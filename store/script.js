// List of products
const products = [
  { name: "Sneakers", price: 59.99, emoji: "👟" },
  { name: "T-Shirt", price: 19.99, emoji: "👕" },
  { name: "Watch", price: 99.99, emoji: "⌚" },
  { name: "Backpack", price: 39.99, emoji: "🎒" },
  { name: "Headphones", price: 79.99, emoji: "🎧" },
  { name: "Sunglasses", price: 24.99, emoji: "🕶️" },
];

let cartCount = 0;
const grid = document.getElementById("products");
const countText = document.getElementById("cart-count");

// Show each product as a card
products.forEach((p) => {
  const card = document.createElement("div");
  card.className = "card";
  card.innerHTML = `
    <div class="emoji">${p.emoji}</div>
    <h3>${p.name}</h3>
    <p class="price">$${p.price}</p>
    <button>Add to cart</button>
  `;

  // Add to cart click
  card.querySelector("button").addEventListener("click", () => {
    cartCount++;
    countText.textContent = cartCount;
  });

  grid.appendChild(card);
});
