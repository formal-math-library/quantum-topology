/-
Twists along the handles of a handlebody, in a group.
-/
import Canon.Lyubashenko.Proofs.MappingClass.Moves

/-!
# Twists along the handles

Cut a surface of genus `g` along the meridians of a handlebody. Twists about curves in the
resulting planar surface, whose holes are `X₁∨, X₁, …, X_g∨, X_g` in this order, are ribbon twists
of segments; `d k` goes round `X_k`, `e k` round `X₁∨ … X_k∨`, `z k` round `X₁∨ … X_k`, `zL k`
round `X_k∨ X_k`, `a k` round `X_k X_{k+1}∨`, `s k` round `X_{k-1} … X_{k+1}∨` and `γ k` round
`X₁∨ … X_{k-1}` and `X_{k+1}∨`. The twist `b k` is the fusion with a loop along the handle `k`.
The relations collected here are those that ribbon twists and fusion satisfy; those of the mapping
class group follow from them.

## Main definitions

* `Lyubashenko.MappingClass.HandleData`: the elements.
* `Lyubashenko.MappingClass.HandleData.IsHandleTwists`: their relations.
* `Lyubashenko.MappingClass.HandleData.thereBack`: the products there and back along the chain.
-/

namespace Lyubashenko.MappingClass

/-- Elements of a group named after the twists along the handles. -/
structure HandleData (G : Type*) where
  /-- The meridian of a handle. -/
  d : ℕ → G
  /-- The loop along a handle. -/
  b : ℕ → G
  /-- The first handles up to the first side of the last. -/
  e : ℕ → G
  /-- The curve joining a handle to the next. -/
  a : ℕ → G
  /-- The block of the first handles. -/
  z : ℕ → G
  /-- The boundary of a handle. -/
  zL : ℕ → G
  /-- The segment between the neighbours of a handle. -/
  s : ℕ → G
  /-- The block before a handle with the first side of the next. -/
  γ : ℕ → G

variable {G : Type*} [Group G]

namespace HandleData

variable (T : HandleData G)

/-- The product there and back along the chain of the first `k` handles. -/
def thereBack : ℕ → G
  | 0 => 1
  | 1 => T.b 1 * (T.d 1 * T.d 1) * T.b 1
  | k + 2 => T.b (k + 2) * (T.a (k + 1) * thereBack (k + 1) * T.a (k + 1)) * T.b (k + 2)

/-- The curve that `thereBack k` makes of `a k`. -/
def skipSide (k : ℕ) : G :=
  (T.a k)⁻¹ * (T.z k)⁻¹ * (T.e k * T.d k * (T.d (k + 1) * T.e (k + 1)))

/-- The curve that `b k * d k * d k * b k` makes of `e k`. -/
def flipPrefix (k : ℕ) : G :=
  (T.e k)⁻¹ * (T.zL k)⁻¹ * (T.d k * T.d k) * (T.z (k - 1) * T.z k)

/-- The curve that `b k * d k * d k * b k` makes of `skipSide k`. -/
def flipSkip (k : ℕ) : G :=
  (T.skipSide k)⁻¹ * (T.zL k)⁻¹ * (T.d k * T.d k) * (T.γ k * T.e (k + 1))

/-- The four holes of the lantern at the handle `k`. -/
def lanternHoles (k : ℕ) : G := T.e (k + 1) * T.e (k - 1) * T.a (k - 1) * T.a k

/-- The curve of the lantern at the handle `k` round its first and last small hole. -/
def outerPair (k : ℕ) : G := (T.e k)⁻¹ * T.lanternHoles k * (T.s k)⁻¹

/-- **The relations of twists along `g` handles.** -/
structure IsHandleTwists (g : ℕ) : Prop where
  /-- The first prefix is the first meridian. -/
  e_one : T.e 1 = T.d 1
  /-- The empty block. -/
  z_zero : T.z 0 = 1
  /-- The first block is the first handle. -/
  zL_one : T.zL 1 = T.z 1
  /-- The twist round a torus with one hole. -/
  pow_six : ∀ {k}, 1 ≤ k → k ≤ g → (T.d k * T.b k) ^ 6 = T.zL k
  /-- Meridians commute. -/
  d_d : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → Commute (T.d i) (T.d j)
  /-- A meridian and a prefix. -/
  d_e : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → Commute (T.d i) (T.e j)
  /-- A meridian and a joining curve. -/
  d_a : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j < g → Commute (T.d i) (T.a j)
  /-- A meridian and a block. -/
  d_z : ∀ {i j}, 1 ≤ i → i ≤ g → j ≤ g → Commute (T.d i) (T.z j)
  /-- A meridian and the boundary of its handle. -/
  d_zL : ∀ {k}, 1 ≤ k → k ≤ g → Commute (T.d k) (T.zL k)
  /-- Prefixes commute. -/
  e_e : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → Commute (T.e i) (T.e j)
  /-- A prefix and a joining curve. -/
  e_a : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j < g → Commute (T.e i) (T.a j)
  /-- A prefix and a block. -/
  e_z : ∀ {i j}, 1 ≤ i → i ≤ g → j ≤ g → Commute (T.e i) (T.z j)
  /-- A prefix contains the earlier handles. -/
  e_zL : ∀ {k}, 1 ≤ k → k < g → Commute (T.e (k + 1)) (T.zL k)
  /-- Joining curves commute. -/
  a_a : ∀ {i j}, 1 ≤ i → i < g → 1 ≤ j → j < g → Commute (T.a i) (T.a j)
  /-- A joining curve and a block that it does not cross. -/
  a_z : ∀ {i j}, 1 ≤ i → i < g → j ≤ g → i ≠ j → Commute (T.a i) (T.z j)
  /-- Loops along different handles. -/
  b_b : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → i ≠ j → Commute (T.b i) (T.b j)
  /-- A loop and the meridian of another handle. -/
  b_d : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → i ≠ j → Commute (T.b i) (T.d j)
  /-- A loop and another prefix. -/
  b_e : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → i ≠ j → Commute (T.b i) (T.e j)
  /-- A loop and a joining curve that misses it. -/
  b_a : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j < g → i ≠ j → i ≠ j + 1 →
    Commute (T.b i) (T.a j)
  /-- A loop and a block. -/
  b_z : ∀ {i j}, 1 ≤ i → i ≤ g → j ≤ g → Commute (T.b i) (T.z j)
  /-- A loop and the boundary of a handle. -/
  b_zL : ∀ {i j}, 1 ≤ i → i ≤ g → 1 ≤ j → j ≤ g → Commute (T.b i) (T.zL j)
  /-- The segment between the neighbours and the loop between them. -/
  s_b : ∀ {k}, 2 ≤ k → k < g → Commute (T.s k) (T.b k)
  /-- The segment between the neighbours and the holes inside and outside it. -/
  s_planar : ∀ {k}, 2 ≤ k → k < g →
    Commute (T.s k) (T.e (k + 1)) ∧ Commute (T.s k) (T.e (k - 1)) ∧
      Commute (T.s k) (T.a (k - 1)) ∧ Commute (T.s k) (T.a k)
  /-- The curve round a handle and what it misses. -/
  γ_commute : ∀ {k}, 1 ≤ k → k < g →
    Commute (T.γ k) (T.b k) ∧ Commute (T.γ k) (T.d k) ∧ Commute (T.γ k) (T.zL k) ∧
      Commute (T.γ k) (T.e (k + 1))
  /-- The meridian crosses the loop once. -/
  d_braid : ∀ {k}, 1 ≤ k → k ≤ g → Braids (T.d k) (T.b k)
  /-- A prefix crosses the last loop once. -/
  e_braid : ∀ {k}, 1 ≤ k → k ≤ g → Braids (T.e k) (T.b k)
  /-- A joining curve crosses the loop before it once. -/
  a_braid : ∀ {k}, 1 ≤ k → k < g → Braids (T.a k) (T.b k)
  /-- A joining curve crosses the loop after it once. -/
  a_braid' : ∀ {k}, 1 ≤ k → k < g → Braids (T.a k) (T.b (k + 1))
  /-- The segment crosses the loop at its start once. -/
  s_braid : ∀ {k}, 2 ≤ k → k < g → Braids (T.s k) (T.b (k - 1))
  /-- The segment crosses the loop at its end once. -/
  s_braid' : ∀ {k}, 2 ≤ k → k < g → Braids (T.s k) (T.b (k + 1))
  /-- The curve round a handle crosses the next loop once. -/
  γ_braid : ∀ {k}, 1 ≤ k → k < g → Braids (T.γ k) (T.b (k + 1))
  /-- The lantern round the block and the next side is a conjugate of a twist. -/
  skipSide_braid : ∀ {k}, 1 ≤ k → k < g → Braids (T.skipSide k) (T.b k)
  /-- The lantern of a prefix and its handle is a conjugate of a twist. -/
  flipPrefix_braid : ∀ {k}, 1 ≤ k → k ≤ g → Braids (T.flipPrefix k) (T.b k)
  /-- The lantern of a skipped side and its handle is a conjugate of a twist. -/
  flipSkip_braid : ∀ {k}, 1 ≤ k → k < g → Braids (T.flipSkip k) (T.b k)
  /-- The pair of outer holes of a lantern is a conjugate of a twist. -/
  outerPair_braid : ∀ {k}, 2 ≤ k → k < g → Braids (T.outerPair k) (T.b k)

/-- The relations on a closed surface: the whole is nothing. -/
structure IsClosedHandleTwists (g : ℕ) : Prop extends T.IsHandleTwists g where
  /-- All but the last side is the last side. -/
  e_last : T.e g = T.d g
  /-- The whole block is nothing. -/
  z_last : T.z g = 1

end HandleData

end Lyubashenko.MappingClass
