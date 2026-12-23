/-
Walls, wall reflections and strong linkage for the linkage relation of a Cartan datum.
-/
import Canon.RootSystem.Highest

/-!
# Walls of the linkage relation

Let `C` be a Cartan datum and `ℓ` a natural number.  The linkage relation at `ℓ` is generated
by the Weyl group, acting on `x + ρ`, and by the translations `∑ i, c i • α_i` with
`ℓ ∣ c i * d i`.  Its reflections are the reflections in the hyperplanes `⟨v, β^∨⟩ = n` of the
positive roots `β` with `ℓ ∣ n * (β, β) / 2`; these hyperplanes are the walls at `ℓ`.  When
`ℓ` is prime to the symmetrizers they are the levels `n ∈ ℓ ℤ` of all roots.

* `QuantumGroup.CartanDatum.IsWallAt C ℓ β n`: the hyperplane `⟨v, β^∨⟩ = n` is a wall.
* `QuantumGroup.CartanDatum.wallReflection C β n`: the reflection in it.
* `QuantumGroup.CartanDatum.IsRegularAt C ℓ x`: `x + ρ` lies on no wall.
* `QuantumGroup.CartanDatum.NotSeparatedAt C ℓ x y`: no wall separates `x + ρ` and `y + ρ`
  strictly, so that the two points lie in the closure of one alcove.
* `QuantumGroup.CartanDatum.StronglyLinkedAt C ℓ y x`: strong linkage `y ↑ x`, a chain of
  dot reflections in walls from `x` down to `y`, none of which raises the weight.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] (C : CartanDatum I)

/-- The hyperplane `⟨v, β^∨⟩ = n` of the positive root `β` is a wall at `ℓ`: the number `ℓ`
divides `n * (β, β) / 2`, so that the reflection `v ↦ s_β v + n β` in the hyperplane is a map
of the linkage relation at `ℓ`. -/
def IsWallAt (ℓ : ℕ) (β : I → ℤ) (n : ℤ) : Prop :=
  β ∈ C.positiveRoots ∧ 2 * (ℓ : ℤ) ∣ n * C.rootNorm β

/-- The reflection `v ↦ v - (⟨v, β^∨⟩ - n) β` of the weight lattice in the hyperplane
`⟨v, β^∨⟩ = n` of the root `β`. -/
def wallReflection (β : I → ℤ) (n : ℤ) (v : I → ℤ) : I → ℤ :=
  v - (C.corootPairing β v - n) • C.toWeight β

/-- The weight `x` is regular at `ℓ`: the point `x + ρ` lies on no wall at `ℓ`. -/
def IsRegularAt (ℓ : ℕ) (x : I → ℤ) : Prop :=
  ∀ β n, C.IsWallAt ℓ β n → C.corootPairing β (x + C.rho) ≠ n

/-- No wall at `ℓ` separates the points `x + ρ` and `y + ρ` strictly: no wall has one of
them strictly on one side and the other strictly on the other side. -/
def NotSeparatedAt (ℓ : ℕ) (x y : I → ℤ) : Prop :=
  ∀ β n, C.IsWallAt ℓ β n →
    ¬ (C.corootPairing β (x + C.rho) < n ∧ n < C.corootPairing β (y + C.rho)) ∧
    ¬ (C.corootPairing β (y + C.rho) < n ∧ n < C.corootPairing β (x + C.rho))

/-- Strong linkage at `ℓ`: the weight `y` is strongly linked to `x` when `y + ρ` is reached
from `x + ρ` by a chain of reflections in walls at `ℓ`, each applied to a point that is not
below the wall, so that no step raises the weight. -/
def StronglyLinkedAt (ℓ : ℕ) : (I → ℤ) → (I → ℤ) → Prop :=
  Relation.ReflTransGen fun y x => ∃ β n, C.IsWallAt ℓ β n ∧
    n ≤ C.corootPairing β (x + C.rho) ∧ y + C.rho = C.wallReflection β n (x + C.rho)

variable {C}

/-- A weight is strongly linked to itself. -/
theorem StronglyLinkedAt.refl (ℓ : ℕ) (x : I → ℤ) : C.StronglyLinkedAt ℓ x x :=
  Relation.ReflTransGen.refl

/-- Strong linkage is transitive. -/
theorem StronglyLinkedAt.trans {ℓ : ℕ} {x y z : I → ℤ} (h : C.StronglyLinkedAt ℓ z y)
    (h' : C.StronglyLinkedAt ℓ y x) : C.StronglyLinkedAt ℓ z x :=
  Relation.ReflTransGen.trans h h'

/-- The dot reflection of `x` in a wall that `x + ρ` is not below is strongly linked to
`x`. -/
theorem StronglyLinkedAt.of_wallReflection {ℓ : ℕ} {β : I → ℤ} {n : ℤ}
    (h : C.IsWallAt ℓ β n) {x y : I → ℤ} (hn : n ≤ C.corootPairing β (x + C.rho))
    (hy : y + C.rho = C.wallReflection β n (x + C.rho)) : C.StronglyLinkedAt ℓ y x :=
  Relation.ReflTransGen.single ⟨β, n, h, hn, hy⟩

/-- No wall separates a point from itself. -/
theorem NotSeparatedAt.refl (ℓ : ℕ) (x : I → ℤ) : C.NotSeparatedAt ℓ x x :=
  fun _ _ _ => ⟨fun h => absurd (h.1.trans h.2) (lt_irrefl _),
    fun h => absurd (h.1.trans h.2) (lt_irrefl _)⟩

/-- The relation of not being separated by a wall is symmetric. -/
theorem NotSeparatedAt.symm {ℓ : ℕ} {x y : I → ℤ} (h : C.NotSeparatedAt ℓ x y) :
    C.NotSeparatedAt ℓ y x :=
  fun β n hw => ⟨(h β n hw).2, (h β n hw).1⟩

/-- If no wall separates `x + ρ` and `y + ρ` strictly and `x + ρ` is strictly above a wall,
then `y + ρ` is not below it. -/
theorem NotSeparatedAt.le_of_lt {ℓ : ℕ} {x y : I → ℤ} (h : C.NotSeparatedAt ℓ x y)
    {β : I → ℤ} {n : ℤ} (hw : C.IsWallAt ℓ β n) (hx : n < C.corootPairing β (x + C.rho)) :
    n ≤ C.corootPairing β (y + C.rho) :=
  not_lt.mp fun hy => (h β n hw).2 ⟨hy, hx⟩

/-- If no wall separates `x + ρ` and `y + ρ` strictly and `x + ρ` is strictly below a wall,
then `y + ρ` is not above it. -/
theorem NotSeparatedAt.le_of_gt {ℓ : ℕ} {x y : I → ℤ} (h : C.NotSeparatedAt ℓ x y)
    {β : I → ℤ} {n : ℤ} (hw : C.IsWallAt ℓ β n) (hx : C.corootPairing β (x + C.rho) < n) :
    C.corootPairing β (y + C.rho) ≤ n :=
  not_lt.mp fun hy => (h β n hw).1 ⟨hx, hy⟩

/-- The reflection in a hyperplane fixes the points of the hyperplane. -/
theorem wallReflection_of_corootPairing_eq {β : I → ℤ} {n : ℤ} {v : I → ℤ}
    (h : C.corootPairing β v = n) : C.wallReflection β n v = v := by
  rw [wallReflection, h, sub_self, zero_smul, sub_zero]

end CartanDatum

end QuantumGroup
