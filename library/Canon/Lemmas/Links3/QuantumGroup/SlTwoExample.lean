/-
The group-like elements and the coordinates of the vector representation of quantum `sl₂`.
-/
import Canon.Lemmas.Links3.QuantumGroup.WeightRepExample

/-!
# The coordinates of the vector representation of quantum `sl₂`

The two coordinates are functionals on the vector representation, and the group-like elements act on
it by diagonal matrices.
-/

universe u

noncomputable section

namespace Published3.QuantumGroup.WeightRep

open _root_.QuantumGroup

variable (k : Type u) [CommRing k] (q : kˣ)

instance : Module.Finite k (vectorRep k q).V :=
  inferInstanceAs (Module.Finite k (Fin 2 → k))

instance : Module.Free k (vectorRep k q).V :=
  inferInstanceAs (Module.Free k (Fin 2 → k))

/-- The first coordinate on the vector representation. -/
abbrev firstCoord : Module.Dual k (vectorRep k q).V :=
  (LinearMap.proj 0 : (Fin 2 → k) →ₗ[k] k)

/-- The second coordinate on the vector representation. -/
abbrev secondCoord : Module.Dual k (vectorRep k q).V :=
  (LinearMap.proj 1 : (Fin 2 → k) →ₗ[k] k)

/-- The operator of `E` on the vector representation is `(a, b) ↦ (b, 0)`. -/
theorem vectorRep_E_eq (i : Unit) : (vectorRep k q).E i =
    (LinearMap.pi ![LinearMap.proj 1, 0] : Module.End k (Fin 2 → k)) :=
  LinearMap.ext fun v : Fin 2 → k => (vectorRep_E k q i v).trans (by
    funext j
    fin_cases j <;> rfl)

/-- The operator of `F` on the vector representation is `(a, b) ↦ (0, a)`. -/
theorem vectorRep_F_eq (i : Unit) : (vectorRep k q).F i =
    (LinearMap.pi ![0, LinearMap.proj 0] : Module.End k (Fin 2 → k)) :=
  LinearMap.ext fun v : Fin 2 → k => (vectorRep_F k q i v).trans (by
    funext j
    fin_cases j <;> rfl)

/-- The element `K_μ` of a coweight `μ` acts on the vector representation as the diagonal matrix
with the entries `q ^ μ(1)` and `q ^ μ(-1)`. -/
theorem vectorRep_K_eq (μ : ℤ →+ ℤ) : (vectorRep k q).K μ = (LinearMap.pi fun j =>
    ((q ^ μ (![1, -1] j) : kˣ) : k) • LinearMap.proj j : Module.End k (Fin 2 → k)) :=
  (vectorRep k q).linearMap_ext fun x (v : Fin 2 → k) hv =>
      ((vectorRep k q).K_apply μ hv).trans <| by
    funext j
    change ((q ^ μ x : kˣ) : k) * v j = ((q ^ μ (![1, -1] j) : kˣ) : k) * v j
    by_cases hj : ![1, -1] j = x
    · rw [hj]
    · rw [hv j hj, mul_zero, mul_zero]

end Published3.QuantumGroup.WeightRep

end
