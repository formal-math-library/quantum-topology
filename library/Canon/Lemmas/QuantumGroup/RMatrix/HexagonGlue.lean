/-
Linear maps that are multiplicative level by level on an h-adic sum.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiExpansion

/-!
# Linear maps that are multiplicative level by level

Let `A` and `B` be algebras over the power series ring `k⟦X⟧`, `h = X`, with `B` separated, let
`θ` be a sequence in `A` with sum `Θ` and `Φ`, `Ι`, `Ψ` linear maps from `A` to `B`.  If
`Φ θ_m = ∑_{p + r = m} Ι θ_p * Ψ θ_r` for every `m`, then `Φ Θ = Ι Θ * Ψ Θ`
(`Hadic.HasSum.map_eq_mul_of_antidiagonal`), by the Cauchy product of `h`-adic sums.  The
variant `Hadic.HasSum.map_mul_unit_eq_of_antidiagonal` has a unit `u` of `B` in the middle:
from `Φ θ_m = ∑_{p + r = m} Ι θ_p * (u * Ψ θ_r * u⁻¹)` it gives `Φ Θ * u = Ι Θ * u * Ψ Θ`.

This is the passage from the coproduct formulas for the homogeneous parts of the
quasi-R-matrix to the hexagon identities of the universal R-matrix of `U_h(𝔤)`.
-/

open PowerSeries

namespace Hadic

variable (k : Type*) [CommRing k] {A B : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring B]
  [Algebra k⟦X⟧ B]

/-- A linear map `Φ` that is the product of two linear maps `Ι` and `Ψ` level by level on a
sequence `θ` with sum `Θ`, in the sense that `Φ θ_m = ∑_{p + r = m} Ι θ_p * Ψ θ_r` for all
`m`, satisfies `Φ Θ = Ι Θ * Ψ Θ`, the target being separated. -/
theorem HasSum.map_eq_mul_of_antidiagonal [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]
    {θ : ℕ → A} {Θ : A} (hθ : HasSum k θ Θ) (Φ Ι Ψ : A →ₗ[k⟦X⟧] B)
    (hm : ∀ m, Φ (θ m) = ∑ p ∈ Finset.antidiagonal m, Ι (θ p.1) * Ψ (θ p.2)) :
    Φ Θ = Ι Θ * Ψ Θ := by
  refine (hθ.map k Φ).unique k ?_
  have h := (hθ.map k Ι).mul_antidiagonal k (hθ.map k Ψ)
  have e : (fun m => Φ (θ m)) = fun m => ∑ p ∈ Finset.antidiagonal m, Ι (θ p.1) * Ψ (θ p.2) :=
    funext hm
  rw [e]
  exact h

/-- The same with a unit in the middle, for maps of any type of linear maps, such as
homomorphisms of algebras: if `Φ θ_m = ∑_{p + r = m} Ι θ_p * (u * Ψ θ_r * u⁻¹)` for all `m`,
for a unit `u` of the separated target, then `Φ Θ * u = Ι Θ * u * Ψ Θ`. -/
theorem HasSum.map_mul_unit_eq_of_antidiagonal [IsHausdorff (Ideal.span {(X : k⟦X⟧)}) B]
    {F : Type*} [FunLike F A B] [LinearMapClass F k⟦X⟧ A B]
    {θ : ℕ → A} {Θ : A} (hθ : HasSum k θ Θ) (Φ Ι Ψ : F) (u : Bˣ)
    (hm : ∀ m, Φ (θ m) =
      ∑ p ∈ Finset.antidiagonal m, Ι (θ p.1) * ((u : B) * Ψ (θ p.2) * ((u⁻¹ : Bˣ) : B))) :
    Φ Θ * (u : B) = Ι Θ * (u : B) * Ψ Θ := by
  have h := hθ.map_eq_mul_of_antidiagonal k
    ((LinearMap.mulRight k⟦X⟧ (u : B)).comp (Φ : A →ₗ[k⟦X⟧] B)) (Ι : A →ₗ[k⟦X⟧] B)
    ((LinearMap.mulLeft k⟦X⟧ (u : B)).comp (Ψ : A →ₗ[k⟦X⟧] B)) (fun m => by
      simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
        LinearMap.coe_coe]
      rw [hm m, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one])
  simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, LinearMap.mulLeft_apply,
    LinearMap.coe_coe] at h
  rw [h, mul_assoc]

end Hadic
