/-
Cochains pulled back along local chain operators and twisted by a cocycle.
-/
import Canon.Lemmas.TopologicalFour.LTwoSignature.Local
import Mathlib.LinearAlgebra.Finsupp.LSum

/-!
# Twisting local operators on based chains

Let `D` be a linear map between free abelian groups whose bases sit at points of a metric space,
let `c` be a cocycle on near pairs with values in `Γ`, and let `Γ` act on `M`.  The twisted
pullback of an `M`-valued cochain along `D` moves each value along `c`.  It is functorial on
operators that move points by a bounded amount, so identities between local operators twist.

## Main results

* `TopologicalFour.LTwo.pullback_comp`, `TopologicalFour.LTwo.pullback_id`: functoriality.
* `TopologicalFour.LTwo.pullback_eq_twist_mulVec`: for coefficients in `ℂ[Γ]` it is the product
  with the twisted matrix.
-/

open Finsupp Matrix

noncomputable section

namespace TopologicalFour.LTwo

variable {X : Type*} {Γ : Type*} [Group Γ] {M : Type*} [AddCommGroup M]
  (act : Γ →* AddMonoid.End M) (c : X → X → Γ) {I J K : Type*} {p : I → X} {q : J → X} {u : K → X}

/-- The twisted pullback of a cochain along an operator on based chains. -/
def pullback (p : I → X) (q : J → X) (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (φ : J → M) (i : I) : M :=
  (D (single i 1)).sum fun j m => m • act (c (p i) (q j)) (φ j)

/-- The twisted pullback along a sum. -/
theorem pullback_add (D E : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (φ : J → M) :
    pullback act c p q (D + E) φ = pullback act c p q D φ + pullback act c p q E φ :=
  funext fun _ => sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

/-- The twisted pullback along a difference. -/
theorem pullback_sub (D E : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (φ : J → M) :
    pullback act c p q (D - E) φ = pullback act c p q D φ - pullback act c p q E φ :=
  funext fun _ => sum_sub_index fun _ _ _ => sub_smul _ _ _

/-- The twisted pullback along zero. -/
theorem pullback_zero (φ : J → M) :
    pullback act c p q (0 : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) φ = 0 :=
  funext fun _ => sum_zero_index

/-- The twisted pullback is additive in the cochain. -/
theorem pullback_add_cochain (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) (φ ψ : J → M) :
    pullback act c p q D (φ + ψ) = pullback act c p q D φ + pullback act c p q D ψ := by
  funext i
  simp [pullback, Finsupp.sum_add, smul_add]

/-- The twisted pullback of the zero cochain. -/
theorem pullback_zero_cochain (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) :
    pullback act c p q D (0 : J → M) = 0 := by
  funext i
  simp [pullback]

/-- Only the values on the support matter. -/
theorem pullback_congr (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ)) {φ ψ : J → M} (i : I)
    (h : ∀ j ∈ (D (single i 1)).support, φ j = ψ j) :
    pullback act c p q D φ i = pullback act c p q D ψ i :=
  Finsupp.sum_congr fun j hj => by rw [h j hj]

variable [PseudoMetricSpace X]

/-- The twisted pullback along the identity. -/
theorem pullback_id {ρ : ℝ} (hρ : 0 ≤ ρ) (hc : IsLocalCocycle ρ c) (φ : I → M) :
    pullback act c p p LinearMap.id φ = φ := by
  funext i
  have h1 : c (p i) (p i) = 1 :=
    mul_eq_left.1 (hc (p i) (p i) (p i) (by simp [hρ]) (by simp [hρ]) (by simp [hρ]))
  simp [pullback, h1]

/-- Twisted pullbacks along local operators compose. -/
theorem pullback_comp {ρ r s : ℝ} (hc : IsLocalCocycle ρ c) (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (E : (J →₀ ℤ) →ₗ[ℤ] (K →₀ ℤ)) (φ : K → M) (i : I) (hr : 0 ≤ r) (hs : 0 ≤ s) (hρ : r + s ≤ ρ)
    (hD : ∀ j ∈ (D (single i 1)).support, dist (p i) (q j) ≤ r)
    (hE : ∀ j ∈ (D (single i 1)).support, ∀ k ∈ (E (single j 1)).support,
      dist (q j) (u k) ≤ s) :
    pullback act c p u (E ∘ₗ D) φ i = pullback act c p q D (pullback act c q u E φ) i := by
  have hsum : E (D (single i 1)) = (D (single i 1)).sum fun j m => m • E (single j 1) := by
    conv_lhs => rw [← (D (single i 1)).sum_single]
    rw [map_finsuppSum]
    exact Finsupp.sum_congr fun j _ => by rw [← map_smul, smul_single_one]
  simp only [pullback, LinearMap.comp_apply, hsum]
  refine (sum_sum_index (h := fun k m => m • act (c (p i) (u k)) (φ k)) (fun _ => zero_smul _ _)
    fun _ _ _ => add_smul _ _ _).trans ?_
  refine Finsupp.sum_congr fun j hj => ?_
  refine (sum_smul_index (h := fun k m => m • act (c (p i) (u k)) (φ k))
    fun _ => zero_smul _ _).trans ?_
  rw [map_finsuppSum, smul_sum]
  refine Finsupp.sum_congr fun k hk => ?_
  rw [← hc _ (q j) _ ((hD j hj).trans (by linarith)) ((hE j hj k hk).trans (by linarith))
    ((dist_triangle _ (q j) _).trans ((add_le_add (hD j hj) (hE j hj k hk)).trans hρ)),
    map_mul, map_zsmul, mul_smul]
  rfl

omit [PseudoMetricSpace X] in
/-- For coefficients in the group algebra the pullback is the product with the twisted matrix of
the coefficients of the operator. -/
theorem pullback_eq_twist_mulVec [Fintype J] (D : (I →₀ ℤ) →ₗ[ℤ] (J →₀ ℤ))
    (act : Γ →* AddMonoid.End (MonoidAlgebra ℂ Γ))
    (hact : ∀ g m, act g m = MonoidAlgebra.single g 1 * m) (φ : J → MonoidAlgebra ℂ Γ) :
    pullback act c p q D φ =
      twist c p q (Matrix.of fun i j => ((D (single i 1) j : ℤ) : ℂ)) *ᵥ φ := by
  funext i
  refine (sum_fintype _ (fun j (m : ℤ) => m • act (c (p i) (q j)) (φ j))
    fun _ => zero_smul _ _).trans ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = MonoidAlgebra.single _ _ * φ j
  rw [hact, ← smul_mul_assoc, ← Int.cast_smul_eq_zsmul ℂ, MonoidAlgebra.smul_single, smul_eq_mul,
    mul_one]
  rfl

end TopologicalFour.LTwo
