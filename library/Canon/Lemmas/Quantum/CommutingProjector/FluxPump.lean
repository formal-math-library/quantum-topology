/-
Threading a flux into a finite system of commuting projections pumps no charge.
-/
import Canon.Lemmas.Quantum.CommutingProjector.EigenprojectionResponse
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# A flux in a finite system of commuting projections

Let `U` be a periodic path of unitaries with generator `Q₁`, let `Sup` and `Sdown` be such that
the twisted element `S t = U t * Sup * U t* + Sdown` has integer spectrum for every `t`, and let
the charge `Q` commute with `U` and with `Sdown`.  The charge in the least eigenspace of `S t` is
periodic in `t`, and its derivative is the value of one fixed element in a state in which no
element seen only by `Sup` lowers the energy.  So, if that value is near `σ` in every such state,
then `σ` is small.

* `CommutingProjector.conjHom`: conjugation by a unitary as an algebra homomorphism.
* `CommutingProjector.fluxResponse`: the fixed element.
* `CommutingProjector.norm_le_of_flux`: the estimate.
-/

open Polynomial Finset ComplexOrder

namespace CommutingProjector

section Conj

variable {B : Type*} [Ring B] [StarMul B] [Algebra ℂ B]

/-- Conjugation `x ↦ u x u*` by a unitary as an algebra homomorphism. -/
def conjHom {u : B} (hu : u ∈ unitary B) : B →ₐ[ℂ] B :=
  AlgHom.ofLinearMap ((LinearMap.mulLeft ℂ u).comp (LinearMap.mulRight ℂ (star u)))
    (by simp [Unitary.mul_star_self_of_mem hu])
    (fun x y => by
      simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]
      calc u * (x * y * star u) = u * x * (1 * (y * star u)) := by simp [mul_assoc]
        _ = u * (x * star u) * (u * (y * star u)) := by
          rw [← Unitary.star_mul_self_of_mem hu]; simp only [mul_assoc])

/-- Conjugation by a unitary on an element. -/
theorem conjHom_apply {u : B} (hu : u ∈ unitary B) (x : B) : conjHom hu x = u * x * star u := by
  simp [conjHom, mul_assoc]

end Conj

variable {B : Type*} [NormedRing B] [StarRing B] [NormedAlgebra ℂ B] [StarModule ℂ B]

/-- The element whose value in the states near the ground state is the charge pumped by a flux:
the commutator of the `j⁻²` action on `[Sup, Q]` with `i [Q₁, Sup]`. -/
noncomputable def fluxResponse (N : ℕ) (Sup Q₁ Q : B) : B :=
  adCalc N Sup invSq (Sup * Q - Q * Sup) * (Complex.I • (Q₁ * Sup - Sup * Q₁)) -
    Complex.I • (Q₁ * Sup - Sup * Q₁) * adCalc N Sup invSq (Sup * Q - Q * Sup)

variable [ContinuousStar B] [Nontrivial B]

/-- Threading a flux into a finite system of integer spectrum pumps no charge: if the flux
response is within `ε` of `σ` in every state in which the elements seen only by `Sup` do not
lower the energy, then `‖σ‖ ≤ ε`. -/
theorem norm_le_of_flux (τ : B →L[ℂ] ℂ) (hτ : ∀ x y, τ (x * y) = τ (y * x))
    (hpos : ∀ x, 0 ≤ τ (star x * x)) (hfaith : ∀ x, τ (star x * x) = 0 → x = 0)
    {U : ℝ → B} {Q₁ Q Sup Sdown : B} {T : ℝ} (hT : 0 < T) (hQ₁ : IsSelfAdjoint Q₁)
    (hU : ∀ t, HasDerivAt U (Complex.I • (Q₁ * U t)) t) (hUu : ∀ t, U t ∈ unitary B)
    (hUQ₁ : ∀ t, Commute (U t) Q₁) (hUQ : ∀ t, Commute (U t) Q) (hper : U T = U 0)
    {N M : ℕ} (hsaUp : IsSelfAdjoint Sup) (hsaDown : IsSelfAdjoint Sdown)
    (hSup : aeval Sup (fallPoly M) = 0)
    (hS : ∀ t, aeval (U t * Sup * star (U t) + Sdown) (fallPoly N) = 0)
    (hUD : ∀ t, Commute (U t * Sup * star (U t)) Sdown) (hDQ : Commute Sdown Q)
    (hxD : ∀ t, Commute (U t * (Sup * Q - Q * Sup) * star (U t)) Sdown) {σ : ℂ} {ε : ℝ}
    (h : ∀ ω : B →ₗ[ℂ] ℂ, ω 1 = 1 → (∀ x, 0 ≤ ω (star x * x)) →
      (∀ y, (∀ t, Commute (U t * y * star (U t)) Sdown) →
        0 ≤ ω (star y * (Sup * y - y * Sup))) →
      ‖ω (fluxResponse M Sup Q₁ Q) - σ‖ ≤ ε) :
    ‖σ‖ ≤ ε := by
  set S : ℝ → B := fun t => U t * Sup * star (U t) + Sdown with hSdef
  have hsa : ∀ t, IsSelfAdjoint (S t) := fun t => (hsaUp.conjugate (U t)).add hsaDown
  set J := Complex.I • (Q₁ * Sup - Sup * Q₁) with hJ
  set x := Sup * Q - Q * Sup with hxdef
  set F := adCalc M Sup invSq x with hFdef
  have hd : ∀ t, HasDerivAt S (U t * J * star (U t)) t := fun t => by
    have h1 := (((hU t).mul_const Sup).mul (hU t).star).add_const Sdown
    refine h1.congr_deriv ?_
    rw [star_smul, star_mul, hQ₁.star_eq, Complex.star_def, Complex.conj_I, hJ]
    simp only [smul_mul_assoc, mul_smul_comm, neg_smul, mul_sub, sub_mul, smul_sub, mul_neg,
      ← sub_eq_add_neg]
    have hU' : Commute (star (U t)) Q₁ := by
      simpa [hQ₁.star_eq] using (hUQ₁ t).symm.star_star.symm
    congr 2
    · rw [← (hUQ₁ t).eq]; simp only [mul_assoc]
    · rw [hU'.eq]; simp only [mul_assoc]
  have hdiff : Differentiable ℝ S := fun t => (hd t).differentiableAt
  classical
  obtain ⟨k₀, hk₀, hne₀⟩ : ∃ k ≤ N, eigIdem N (S 0) k ≠ 0 := by
    by_contra hall
    push Not at hall
    have := sum_eigIdem N (S 0)
    rw [sum_eq_zero fun k hk => hall k (Nat.lt_succ_iff.1 (mem_range.1 hk))] at this
    exact zero_ne_one this
  have hex : ∃ k, k ≤ N ∧ eigIdem N (S 0) k ≠ 0 := ⟨k₀, hk₀, hne₀⟩
  set m := Nat.find hex with hmdef
  obtain ⟨hm, hne⟩ := Nat.find_spec hex
  have hneT : ∀ t, eigIdem N (S t) m ≠ 0 := fun t ht =>
    hne ((eigIdem_eq_zero_iff hdiff hS hm t 0).1 ht)
  have hlow : ∀ t, ∀ k < m, eigIdem N (S t) k = 0 := fun t k hk =>
    (eigIdem_eq_zero_iff hdiff hS (le_trans hk.le hm) 0 t).1
      (not_not.1 fun hk' => Nat.find_min hex hk ⟨le_trans hk.le hm, hk'⟩)
  set G : ℝ → B := fun t => eigIdem N (S t) m with hGdef
  have hGsa : ∀ t, star (G t) = G t := fun t => star_eigIdem (hsa t) m
  have hGG : ∀ t, G t * G t = G t := fun t => by
    rw [hGdef]; simp only; rw [eigIdem_mul (hS t) hm hm, if_pos rfl]
  have hnorm : ∀ t, 0 < τ (G t) := fun t => by
    have h0 := hpos (G t)
    rw [hGsa, hGG] at h0
    refine h0.lt_of_ne fun he => hneT t (hfaith (G t) ?_)
    rw [hGsa, hGG, ← he]
  -- the derivative of the charge
  have hUS : ∀ t, Commute (star (U t)) Q := fun t =>
    Commute.units_inv_left (u := Unitary.toUnits ⟨U t, hUu t⟩) (hUQ t)
  have hb : ∀ t, S t * Q - Q * S t = conjHom (hUu t) x := fun t => by
    rw [conjHom_apply, hxdef, hSdef]
    simp only [add_mul, mul_add, hDQ.eq, add_sub_add_right_eq_sub, mul_sub, sub_mul]
    congr 1
    · rw [mul_assoc _ (star (U t)), (hUS t).eq]; simp only [mul_assoc]
    · rw [← mul_assoc Q, ← mul_assoc Q, ← (hUQ t).eq]; simp only [mul_assoc]
  have hF : ∀ t, adCalc N (S t) invSq (conjHom (hUu t) x) = conjHom (hUu t) F := fun t => by
    rw [hFdef, map_adCalc (conjHom (hUu t))]
    simp only [conjHom_apply, hSdef]
    refine adCalc_add_left ?_ (hS t) (hUD t) (hxD t) invSq
    rw [← conjHom_apply (hUu t) Sup, aeval_algHom_apply, hSup, map_zero]
  have hq : ∀ t, HasDerivAt (fun t => τ (G t * Q))
      (τ (G t * conjHom (hUu t) (fluxResponse M Sup Q₁ Q))) t := fun t => by
    have h1 := hasDerivAt_apply_eigIdem_mul (hS t) hm τ hτ (path := S) (t := t) rfl hS (hd t) Q
    convert h1 using 1
    rw [hb, hF, fluxResponse, map_sub (conjHom (hUu t)), map_mul (conjHom (hUu t)),
      map_mul (conjHom (hUu t)), ← hJ, ← hxdef, ← hFdef, conjHom_apply _ J]
  have hc0 : ∀ t, τ (G t) = τ (G 0) := by
    have hd0 : ∀ t, HasDerivAt (fun t => τ (G t * 1)) 0 t := fun t => by
      have h1 := hasDerivAt_apply_eigIdem_mul (hS t) hm τ hτ (path := S) (t := t) rfl hS (hd t) 1
      convert h1 using 1
      simp
    intro t
    have := is_const_of_deriv_eq_zero (fun t => (hd0 t).differentiableAt)
      (fun t => (hd0 t).deriv) t 0
    simpa using this
  -- the states
  have hinv : 0 ≤ (τ (G 0))⁻¹ := by
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 (hnorm 0).le
    refine Complex.nonneg_iff.2 ⟨?_, ?_⟩
    · rw [Complex.inv_re]; exact div_nonneg hre (Complex.normSq_nonneg _)
    · rw [Complex.inv_im, ← him]; simp
  refine norm_le_of_periodic (f := fun t => τ (G t * Q) / τ (G 0)) hT
    (fun t => (hq t).div_const _) (fun t => ?_)
    (by simp only [hGdef, hSdef, hper])
  have := h (((τ (G 0))⁻¹ • τ.toLinearMap).comp ((LinearMap.mulLeft ℂ (G t)).comp
    (conjHom (hUu t)).toLinearMap)) ?_ (fun y => ?_) (fun y hy => ?_)
  · simpa [div_eq_inv_mul] using this
  · simp [← hc0 t, (hnorm t).ne']
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    refine mul_nonneg (hinv) ?_
    have h2 : τ (G t * conjHom (hUu t) (star y * y)) =
        τ (star (y * star (U t) * G t) * (y * star (U t) * G t)) := by
      rw [star_mul, star_mul, star_star, hGsa, conjHom_apply]
      conv_lhs => rw [← hGG t, mul_assoc, hτ]
      simp only [mul_assoc]
    rw [h2]
    exact hpos _
  · simp only [LinearMap.comp_apply, AlgHom.toLinearMap_apply, LinearMap.mulLeft_apply,
      LinearMap.smul_apply, ContinuousLinearMap.coe_coe, smul_eq_mul]
    refine mul_nonneg (hinv) ?_
    have h3 := apply_commutator_nonneg (hS t) (hsa t) hm (hlow t) τ hτ hpos
      (conjHom (hUu t) y)
    have h4 : conjHom (hUu t) (star y * (Sup * y - y * Sup)) = star (conjHom (hUu t) y) *
        (S t * conjHom (hUu t) y - conjHom (hUu t) y * S t) := by
      have hy' : Commute (conjHom (hUu t) y) Sdown := by
        rw [conjHom_apply]; exact hy t
      rw [map_mul, map_sub, map_mul, map_mul, hSdef]
      simp only [add_mul, mul_add, hy'.eq, add_sub_add_right_eq_sub]
      rw [← conjHom_apply (hUu t) Sup]
      congr 1
      simp [conjHom_apply, mul_assoc]
    rw [h4]
    exact h3

end CommutingProjector
