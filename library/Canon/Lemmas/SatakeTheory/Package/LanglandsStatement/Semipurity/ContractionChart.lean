import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial

/-!
# Charts of contracting group actions on affine spaces

A map of polynomial rings with positive weights that is homogeneous and bijective on linear parts
is bijective. So, when a group `U` with coordinates of positive weights acts homogeneously on an
affine space `W` with positive weights and some of the coordinates of `W` restrict to a basis of
forms on the tangent of the orbit at the origin, the action is an isomorphism `U × S → W` for the
subspace `S` where these coordinates vanish. It commutes with `U`, so an equivariant module on
`W` is the functions of `U` tensor its invariants.

## Main results

* `MvPolynomial.bijective_of_bijective_linearPart`: triangularity by weights.
-/

noncomputable section

open MvPolynomial

universe u

namespace SatakePackage.MvPolynomial

variable {k : Type u} [Field k] {σ τ : Type*}

/-- The coefficient of a variable in a product. -/
theorem coeff_single_one_mul (j : σ) (p q : MvPolynomial σ k) :
    coeff (Finsupp.single j 1) (p * q) =
      constantCoeff p * coeff (Finsupp.single j 1) q +
        coeff (Finsupp.single j 1) p * constantCoeff q := by
  classical
  rw [coeff_mul, Finsupp.antidiagonal_single, Finset.sum_map,
    show Finset.antidiagonal 1 = {((0 : ℕ), (1 : ℕ)), (1, 0)} by decide,
    Finset.sum_pair (by decide)]
  simp [constantCoeff_eq]

/-- Outside a variable, a monomial of weight `d` has only variables of weight below `d`. -/
theorem weight_lt_of_ne_single {w : τ → ℕ} (hw : ∀ j, 0 < w j) {m : τ →₀ ℕ} {d : ℕ}
    (hm : Finsupp.weight w m = d) {j : τ} (hj : j ∈ m.support) (hne : m ≠ Finsupp.single j 1) :
    w j < d := by
  classical
  have h1 : 1 ≤ m j := Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 hj)
  obtain ⟨r, rfl⟩ : ∃ r, m = Finsupp.single j 1 + r :=
    ⟨m - Finsupp.single j 1, (add_tsub_cancel_of_le (Finsupp.single_le_iff.2 h1)).symm⟩
  have hr : r ≠ 0 := fun h => hne (by rw [h, add_zero])
  obtain ⟨l, hl⟩ := Finsupp.support_nonempty_iff.2 hr
  have hle : w l ≤ Finsupp.weight w r :=
    Finsupp.le_weight_of_ne_zero' (w := w) (Finsupp.mem_support_iff.1 hl)
  rw [map_add, Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul] at hm
  have := hw l
  omega

/-- A homogeneous map of polynomial rings with positive weights that is bijective on linear
parts is bijective. -/
theorem bijective_of_bijective_linearPart [Fintype σ] [Fintype τ] {wσ : σ → ℕ} {wτ : τ → ℕ}
    (hτ : ∀ j, 0 < wτ j) (φ : MvPolynomial σ k →ₐ[k] MvPolynomial τ k)
    (hφ : ∀ i, IsWeightedHomogeneous wτ (φ (X i)) (wσ i))
    (hlin : Function.Bijective (Fintype.linearCombination k
      fun i j => coeff (Finsupp.single j 1) (φ (X i)))) :
    Function.Bijective φ := by
  classical
  have key : ∀ d j, wτ j = d → X j ∈ φ.range := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
    intro j hjd
    obtain ⟨c, hc⟩ := hlin.2 (Pi.single j 1)
    let q := ∑ i with wσ i = d, C (c i) * X i
    have hq : IsWeightedHomogeneous wτ (φ q - X j) d := by
      refine IsWeightedHomogeneous.sub ?_ (hjd ▸ isWeightedHomogeneous_X k wτ j)
      simp only [q, map_sum, map_mul, MvPolynomial.algHom_C, algebraMap_eq]
      exact IsWeightedHomogeneous.sum _ _ _ fun i hi =>
        ((Finset.mem_filter.1 hi).2 ▸ hφ i).C_mul (c i)
    have hlinq : ∀ l, coeff (Finsupp.single l 1) (φ q - X j) = 0 := fun l => by
      by_cases hl : wτ l = d
      · rw [coeff_sub, coeff_X, sub_eq_zero]
        simp only [q, map_sum, map_mul, MvPolynomial.algHom_C, algebraMap_eq, coeff_sum,
          coeff_C_mul]
        have h := congrFun hc l
        rw [Fintype.linearCombination_apply, Finset.sum_apply] at h
        simp only [Pi.smul_apply, smul_eq_mul] at h
        rw [Finset.sum_filter_of_ne fun i _ hne => ?_, h, Pi.single_apply]
        · exact if_congr ⟨fun h => by rw [h],
            fun h => (Finsupp.single_left_injective one_ne_zero h).symm⟩ rfl rfl
        · by_contra hi
          exact hne (by
            rw [(hφ i).coeff_eq_zero _ (by
              rw [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul, hl]
              exact Ne.symm hi), mul_zero])
      · refine hq.coeff_eq_zero _ ?_
        rwa [Finsupp.weight_apply, Finsupp.sum_single_index (by simp), one_smul]
    have hmem : φ q - X j ∈ φ.range := by
      rw [as_sum (φ q - X j)]
      refine sum_mem fun m hm => ?_
      have hwm := hq (mem_support_iff.1 hm)
      rw [monomial_eq, ← algebraMap_eq]
      refine mul_mem (φ.range.algebraMap_mem _) (prod_mem fun l hl => pow_mem ?_ _)
      refine ih _ (weight_lt_of_ne_single hτ hwm hl ?_) l rfl
      rintro rfl
      exact mem_support_iff.1 hm (hlinq l)
    simpa using sub_mem (show φ q ∈ φ.range from ⟨q, rfl⟩) hmem
  have hsurj : Function.Surjective φ := by
    rw [← AlgHom.range_eq_top, eq_top_iff, ← adjoin_range_X, Algebra.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact key _ j rfl
  obtain ⟨eq⟩ : Nonempty (σ ≃ τ) := Fintype.card_eq.1 <| by
    have := LinearEquiv.finrank_eq (LinearEquiv.ofBijective _ hlin)
    simpa using this
  let ψ : MvPolynomial σ k →ₐ[k] MvPolynomial σ k := (rename eq.symm).comp φ
  have hs : Function.Surjective ψ := (renameEquiv k eq.symm).surjective.comp hsurj
  let I : ℕ →o Ideal (MvPolynomial σ k) :=
    ⟨fun m => RingHom.ker (ψ ^ m).toRingHom, monotone_nat_of_le_succ fun m x hx => by
      rw [RingHom.mem_ker] at hx ⊢
      change (ψ ^ (m + 1)) x = 0
      rw [pow_succ']
      exact (congrArg ψ hx).trans (map_zero ψ)⟩
  obtain ⟨N, hN⟩ := monotone_stabilizes_iff_noetherian.2
    (inferInstanceAs (IsNoetherian (MvPolynomial σ k) (MvPolynomial σ k))) I
  have hψ : Function.Injective ψ := (injective_iff_map_eq_zero ψ).2 fun x hx => by
    have hsN : Function.Surjective ⇑(ψ ^ N) := by
      rw [AlgHom.coe_pow]
      exact hs.iterate N
    obtain ⟨y, rfl⟩ := hsN x
    have hy : y ∈ I (N + 1) := by
      change (ψ ^ (N + 1)) y = 0
      rw [pow_succ']
      exact hx
    rw [← hN (N + 1) N.le_succ] at hy
    exact hy
  exact ⟨Function.Injective.of_comp (f := rename eq.symm) hψ, hsurj⟩

end SatakePackage.MvPolynomial
