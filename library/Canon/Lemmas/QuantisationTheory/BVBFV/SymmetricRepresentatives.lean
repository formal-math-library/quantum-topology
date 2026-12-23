/-
Symmetric propagators for given representatives.
-/
import Canon.FieldTheory.BVBFV.SymmetricPropagator
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Existence
import Canon.Lemmas.FieldTheoryResults.BVBFV.SymmetricParametrix
import Canon.Lemmas.FieldTheoryResults.BVBFV.TangentialPeriods

/-!
# Symmetric propagators for given representatives

Subtract from the parametrix that is symmetric near the diagonal of the interior a smooth form with
the boundary conditions whose derivative is the defect of the kernel of dual bases.  The result is
a propagator for the given representatives, and as only a smooth form was subtracted it is still
symmetric up to smooth forms.

## Main results

* `FieldTheoryResults.BVBFV.exists_isPropagator_isSymmetricUpToSmooth`: representatives that vanish near
  their parts of the boundary have such a propagator.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module
open scoped Manifold ContDiff Topology
open Manifold Manifold.LocalCohomology Manifold.BoundaryKernel
open BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace FieldTheoryResults.BVBFV

variable {n : ℕ} (P : PolarisedManifold n)

variable {P} in
/-- A form agreeing, with its signed transpose subtracted, with a smooth form near the diagonal of
the interior is symmetric up to a smooth form. -/
theorem isSymmetricUpToSmooth_of_eqOn {η G : P.PairForm n} {W : Set (P.M × P.M)} (hW : IsOpen W)
    (hdiag : ∀ x, (𝓡∂ (n + 1)).IsInteriorPoint x → (x, x) ∈ W)
    (hG : IsSmoothFormOn ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) W G)
    (heq : ∀ q ∈ W, q.1 ≠ q.2 → (η - (-1 : ℝ) ^ (n + 1) • transposeForm η) q = G q) :
    IsSymmetricUpToSmooth η := by
  classical
  refine ⟨fun q => if q ∈ W then G q else (η - (-1 : ℝ) ^ (n + 1) • transposeForm η) q,
    fun x hx => ?_, fun q hq w => ?_⟩
  · have hint : (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x)).target ∈
        𝓝 (extChartAt ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (x, x) (x, x)) := by
      refine mem_interior_iff_mem_nhds.1 ((ModelWithCorners.isInteriorPoint_iff).1 ?_)
      show _ ∈ ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))).interior (P.M × P.M)
      rw [ModelWithCorners.interior_prod]
      exact ⟨hx, hx⟩
    exact ((hG.congr hW fun q hq => if_pos hq) _ (hdiag x hx)).contDiffAt
      (mem_of_superset hint (extChartAt_target_subset_range _))
  · have h : (if q ∈ W then G q else (η - (-1 : ℝ) ^ (n + 1) • transposeForm η) q) w =
        (η - (-1 : ℝ) ^ (n + 1) • transposeForm η) q w := by
      split_ifs with hqW
      · rw [heq q hqW hq]
      · rfl
    refine h.trans ?_
    rw [← transposeForm_apply η q w]
    rfl

/-- **Representatives have a propagator that is symmetric up to smooth forms.** -/
theorem exists_isPropagator_isSymmetricUpToSmooth
    {repA : ∀ p, P.cohomologyA p →ₗ[ℝ] P.closedA p} {repB : ∀ p, P.cohomologyB p →ₗ[ℝ] P.closedB p}
    (hA : ∀ p x, P.classA p (repA p x) = x) (hB : ∀ p x, P.classB p (repB p x) = x)
    (hA0 : ∀ p x, ∀ z ∈ P.incl '' P.aPart, ∀ᶠ y in 𝓝 z, (repA p x).1.1 y = 0)
    (hB0 : ∀ p x, ∀ z ∈ P.incl '' P.bPart, ∀ᶠ y in 𝓝 z, (repB p x).1.1 y = 0) :
    ∃ η, IsPropagator P repA repB η ∧ IsSymmetricUpToSmooth η := by
  obtain ⟨r, eA, eB, hdual⟩ := P.exists_dualBases hA hB
  obtain ⟨η, G, D, W, hη, h0, hlim, hD, hDd, hdη, hD0, hW, hdiag, hG, heq⟩ :=
    exists_symmetricParametrix P
  let a : ∀ p : Fin (n + 2), Fin (r p) → P.closedA p := fun p i => repA _ (eA p i)
  let b : ∀ p : Fin (n + 2), Fin (r p) → P.closedB (n + 1 - p) := fun p i => repB _ (eB p i)
  obtain ⟨hC, hCd⟩ := crossForm_smooth_closed a b
  have hmem := fun {k : ℕ} {A : P.PairForm k} (hA : IsSmoothForm ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) A)
      =>
    IsSmoothForm.mem_smoothFormsOn_unrestricted hA (univ : Set (P.M × P.M))
  have hcond : ∀ q, (D - crossForm a b) q ∈
      productTangentialZero (P.incl '' P.aPart) (P.incl '' P.bPart) (n + 1) q := fun q => by
    refine ⟨fun hq v hv => ?_, fun hq v hv => ?_⟩
    · exact (sub_eq_zero_of_eq (((hD0 q).1 hq v hv).trans (DFunLike.congr_fun
        (crossForm_eq_zero P a b (Or.inl fun p i => (hA0 _ _ _ hq).self_of_nhds)) v).symm) :)
    · exact (sub_eq_zero_of_eq (((hD0 q).2 hq v hv).trans (DFunLike.congr_fun
        (crossForm_eq_zero P a b (Or.inr fun p i => (hB0 _ _ _ hq).self_of_nhds)) v).symm) :)
  obtain ⟨γ, hγ, hγd, hγa, hγb⟩ := P.exists_extDeriv_eq_of_pairing_eq_zero
    ((smoothForms ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) (P.M × P.M) (n + 1)).sub_mem hD hC)
    (funext fun z => by
      rw [extDeriv_sub_apply (P := unrestricted) (hmem hD) (hmem hC) (mem_univ z), hDd, hCd,
        Pi.zero_apply, sub_zero])
    hcond fun i j hij θ hθ hθd hθ0 φ hφ hφd hφ0 => by
      refine (pairing_sub_left (P₁ := unrestricted) (P₂ := unrestricted) _
        (show n + 1 + (i + j) =
            finrank ℝ (EuclideanSpace ℝ (Fin (n + 1)) × EuclideanSpace ℝ (Fin (n + 1))) by
          rw [finrank_prod, finrank_euclideanSpace_fin]; omega)
        isOpen_univ (hmem hD) (hmem hC)
        ⟨hmem (isSmoothForm_externalWedge hθ hφ), univ, isCompact_univ, subset_rfl,
          fun z hz => absurd (mem_univ z) hz⟩).trans (sub_eq_zero_of_eq ?_)
      exact (pairing_parametrix_of_vanishesOnParts hη h0 hlim hD hDd hdη (by omega) hθ hθd hθ0 hφ
        hφd hφ0).trans
          (P.pairing_crossForm_externalWedge hA hB hdual hij hθ hθd hθ0 hφ hφd hφ0).symm
  have htan : ∀ (z : P.N) (u : TangentSpace (𝓡 n) z),
      (show EuclideanSpace ℝ (Fin (n + 1)) from mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z u) 0 = 0 :=
    fun z u => mfderiv_apply_zero_eq_zero ((P.smooth_incl z).mdifferentiableAt (by simp))
      BoundarylessManifold.isInteriorPoint (isBoundaryPoint_incl P z) u
  refine ⟨η - γ, ⟨hη.sub (isSmoothOnTwoPoints_of_isSmoothForm hγ),
    fun z hz y hne u w => ?_, fun z hz x hne u w => ?_,
    ⟨r, eA, eB, hdual, fun x hx w => ?_⟩,
    fun y hy => tendsto_integral_spherePair_sub hη hγ hy (hlim y hy)⟩,
    isSymmetricUpToSmooth_of_eqOn hW hdiag
      (hG.sub ((hγ.isSmoothFormOn W).sub
        (((isSmoothForm_transposeForm hγ).isSmoothFormOn W).smul ((-1 : ℝ) ^ (n + 1)))))
      fun q hq _ => ?_⟩
  · exact sub_eq_zero_of_eq (((vanishesOnParts_iff.1 h0).1 z hz y hne (mem_univ _)
      (fun i => (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i), w i))
      fun i => htan z (u i)).trans (hγa z hz y u w).symm)
  · exact sub_eq_zero_of_eq (((vanishesOnParts_iff.1 h0).2 z hz x hne (mem_univ _)
      (fun i => (w i, mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z (u i)))
      fun i => htan z (u i)).trans (hγb z hz x u w).symm)
  · have hoff : η ∈ smoothFormsOn (I := ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1)))) unrestricted
      {q : P.M × P.M | q.1 ≠ q.2} n :=
      fun q hq => ⟨hη.contDiffWithinAt q hq, trivial⟩
    rw [extDeriv_sub_apply (P := unrestricted) hoff
      (IsSmoothForm.mem_smoothFormsOn_unrestricted hγ _) hx, hdη x hx, hγd,
      show D x - (D - crossForm a b) x = crossForm a b x from sub_sub_cancel _ _]
    exact crossForm_apply a b x w
  · have e := heq q hq
    simp only [Pi.sub_apply, Pi.smul_apply, transposeForm_sub] at e ⊢
    rw [← e, smul_sub]
    abel

end FieldTheoryResults.BVBFV

end
