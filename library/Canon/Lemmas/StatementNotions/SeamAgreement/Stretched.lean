/-
Embeddings of product shape stretched in the direction across the seam.
-/
import Mathlib.LinearAlgebra.Transvection.Basic
import Canon.Lemmas.StatementNotions.SeamAgreement.ProductShape
import Canon.Lemmas.StatementNotions.SeamAgreement.SeamCoefficient

/-!
# Stretched embeddings

An embedding of product shape at a seam, stretched by the factor two in the direction across the
seam, has again product shape, and the solid angle in a direction of the seam is doubled.

## Main results

* `StatementNotions.HasProductShape.exists_stretched`
-/

open Set Filter Function Module
open scoped Manifold ContDiff Topology RealInnerProductSpace
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions

/-- The solid angle in a direction orthogonal to the one of a stretching. -/
theorem solidAngle_stretched {n N : ℕ}
    {B B' : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N)}
    {ν : EuclideanSpace ℝ (Fin N)} (hν : ‖ν‖ = 1) (hνB : ν ∈ range B)
    (hB' : ∀ v, B' v = B v + ⟪ν, B v⟫ • ν) {d : EuclideanSpace ℝ (Fin (n + 1))}
    (hd : ⟪ν, B d⟫ = 0) : solidAngle B' d = 2 * solidAngle B d := by
  obtain ⟨u, hu⟩ := hνB
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  let M : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    ContinuousLinearMap.id ℝ _ + (innerSL ℝ ν ∘L B).smulRight u
  have hM : ∀ v, M v = v + ⟪ν, B v⟫ • u := fun v => rfl
  have hBM : B' = B ∘L M := by
    ext1 v
    rw [hB', ContinuousLinearMap.comp_apply, hM, map_add, map_smul, hu]
  have hdet : LinearMap.det M.toLinearMap = 2 := by
    have h : M.toLinearMap = LinearMap.transvection (innerSL ℝ ν ∘L B).toLinearMap u :=
      LinearMap.ext fun v => rfl
    rw [h, LinearMap.transvection.det]
    show 1 + ⟪ν, B u⟫ = 2
    rw [hu, hνν]
    norm_num
  rw [hBM, solidAngle_comp B (by rw [hM, hd, zero_smul, add_zero]), hdet, abs_two]

variable {m N : ℕ} {P₁ P₂ P : PolarisedManifold (m + 1)} {G : BoundaryGluing P₁ P₂ P}

/-- **A stretched embedding.** -/
theorem HasProductShape.exists_stretched [Nonempty G.S] {e : P.M → EuclideanSpace ℝ (Fin N)}
    {r : P.M → P.M} (h : HasProductShape G e r) :
    ∃ e' : P.M → EuclideanSpace ℝ (Fin N), HasProductShape G e' r ∧ ∀ s w,
      solidAngle (differentialAt e' (G.seam s)) (seamTangent G s w) =
        2 * solidAngle (differentialAt e (G.seam s)) (seamTangent G s w) := by
  set I := 𝓡∂ (m + 1 + 1)
  obtain ⟨he, hinj, hde, ν, hν, hν0, hnear, hside⟩ := h
  have hνν : ⟪ν, ν⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hν, one_pow]
  let T : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
    ContinuousLinearMap.id ℝ _ + (innerSL ℝ ν).smulRight ν
  have hT : ∀ v, T v = v + ⟪ν, v⟫ • ν := fun v => rfl
  have hνT : ∀ v, ⟪ν, T v⟫ = 2 * ⟪ν, v⟫ := fun v => by
    rw [hT, inner_add_right, inner_smul_right, hνν]
    ring
  have hTi : Injective T := (injective_iff_map_eq_zero T).2 fun v hv => by
    have h1 := hνT v
    rw [hv, inner_zero_right] at h1
    have h2 : ⟪ν, v⟫ = 0 := by linarith
    rw [hT, h2, zero_smul, add_zero] at hv
    exact hv
  have hd : ∀ x v, differentialAt (T ∘ e) x v = T (differentialAt e x v) := fun x v =>
    DFunLike.congr_fun (Manifold.mvfderiv_clm_comp T (he.mdifferentiableAt (by simp))) v
  obtain ⟨A, es, t, W, p, rfl, hS⟩ :=
    exists_isSeamGeometry_of_embedding he hinj hde hν hν0 hnear hside
  refine ⟨T ∘ A.e, ⟨T.contMDiff.comp he, hTi.comp hinj, fun x => ?_, ν, hν, fun s => ?_, ?_, ?_⟩,
    fun s w => solidAngle_stretched hν (hS.frame.mem_range _ (hS.range_subset ⟨s, rfl⟩))
      (fun v => (hd _ v).trans (hT _)) (inner_seamTangent he hν0 w)⟩
  · intro u v huv
    exact hde x (hTi ((hd x u).symm.trans (huv.trans (hd x v))))
  · rw [comp_apply, hνT, hν0, mul_zero]
  · filter_upwards [hnear] with x hx
    obtain ⟨⟨s, hs⟩, hr⟩ := hx
    refine ⟨⟨s, ?_⟩, ?_⟩
    · have hs' : A.e (G.seam s) = A.e x - ⟪ν, A.e x⟫ • ν := hs
      show T (A.e (G.seam s)) = T (A.e x) - ⟪ν, T (A.e x)⟫ • ν
      rw [hνT, hT, hT, hν0, hs']
      module
    · show T (A.e (r x)) = T (A.e x) - (2 * ⟪ν, T (A.e x)⟫) • ν
      rw [hr, map_sub, map_smul, hνT, hT ν, hνν]
      module
  · exact hside.mono fun x hx => by
      rw [comp_apply, hνT]
      positivity

end StatementNotions
