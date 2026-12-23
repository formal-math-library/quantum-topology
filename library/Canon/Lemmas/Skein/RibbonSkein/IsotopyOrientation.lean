/-
Ambient isotopies of space keep the orientation.
-/
import Canon.Lemmas.Skein.RibbonSkein.Isotopy
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Ambient isotopies of space keep the orientation

A smooth family `Φ t`, `t : ℝ`, of maps of a real normed space which starts at the identity and
whose differentials have a determinant other than zero at every time and every point has
differentials of positive determinant: the determinant of the differential of `Φ t` at a point
depends continuously on `t`, does not vanish and is `1` at `t = 0`.  For the ambient isotopies of
ribbon graphs in space this says that every stage of an ambient isotopy keeps the orientation; in
particular an ambient isotopy does not end at the reflection of space in the origin.

## Main results

* `RibbonSkein.det_fderiv_pos_of_smooth_family`: the statement for a real normed space.
* `RibbonSkein.EmbeddedRibbonGraph.IsAmbientIsotopy.det_fderiv_pos`: every stage of an ambient
  isotopy of ribbon graphs in space has differentials of positive determinant.
* `RibbonSkein.EmbeddedRibbonGraph.IsAmbientIsotopy.apply_one_ne_neg`: an ambient isotopy of
  space does not end at the reflection in the origin.
-/

universe v u

open CategoryTheory MonoidalCategory Set RibbonGraphB Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace RibbonSkein

section Family

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The differential of a stage `Φ t` of a differentiable family of maps is the differential of
the family, as a map of the pairs `(t, x)`, restricted to the second factor. -/
theorem fderiv_stage_eq {Φ : ℝ → E → E}
    (hΦ : ContDiff ℝ 1 fun p : ℝ × E => Φ p.1 p.2) (t : ℝ) (x : E) :
    fderiv ℝ (Φ t) x =
      (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) := by
  have h1 : HasFDerivAt (fun y : E => ((t, y) : ℝ × E)) (ContinuousLinearMap.inr ℝ ℝ E) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  have h2 : HasFDerivAt (fun p : ℝ × E => Φ p.1 p.2)
      (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (t, x)) (t, x) :=
    ((hΦ.differentiable one_ne_zero) (t, x)).hasFDerivAt
  exact (h2.comp x h1).fderiv

/-- A family `Φ t`, `t : ℝ`, of maps of a real normed space such that `(t, x) ↦ Φ t x` is
continuously differentiable, `Φ 0` is the identity and the differential of every `Φ t` at every
point has a determinant other than zero: all these determinants are positive. -/
theorem det_fderiv_pos_of_smooth_family {Φ : ℝ → E → E}
    (hΦ : ContDiff ℝ 1 fun p : ℝ × E => Φ p.1 p.2) (h0 : ∀ x, Φ 0 x = x)
    (hdet : ∀ t x, (fderiv ℝ (Φ t) x).det ≠ 0) (t : ℝ) (x : E) :
    0 < (fderiv ℝ (Φ t) x).det := by
  have hcont : Continuous fun s : ℝ => (fderiv ℝ (Φ s) x).det := by
    have h1 : Continuous fun s : ℝ => fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (s, x) :=
      (hΦ.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
    have h2 : Continuous fun s : ℝ =>
        (fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (s, x)).comp (ContinuousLinearMap.inr ℝ ℝ E) :=
      h1.clm_comp continuous_const
    have h3 : (fun s : ℝ => (fderiv ℝ (Φ s) x).det) = fun s : ℝ =>
        ((fderiv ℝ (fun p : ℝ × E => Φ p.1 p.2) (s, x)).comp
          (ContinuousLinearMap.inr ℝ ℝ E)).det :=
      funext fun s => by rw [fderiv_stage_eq hΦ s x]
    rw [h3]
    exact ContinuousLinearMap.continuous_det.comp h2
  have hone : (fderiv ℝ (Φ 0) x).det = 1 := by
    have h : Φ 0 = id := funext h0
    rw [h, fderiv_id]
    exact LinearMap.det_id
  by_contra hneg
  have hlt : (fderiv ℝ (Φ t) x).det < 0 := lt_of_le_of_ne (not_lt.1 hneg) (hdet t x)
  have hmem : (0 : ℝ) ∈ uIcc ((fderiv ℝ (Φ 0) x).det) ((fderiv ℝ (Φ t) x).det) := by
    rw [hone, mem_uIcc]
    exact Or.inr ⟨hlt.le, zero_le_one⟩
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont.continuousOn hmem
  exact hdet s x hs

end Family

namespace EmbeddedRibbonGraph

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]

/-- Every stage of an ambient isotopy of ribbon graphs in space keeps the orientation: the
differential of `Φ t` at every point has positive determinant, for every time `t`. -/
theorem IsAmbientIsotopy.det_fderiv_pos {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {T T' : InManifold V spaceManifoldOrientation} (h : IsAmbientIsotopy Φ T T')
    (t : ℝ) (x : ℝ × ℝ × ℝ) : 0 < (fderiv ℝ (Φ t) x).det := by
  obtain ⟨hsm, h0, hdiff, -⟩ := h
  have hΦ : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ × ℝ => Φ p.1 p.2 := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod] at hsm
    exact contMDiff_iff_contDiff.1 hsm
  refine det_fderiv_pos_of_smooth_family (hΦ.of_le (by norm_num)) h0 (fun s y => ?_) t x
  obtain ⟨e, he⟩ := hdiff s
  have he1 : ContDiff ℝ ∞ (Φ s) := he ▸ contMDiff_iff_contDiff.1 e.contMDiff
  have he2 : ContDiff ℝ ∞ e.symm := contMDiff_iff_contDiff.1 e.symm.contMDiff
  have hcomp : (fun z => e.symm (Φ s z)) = id :=
    funext fun z => by rw [← he]; exact e.symm_apply_apply z
  have hd1 : DifferentiableAt ℝ (Φ s) y := (he1.differentiable (by norm_num)) y
  have hd2 : DifferentiableAt ℝ e.symm (Φ s y) := (he2.differentiable (by norm_num)) (Φ s y)
  have hchain : (fderiv ℝ e.symm (Φ s y)).comp (fderiv ℝ (Φ s) y) =
      ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) := by
    have h1 := fderiv_comp y hd2 hd1
    have h2 : (⇑e.symm ∘ Φ s) = id := hcomp
    rw [h2, fderiv_id] at h1
    exact h1.symm
  intro hzero
  have hmul : (fderiv ℝ e.symm (Φ s y)).det * (fderiv ℝ (Φ s) y).det = 1 := by
    have h1 := congrArg ContinuousLinearMap.det hchain
    rw [show ((fderiv ℝ e.symm (Φ s y)).comp (fderiv ℝ (Φ s) y)).det =
      (fderiv ℝ e.symm (Φ s y)).det * (fderiv ℝ (Φ s) y).det from LinearMap.det_comp _ _] at h1
    rw [h1]
    exact LinearMap.det_id
  rw [hzero, mul_zero] at hmul
  exact zero_ne_one hmul

/-- An ambient isotopy of ribbon graphs in space does not end at the reflection of space in the
origin, `x ↦ -x`, which reverses the orientation of space. -/
theorem IsAmbientIsotopy.apply_one_ne_neg {Φ : ℝ → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ}
    {T T' : InManifold V spaceManifoldOrientation} (h : IsAmbientIsotopy Φ T T') :
    Φ 1 ≠ fun x => -x := by
  intro h1
  have hpos := h.det_fderiv_pos 1 0
  have hneg : (fderiv ℝ (Φ 1) (0 : ℝ × ℝ × ℝ)).det = -1 := by
    rw [h1]
    have hf : fderiv ℝ (fun x : ℝ × ℝ × ℝ => -x) 0 = -ContinuousLinearMap.id ℝ (ℝ × ℝ × ℝ) :=
      ((hasFDerivAt_id (0 : ℝ × ℝ × ℝ)).neg).fderiv
    rw [hf]
    show LinearMap.det (-(LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ)) = -1
    rw [← neg_one_smul ℝ (LinearMap.id : (ℝ × ℝ × ℝ) →ₗ[ℝ] ℝ × ℝ × ℝ), LinearMap.det_smul,
      LinearMap.det_id, mul_one]
    have h3 : finrank ℝ (ℝ × ℝ × ℝ) = 3 := by simp
    rw [h3]
    norm_num
  rw [hneg] at hpos
  exact absurd hpos (by norm_num)

end EmbeddedRibbonGraph

end RibbonSkein
