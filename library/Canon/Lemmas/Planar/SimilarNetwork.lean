/-
Planar networks under the similarities of the plane.
-/
import Canon.Skein.Planar.Tangle
import Canon.Lemmas.Planar.CircleArc
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.OperatorNorm
import Mathlib.RingTheory.Complex
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Planar networks under similarities

A similarity `z ↦ a z + v` of the plane, with `a ≠ 0`, preserves the orientation of the plane
and carries a planar network onto a planar network: the boxes are placed by the charts followed
by the similarity, the curves are the images of the curves, and the images of the positively
oriented regions of a coherent orientation form a coherent orientation.

## Main definitions

* `PlanarAlgebra.similarity a v ha`: the similarity `z ↦ a z + v` as a homeomorphism.
* `PlanarAlgebra.CurveSystem.similar`, `PlanarAlgebra.PlanarNetwork.similar`: the image of a
  curve system and of a planar network under a similarity.

## Main statements

* `PlanarAlgebra.CurveSystem.IsCoherent.similar`: the image of a coherent orientation is
  coherent.
-/

open Set Filter Topology Complex PlanarCurve
open scoped ContDiff

noncomputable section

namespace PlanarAlgebra

variable {a v : ℂ} {ha : a ≠ 0}

/-! ### Similarities -/

/-- The similarity `z ↦ a z + v` of the plane, for `a ≠ 0`. -/
def similarity (a v : ℂ) (ha : a ≠ 0) : ℂ ≃ₜ ℂ :=
  (Homeomorph.mulLeft₀ a ha).trans (Homeomorph.addRight v)

theorem similarity_apply (z : ℂ) : similarity a v ha z = a * z + v := rfl

theorem similarity_symm_apply (w : ℂ) : (similarity a v ha).symm w = a⁻¹ * (w - v) := by
  rw [Homeomorph.symm_apply_eq, similarity_apply, mul_inv_cancel_left₀ ha, sub_add_cancel]

theorem similarity_add (z w : ℂ) : similarity a v ha (z + w) = similarity a v ha z + a * w := by
  rw [similarity_apply, similarity_apply]
  ring

theorem similarity_sub (z w : ℂ) : similarity a v ha (z - w) = similarity a v ha z - a * w := by
  rw [similarity_apply, similarity_apply]
  ring

theorem similarity_mem_image {A : Set ℂ} {z : ℂ} : similarity a v ha z ∈ similarity a v ha '' A ↔
    z ∈ A :=
  (similarity a v ha).injective.mem_set_image

/-- A similarity multiplies the distances by the norm of its ratio. -/
theorem dist_similarity (z w : ℂ) :
    dist (similarity a v ha z) (similarity a v ha w) = ‖a‖ * dist z w := by
  rw [dist_eq_norm, dist_eq_norm, similarity_apply, similarity_apply, add_sub_add_right_eq_sub,
    ← mul_sub, norm_mul]

/-- A similarity with a real ratio `r` carries the curve on the circle with centre `c` and
radius `ρ` onto the curve on the circle with centre `a c + v` and radius `r ρ`, with the same
angles. -/
theorem similarity_circleArc {r : ℝ} (h : a = (r : ℂ)) (c : ℂ) (ρ θ w t : ℝ) :
    similarity a v ha (circleArc c ρ θ w t) = circleArc (a * c + v) (r * ρ) θ w t := by
  subst h
  simp only [similarity_apply, circleArc]
  push_cast
  ring

/-- A chart followed by a similarity is an orientation-preserving diffeomorphism. -/
theorem IsOrientedDiffeo.trans_similarity {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ) :
    IsOrientedDiffeo (φ.trans (similarity a v ha)) := by
  have hs : ⇑(φ.trans (similarity a v ha)).symm = fun w => φ.symm (a⁻¹ * (w - v)) := by
    funext w
    rw [Homeomorph.symm_trans_apply, similarity_symm_apply]
  refine ⟨(contDiff_const.mul hφ.1).add contDiff_const, ?_, fun z => ?_⟩
  · rw [hs]
    exact hφ.2.1.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))
  · have hd : HasFDerivAt (⇑φ) (fderiv ℝ (⇑φ) z) z :=
      ((hφ.1.differentiable (by simp)) z).hasFDerivAt
    have h : fderiv ℝ (⇑(φ.trans (similarity a v ha))) z =
        (ContinuousLinearMap.mul ℝ ℂ a).comp (fderiv ℝ (⇑φ) z) :=
      (((ContinuousLinearMap.mul ℝ ℂ a).hasFDerivAt.comp z hd).add_const v).fderiv
    have h' : ((ContinuousLinearMap.mul ℝ ℂ a : ℂ →L[ℝ] ℂ) : ℂ →ₗ[ℝ] ℂ) = LinearMap.mul ℝ ℂ a :=
      rfl
    rw [h, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, h', ← Algebra.coe_lmul_eq_mul,
      ← Algebra.norm_apply, Algebra.norm_complex_apply]
    exact mul_pos (Complex.normSq_pos.2 ha) (hφ.2.2 z)

/-- The derivative of the inverse of a chart followed by a similarity, at the image of a point,
in the image of a direction: the derivative of the inverse of the chart. -/
theorem fderiv_trans_similarity_symm {φ : ℂ ≃ₜ ℂ} (hφ : IsOrientedDiffeo φ) (p d : ℂ) :
    fderiv ℝ (⇑(φ.trans (similarity a v ha)).symm) (similarity a v ha p) (a * d) =
      fderiv ℝ (⇑φ.symm) p d := by
  have hs : ⇑(φ.trans (similarity a v ha)).symm = ⇑φ.symm ∘ fun w => a⁻¹ * (w - v) := by
    funext w
    rw [Homeomorph.symm_trans_apply, similarity_symm_apply, Function.comp_apply]
  have hp : a⁻¹ * (similarity a v ha p - v) = p := by
    rw [similarity_apply, add_sub_cancel_right, inv_mul_cancel_left₀ ha]
  have hg : HasFDerivAt (⇑φ.symm) (fderiv ℝ (⇑φ.symm) p)
      ((fun w : ℂ => a⁻¹ * (w - v)) (similarity a v ha p)) := by
    show HasFDerivAt (⇑φ.symm) (fderiv ℝ (⇑φ.symm) p) (a⁻¹ * (similarity a v ha p - v))
    rw [hp]
    exact ((hφ.2.1.differentiable (by simp)) p).hasFDerivAt
  have hL : HasFDerivAt (fun w : ℂ => a⁻¹ * (w - v))
      ((ContinuousLinearMap.mul ℝ ℂ a⁻¹).comp (ContinuousLinearMap.id ℝ ℂ))
      (similarity a v ha p) :=
    (ContinuousLinearMap.mul ℝ ℂ a⁻¹).hasFDerivAt.comp _ ((hasFDerivAt_id _).sub_const v)
  rw [hs, (HasFDerivAt.comp (f := fun w : ℂ => a⁻¹ * (w - v)) _ hg hL).fderiv]
  show fderiv ℝ (⇑φ.symm) p (a⁻¹ * (a * d)) = _
  rw [inv_mul_cancel_left₀ ha]

/-! ### Curve systems -/

/-- The image of a curve system under the similarity `z ↦ a z + v`. -/
def CurveSystem.similar (C : CurveSystem) (a v : ℂ) (ha : a ≠ 0) : CurveSystem where
  m := C.m
  l := C.l
  curve s t := a * C.curve s t + v
  smooth s := (contDiff_const.mul (C.smooth s)).add contDiff_const
  regular s t := by
    have hd : HasDerivAt (C.curve s) (deriv (C.curve s) t) t :=
      ((C.smooth s).differentiable (by simp) t).hasDerivAt
    rw [((hd.const_mul a).add_const v).deriv]
    exact mul_ne_zero ha (C.regular s t)
  injOn_arc x := fun _ ht _ ht' h =>
    C.injOn_arc x ht ht' (mul_left_cancel₀ ha (add_right_cancel h))
  periodic c t := by
    show a * C.curve (.inr c) (t + 1) + v = a * C.curve (.inr c) t + v
    rw [C.periodic c t]
  injOn_loop c := fun _ ht _ ht' h =>
    C.injOn_loop c ht ht' (mul_left_cancel₀ ha (add_right_cancel h))
  disjoint := fun s s' h => by
    have hd : Disjoint (C.curve s '' Icc 0 1) (C.curve s' '' Icc 0 1) := C.disjoint h
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨t, ht, rfl⟩ ⟨t', ht', h'⟩
    exact Set.disjoint_left.1 hd ⟨t, ht, rfl⟩
      ⟨t', ht', mul_left_cancel₀ ha (add_right_cancel h')⟩

variable (C : CurveSystem)

theorem CurveSystem.similar_curve (s : Fin C.m ⊕ Fin C.l) (t : ℝ) :
    (C.similar a v ha).curve s t = similarity a v ha (C.curve s t) := rfl

theorem CurveSystem.similar_endpoint (x : Fin C.m × Bool) :
    (C.similar a v ha).endpoint x = similarity a v ha (C.endpoint x) := rfl

/-- The velocity of the image of a curve under the similarity `z ↦ a z + v`. -/
theorem CurveSystem.deriv_similar (s : Fin C.m ⊕ Fin C.l) (t : ℝ) :
    deriv ((C.similar a v ha).curve s) t = a * deriv (C.curve s) t := by
  have hd : HasDerivAt (C.curve s) (deriv (C.curve s) t) t :=
    ((C.smooth s).differentiable (by simp) t).hasDerivAt
  exact ((hd.const_mul a).add_const v).deriv

theorem CurveSystem.support_similar :
    (C.similar a v ha).support = similarity a v ha '' C.support := by
  unfold CurveSystem.support
  rw [image_iUnion]
  refine iUnion_congr fun s => ?_
  rw [← image_comp]
  rfl

theorem CurveSystem.range_endpoint_similar :
    range (C.similar a v ha).endpoint = similarity a v ha '' range C.endpoint := by
  rw [← range_comp]
  rfl

theorem boxUnion_trans_similarity {b : ℕ} (size : Fin b → ℕ) (chart : Fin b → ℂ ≃ₜ ℂ) :
    boxUnion size (fun i => (chart i).trans (similarity a v ha)) =
      similarity a v ha '' boxUnion size chart := by
  unfold boxUnion
  rw [image_iUnion]
  refine iUnion_congr fun i => ?_
  rw [← image_comp]
  rfl

variable {C}

/-- The image of a coherent orientation under a similarity is a coherent orientation of the
image: the positive regions of the image are the images of the positive regions. -/
theorem CurveSystem.IsCoherent.similar {B P : Set ℂ} (h : C.IsCoherent B P) :
    (C.similar a v ha).IsCoherent (similarity a v ha '' B) (similarity a v ha '' P) := by
  have hK : ((C.similar a v ha).support ∪ similarity a v ha '' B)ᶜ =
      similarity a v ha '' (C.support ∪ B)ᶜ := by
    rw [C.support_similar, ← image_union, image_compl_eq (similarity a v ha).bijective]
  rw [CurveSystem.IsCoherent, hK]
  refine ⟨image_mono h.1, ?_, fun s t ht hne => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← (similarity a v ha).image_connectedComponentIn (h.1 hx)]
    exact image_mono (h.2.1 x hx)
  · have hne' : C.curve s t ∉ range C.endpoint := by
      rintro ⟨x, hx⟩
      exact hne ⟨x, congrArg (similarity a v ha) hx⟩
    have hd : deriv ((C.similar a v ha).curve s) t = a * deriv (C.curve s) t :=
      C.deriv_similar s t
    have hc : (C.similar a v ha).curve s t = similarity a v ha (C.curve s t) :=
      C.similar_curve s t
    filter_upwards [h.2.2 s t ht hne'] with r hr
    rw [hd, hc,
      show similarity a v ha (C.curve s t) + ↑r * I * (a * deriv (C.curve s) t) =
        similarity a v ha (C.curve s t + ↑r * I * deriv (C.curve s) t) by
        rw [similarity_add]; ring,
      show similarity a v ha (C.curve s t) - ↑r * I * (a * deriv (C.curve s) t) =
        similarity a v ha (C.curve s t - ↑r * I * deriv (C.curve s) t) by
        rw [similarity_sub]; ring]
    exact ⟨mem_image_of_mem _ hr.1, mem_image_of_mem _ hr.2.1,
      fun h' => hr.2.2 (similarity_mem_image.1 h')⟩

/-! ### Planar networks -/

/-- The image of a planar network under the similarity `z ↦ a z + v`: the boxes are placed by
the charts followed by the similarity and the curves are the images of the curves. -/
def PlanarNetwork.similar (N : PlanarNetwork) (a v : ℂ) (ha : a ≠ 0) : PlanarNetwork where
  b := N.b
  size := N.size
  chart i := (N.chart i).trans (similarity a v ha)
  chart_diffeo i := (N.chart_diffeo i).trans_similarity
  disjoint := fun i j h => by
    have hd : Disjoint (N.chart i '' standardBox (N.size i))
        (N.chart j '' standardBox (N.size j)) := N.disjoint h
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h'⟩
    exact Set.disjoint_left.1 hd ⟨x, hx, rfl⟩ ⟨y, hy, (similarity a v ha).injective h'⟩
  curves := N.curves.similar a v ha
  interior := by
    rw [boxUnion_trans_similarity, N.curves.support_similar, N.curves.range_endpoint_similar,
      ← image_sdiff (similarity a v ha).injective,
      disjoint_image_iff (similarity a v ha).injective]
    exact N.interior
  transversal := fun x i j h => by
    have h' : N.curves.endpoint x = N.chart i (standardBoxMark _ j) :=
      (similarity a v ha).injective h
    have hd : deriv ((N.curves.similar a v ha).curve (.inl x.1)) (bif x.2 then 1 else 0) =
        a * deriv (N.curves.curve (.inl x.1)) (bif x.2 then 1 else 0) :=
      N.curves.deriv_similar _ _
    have he : (N.curves.similar a v ha).endpoint x = similarity a v ha (N.curves.endpoint x) :=
      N.curves.similar_endpoint x
    rw [hd, he, fderiv_trans_similarity_symm (N.chart_diffeo i)]
    exact N.transversal x i j h'
  ends := by
    refine ⟨fun x _ => ?_, fun x _ y _ h => N.ends.2.1 (mem_univ x) (mem_univ y)
      ((similarity a v ha).injective h), ?_⟩
    · obtain ⟨i, j, h⟩ := N.ends.1 (mem_univ x)
      exact ⟨i, j, congrArg (similarity a v ha) h⟩
    · rintro _ ⟨i, j, rfl⟩
      obtain ⟨x, -, hx⟩ := N.ends.2.2 ⟨i, j, rfl⟩
      exact ⟨x, mem_univ x, congrArg (similarity a v ha) hx⟩
  exits := fun x i j hj h => N.exits x i j hj ((similarity a v ha).injective h)
  coherent := by
    obtain ⟨P, hP⟩ := N.coherent
    exact ⟨similarity a v ha '' P, by rw [boxUnion_trans_similarity]; exact hP.similar⟩

end PlanarAlgebra
