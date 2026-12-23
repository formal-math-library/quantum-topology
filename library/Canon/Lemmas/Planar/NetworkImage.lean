/-
Planar networks under the orientation-preserving diffeomorphisms of the plane.
-/
import Canon.Lemmas.Planar.BoxCircle
import Canon.Lemmas.Planar.CoherentImage
import Canon.Lemmas.PlanarDomain.Diffeo.Basic
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Planar networks under diffeomorphisms

An orientation-preserving diffeomorphism of the plane carries a planar network onto a planar
network: the boxes are placed by the charts followed by the diffeomorphism, the curves are the
images of the curves, and the images of the positively oriented regions of a coherent orientation
form a coherent orientation.

## Main definitions

* `PlanarAlgebra.CurveSystem.image`, `PlanarAlgebra.PlanarNetwork.image`: the image of a curve
  system and of a planar network under a diffeomorphism.

## Main statements

* `PlanarAlgebra.CurveSystem.IsCoherent.image`: the image of a coherent orientation is coherent.
-/

open Set Filter Topology Complex ComplexConjugate
open FurtherNotions.PlanarIsotopy (isOrientedDiffeo_iff)
open scoped ContDiff

noncomputable section

namespace PlanarAlgebra

variable {C : CurveSystem} {P : Set ℂ} {ψ : ℂ ≃ₜ ℂ}

/-! ### The image of a curve system -/

/-- The derivative of the inverse of a composite undoes the derivative of its last factor. -/
theorem IsOrientedDiffeo.fderiv_trans_symm (hψ : IsOrientedDiffeo ψ) {φ : ℂ ≃ₜ ℂ}
    (hφ : IsOrientedDiffeo φ) (z v : ℂ) :
    fderiv ℝ (φ.trans ψ).symm (ψ z) (fderiv ℝ ψ z v) = fderiv ℝ φ.symm z v := by
  have h1 := fderiv_comp (g := (φ.trans ψ).symm) z
    ((hφ.2.1.comp hψ.2.1).differentiable (by simp) _) (hψ.1.differentiable (by simp) z)
  rw [show ⇑(φ.trans ψ).symm ∘ ψ = φ.symm from
    funext fun z => congrArg φ.symm (ψ.symm_apply_apply z)] at h1
  rw [h1]
  rfl

theorem IsOrientedDiffeo.fderiv_symm_apply_fderiv (hψ : IsOrientedDiffeo ψ) (z v : ℂ) :
    fderiv ℝ ψ.symm (ψ z) (fderiv ℝ ψ z v) = v := by
  have h1 := hψ.fderiv_trans_symm (isOrientedDiffeo_iff.2 .refl) z v
  exact h1.trans (congrArg (fun L : ℂ →L[ℝ] ℂ => L v) fderiv_id)

/-- The velocity of the image of a curve under a diffeomorphism. -/
theorem IsOrientedDiffeo.hasDerivAt_curve (hψ : IsOrientedDiffeo ψ) (s : Fin C.m ⊕ Fin C.l)
    (t : ℝ) :
    HasDerivAt (fun t => ψ (C.curve s t)) (fderiv ℝ ψ (C.curve s t) (deriv (C.curve s) t)) t :=
  ((hψ.1.differentiable (by simp)) _).hasFDerivAt.comp_hasDerivAt t
    ((C.smooth s).differentiable (by simp) t).hasDerivAt

/-- The image of a curve system under an orientation-preserving diffeomorphism of the plane. -/
def CurveSystem.image (C : CurveSystem) (hψ : IsOrientedDiffeo ψ) : CurveSystem where
  m := C.m
  l := C.l
  curve s t := ψ (C.curve s t)
  smooth s := hψ.1.comp (C.smooth s)
  regular s t h := by
    rw [(hψ.hasDerivAt_curve s t).deriv] at h
    have h1 := hψ.fderiv_symm_apply_fderiv (C.curve s t) (deriv (C.curve s) t)
    rw [h, map_zero] at h1
    exact C.regular s t h1.symm
  injOn_arc a := ψ.injective.comp_injOn (C.injOn_arc a)
  periodic c t := congrArg ψ (C.periodic c t)
  injOn_loop c := ψ.injective.comp_injOn (C.injOn_loop c)
  disjoint s s' h := by
    have h1 := (disjoint_image_iff ψ.injective).2 (C.disjoint h)
    rwa [image_image, image_image] at h1

variable (C) (hψ : IsOrientedDiffeo ψ)

theorem CurveSystem.support_image : (C.image hψ).support = ψ '' C.support := by
  simp only [CurveSystem.support, image_iUnion, image_image]
  rfl

theorem CurveSystem.range_endpoint_image :
    range (C.image hψ).endpoint = ψ '' range C.endpoint := (range_comp ψ C.endpoint).trans rfl

theorem boxUnion_trans {b : ℕ} (size : Fin b → ℕ) (chart : Fin b → ℂ ≃ₜ ℂ) (ψ : ℂ ≃ₜ ℂ) :
    boxUnion size (fun i => (chart i).trans ψ) = ψ '' boxUnion size chart := by
  simp only [boxUnion, image_iUnion, image_image]
  rfl

/-- A linear map multiplies the oriented area of parallelograms by its determinant. -/
theorem im_conj_map_mul (L : ℂ →ₗ[ℝ] ℂ) (v w : ℂ) :
    (conj (L v) * L w).im = LinearMap.det L * (conj v * w).im := by
  have h1 : ∀ f : Fin 2 → ℂ, basisOneI.det f = (conj (f 0) * f 1).im := fun f => by
    simp [Module.Basis.det_apply, Matrix.det_fin_two, Module.Basis.toMatrix_apply]
    ring
  have h2 := basisOneI.det_comp L ![v, w]
  rwa [h1, h1] at h2

variable {C}

/-- The boxes of a planar network form a closed set. -/
theorem isClosed_boxUnion {b : ℕ} (size : Fin b → ℕ) (chart : Fin b → ℂ ≃ₜ ℂ) :
    IsClosed (boxUnion size chart) :=
  isClosed_iUnion_of_finite fun i => (chart i).isClosedMap _ (isClosed_standardBox _)

/-- The image of a coherent orientation under an orientation-preserving diffeomorphism is
coherent. -/
theorem CurveSystem.IsCoherent.image {b : ℕ} {size : Fin b → ℕ} {chart : Fin b → ℂ ≃ₜ ℂ}
    (h : C.IsCoherent (boxUnion size chart) P)
    (hC : Disjoint (C.support \ range C.endpoint) (boxUnion size chart)) :
    (C.image hψ).IsCoherent (boxUnion size fun i => (chart i).trans ψ) (ψ '' P) := by
  have hB := isClosed_boxUnion size chart
  have hK : ((C.image hψ).support ∪ boxUnion size fun i => (chart i).trans ψ)ᶜ =
      ψ '' (C.support ∪ boxUnion size chart)ᶜ := by
    rw [C.support_image, boxUnion_trans, ← image_union, image_compl_eq ψ.bijective]
  rw [CurveSystem.IsCoherent, hK]
  refine ⟨image_mono h.1, ?_, fun (s : Fin C.m ⊕ Fin C.l) t ht hne => ?_⟩
  · rintro _ ⟨x, hx, rfl⟩
    rw [← ψ.image_connectedComponentIn (h.1 hx)]
    exact image_mono (h.2.1 x hx)
  · have hne' : C.curve s t ∉ range C.endpoint := fun ⟨x, hx⟩ => hne ⟨x, congrArg ψ hx⟩
    have hzB : C.curve s t ∉ boxUnion size chart :=
      disjoint_left.1 hC ⟨mem_iUnion_of_mem s (mem_image_of_mem _ ht), hne'⟩
    set d := deriv ((C.image hψ).curve s) t
    have hd : fderiv ℝ ψ.symm (ψ (C.curve s t)) d = deriv (C.curve s) t :=
      (congrArg _ (hψ.hasDerivAt_curve s t).deriv).trans (hψ.fderiv_symm_apply_fderiv _ _)
    -- the path that the diffeomorphism carries onto the ray in the direction `v`
    have hq : ∀ v : ℂ, HasDerivAt (fun r : ℝ => ψ.symm (ψ (C.curve s t) + r * v))
        (fderiv ℝ ψ.symm (ψ (C.curve s t)) v) 0 := fun v => by
      have h1 : HasDerivAt (fun r : ℝ => ψ (C.curve s t) + r * v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const v).const_add (ψ (C.curve s t))
      have h2 := ((hψ.2.1.differentiable (by simp)) (ψ (C.curve s t))).hasFDerivAt
      exact HasFDerivAt.comp_hasDerivAt_of_eq 0 h2 h1 (by simp)
    have hv : ∀ v, (conj (deriv (C.curve s) t) * fderiv ℝ ψ.symm (ψ (C.curve s t)) v).im =
        LinearMap.det (fderiv ℝ ψ.symm (ψ (C.curve s t))).toLinearMap * (conj d * v).im :=
      fun v => by
        rw [← im_conj_map_mul, ← hd]
        rfl
    have hdet := (isOrientedDiffeo_iff.1 hψ).symm.det_pos (ψ (C.curve s t))
    have hI : 0 < (conj d * (I * d)).im := by
      rw [mul_left_comm, ← normSq_eq_conj_mul_self, I_mul_im, ofReal_re]
      exact normSq_pos.2 ((C.image hψ).regular s t)
    have h1 := h.eventually_mem hB ht hne' hzB (hq (I * d)) (by simp)
      ((hv _).symm ▸ mul_pos hdet hI)
    have h2 := h.eventually_mem_sdiff hB ht hne' hzB (hq (-(I * d))) (by simp)
      (by rw [hv, mul_neg, neg_im]; exact mul_neg_of_pos_of_neg hdet (neg_neg_of_pos hI))
    filter_upwards [h1, h2] with r hr hr'
    rw [← image_sdiff ψ.injective, mul_assoc, sub_eq_add_neg, ← mul_neg]
    exact ⟨⟨_, hr, ψ.apply_symm_apply _⟩, ⟨_, hr', ψ.apply_symm_apply _⟩⟩

/-! ### The image of a planar network -/

/-- The image of a planar network under an orientation-preserving diffeomorphism of the plane. -/
def PlanarNetwork.image (N : PlanarNetwork) : PlanarNetwork where
  b := N.b
  size := N.size
  chart i := (N.chart i).trans ψ
  chart_diffeo i := isOrientedDiffeo_iff.2
    ((isOrientedDiffeo_iff.1 (N.chart_diffeo i)).trans
      (isOrientedDiffeo_iff.1 hψ))
  disjoint i j h := by
    have h1 := (disjoint_image_iff ψ.injective).2 (N.disjoint h)
    rwa [image_image, image_image] at h1
  curves := N.curves.image hψ
  interior := by
    rw [boxUnion_trans, N.curves.support_image, N.curves.range_endpoint_image,
      ← image_sdiff ψ.injective, disjoint_image_iff ψ.injective]
    exact N.interior
  transversal x i j h := by
    have h1 : deriv ((N.curves.image hψ).curve (.inl x.1)) (bif x.2 then 1 else 0) =
        fderiv ℝ ψ (N.curves.endpoint x) (deriv (N.curves.curve (.inl x.1)) _) :=
      (hψ.hasDerivAt_curve (C := N.curves) _ _).deriv
    have h2 := hψ.fderiv_trans_symm (N.chart_diffeo i) (N.curves.endpoint x)
    exact h1 ▸ h2 _ ▸ N.transversal x i j (ψ.injective h)
  ends := by
    have h1 : {p | ∃ i j, (N.chart i).trans ψ (standardBoxMark (N.size i) j) = p} =
        ψ '' {p | ∃ i j, N.chart i (standardBoxMark (N.size i) j) = p} := by
      ext p
      simp
    rw [h1]
    exact (ψ.injective.injOn.bijOn_image).comp N.ends
  exits a i j hj h := N.exits a i j hj (ψ.injective h)
  coherent := N.coherent.imp' (ψ '' ·) fun _ hP => hP.image hψ N.interior

end PlanarAlgebra
