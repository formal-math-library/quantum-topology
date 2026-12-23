/-
Functions in the coordinates of a centre carried back to the domain of Dirac frame data.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Adapted
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Group.Integral

/-!
# Pushing forward from the coordinates of a centre

A compactly supported function `g` in the coordinates of a model at `x` gives, by the change of
spinor frame, the function `push` on the domain of the original data.  Pushing commutes with the
Dirac operators and preserves pointwise products, and integrals change by the volume of the frame
at `x`.
-/

open Finset Set MeasureTheory
open scoped Topology ContDiff

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The coordinates of a point in the affine coordinates at `x`. -/
def centreCoord (F : DiracFrame ι E W) (x y : E) : ι → ℝ := (frameMap F x).inverse (y - x)

/-- A function in the coordinates at `x` carried to the original coordinates and spinor frame. -/
def push (F : DiracFrame ι E W) (G : E × (ι → ℝ) → W →L[ℝ] W) (x : E) (g : (ι → ℝ) → W) (y : E) :
    W :=
  G (x, centreCoord F x y) (g (centreCoord F x y))

variable {F : DiracFrame ι E W} {γ : ι → W →L[ℝ] W} {F' : E → DiracFrame ι (ι → ℝ) W}
  {R : E × (ι → ℝ) → ι → ι → ℝ} {G Ginv : E × (ι → ℝ) → W →L[ℝ] W} {x : E} {g : (ι → ℝ) → W}

omit [DecidableEq ι] in
/-- The coordinates invert the affine coordinates. -/
theorem centreCoord_centreMap (hinv : (frameMap F x).IsInvertible) (z : ι → ℝ) :
    centreCoord F x (centreMap F (x, z)) = z := by
  simp [centreCoord, centreMap, hinv.inverse_apply_self]

omit [DecidableEq ι] in
/-- The affine coordinates invert the coordinates. -/
theorem centreMap_centreCoord (hinv : (frameMap F x).IsInvertible) (y : E) :
    centreMap F (x, centreCoord F x y) = y := by
  simp [centreCoord, centreMap, hinv.self_apply_inverse]

omit [DecidableEq ι] in
/-- The pushed function at a point given in the coordinates at the centre. -/
theorem push_centreMap (hinv : (frameMap F x).IsInvertible) (z : ι → ℝ) :
    push F G x g (centreMap F (x, z)) = G (x, z) (g z) := by
  rw [push, centreCoord_centreMap hinv]

omit [DecidableEq ι] in
/-- Pushing forward is additive. -/
theorem push_add (g₁ g₂ : (ι → ℝ) → W) :
    push F G x (fun z => g₁ z + g₂ z) = fun y => push F G x g₁ y + push F G x g₂ y := by
  funext y
  simp [push]

omit [DecidableEq ι] in
/-- A compactly supported function pushes to one supported in the image of its support. -/
theorem tsupport_push_subset (hinv : (frameMap F x).IsInvertible) (hg : HasCompactSupport g) :
    tsupport (push F G x g) ⊆ (fun z => centreMap F (x, z)) '' tsupport g := by
  refine closure_minimal (fun y hy => ⟨centreCoord F x y, subset_tsupport g fun h0 => hy ?_,
    centreMap_centreCoord hinv y⟩) (hg.image ?_).isClosed
  · simp [push, h0]
  · exact continuous_const.add (frameMap F x).continuous

omit [DecidableEq ι] in
/-- A compactly supported function pushes to one with compact support. -/
theorem hasCompactSupport_push (hinv : (frameMap F x).IsInvertible) (hg : HasCompactSupport g) :
    HasCompactSupport (push F G x g) :=
  (hg.image (f := fun z => centreMap F (x, z))
    (continuous_const.add (frameMap F x).continuous)).of_isClosed_subset (isClosed_tsupport _)
    (tsupport_push_subset hinv hg)

omit [DecidableEq ι] in
/-- The pushed support lies in the domain. -/
theorem tsupport_push_subset_domain (hinv : (frameMap F x).IsInvertible) (hg : HasCompactSupport g)
    (hsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F}) : tsupport (push F G x g) ⊆ F.domain :=
  (tsupport_push_subset hinv hg).trans (Set.image_subset_iff.2 fun _ hz => (hsub hz).2)

omit [DecidableEq ι] in
/-- The Dirac operator of zero. -/
theorem DiracFrame.dirac_eq_zero (F : DiracFrame ι E W) {ψ : E → W} {y : E}
    (h : ψ =ᶠ[𝓝 y] fun _ => 0) : F.dirac ψ y = 0 := by
  rw [F.dirac_congr h]
  simp [DiracFrame.dirac, DiracFrame.nabla, DiracFrame.dv]

omit [DecidableEq ι] in
/-- The Dirac operator keeps supports. -/
theorem DiracFrame.tsupport_dirac_subset (F : DiracFrame ι E W) (ψ : E → W) :
    tsupport (F.dirac ψ) ⊆ tsupport ψ :=
  closure_minimal (fun y hy => by
    by_contra h
    exact hy (F.dirac_eq_zero (notMem_tsupport_iff_eventuallyEq.1 h))) (isClosed_tsupport _)

namespace IsCentredModel

variable (h : IsCentredModel F γ F' R G Ginv)
include h

/-- The pushed function of a smooth function supported in the coordinate set is smooth. -/
theorem contDiff_push (hg : ContDiff ℝ ∞ g) (hsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F}) :
    ContDiff ℝ ∞ (push F G x g) := by
  have hc : ContDiff ℝ ∞ (centreCoord F x) :=
    (frameMap F x).inverse.contDiff.comp (contDiff_id.sub contDiff_const)
  refine contDiff_iff_contDiffAt.2 fun y => ?_
  by_cases hy : (x, centreCoord F x y) ∈ centreSet F
  · exact ((h.contDiffOn_frame.contDiffAt (h.family.isOpen.mem_nhds hy)).comp y
      (contDiffAt_const.prodMk hc.contDiffAt)).clm_apply (hg.comp hc).contDiffAt
  · have h0 : g =ᶠ[𝓝 (centreCoord F x y)] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hm => hy (hsub hm)
    refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    filter_upwards [hc.continuous.continuousAt.eventually h0] with w hw
    simp [push, hw]

/-- The Dirac operator of a model applied to a smooth function with support in the coordinate
set is smooth. -/
theorem contDiff_dirac (hg : ContDiff ℝ ∞ g) (hsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F}) :
    ContDiff ℝ ∞ ((F' x).dirac g) := by
  refine contDiff_iff_contDiffAt.2 fun z => ?_
  by_cases hz : (x, z) ∈ centreSet F
  · have hmem : z ∈ (F' x).domain := by rw [h.family.domain_eq]; exact hz
    have hs : ∀ {f : E × (ι → ℝ) → W →L[ℝ] W}, ContDiffOn ℝ ∞ f (centreSet F) →
        ContDiffAt ℝ ∞ (fun w => f (x, w)) z := fun hf =>
      (hf.contDiffAt (h.family.isOpen.mem_nhds hz)).comp z (contDiffAt_const.prodMk contDiffAt_id)
    have hv : ∀ a, ContDiffAt ℝ ∞ ((F' x).vec a) z := fun a =>
      ((h.family.contDiffOn_vec a).contDiffAt (h.family.isOpen.mem_nhds hz)).comp z
        (contDiffAt_const.prodMk contDiffAt_id)
    have key : ContDiffAt ℝ ∞ (fun w => ∑ a, γ a (fderiv ℝ g w ((F' x).vec a w)
        + (F' x).conn a w (g w))) z :=
      ContDiffAt.sum fun a _ => (γ a).contDiff.contDiffAt.comp z
        (((hg.fderiv_right (m := ∞) le_rfl).contDiffAt.clm_apply (hv a)).add
          ((hs (h.family.contDiffOn_conn a)).clm_apply hg.contDiffAt))
    refine key.congr_of_eventuallyEq (Filter.eventually_of_mem
      ((h.family.isDiracFrame x).isOpen.mem_nhds hmem) fun w hw => ?_)
    rw [h.family.domain_eq] at hw
    simp [DiracFrame.dirac, DiracFrame.nabla, DiracFrame.dv, h.family.cliff_eq (x, w) hw]
  · refine (contDiffAt_const (c := (0 : W))).congr_of_eventuallyEq ?_
    exact notMem_tsupport_iff_eventuallyEq.1 fun hm =>
      hz (hsub ((F' x).tsupport_dirac_subset g hm))

/-- **The Dirac operators correspond on pushed functions.** -/
theorem dirac_push (hinv : (frameMap F x).IsInvertible) (hg : ContDiff ℝ ∞ g)
    (hsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F}) :
    F.dirac (push F G x g) = push F G x ((F' x).dirac g) := by
  funext y
  obtain ⟨z, rfl⟩ : ∃ z, centreMap F (x, z) = y := ⟨_, centreMap_centreCoord hinv y⟩
  rw [push_centreMap hinv]
  by_cases hz : (x, z) ∈ centreSet F
  · have hψ : DifferentiableAt ℝ (push F G x g) (centreMap F (x, z)) :=
      (h.contDiff_push hg hsub).differentiable (by simp) _
    have e := h.dirac_eq (x, z) hz (push F G x g) hψ
    have hmem : z ∈ (F' x).domain := by rw [h.family.domain_eq]; exact hz
    have hev : (fun w => Ginv (x, w) (push F G x g (centreMap F (x, w)))) =ᶠ[𝓝 z] g :=
      Filter.eventually_of_mem ((h.family.isDiracFrame x).isOpen.mem_nhds hmem) fun w hw => by
        rw [h.family.domain_eq] at hw
        simpa [push_centreMap hinv] using
          congrArg (fun L : W →L[ℝ] W => L (g w)) (h.lift _ hw).inv_mul
    rw [(F' x).dirac_congr hev] at e
    rw [e]
    exact (congrArg (fun L : W →L[ℝ] W => L (F.dirac (push F G x g) (centreMap F (x, z))))
      (h.lift _ hz).mul_inv).symm
  · have h0 : g =ᶠ[𝓝 z] fun _ => 0 :=
      notMem_tsupport_iff_eventuallyEq.1 fun hm => hz (hsub hm)
    rw [(F' x).dirac_eq_zero h0, map_zero]
    refine F.dirac_eq_zero ?_
    have hc : Continuous (centreCoord F x) :=
      (frameMap F x).inverse.continuous.comp (continuous_id.sub continuous_const)
    rw [← centreCoord_centreMap hinv z] at h0
    filter_upwards [hc.continuousAt.eventually h0] with w hw
    simp [push, hw]

/-- The change of spinor frame preserves the pointwise product with a pushed function. -/
theorem inner_push (hinv : (frameMap F x).IsInvertible)
    (hsub : tsupport g ⊆ {z | (x, z) ∈ centreSet F}) (v : W) (z : ι → ℝ) :
    inner ℝ v (push F G x g (centreMap F (x, z))) = inner ℝ (Ginv (x, z) v) (g z) := by
  rw [push_centreMap hinv]
  by_cases hz : (x, z) ∈ centreSet F
  · conv_rhs => rw [← (h.lift _ hz).inner_map]
    congr 1
    exact (congrArg (fun L : W →L[ℝ] W => L v) (h.lift _ hz).mul_inv).symm
  · have h0 : g z = 0 := image_eq_zero_of_notMem_tsupport fun hm => hz (hsub hm)
    simp [h0]

end IsCentredModel

omit [DecidableEq ι] in
/-- An integral in the affine coordinates at a centre. -/
theorem integral_eq_integral_centreMap [MeasurableSpace E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddRightInvariant] {c : ℝ} (hc : 0 < c)
    (hinv : (frameMap F x).IsInvertible)
    (hmap : Measure.map (frameMap F x) volume = ENNReal.ofReal c • μ) (f : E → ℝ) :
    ∫ y, f y ∂μ = c⁻¹ * ∫ z, f (centreMap F (x, z)) := by
  obtain ⟨e, he⟩ := hinv
  have h1 : ∫ z, f (centreMap F (x, z)) = ∫ y, f (x + y) ∂(Measure.map (frameMap F x) volume) := by
    have h2 := e.toHomeomorph.isClosedEmbedding.measurableEmbedding.integral_map (μ := volume)
      fun y => f (x + y)
    rw [← he]
    simpa [centreMap, ← he] using h2.symm
  rw [h1, hmap, integral_smul_measure, ENNReal.toReal_ofReal hc.le, smul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hc.ne', one_mul]
  simp_rw [add_comm x]
  exact (integral_add_right_eq_self f x).symm

end Weitzenbock

end Riemannian
