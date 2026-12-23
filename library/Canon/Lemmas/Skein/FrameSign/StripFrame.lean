/-
The frames along the core of a strip.
-/
import Canon.Lemmas.Skein.FrameSign.Band
import Canon.Lemmas.Skein.RibbonSurgery.PieceValue
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# The frames along the core of a strip

Along a strip on `[0, ℓ] × [-1, 1]` in a parallelized manifold the derivatives within the
rectangle, along the strip and across it, give a curve of frames of `ℝ³`.  A strip read with a
positive speed has the frames of the strip, and a strip run backwards has these frames turned by
a half turn about their second vector.

## Main definitions and statements

* `Skein.FrameSign.stripFrame`: the frame at a point of the core of a strip.
* `Skein.FrameSign.stripFrame_affine`, `Skein.FrameSign.stripFrame_affine_neg`: the frames of a
  strip read with another speed.
* `Skein.FrameSign.halfTurnSign`: the sign of the half turn from a frame, with
  `Skein.FrameSign.halfTurnSign_rot`.
-/

open scoped Manifold ContDiff
open Matrix Set Function FundamentalGroup

noncomputable section

namespace Skein

namespace FrameSign

/-- The sign of the half turn of a frame in the plane of its first and third vectors. -/
def halfTurnSign (F : Frame) : ℤˣ :=
  seg (rot F 0 2 (by decide)) 0 Real.pi

/-- The half turns from the two ends of a half turn have opposite signs. -/
theorem halfTurnSign_rot (F : Frame) :
    halfTurnSign (rot F 0 2 (by decide) Real.pi) = -halfTurnSign F := by
  have hc := (continuous_rot F 0 2 (by decide)).continuousOn (s := univ)
  have h1 : seg (rot (rot F 0 2 (by decide) Real.pi) 0 2 (by decide)) 0 Real.pi =
      seg (rot F 0 2 (by decide)) Real.pi (2 * Real.pi) := by
    rw [show rot (rot F 0 2 (by decide) Real.pi) 0 2 (by decide) =
      rot F 0 2 (by decide) ∘ fun θ => Real.pi + θ from funext (rot_rot F 0 2 _ Real.pi),
      seg, segValue_comp ordConnected_univ hc (by fun_prop) (mapsTo_univ _ _), add_zero,
      ← two_mul]
  have h2 := seg_rot F 0 2 (by decide) 0
  rw [zero_add, seg, ← segValue_mul_segValue ordConnected_univ hc (mem_univ _) (mem_univ Real.pi)
    (mem_univ _)] at h2
  calc halfTurnSign (rot F 0 2 (by decide) Real.pi)
      = seg (rot F 0 2 (by decide)) Real.pi (2 * Real.pi) := h1
    _ = halfTurnSign F * (seg (rot F 0 2 (by decide)) 0 Real.pi *
          seg (rot F 0 2 (by decide)) Real.pi (2 * Real.pi)) := by
        rw [← mul_assoc, halfTurnSign, Int.units_mul_self, one_mul]
    _ = -halfTurnSign F := by rw [h2, mul_neg_one]

section Strip

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (J : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The frame at the point `(x, 0)` of a strip of length `ℓ`, for a parallelization `τ`: the frame
of the derivatives within the rectangle along the strip and across it. -/
def stripFrame (τ : TangentBundle J M → Fin 3 → ℝ) (S : ℝ × ℝ → M) (ℓ x : ℝ) : Frame :=
  flagFrame
    (τ ⟨S (x, 0), mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (x, 0) (1, 0)⟩)
    (τ ⟨S (x, 0), mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (x, 0) (0, 1)⟩)

variable {J} {τ : TangentBundle J M → Fin 3 → ℝ} {T : Set M} {S : ℝ × ℝ → M} {ℓ : ℝ}

/-- The middle line of a rectangle lies in it. -/
theorem mk_zero_mem_rect {a b x : ℝ} (hx : x ∈ Icc a b) :
    (x, (0 : ℝ)) ∈ Icc a b ×ˢ Icc (-1 : ℝ) 1 :=
  ⟨hx, by norm_num, by norm_num⟩

/-- A rectangle of positive length has unique derivatives. -/
theorem uniqueMDiffOn_rect (hℓ : 0 < ℓ) :
    UniqueMDiffOn 𝓘(ℝ, ℝ × ℝ) (Icc 0 ℓ ×ˢ Icc (-1 : ℝ) 1) :=
  ((uniqueDiffOn_Icc hℓ).prod (uniqueDiffOn_Icc (by norm_num))).uniqueMDiffOn

/-- Strips that agree on their rectangle have the same frames. -/
theorem stripFrame_congr {S' : ℝ × ℝ → M} (h : EqOn S S' (Icc 0 ℓ ×ˢ Icc (-1) 1)) {x : ℝ}
    (hx : x ∈ Icc 0 ℓ) : stripFrame J τ S ℓ x = stripFrame J τ S' ℓ x := by
  rw [stripFrame, stripFrame, mfderivWithin_congr_of_mem (fun z hz => h hz) (mk_zero_mem_rect hx),
    h (mk_zero_mem_rect hx)]

/-- On a strip that extends smoothly, the frame is the frame of the band. -/
theorem stripFrame_eq_bandFrame {x : ℝ} (hℓ : 0 < ℓ) (hx : x ∈ Icc 0 ℓ)
    (hS : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) J S (x, 0)) :
    stripFrame J τ S ℓ x = bandFrame J τ S (x, 0) := by
  rw [stripFrame, bandFrame,
    mfderivWithin_eq_mfderiv (uniqueMDiffOn_rect hℓ _ (mk_zero_mem_rect hx)) hS]

variable [IsManifold J ∞ M]

/-- The two vectors of a frame of a strip are independent. -/
theorem cross_stripFrame_ne_zero (hτ : IsParallelization J τ)
    (hS : RibbonSurgery.IsStrip J T S ℓ) {x : ℝ} (hx : x ∈ Icc 0 ℓ) :
    let L := mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (x, 0)
    τ ⟨S (x, 0), L (1, 0)⟩ ⨯₃ τ ⟨S (x, 0), L (0, 1)⟩ ≠ 0 := by
  intro L
  refine hτ.cross_ne_zero (LinearIndependent.pair_iff.2 fun c d hcd => ?_)
  have e : ((c, d) : ℝ × ℝ) = c • ((1, 0) : ℝ × ℝ) + d • ((0, 1) : ℝ × ℝ) := by
    ext <;> simp
  have h1 : L (c, d) = 0 :=
    (congrArg L e).trans ((L.map_add _ _).trans
      ((congrArg₂ (· + ·) (L.map_smul _ _) (L.map_smul _ _)).trans hcd))
  have h2 : ((c, d) : ℝ × ℝ) = 0 :=
    hS.injective_mfderivWithin _ (mk_zero_mem_rect hx) (h1.trans (map_zero L).symm)
  exact ⟨congrArg Prod.fst h2, congrArg Prod.snd h2⟩

/-- The frames along a strip form a continuous curve. -/
theorem continuousOn_stripFrame (hτ : IsParallelization J τ)
    (hS : RibbonSurgery.IsStrip J T S ℓ) : ContinuousOn (stripFrame J τ S ℓ) (Icc 0 ℓ) := by
  have h : ∀ w : ℝ × ℝ, ContinuousOn (fun x : ℝ => τ (⟨S (x, 0),
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (x, 0) w⟩ : TangentBundle J M))
      (Icc 0 ℓ) := fun w => by
    have h2 : Continuous fun x : ℝ =>
        (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm ((x, (0 : ℝ)), w) :=
      (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ)).symm.continuous.comp (by fun_prop)
    exact hτ.continuous.comp_continuousOn
      ((hS.contMDiffOn.continuousOn_tangentMapWithin (by simp)
        (uniqueMDiffOn_rect hS.pos)).comp h2.continuousOn fun x hx => mk_zero_mem_rect hx)
  exact continuousOn_flagFrame_comp (h _) (h _) fun x hx => cross_stripFrame_ne_zero hτ hS hx

omit [IsManifold J ∞ M] in
/-- The derivative within a rectangle of a strip read through an affine change of the lengthwise
parameter. -/
theorem mfderivWithin_affine (hS : RibbonSurgery.IsStrip J T S ℓ) {c w ℓ' : ℝ} (hℓ' : 0 < ℓ')
    (hmap : ∀ y ∈ Icc 0 ℓ', c + w * y ∈ Icc 0 ℓ) {x : ℝ} (hx : x ∈ Icc 0 ℓ') (v : ℝ × ℝ) :
    (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (fun q : ℝ × ℝ => S (c + w * q.1, q.2))
        (Icc 0 ℓ' ×ˢ Icc (-1) 1) (x, 0) v : E) =
      mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (c + w * x, 0) (w * v.1, v.2) := by
  let A : ℝ × ℝ → ℝ × ℝ := fun q => (c + w * q.1, q.2)
  have hA : HasFDerivAt A ((w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      (ContinuousLinearMap.snd ℝ ℝ ℝ)) (x, 0) :=
    ((hasFDerivAt_fst.const_mul w).const_add c).prodMk hasFDerivAt_snd
  have hu := uniqueMDiffOn_rect hℓ' _ (mk_zero_mem_rect hx)
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (A (x, 0)) :=
    (hS.contMDiffOn _ (mk_zero_mem_rect (hmap x hx))).mdifferentiableWithinAt (by simp)
  have hc : mfderivWithin 𝓘(ℝ, ℝ × ℝ) J (S ∘ A) (Icc 0 ℓ' ×ˢ Icc (-1) 1) (x, 0) =
      (mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (A (x, 0))).comp
        (mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A (Icc 0 ℓ' ×ˢ Icc (-1) 1) (x, 0)) :=
    mfderivWithin_comp _ hd hA.differentiableAt.mdifferentiableAt.mdifferentiableWithinAt
      (fun q hq => ⟨hmap q.1 hq.1, hq.2⟩) hu
  have hAd : mfderivWithin 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) A (Icc 0 ℓ' ×ˢ Icc (-1) 1) (x, 0) =
      (w • ContinuousLinearMap.fst ℝ ℝ ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ) := by
    rw [mfderivWithin_eq_fderivWithin]
    exact hA.hasFDerivWithinAt.fderivWithin
      (((uniqueDiffOn_Icc hℓ').prod (uniqueDiffOn_Icc (by norm_num))) _ (mk_zero_mem_rect hx))
  refine (congrFun (congrArg DFunLike.coe hc) v).trans ?_
  rw [hAd]
  rfl

/-- A strip read with a positive speed has the frames of the strip. -/
theorem stripFrame_affine (hτ : IsParallelization J τ) (hS : RibbonSurgery.IsStrip J T S ℓ)
    {c w ℓ' : ℝ} (hw : 0 < w) (hℓ' : 0 < ℓ') (hmap : ∀ y ∈ Icc 0 ℓ', c + w * y ∈ Icc 0 ℓ)
    {x : ℝ} (hx : x ∈ Icc 0 ℓ') :
    stripFrame J τ (fun q => S (c + w * q.1, q.2)) ℓ' x = stripFrame J τ S ℓ (c + w * x) := by
  let L : ℝ × ℝ →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (c + w * x, 0)
  have e1 : L (w * 1, 0) = w • L (1, 0) :=
    (congrArg L (Prod.ext (by simp) (by simp) : (w * 1, (0 : ℝ)) = w • ((1 : ℝ), (0 : ℝ)))).trans
      (L.map_smul w _)
  have e2 : L (w * 0, 1) = L (0, 1) := congrArg L (Prod.ext (by simp) rfl)
  rw [stripFrame, stripFrame, mfderivWithin_affine hS hℓ' hmap hx,
    mfderivWithin_affine hS hℓ' hmap hx]
  refine (congrArg₂ flagFrame (congrArg τ (congrArg (Bundle.TotalSpace.mk (S (c + w * x, 0))) e1))
    (congrArg τ (congrArg (Bundle.TotalSpace.mk (S (c + w * x, 0))) e2))).trans ?_
  refine (congrArg (flagFrame · _) (hτ.map_smul _ w (L (1, 0)))).trans ?_
  have h := flagFrame_smul_add (τ ⟨S (c + w * x, 0), L (1, 0)⟩)
    (τ ⟨S (c + w * x, 0), L (0, 1)⟩) hw 0 one_pos
  rw [zero_smul, zero_add, one_smul] at h
  exact h

/-- A strip read backwards has the frames of the strip turned by a half turn. -/
theorem stripFrame_affine_neg (hτ : IsParallelization J τ) (hS : RibbonSurgery.IsStrip J T S ℓ)
    {c w ℓ' : ℝ} (hw : w < 0) (hℓ' : 0 < ℓ') (hmap : ∀ y ∈ Icc 0 ℓ', c + w * y ∈ Icc 0 ℓ)
    {x : ℝ} (hx : x ∈ Icc 0 ℓ') :
    stripFrame J τ (fun q => S (c + w * q.1, q.2)) ℓ' x =
      rot (stripFrame J τ S ℓ (c + w * x)) 0 2 (by decide) Real.pi := by
  let L : ℝ × ℝ →L[ℝ] E :=
    mfderivWithin 𝓘(ℝ, ℝ × ℝ) J S (Icc 0 ℓ ×ˢ Icc (-1) 1) (c + w * x, 0)
  have e1 : L (w * 1, 0) = w • L (1, 0) :=
    (congrArg L (Prod.ext (by simp) (by simp) : (w * 1, (0 : ℝ)) = w • ((1 : ℝ), (0 : ℝ)))).trans
      (L.map_smul w _)
  have e2 : L (w * 0, 1) = L (0, 1) := congrArg L (Prod.ext (by simp) rfl)
  rw [stripFrame, stripFrame, mfderivWithin_affine hS hℓ' hmap hx,
    mfderivWithin_affine hS hℓ' hmap hx]
  refine (congrArg₂ flagFrame (congrArg τ (congrArg (Bundle.TotalSpace.mk (S (c + w * x, 0))) e1))
    (congrArg τ (congrArg (Bundle.TotalSpace.mk (S (c + w * x, 0))) e2))).trans ?_
  refine (congrArg (flagFrame · _) (hτ.map_smul _ w (L (1, 0)))).trans ?_
  refine Eq.trans ?_ (flagFrame_neg_left (cross_stripFrame_ne_zero hτ hS (hmap x hx)))
  have h := flagFrame_smul_add (-τ ⟨S (c + w * x, 0), L (1, 0)⟩)
    (τ ⟨S (c + w * x, 0), L (0, 1)⟩) (neg_pos.2 hw) 0 one_pos
  rw [zero_smul, zero_add, one_smul, neg_smul_neg] at h
  exact h

end Strip

end FrameSign

end Skein

end
