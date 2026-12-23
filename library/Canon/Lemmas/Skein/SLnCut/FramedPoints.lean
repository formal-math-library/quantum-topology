/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Skein.SLn.Web
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.MFDeriv.Tangent
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Oriented framed points under smooth maps and changes of parameter

The oriented framed points of a framed curve are unchanged when the framing is changed by
multiples of the velocity, they go to those of the image curve under the differential of a map,
and they are changed only in their times by an increasing change of parameter.

## Main statements

* `Skein.curveVelocity_comp_map`, `Skein.tangentPairMap_framed`: images under a smooth map.
* `Skein.framedPoints_eq_of_framing`: changes of the framing.
* `Skein.curveVelocity_comp_affine`, `Skein.framedPoints_comp_affine`: changes of parameter.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]
  {F F' : ℝ → TangentBundle J M} {G : ℝ → TangentBundle J' N} {s : Set ℝ} {t : ℝ}

/-- Two pairs of tangent vectors are equal if their points and their vectors, read in the model
space, are. -/
theorem tangentPair_ext {p q : M} {v w : TangentSpace J p} {v' w' : TangentSpace J q} (h : p = q)
    (hv : @Eq E v v') (hw : @Eq E w w') : (⟨p, v, w⟩ : TangentPair J M) = ⟨q, v', w'⟩ := by
  subst h
  exact congrArg (Sigma.mk p) (Prod.ext hv hw)

/-- Two tangent vectors are equal if their points and their values in the model space are. -/
theorem tangentBundle_ext {x y : TangentBundle J M} (h : x.proj = y.proj)
    (hv : @Eq E x.2 y.2) : x = y := by
  obtain ⟨p, v⟩ := x
  obtain ⟨q, w⟩ := y
  obtain rfl : p = q := h
  exact congrArg (Bundle.TotalSpace.mk p) hv

/-- A differential of a map with injective differentials determines a pair of tangent vectors at a
given point from its image. -/
theorem tangentPairMap_injective {φ : M → N} {p : M}
    (hφ : Function.Injective (mfderiv J J' φ p)) {v w v' w' : TangentSpace J p}
    (h : tangentPairMap (J' := J') φ ⟨p, v, w⟩ = tangentPairMap φ ⟨p, v', w'⟩) :
    (⟨p, v, w⟩ : TangentPair J M) = ⟨p, v', w'⟩ := by
  have h' := eq_of_heq (Sigma.mk.inj h).2
  exact tangentPair_ext rfl (hφ (congrArg Prod.fst h')) (hφ (congrArg Prod.snd h'))

/-- The velocity of the image of a curve is the image of its velocity. -/
theorem curveVelocity_comp_map {φ : M → N} (hφ : ∀ p, MDifferentiableAt J J' φ p)
    (hs : UniqueDiffWithinAt ℝ s t) (ht : t ∈ s)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t)
    (h : ∀ r ∈ s, (G r).proj = φ (F r).proj) :
    @Eq E' (curveVelocity G s t) (mfderiv J J' φ (F t).proj (curveVelocity F s t)) := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) J' (fun r => (G r).proj) s t =
      mfderivWithin 𝓘(ℝ, ℝ) J' (φ ∘ fun r => (F r).proj) s t :=
    mfderivWithin_congr h (h t ht)
  have h2 := mfderiv_comp_mfderivWithin t (hφ _) hF hs.uniqueMDiffWithinAt
  unfold curveVelocity
  rw [h1, h2]
  rfl

/-- The oriented framed point of the image curve at a time is the image of that of the curve. -/
theorem tangentPairMap_framed {φ : M → N} (hG : G t = tangentMap J J' φ (F t))
    (hv : @Eq E' (curveVelocity G s t) (mfderiv J J' φ (F t).proj (curveVelocity F s t)))
    (a b c : ℝ) :
    tangentPairMap (J' := J') φ
        ⟨(F t).proj, a • curveVelocity F s t, b • (F t).2 + c • curveVelocity F s t⟩ =
      ⟨(G t).proj, a • curveVelocity G s t, b • (G t).2 + c • curveVelocity G s t⟩ := by
  have hp : (G t).proj = φ (F t).proj := by rw [hG]; rfl
  have h2 : @Eq E' (G t).2 (mfderiv J J' φ (F t).proj (F t).2) := by rw [hG]; rfl
  refine tangentPair_ext hp.symm ?_ ?_
  · rw [map_smul]
    exact congrArg (a • · : E' → E') hv.symm
  · rw [map_add, map_smul, map_smul]
    exact congrArg₂ (fun x y : E' => b • x + c • y) h2.symm hv.symm

/-- The velocity does not depend on the framing. -/
theorem curveVelocity_congr (ht : t ∈ s) (h : ∀ r ∈ s, (F' r).proj = (F r).proj) :
    @Eq E (curveVelocity F' s t) (curveVelocity F s t) := by
  have h1 : mfderivWithin 𝓘(ℝ, ℝ) J (fun r => (F' r).proj) s t =
      mfderivWithin 𝓘(ℝ, ℝ) J (fun r => (F r).proj) s t := mfderivWithin_congr h (h t ht)
  unfold curveVelocity
  exact congrArg (fun L : ℝ →L[ℝ] E => L 1) h1

/-- Changing the framing by positive factors and multiples of the velocity does not change the
oriented framed points. -/
theorem framedPoints_eq_of_framing {a b : ℝ → ℝ} (hb : ∀ r ∈ s, 0 < b r)
    (h : ∀ r ∈ s, (F' r).proj = (F r).proj)
    (h2 : ∀ r ∈ s, @Eq E (F' r).2 (b r • (F r).2 + a r • curveVelocity F s r)) :
    framedPoints F' s = framedPoints F s := by
  have key : ∀ (β γ b a : ℝ) (v w : E),
      β • (b • v + a • w) + γ • w = (β * b) • v + (β * a + γ) • w := fun β γ b a v w => by module
  ext x
  constructor
  · rintro ⟨r, hr, α, β, γ, hα, hβ, rfl⟩
    refine ⟨r, hr, α, β * b r, β * a r + γ, hα, mul_pos hβ (hb r hr),
      tangentPair_ext (h r hr) ?_ ?_⟩
    · exact congrArg (α • · : E → E) (curveVelocity_congr hr h)
    · exact (congrArg₂ (fun v w : E => β • v + γ • w) (h2 r hr) (curveVelocity_congr hr h)).trans
        (key β γ (b r) (a r) _ _)
  · rintro ⟨r, hr, α, β, γ, hα, hβ, rfl⟩
    have hb0 : b r ≠ 0 := (hb r hr).ne'
    refine ⟨r, hr, α, β / b r, γ - β / b r * a r, hα, div_pos hβ (hb r hr),
      tangentPair_ext (h r hr).symm ?_ ?_⟩
    · exact (congrArg (α • · : E → E) (curveVelocity_congr hr h)).symm
    · refine ((congrArg₂ (fun v w : E => (β / b r) • v + (γ - β / b r * a r) • w) (h2 r hr)
        (curveVelocity_congr hr h)).trans ((key _ _ (b r) (a r) _ _).trans ?_)).symm
      rw [div_mul_cancel₀ β hb0, add_sub_cancel]
      rfl

/-- The change of parameter from `[0, 1]` onto the interval between `lo` and `hi`. -/
def affineTime (lo hi : ℝ) (r : ℝ) : ℝ :=
  lo + r * (hi - lo)

/-- The change of parameter maps `[0, 1]` onto `[lo, hi]`. -/
theorem image_affineTime {lo hi : ℝ} (h : lo < hi) :
    affineTime lo hi '' Icc 0 1 = Icc lo hi := by
  have h' : (0 : ℝ) < hi - lo := sub_pos.2 h
  ext y
  constructor
  · rintro ⟨r, ⟨h0, h1⟩, rfl⟩
    refine ⟨?_, ?_⟩ <;> simp only [affineTime] <;> nlinarith
  · rintro ⟨h0, h1⟩
    refine ⟨(y - lo) / (hi - lo), ⟨div_nonneg (sub_nonneg.2 h0) h'.le,
      (div_le_one h').2 (by linarith)⟩, ?_⟩
    simp only [affineTime]
    field_simp
    ring

/-- The velocity of a piece of a curve, run through at constant speed. -/
theorem curveVelocity_comp_affine {lo hi : ℝ} (h : lo < hi) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    (hsub : Icc lo hi ⊆ s)
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s (affineTime lo hi r)) :
    @Eq E (curveVelocity (fun t => F (affineTime lo hi t)) (Icc 0 1) r)
      ((hi - lo) • (show E from curveVelocity F s (affineTime lo hi r))) := by
  have hmaps : MapsTo (affineTime lo hi) (Icc 0 1) s := fun x hx =>
    hsub (image_affineTime h ▸ mem_image_of_mem _ hx)
  have hd : HasDerivWithinAt (affineTime lo hi) (hi - lo) (Icc 0 1) r := by
    unfold affineTime
    simpa using ((HasDerivWithinAt.mul_const (hasDerivWithinAt_id r (Icc (0 : ℝ) 1))
      (hi - lo)).const_add lo)
  have hu : UniqueDiffWithinAt ℝ (Icc (0 : ℝ) 1) r := uniqueDiffOn_Icc_zero_one r hr
  have hm : HasMFDerivWithinAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (affineTime lo hi) (Icc 0 1) r
      ((ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) (hi - lo))) :=
    hd.hasFDerivWithinAt.hasMFDerivWithinAt
  have h2 := hF.hasMFDerivWithinAt.comp r hm hmaps
  unfold curveVelocity
  have h3 := h2.mfderivWithin hu.uniqueMDiffWithinAt
  refine (congrArg (fun L : ℝ →L[ℝ] E => L 1) h3).trans ?_
  exact (congrArg (mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s (affineTime lo hi r))
    (show ((1 : ℝ) • (hi - lo) : ℝ) = (hi - lo) • (1 : ℝ) by simp)).trans (map_smul _ _ _)

/-- The oriented framed points of a piece of a curve, run through at constant speed, are those of
the curve at the times of the piece. -/
theorem framedPoints_comp_affine {lo hi : ℝ} (h : lo < hi) (hsub : Icc lo hi ⊆ s)
    (hF : ∀ t ∈ Icc lo hi, MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t) :
    framedPoints (fun t => F (affineTime lo hi t)) (Icc 0 1) =
      {x | ∃ t ∈ Icc lo hi, ∃ a b c : ℝ, 0 < a ∧ 0 < b ∧
        x = ⟨(F t).proj, a • curveVelocity F s t, b • (F t).2 + c • curveVelocity F s t⟩} := by
  have h' : (0 : ℝ) < hi - lo := sub_pos.2 h
  have hmem : ∀ r ∈ Icc (0 : ℝ) 1, affineTime lo hi r ∈ Icc lo hi := fun r hr =>
    image_affineTime h ▸ mem_image_of_mem _ hr
  ext x
  constructor
  · rintro ⟨r, hr, a, b, c, ha, hb, rfl⟩
    have hv := curveVelocity_comp_affine h hr hsub (hF _ (hmem r hr))
    refine ⟨_, hmem r hr, a * (hi - lo), b, c * (hi - lo), mul_pos ha h', hb,
      tangentPair_ext rfl ?_ ?_⟩
    · exact (congrArg (a • · : E → E) hv).trans (smul_smul a (hi - lo) _)
    · exact congrArg (b • (show E from (F (affineTime lo hi r)).2) + · : E → E)
        ((congrArg (c • · : E → E) hv).trans (smul_smul c (hi - lo) _))
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (image_affineTime h).ge ht
    have hv := curveVelocity_comp_affine h hr hsub (hF _ (hmem r hr))
    refine ⟨r, hr, a / (hi - lo), b, c / (hi - lo), div_pos ha h', hb,
      tangentPair_ext rfl ?_ ?_⟩
    · refine ((congrArg ((a / (hi - lo)) • · : E → E) hv).trans ?_).symm
      rw [smul_smul, div_mul_cancel₀ a h'.ne']
      rfl
    · refine congrArg (b • (show E from (F (affineTime lo hi r)).2) + · : E → E) ?_
      refine ((congrArg ((c / (hi - lo)) • · : E → E) hv).trans ?_).symm
      rw [smul_smul, div_mul_cancel₀ c h'.ne']
      rfl

end Skein
