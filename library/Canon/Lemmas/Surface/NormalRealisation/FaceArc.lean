/-
A curve of the surface which runs through a face from a whisker to a whisker.
-/
import Canon.Lemmas.Surface.NormalRealisation.Whisker
import Canon.Lemmas.Surface.NormalCurve.UTurn.Smooth
import Canon.Lemmas.Skein.Wall.WallBoxes

/-!
# Arcs through a face, from a whisker to a whisker

Let `A` be a path of the triangle of a face `f` of a smooth ideal triangulation, which between
the parameters `0` and `1` runs in the open triangle, smooth and regular, and which near `0` and
near `1` lifts two crossing arcs `w₀` and `w₁`, the second one run backwards.  The curve of the
surface which is `w₀` up to the parameter `0`, the image of `A` between `0` and `1`, and `w₁`
run backwards from the parameter `1` on, is smooth and regular on the whole line and crosses the
edges transversally.

## Main definitions

* `Surface.IdealTriangulation.faceCurve lam f A w₀ w₁`: the curve.
* `Surface.IdealTriangulation.IsFaceArc lam f A w₀ w₁ δ`: the hypotheses on the path and the
  two crossing arcs.

## Main statements

* `Surface.IdealTriangulation.IsFaceArc.contMDiff`,
  `Surface.IdealTriangulation.IsFaceArc.mfderiv_ne_zero`,
  `Surface.IdealTriangulation.IsFaceArc.isEdgeTransverse`: the curve is smooth and regular and
  crosses the edges transversally.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

open Classical in
/-- The curve of the surface which is the image under the characteristic map of the face `f` of
the path `A` of the triangle between the parameters `0` and `1`, the curve `w₀` up to the
parameter `0` and the curve `w₁` run backwards, `s ↦ w₁ (1 - s)`, from the parameter `1` on. -/
def faceCurve (lam : IdealTriangulation S F E) (f : F) (A : ℝ → Fin 3 → ℝ) (w₀ w₁ : ℝ → S)
    (s : ℝ) : S :=
  if h : A s ∈ idealTriangle ∧ 0 < s ∧ s < 1 then lam.faceMap f ⟨A s, h.1⟩
  else if s ≤ 1 / 2 then w₀ s else w₁ (1 - s)

/-- The path `A` of the triangle of the face `f` is an *arc from the crossing arc `w₀` to the
crossing arc `w₁`*: it runs in the ideal triangle for the parameters in `[0, 1]`, and in the
open triangle, smooth and regular, between `0` and `1`; on `[0, δ]` it lifts `w₀`, and on
`[1 - δ, 1]` it lifts `w₁` run backwards. -/
structure IsFaceArc (lam : IdealTriangulation S F E) (f : F) (A : ℝ → Fin 3 → ℝ)
    (w₀ w₁ : ℝ → S) (δ : ℝ) : Prop where
  /-- The margin is positive. -/
  delta_pos : 0 < δ
  /-- The margin is less than a half. -/
  delta_lt : δ < 1 / 2
  /-- The path runs in the ideal triangle. -/
  mem : ∀ s ∈ Icc (0 : ℝ) 1, A s ∈ idealTriangle
  /-- The path is smooth between its ends. -/
  contDiffAt : ∀ s ∈ Ioo (0 : ℝ) 1, ContDiffAt ℝ ∞ A s
  /-- The path is regular between its ends. -/
  deriv_ne_zero : ∀ s ∈ Ioo (0 : ℝ) 1, deriv A s ≠ 0
  /-- Between its ends the path runs in the open triangle. -/
  pos : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < A s i
  /-- The first curve is a crossing arc. -/
  isCrossingArc_left : lam.IsCrossingArc w₀
  /-- The second curve is a crossing arc. -/
  isCrossingArc_right : lam.IsCrossingArc w₁
  /-- Near its start the path lifts the first crossing arc. -/
  lift_left : ∀ s ∈ Icc (0 : ℝ) δ, ∀ h : A s ∈ idealTriangle, lam.faceMap f ⟨A s, h⟩ = w₀ s
  /-- Near its end the path lifts the second crossing arc, run backwards. -/
  lift_right : ∀ s ∈ Icc (1 - δ) 1, ∀ h : A s ∈ idealTriangle,
    lam.faceMap f ⟨A s, h⟩ = w₁ (1 - s)

namespace IsFaceArc

variable {f : F} {A : ℝ → Fin 3 → ℝ} {w₀ w₁ : ℝ → S} {δ : ℝ}

section

variable (hA : lam.IsFaceArc f A w₀ w₁ δ)
include hA

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Between `0` and `1` the curve is the image of the path. -/
theorem faceCurve_eq_faceMap {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    lam.faceCurve f A w₀ w₁ s = lam.faceMap f ⟨A s, hA.mem s hs⟩ := by
  have hδ := hA.delta_pos
  have hδ' := hA.delta_lt
  by_cases h : A s ∈ idealTriangle ∧ 0 < s ∧ s < 1
  · rw [faceCurve, dif_pos h]
  · rw [faceCurve, dif_neg h]
    have h' : ¬ (0 < s ∧ s < 1) := fun h2 => h ⟨hA.mem s hs, h2⟩
    rw [not_and_or, not_lt, not_lt] at h'
    rcases h' with h' | h'
    · have h0 : s = 0 := le_antisymm h' hs.1
      rw [if_pos (by linarith)]
      exact (hA.lift_left s ⟨hs.1, by linarith⟩ _).symm
    · have h1 : s = 1 := le_antisymm hs.2 h'
      rw [if_neg (by linarith)]
      exact (hA.lift_right s ⟨by linarith, hs.2⟩ _).symm

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Up to the parameter `δ` the curve is the first crossing arc. -/
theorem faceCurve_of_le {s : ℝ} (hs : s ≤ δ) : lam.faceCurve f A w₀ w₁ s = w₀ s := by
  have hδ' := hA.delta_lt
  rcases le_or_gt 0 s with h0 | h0
  · have hmem : s ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
    rw [hA.faceCurve_eq_faceMap hmem]
    exact hA.lift_left s ⟨h0, hs⟩ _
  · have hn : ¬ (A s ∈ idealTriangle ∧ 0 < s ∧ s < 1) := fun h => absurd h.2.1 (not_lt.2 h0.le)
    rw [faceCurve, dif_neg hn, if_pos (by linarith)]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- From the parameter `1 - δ` on the curve is the second crossing arc, run backwards. -/
theorem faceCurve_of_ge {s : ℝ} (hs : 1 - δ ≤ s) :
    lam.faceCurve f A w₀ w₁ s = w₁ (1 - s) := by
  have hδ' := hA.delta_lt
  rcases le_or_gt s 1 with h1 | h1
  · have hmem : s ∈ Icc (0 : ℝ) 1 := ⟨by linarith, h1⟩
    rw [hA.faceCurve_eq_faceMap hmem]
    exact hA.lift_right s ⟨hs, h1⟩ _
  · have hn : ¬ (A s ∈ idealTriangle ∧ 0 < s ∧ s < 1) := fun h => absurd h.2.2 (not_lt.2 h1.le)
    rw [faceCurve, dif_neg hn, if_neg (by linarith)]

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- Between `0` and `1` the curve meets no edge. -/
theorem faceCurve_notMem_edgeSet {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) (e : E) :
    lam.faceCurve f A w₀ w₁ s ∉ lam.edgeSet e := by
  rw [hA.faceCurve_eq_faceMap ⟨hs.1.le, hs.2.le⟩]
  exact lam.faceMap_notMem_edgeSet_of_pos (hA.pos s hs) e

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The second crossing arc run backwards from the parameter `1` is smooth and regular and
crosses the edges transversally. -/
theorem one_sub : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (fun s => w₁ (1 - s)) ∧
    (∀ s, mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (fun s => w₁ (1 - s)) s ≠ 0) ∧
    lam.IsEdgeTransverse fun s => w₁ (1 - s) := by
  have hw := hA.isCrossingArc_right
  have hsub : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ fun s : ℝ => 1 - s :=
    (contDiff_const.sub contDiff_id).contMDiff
  refine ⟨hw.contMDiff.comp hsub, fun s => ?_, fun t e hte => ?_⟩
  · intro h0
    apply hw.mfderiv_ne_zero (1 - s)
    have hφ : DifferentiableAt ℝ (fun s : ℝ => 1 - s) s := differentiableAt_id.const_sub 1
    have hcomp : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (w₁ ∘ fun s : ℝ => 1 - s) s =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) w₁ (1 - s)).comp
          (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) s) :=
      mfderiv_comp s (hw.contMDiff.mdifferentiableAt (by simp)) hφ.mdifferentiableAt
    have h1 : mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) w₁ (1 - s)
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) s (1 : ℝ)) = 0 :=
      DFunLike.congr_fun (hcomp.symm.trans h0) (1 : ℝ)
    have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun s : ℝ => 1 - s) s (1 : ℝ) = -1 := by
      rw [mfderiv_eq_fderiv]
      show fderiv ℝ (fun s : ℝ => 1 - s) s 1 = -1
      rw [fderiv_apply_one_eq_deriv, deriv_const_sub, deriv_id'']
    rw [h2, map_neg, neg_eq_zero] at h1
    exact ContinuousLinearMap.ext_ring h1
  · have h1 : Skein.IsTransverseAtB (𝓡∂ 2) (lam.edgeSet e) w₁ (1 + -1 * t) := by
      have h2 : (1 : ℝ) + -1 * t = 1 - t := by ring
      rw [h2]
      exact hw.isEdgeTransverse (1 - t) e hte
    have h3 := h1.comp_affine (by norm_num : (-1 : ℝ) ≠ 0)
    have h4 : (fun s : ℝ => w₁ (1 + -1 * s)) = fun s => w₁ (1 - s) := by
      funext s
      congr 1
      ring
    rwa [h4] at h3

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The curve crosses the edges transversally. -/
theorem isEdgeTransverse : lam.IsEdgeTransverse (lam.faceCurve f A w₀ w₁) := by
  have hδ := hA.delta_pos
  have hδ' := hA.delta_lt
  intro t e hte
  rcases le_or_gt t 0 with h0 | h0
  · have heq : lam.faceCurve f A w₀ w₁ =ᶠ[𝓝 t] w₀ := by
      filter_upwards [Iio_mem_nhds (show t < δ by linarith)] with x hx
      exact hA.faceCurve_of_le (le_of_lt hx)
    rw [hA.faceCurve_of_le (by linarith)] at hte
    exact (hA.isCrossingArc_left.isEdgeTransverse t e hte).congr_of_eventuallyEq heq
  rcases lt_or_ge t 1 with h1 | h1
  · exact absurd hte (hA.faceCurve_notMem_edgeSet ⟨h0, h1⟩ e)
  · have heq : lam.faceCurve f A w₀ w₁ =ᶠ[𝓝 t] fun s => w₁ (1 - s) := by
      filter_upwards [Ioi_mem_nhds (show 1 - δ < t by linarith)] with x hx
      exact hA.faceCurve_of_ge (le_of_lt hx)
    rw [hA.faceCurve_of_ge (by linarith)] at hte
    exact (hA.one_sub.2.2 t e hte).congr_of_eventuallyEq heq

end

variable {o : Manifold.Orientation (𝓡∂ 2) S}

/-- The curve is smooth at every parameter, with nonzero velocity. -/
theorem contMDiffAt_and_mfderiv_ne_zero (h : lam.IsSmooth (𝓡∂ 2) o)
    (hA : lam.IsFaceArc f A w₀ w₁ δ) (s : ℝ) :
    ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (lam.faceCurve f A w₀ w₁) s ∧
      mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (lam.faceCurve f A w₀ w₁) s ≠ 0 := by
  have hδ := hA.delta_pos
  have hδ' := hA.delta_lt
  rcases le_or_gt s 0 with h0 | h0
  · have heq : lam.faceCurve f A w₀ w₁ =ᶠ[𝓝 s] w₀ := by
      filter_upwards [Iio_mem_nhds (show s < δ by linarith)] with x hx
      exact hA.faceCurve_of_le (le_of_lt hx)
    refine ⟨(hA.isCrossingArc_left.contMDiff s).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.mfderiv_eq]
    exact hA.isCrossingArc_left.mfderiv_ne_zero s
  rcases lt_or_ge s 1 with h1 | h1
  · have hev : ∀ᶠ s' in 𝓝 s, ∃ h' : A s' ∈ idealTriangle,
        lam.faceCurve f A w₀ w₁ s' = lam.faceMap f ⟨A s', h'⟩ := by
      filter_upwards [Ioo_mem_nhds h0 h1] with x hx
      exact ⟨hA.mem x ⟨hx.1.le, hx.2.le⟩, hA.faceCurve_eq_faceMap ⟨hx.1.le, hx.2.le⟩⟩
    obtain ⟨h2, h3⟩ := h.contMDiffAt_of_eq_faceMap f (hA.contDiffAt s ⟨h0, h1⟩)
      (hA.pos s ⟨h0, h1⟩) hev
    exact ⟨h2, h3 (hA.deriv_ne_zero s ⟨h0, h1⟩)⟩
  · have heq : lam.faceCurve f A w₀ w₁ =ᶠ[𝓝 s] fun s => w₁ (1 - s) := by
      filter_upwards [Ioi_mem_nhds (show 1 - δ < s by linarith)] with x hx
      exact hA.faceCurve_of_ge (le_of_lt hx)
    refine ⟨(hA.one_sub.1 s).congr_of_eventuallyEq heq, ?_⟩
    rw [heq.mfderiv_eq]
    exact hA.one_sub.2.1 s

/-- The curve is smooth. -/
theorem contMDiff (h : lam.IsSmooth (𝓡∂ 2) o) (hA : lam.IsFaceArc f A w₀ w₁ δ) :
    ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ (lam.faceCurve f A w₀ w₁) := fun s =>
  (contMDiffAt_and_mfderiv_ne_zero h hA s).1

/-- The velocity of the curve vanishes nowhere. -/
theorem mfderiv_ne_zero (h : lam.IsSmooth (𝓡∂ 2) o) (hA : lam.IsFaceArc f A w₀ w₁ δ) (s : ℝ) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) (lam.faceCurve f A w₀ w₁) s ≠ 0 :=
  (contMDiffAt_and_mfderiv_ne_zero h hA s).2

end IsFaceArc

end IdealTriangulation

end Surface
