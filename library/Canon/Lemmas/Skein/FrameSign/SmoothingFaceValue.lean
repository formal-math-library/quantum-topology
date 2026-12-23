/-
The sign of the band of a smoothing in the box of a crossing.
-/
import Canon.Lemmas.Skein.FrameSign.BoxPieces
import Canon.Lemmas.Skein.FrameSign.SmoothingValue
import Canon.Lemmas.Skein.FrameSign.CutClosingManifold
import Canon.Lemmas.Skein.SqrtSign
import Canon.Lemmas.Skein.CrossingChange

/-!
# The sign of the band of a smoothing in the box of a crossing

The band of a smoothing of a standard crossing which enters the box through the face `d` and
leaves it through a neighbouring face `d'`, seen through a chart of a parallelized manifold and
run through with a change of speed, has the sign
`Skein.FrameSign.Flip.closeVal (faceValue J τ φ) d d'`: the product of the values of the
potential of the flat bands at the centre of the face `d`, in the direction in which the band
enters, and at the centre of the face `d'`, in the direction in which it leaves after its
quarter turn.
-/

open scoped Manifold ContDiff Topology
open Matrix Set Real

noncomputable section

namespace Skein.FrameSign

open KauffmanSphere

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold J ∞ M] {τ : TangentBundle J M → Fin 3 → ℝ} {φ : E3 → M}

/-- **The sign of the band of a smoothing in the box.**  The curve of frames of the band of a
smoothing which turns from the face `d` of the box to a neighbouring face `d'`, seen through the
chart `φ` and run through with a change of speed, has the sign given by the potential of the
flat bands at the centres of the two faces. -/
theorem IsParallelization.seg_bandFrame_chartStripM_smoothingStrip_eq_closeVal
    (hτ : IsParallelization J τ) (hφ : ContMDiff 𝓘(ℝ, E3) J ∞ φ)
    (hder : ∀ p ∈ standardBall, Function.Injective (mfderiv 𝓘(ℝ, E3) J φ p)) {d d' : Fin 4}
    (hd : d' = d + 1 ∨ d' = d + 3) {θ : ℝ → ℝ} {l l' : ℝ} (hθ : IsSpeedChange θ l l')
    (hl : 0 < l) (hl' : 0 < l') :
    seg (fun x => bandFrame J τ (chartStripM φ (smoothingStrip (axis d) (axis d')) θ) (x, 0))
        0 (9 * (l + l') / 4) = Flip.closeVal (faceValue J τ φ) d d' := by
  obtain ⟨α, hα, hα0, hα1, hfr⟩ :=
    exists_angle_smoothingStrip hτ hφ hd hθ.contDiff hθ.deriv_pos
  have hL : (0 : ℝ) ≤ 9 * (l + l') / 4 := by positivity
  have h1 : (fun x => bandFrame J τ
      (chartStripM φ (smoothingStrip (axis d) (axis d')) θ) (x, 0)) =
      fun x => planarFrame J τ φ (smoothingStrip (axis d) (axis d') (θ x, 0), α x) := by
    funext x
    exact hfr x
  have hc : ContinuousOn (fun x : ℝ =>
      ((smoothingStrip (axis d) (axis d') (θ x, 0), α x) : E3 × ℝ))
      (uIcc 0 (9 * (l + l') / 4)) := by
    have h2 : Continuous fun x : ℝ => smoothingStrip (axis d) (axis d') (θ x, 0) :=
      (contDiff_smoothingStrip _ _).continuous.comp
        (hθ.contDiff.continuous.prodMk continuous_const)
    exact (h2.prodMk hα).continuousOn
  have hm : ∀ x ∈ uIcc 0 (9 * (l + l') / 4),
      smoothingStrip (axis d) (axis d') (θ x, 0) ∈ standardBall := by
    intro x hx
    rw [uIcc_of_le hL] at hx
    have h2 : |θ x| ≤ 9 / 4 := abs_le.2 ((hθ.image_Icc hl hl').subset ⟨x, hx, rfl⟩)
    exact crossBox_subset_standardBall
      ((isBoxStrip_smoothingStrip hd).mem_crossBox (θ x) 0 h2 (by simp))
  have h := seg_planarFrame hτ hφ convex_standardBall zero_mem_standardBall hder hc hm
  have e0 : smoothingStrip (axis d) (axis d') (θ 0, 0) = faceCentre d := by
    rw [hθ.apply_zero hl, smoothingStrip_of_le hd (by norm_num) (by simp), faceCentre]
    norm_num
  have e1 : smoothingStrip (axis d) (axis d') (θ (9 * (l + l') / 4), 0) = faceCentre d' := by
    rw [hθ.apply_length hl', smoothingStrip_of_ge hd (by norm_num) (by simp), faceCentre]
    norm_num
  have a0 : α 0 = (((d : ℕ) : ℝ) + 2) * (π / 2) :=
    hα0 0 (by rw [hθ.apply_zero hl]; norm_num)
  have a1 : α (9 * (l + l') / 4) =
      (((d : ℕ) : ℝ) + 2 + ((Flip.quarterTurn d d' : ℤ) : ℝ)) * (π / 2) :=
    hα1 _ (by rw [hθ.apply_length hl']; norm_num)
  rw [h1, h, e0, e1, a0, a1, Flip.closeVal, faceValue, faceValue]
  push_cast
  rfl

end Skein.FrameSign
