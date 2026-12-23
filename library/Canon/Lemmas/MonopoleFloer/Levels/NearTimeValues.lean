/-
The values of pairs for near perturbations at near times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.NearSlopes
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Levels.PeriodInvariance
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Energy.Function

/-!
# Values at near times

Let the perturbation of the monopole equations at one time be near that of a path of data.  Then the
values of a pair at this time and at a near time of the path differ little, compared with the square
of the gradient.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_value_gaugeField_sub_eq`: a gauge
  transformation changes all values by the same number.
* `FurtherProofs.MonopoleKnot.DataPath.exists_fieldNorm_gaugeField_sq_le_slopeNorm`: pairs are
  bounded by the gradient.
* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_abs_value_sub_le`: values at near times.
-/

open scoped ContDiff Manifold Quaternion
open Manifold MeasureTheory MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {V : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] (P : DataPath Y V)

/-- **A gauge transformation** changes the values at all times and for all perturbations by the same
number. -/
theorem exists_forall_value_gaugeField_sub_eq {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) :
    ∃ c : ℝ, ∀ s q (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q) x,
      IsSmoothField x → ∀ m, ((P.datum s).perturb hq).value
        (gaugeField (P.datum s).isLocalFrameOn (P.datum s).field g x) m -
          ((P.datum s).perturb hq).value x m = c := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨o, ⟨f, hf, hp⟩, rfl⟩ := FrameHodge.exists_orientedFrame (P.isLocalFrameOn 0)
  set h : Y → ℍ[ℝ] := fun y =>
    SeibergWitten.spinorSMul ((√(∑ j, P.direction y j ^ 2))⁻¹ • P.direction y) (g y) 1
  refine ⟨-(2 * Real.pi ^ 2) * InstantonFloer.Closed.gaugeDegree ⟨P.frame 0, hf, hp⟩ h,
    fun s q hq x hx m => ?_⟩
  let F : InstantonFloer.Closed.OrientedFrame o := ⟨P.frame s, P.isLocalFrameOn s, fun y =>
    (orientation_eq_of_det_frameMatrix_pos _ hf _ (P.det_frameMatrix_pos s 0 y)).trans (hp y)⟩
  have h1 := chernSimonsDirac_gaugeField_sub F (P.datum s).contMDiff_field (P.datum s).field_ne_zero
    hg hx
  have h2 := hq.exists_gradient.choose_spec.1 g hg x hx
  have h3 : gaugeQuaternion F.isFrame (P.datum s).field g = h :=
    SeibergWitten.VortexSurface.gaugeQuaternion_datum P s g
  have h4 : h ∈ InstantonFloer.Closed.gaugeGroup Y := h3 ▸ gaugeQuaternion_mem
    (P.datum s).field_ne_zero (SeibergWitten.contMDiff_direction (P.datum s).isLocalFrameOn _
      (P.datum s).contMDiff_field (P.datum s).field_ne_zero) hg
  rw [h3, FarTopology.InstantonClosed.gaugeDegree_frame_eq F ⟨P.frame 0, hf, hp⟩ h4] at h1
  have key {a a' b b' c k r : ℝ} (h : a - a' = r) (h' : b = b') :
      a + b - c + k - (a' + b' - c + k) = r := by linarith
  exact key h1 h2

/-- **A pair is bounded by its gradient** after a gauge transformation. -/
theorem exists_fieldNorm_gaugeField_sq_le_slopeNorm (t : V) : ∃ C, 0 ≤ C ∧ ∀ x, IsSmoothField x →
    ∃ g ∈ gaugeGroup Y, fieldNorm (P.datum t).frame 0
      (gaugeField (P.datum t).isLocalFrameOn (P.datum t).field g x) ^ 2 ≤
        C * (1 + P.slopeNorm t x (P.form t, 0) ^ 2) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have he := P.isLocalFrameOn t
  have hu := (P.datum t).contMDiff_field
  have hu0 := (P.datum t).field_ne_zero
  obtain ⟨C, hC, h1⟩ := exists_fieldNorm_gaugeField_sq_le he hu0 hu
  obtain ⟨L, hL, h2⟩ := P.exists_sqrt_integral_le t
  obtain ⟨K, hK, h3⟩ := exists_sliceEnergy_le_of_linear he (P.datum t).field hu hu0
    (fieldNorm (P.frame t) 0 (P.form t, 0))
  refine ⟨2 * L ^ 2 + C * (1 + K), by positivity, fun x hx => ?_⟩
  obtain ⟨g, hg, h4⟩ := h1 x hx
  refine ⟨g, hg, h4.trans ?_⟩
  set N := P.slopeNorm t x (P.form t, 0)
  have h5 : ∫ y, ‖x.2 y‖ ^ 2 ∂frameVolume (P.frame t) ≤ (L * (1 + N)) ^ 2 :=
    (Real.sqrt_le_iff.1 (h2 x hx)).2
  have h6 : ∫ y, ∑ k, starCurvature he (P.datum t).field x.1 y k ^ 2 ∂frameVolume (P.frame t) ≤
      K * (1 + N ^ 2) := by
    have hdir := SeibergWitten.contMDiff_direction he (P.datum t).field hu hu0
    refine (integral_mono_of_nonneg (.of_forall fun y => by positivity)
      (integrable_sliceDensity he hdir hx) (.of_forall fun y => ?_)).trans
        (h3 x (P.form t, 0) hx (P.isSmoothField_form t) (le_mul_of_one_le_right
          (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _))))
    exact le_add_of_nonneg_left (by positivity)
  nlinarith [mul_le_mul_of_nonneg_left h6 hC, sq_nonneg (L * (1 - N)), mul_nonneg hC (sq_nonneg N)]

/-- The gradient keeps its norm under gauge transformations. -/
theorem slopeNorm_gaugeField (t : V) {g : Y → ℂ} (hg : g ∈ gaugeGroup Y) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) : P.slopeNorm t (gaugeField (P.isLocalFrameOn t) (P.datum t).field g x)
      (P.form t, 0) = P.slopeNorm t x (P.form t, 0) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  exact (congrArg (fieldNorm (P.frame t) 0) (gradient_gaugeField (P.datum t).isTame
    (P.datum t).field_ne_zero (SeibergWitten.contMDiff_direction (P.isLocalFrameOn t) _
      (P.datum t).contMDiff_field (P.datum t).field_ne_zero) hg hx)).trans
        (fieldNorm_zero_turnField (P.datum t).field_ne_zero hg _)

/-- The gradient at a near time of the path is bounded by the perturbed one. -/
theorem exists_forall_slopeNorm_transfer_le (t : V) : ∃ ρ > 0, ∀ s, ‖s - t‖ ≤ ρ → ∀ x w,
    IsSmoothField x → IsSmoothField w → P.IsNearForm s ρ x w →
      P.slopeNorm t (P.transfer s t x) (P.form t, 0) ≤ 4 * P.slopeNorm s x w + 1 := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  have he := P.isLocalFrameOn t
  obtain ⟨ρ₁, hρ₁, h1⟩ := P.exists_forall_fieldNorm_sub_le t one_half_pos
  obtain ⟨ρ₂, hρ₂, h2⟩ := P.exists_fieldNorm_transfer_le t
  refine ⟨min ρ₁ ρ₂, by positivity, fun s hs x w hx hw hn => ?_⟩
  have hT : IsSmoothField (P.transfer s t (P.slope s x w)) :=
    isSmoothField_transfer (P.isSmoothField_slope s hx hw)
  have hG : IsSmoothField (P.slope t (P.transfer s t x) (P.form t, 0)) :=
    P.isSmoothField_slope t (isSmoothField_transfer hx) (P.isSmoothField_form t)
  have h3 := h1 s (hs.trans (min_le_left _ _)) x w hx hw (hn.trans
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)))
  have h4 := (h2 s (hs.trans (min_le_right _ _)) _ (P.isSmoothField_slope s hx hw)).1
  have h5 := fieldNorm_add_le he 0 (x := P.slope t (P.transfer s t x) (P.form t, 0) -
    P.transfer s t (P.slope s x w)) ⟨hG.1.sub hT.1, hG.2.sub hT.2⟩ hT
  rw [sub_add_cancel, fieldNorm_sub_comm he hG hT] at h5
  have h6 := h5.trans (add_le_add h3 h4)
  change P.slopeNorm t (P.transfer s t x) (P.form t, 0) ≤ 1 / 2 * (1 + _) + 2 * P.slopeNorm s x w
    at h6
  linarith

private theorem add_le_of_le {ρ ε M C Y W G S : ℝ} (hρ : 0 ≤ ρ) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hY : 0 ≤ Y) (hG : 0 ≤ G) (h1 : Y ≤ 2 * W) (h2 : W ^ 2 ≤ M * (1 + G ^ 2)) (h3 : G ≤ 4 * S + 1)
    (h4 : ρ * (33 * (8 * M + 1 + C * (1 + M))) ≤ ε) :
    ρ * (Y + 1) * Y + C * (1 + W ^ 2 + G ^ 2) * ρ ≤ ε * (1 + S ^ 2) := by
  have h5 : (Y + 1) * Y ≤ (8 * M + 1) * (1 + G ^ 2) := by
    nlinarith [pow_le_pow_left₀ hY h1 2, sq_nonneg (Y - 1), sq_nonneg G]
  have h6 : 1 + W ^ 2 + G ^ 2 ≤ (1 + M) * (1 + G ^ 2) := by linarith
  have h7 : 1 + G ^ 2 ≤ 33 * (1 + S ^ 2) := by
    nlinarith [pow_le_pow_left₀ hG h3 2, sq_nonneg (S - 1)]
  calc _ = ρ * ((Y + 1) * Y + C * (1 + W ^ 2 + G ^ 2)) := by ring
    _ ≤ ρ * ((8 * M + 1) * (1 + G ^ 2) + C * ((1 + M) * (1 + G ^ 2))) := by gcongr
    _ = ρ * (8 * M + 1 + C * (1 + M)) * (1 + G ^ 2) := by ring
    _ ≤ ρ * (8 * M + 1 + C * (1 + M)) * (33 * (1 + S ^ 2)) := by gcongr
    _ = ρ * (33 * (8 * M + 1 + C * (1 + M))) * (1 + S ^ 2) := by ring
    _ ≤ ε * (1 + S ^ 2) := by gcongr

/-- **Values at near times.** -/
theorem exists_forall_abs_value_sub_le (t : V) {ε : ℝ} (hε : 0 < ε) :
    ∃ ρ > 0, ∀ s, ‖s - t‖ ≤ ρ → ∀ q (hq : IsTame (P.datum s).isLocalFrameOn (P.datum s).field q),
      (∀ x, IsSmoothField x → P.IsNearForm s ρ x (q x)) → ∀ x, IsSmoothField x →
        |((P.datum s).perturb hq).value x 0 - (P.datum t).value (P.transfer s t x) 0| ≤
          ε * (1 + P.slopeNorm s x (q x) ^ 2) := by
  let : MeasurableSpace Y := borel Y
  have : BorelSpace Y := ⟨rfl⟩
  obtain ⟨M, hM, h1⟩ := P.exists_fieldNorm_gaugeField_sq_le_slopeNorm t
  obtain ⟨ρ₁, hρ₁, h2⟩ := P.exists_forall_slopeNorm_transfer_le t
  obtain ⟨ρ₂, hρ₂, h3⟩ := P.exists_fieldNorm_transfer_le t
  obtain ⟨ρ₃, hρ₃, C, hC, h4⟩ := P.exists_forall_abs_value_transfer_sub_le t
  set A := 8 * M + 1 + C * (1 + M)
  have hA0 : 0 < A := by positivity
  set ρ := min (min ρ₁ ρ₂) (min ρ₃ (ε / (33 * A)))
  have hρ : 0 < ρ := by positivity
  refine ⟨ρ, hρ, fun s hs q hq hn x hx => ?_⟩
  set z := P.transfer s t x
  have hz : IsSmoothField z := isSmoothField_transfer hx
  obtain ⟨g, hg, h5⟩ := h1 z hz
  obtain ⟨c, hc⟩ := P.exists_forall_value_gaugeField_sub_eq hg
  -- a gauge transformation
  set y := gaugeField (P.isLocalFrameOn s) (P.datum s).field g x
  have hy : IsSmoothField y := isSmoothField_gaugeField (SeibergWitten.contMDiff_direction
    (P.isLocalFrameOn s) _ (P.datum s).contMDiff_field (P.datum s).field_ne_zero) hg hx
  let w := gaugeField (P.isLocalFrameOn t) (P.datum t).field g z
  have hw : w = P.transfer s t y := (transfer_gaugeField g).symm
  have h6 : P.slopeNorm t w _ = _ := P.slopeNorm_gaugeField t hg hz
  have h7 := (hc s q hq x hx 0).trans (hc t _ (P.datum t).isTame z hz 0).symm
  change fieldNorm (P.frame t) 0 w ^ 2 ≤ _ at h5
  change ((P.datum s).perturb hq).value y 0 - _ = (P.datum t).value w 0 - (P.datum t).value z 0
    at h7
  rw [hw] at h5 h6 h7
  -- the perturbation and the time
  have h8 := SliceDatum.abs_value_perturb_sub_le (D := P.datum s) hq hρ.le hn hy 0
  have h9 := (h3 s (hs.trans ((min_le_left _ _).trans (min_le_right _ _))) y hy).2
  have h10 : |(P.datum s).value (P.transfer t s (P.transfer s t y)) 0 -
      (P.datum t).value (P.transfer s t y) 0| ≤ C * (1 + fieldNorm (P.frame t) 0
        (P.transfer s t y) ^ 2 + P.slopeNorm t (P.transfer s t y) (P.form t, 0) ^ 2) * ‖s - t‖ :=
    h4 s (hs.trans ((min_le_right _ _).trans (min_le_left _ _))) _ (isSmoothField_transfer hy)
  rw [transfer_transfer, transfer_self, h6] at h10
  have h11 := h2 s (hs.trans ((min_le_left _ _).trans (min_le_left _ _))) x (q x) hx
    (isSmoothField_apply hq.smooth hx) ((hn x hx).trans (mul_le_mul_of_nonneg_right
      ((min_le_left _ _).trans (min_le_left _ _)) (by positivity)))
  have h12 : ρ * (33 * A) ≤ ε :=
    (le_div_iff₀ (by positivity)).1 ((min_le_right _ _).trans (min_le_right _ _))
  have h13 : ((P.datum s).perturb hq).value x 0 - (P.datum t).value z 0 =
      (((P.datum s).perturb hq).value y 0 - (P.datum s).value y 0) +
        ((P.datum s).value y 0 - (P.datum t).value (P.transfer s t y) 0) := by linarith
  rw [h13]
  refine (abs_add_le _ _).trans ((add_le_add h8 (h10.trans (mul_le_mul_of_nonneg_left hs
    (by positivity)))).trans ?_)
  exact add_le_of_le hρ.le hM hC (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) h9 h5 h11 h12

end FurtherProofs.MonopoleKnot.DataPath
