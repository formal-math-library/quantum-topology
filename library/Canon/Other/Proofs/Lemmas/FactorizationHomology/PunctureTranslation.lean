import Canon.Other.Proofs.Lemmas.FactorizationHomology.PuncturePush
import Canon.Other.Proofs.Lemmas.Manifold.FanMap

/-!
# Translations near the centre of an embedded disc

An embedded disc gives coordinates at its centre. For a small vector `y` the translation by `-y`
on the disc of radius `1/4`, cut off between the radii `1/4` and `3/4`, is an open embedding of the
surface into itself which preserves orientation, depends continuously on `y`, and sends to the
centre exactly the point with coordinates `y`.

## Main definitions

* `Canon.planeTranslation`: the cut off translation of the plane.
* `Canon.DiscEmbeddings.translate`: the translation of the surface.
-/

open Set Metric Topology Filter

noncomputable section

namespace Canon

/-- One up to radius `1/4`, zero from radius `3/4` on. -/
def translationCutoff (t : ℝ) : ℝ := max 0 (min 1 (3 / 2 - 2 * t))

theorem translationCutoff_nonneg (t : ℝ) : 0 ≤ translationCutoff t := le_max_left _ _

theorem translationCutoff_of_le {t : ℝ} (h : t ≤ 1 / 4) : translationCutoff t = 1 := by
  rw [translationCutoff, min_eq_left (by linarith), max_eq_right zero_le_one]

theorem translationCutoff_of_ge {t : ℝ} (h : 3 / 4 ≤ t) : translationCutoff t = 0 :=
  max_eq_left (min_le_of_right_le (by linarith))

theorem abs_translationCutoff_sub_le (s t : ℝ) :
    |translationCutoff s - translationCutoff t| ≤ 2 * |s - t| := by
  unfold translationCutoff
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [min_comm 1, min_comm 1]
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [show 3 / 2 - 2 * s - (3 / 2 - 2 * t) = 2 * (t - s) by ring, abs_mul, abs_two, abs_sub_comm]
  · rw [sub_self, abs_zero]
    positivity

/-- The translation of the plane by `-y` near the origin, cut off outside the disc of radius
`3/4`. -/
def planeTranslation (y z : ℂ) : ℂ := z - translationCutoff ‖z‖ * y

theorem continuous_planeTranslation :
    Continuous fun q : ℂ × ℂ => planeTranslation q.1 q.2 := by
  unfold planeTranslation translationCutoff
  fun_prop

theorem planeTranslation_zero (z : ℂ) : planeTranslation 0 z = z := by simp [planeTranslation]

theorem planeTranslation_of_le (y : ℂ) {z : ℂ} (h : ‖z‖ ≤ 1 / 4) :
    planeTranslation y z = z - y := by
  simp [planeTranslation, translationCutoff_of_le h]

theorem planeTranslation_of_ge (y : ℂ) {z : ℂ} (h : 3 / 4 ≤ ‖z‖) :
    planeTranslation y z = z := by
  simp [planeTranslation, translationCutoff_of_ge h]

theorem injective_planeTranslation {y : ℂ} (hy : ‖y‖ < 1 / 2) :
    Function.Injective (planeTranslation y) := by
  intro z w h
  have e : z - w = ((translationCutoff ‖z‖ - translationCutoff ‖w‖ : ℝ) : ℂ) * y := by
    simp only [planeTranslation] at h
    push_cast
    linear_combination h
  by_contra hne
  have hn : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 : ‖z - w‖ ≤ 2 * ‖z - w‖ * ‖y‖ := by
    conv_lhs => rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    gcongr
    exact (abs_translationCutoff_sub_le _ _).trans
      (mul_le_mul_of_nonneg_left (abs_norm_sub_norm_le z w) zero_le_two)
  nlinarith

theorem norm_planeTranslation_lt_one {y z : ℂ} (hy : ‖y‖ < 1 / 2) (hz : ‖z‖ < 1) :
    ‖planeTranslation y z‖ < 1 := by
  rcases le_or_gt (3 / 4) ‖z‖ with h | h
  · rwa [planeTranslation_of_ge y h]
  · have hlt : translationCutoff ‖z‖ * ‖y‖ < 1 - ‖z‖ := by
      rcases le_total ‖z‖ (1 / 4) with h' | h'
      · rw [translationCutoff_of_le h', one_mul]
        linarith
      · rw [translationCutoff, min_eq_right (by linarith), max_eq_right (by linarith)]
        nlinarith
    refine (norm_sub_le _ _).trans_lt ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (translationCutoff_nonneg _)]
    linarith

theorem planeTranslation_eq_zero_iff {y z : ℂ} (hy : ‖y‖ ≤ 1 / 4) :
    planeTranslation y z = 0 ↔ z = y := by
  have h0 : planeTranslation y y = 0 := by rw [planeTranslation_of_le y hy, sub_self]
  exact ⟨fun h => injective_planeTranslation (hy.trans_lt (by norm_num)) (h.trans h0.symm),
    fun h => h ▸ h0⟩

theorem isPlaneOrientationPreservingAt_planeTranslation {y : ℂ} (hy : ‖y‖ < 1 / 2) (p : ℂ) :
    IsPlaneOrientationPreservingAt (planeTranslation y) p :=
  isPlaneOrientationPreservingAt_of_isotopy (fun t : ℝ => planeTranslation ((t : ℂ) * y))
    (continuous_planeTranslation.comp (f := fun q : ℝ × ℂ => ((q.1 : ℂ) * y, q.2)) (by fun_prop))
    (fun t ht => injective_planeTranslation (lt_of_le_of_lt (by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1]
      exact mul_le_of_le_one_left (norm_nonneg y) ht.2) hy))
    (funext fun z => by simp [planeTranslation_zero]) (by simp) p

namespace DiscEmbeddings

universe u

variable {S : Type u} [TopologicalSpace S] {o : SurfaceOrientation S} (d : DiscEmbeddings o 1)

/-- The translation of the surface by `-y` near the centre of the disc, in its coordinates. -/
def translate (y : ℂ) (s : S) : S :=
  d.carry (planeTranslation y) s

theorem translate_of_mem (y : ℂ) {s : S} (hs : s ∈ d.coord.source) :
    d.translate y s = d.coord.symm (planeTranslation y (d.coord s)) :=
  d.carry_of_mem _ hs

theorem translate_of_notMem (y : ℂ) {s : S} (hs : s ∉ d.coord.source) : d.translate y s = s :=
  d.carry_of_notMem _ hs

theorem translate_of_notMem_image (y : ℂ) {s : S}
    (hs : s ∉ d.coord.symm '' closedBall (0 : ℂ) (3 / 4)) : d.translate y s = s :=
  d.carry_of_notMem_image (fun _ => planeTranslation_of_ge y) hs

theorem translate_zero (s : S) : d.translate 0 s = s :=
  (congrArg (d.carry · s) (funext planeTranslation_zero : planeTranslation 0 = id)).trans
    (d.carry_id s)

theorem planeTranslation_mem {y z : ℂ} (hy : ‖y‖ < 1 / 2) (hz : z ∈ ball (0 : ℂ) 1) :
    planeTranslation y z ∈ ball (0 : ℂ) 1 :=
  mem_ball_zero_iff.2 (norm_planeTranslation_lt_one hy (mem_ball_zero_iff.1 hz))

theorem translate_coord_symm (y : ℂ) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    d.translate y (d.coord.symm z) = d.coord.symm (planeTranslation y z) := by
  rw [d.translate_of_mem y (d.coord.map_target (d.coord_target.symm ▸ hz)),
    d.coord.right_inv (d.coord_target.symm ▸ hz)]

theorem translate_mem_source {y : ℂ} (hy : ‖y‖ < 1 / 2) {s : S} (hs : s ∈ d.coord.source) :
    d.translate y s ∈ d.coord.source := by
  rw [d.translate_of_mem y hs]
  exact d.coord.map_target (d.coord_target.symm ▸ planeTranslation_mem hy (d.coord_mem_ball hs))

theorem translate_eq_centrePoint_iff {y : ℂ} (hy : ‖y‖ ≤ 1 / 4) {s : S} :
    d.translate y s = d.centrePoint ↔ s = d.coord.symm y := by
  have hy1 : y ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (hy.trans_lt (by norm_num))
  refine ⟨fun h => ?_, fun h => ?_⟩
  · by_cases hs : s ∈ d.coord.source
    · rw [d.translate_of_mem y hs] at h
      have h0 := congrArg d.coord h
      rw [d.coord.right_inv (d.coord_target.symm ▸ planeTranslation_mem (hy.trans_lt (by norm_num))
        (d.coord_mem_ball hs)), d.coord_centrePoint, planeTranslation_eq_zero_iff hy] at h0
      rw [← h0, d.coord.left_inv hs]
    · rw [d.translate_of_notMem y hs] at h
      exact absurd (h ▸ d.centrePoint_mem) hs
  · rw [h, d.translate_coord_symm y hy1, (planeTranslation_eq_zero_iff hy).2 rfl,
      ← d.coord_centrePoint, d.coord.left_inv d.centrePoint_mem]

theorem injective_translate {y : ℂ} (hy : ‖y‖ < 1 / 2) : Function.Injective (d.translate y) :=
  fun _ _ => d.injOn_carry (f := planeTranslation y) (V := univ)
    (fun _ hz _ => planeTranslation_mem hy hz) (injective_planeTranslation hy).injOn
    (fun _ => mem_univ _) fun _ => mem_univ _

variable [T2Space S]

theorem continuousAt_translate {y : ℂ} (hy : ‖y‖ < 1 / 2) (s : S) :
    ContinuousAt (fun p : ℂ × S => d.translate p.1 p.2) (y, s) :=
  d.continuousAt_carry (fun a _ => planeTranslation_of_ge a)
    (fun _ => continuous_planeTranslation.continuousAt)
    fun h => planeTranslation_mem hy (d.coord_mem_ball h)

theorem continuous_translate {y : ℂ} (hy : ‖y‖ < 1 / 2) : Continuous (d.translate y) :=
  continuous_iff_continuousAt.2 fun s =>
    (d.continuousAt_translate hy s).comp (f := fun t : S => (y, t)) (by fun_prop)

theorem isOpenEmbedding_translate {y : ℂ} (hy : ‖y‖ < 1 / 2) :
    IsOpenEmbedding (d.translate y) :=
  .of_continuous_injective_isOpenMap (d.continuous_translate hy) (d.injective_translate hy)
    fun _ hV => d.isOpen_image_carry (f := planeTranslation y) (V := univ)
      (fun _ => planeTranslation_of_ge y) (fun _ hz _ => planeTranslation_mem hy hz)
      (continuous_planeTranslation.comp (Continuous.prodMk_right y)).continuousOn
      (injective_planeTranslation hy).injOn hV fun _ _ _ => mem_univ _

theorem isPositiveAt_translate_comp {y : ℂ} (hy : ‖y‖ < 1 / 2) {h : ℂ → S} {p : ℂ}
    (hh : o.IsPositiveAt h p) : o.IsPositiveAt (fun z => d.translate y (h z)) p :=
  d.isPositiveAt_carry_comp (f := planeTranslation y) (V := univ)
    (fun _ => planeTranslation_of_ge y) (fun _ hz _ => planeTranslation_mem hy hz) isOpen_univ
    (continuous_planeTranslation.comp (Continuous.prodMk_right y)).continuousOn
    (injective_planeTranslation hy).injOn
    (fun z _ => isPlaneOrientationPreservingAt_planeTranslation hy z) hh fun _ => mem_univ _

end DiscEmbeddings

end Canon

end
