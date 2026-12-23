import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSurface
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.StateMapInverse.PositiveConnected
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Topology.IsLocalHomeomorph

/-!
# The developing map of the surface of a gluing pattern

The surface of a gluing pattern is immersed in the plane: the disc stays where it is and a band
becomes a half annulus under the two legs of its handle, prolonged by the legs up to the disc.

## Main definitions

* `Canon.GluingPattern.bandDevelop`: the immersion of one band.
* `Canon.GluingPattern.develop`: the developing map.

## Main results

* `Canon.GluingPattern.isLocalHomeomorph_develop`: it is a local homeomorphism.
* `Canon.GluingPattern.isPlaneOrientationPreservingAt_develop`: it keeps the orientation.
-/

open Set Topology Filter Complex
open scoped Real

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n)

/-- The middle between the inner edges of the two legs of a handle. -/
def bendCenter (i : Fin n) : ℝ := ((2 * (P.fst i : ℕ) + 1) + 2 * (P.snd i : ℕ) : ℝ) / 2

/-- Half the distance between the inner edges of the two legs of a handle. -/
def bendRadius (i : Fin n) : ℝ := (2 * (P.snd i : ℕ) - (2 * (P.fst i : ℕ) + 1) : ℝ) / 2

theorem bendRadius_pos (i : Fin n) : 0 < P.bendRadius i := by
  have h : ((P.fst i : ℕ) : ℝ) + 1 ≤ (P.snd i : ℕ) := by exact_mod_cast P.lt i
  unfold bendRadius
  linarith

/-- The angle of a height in a band: from a half turn at height `-1` to a full turn at height
`1`. -/
def bendAngle (y : ℝ) : ℝ := π * (3 + max (-1) (min 1 y)) / 2

/-- The immersion of a band: its middle is bent to a half annulus under the two legs, and the rest
runs up along them. -/
def bandDevelop (i : Fin n) (w : ℂ) : ℂ :=
  (P.bendCenter i : ℂ) - I + ((P.bendRadius i + w.re : ℝ) : ℂ) * exp (bendAngle w.im * I) +
    (max 0 (|w.im| - 1) : ℝ) * I

theorem continuous_bandDevelop (i : Fin n) : Continuous (P.bandDevelop i) := by
  unfold bandDevelop bendAngle
  fun_prop

theorem bandDevelop_re (i : Fin n) (w : ℂ) : (P.bandDevelop i w).re =
    P.bendCenter i + (P.bendRadius i + w.re) * Real.cos (bendAngle w.im) := by
  simp [bandDevelop, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem bandDevelop_im (i : Fin n) (w : ℂ) : (P.bandDevelop i w).im =
    -1 + (P.bendRadius i + w.re) * Real.sin (bendAngle w.im) + max 0 (|w.im| - 1) := by
  simp [bandDevelop, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]

theorem bandDevelop_of_le_neg_one (i : Fin n) {w : ℂ} (h : w.im ≤ -1) :
    P.bandDevelop i w = P.lowerEnd i w := by
  have e : bendAngle w.im = π := by
    rw [bendAngle, min_eq_right (by linarith), max_eq_left h]
    ring
  apply Complex.ext <;>
    simp [bandDevelop_re, bandDevelop_im, e, lowerEnd, bendCenter, bendRadius,
      abs_of_neg (show w.im < 0 by linarith), max_eq_right (show (0 : ℝ) ≤ -w.im - 1 by linarith)]
      <;> ring

theorem bandDevelop_of_one_le (i : Fin n) {w : ℂ} (h : 1 ≤ w.im) :
    P.bandDevelop i w = P.upperEnd i w := by
  have e : bendAngle w.im = 2 * π := by
    rw [bendAngle, min_eq_left h, max_eq_right (by norm_num)]
    ring
  apply Complex.ext <;>
    simp [bandDevelop_re, bandDevelop_im, e, upperEnd, bendCenter, bendRadius,
      abs_of_pos (show 0 < w.im by linarith), max_eq_right (show (0 : ℝ) ≤ w.im - 1 by linarith)]
      <;> ring

theorem bandDevelop_of_abs_le_one (i : Fin n) {w : ℂ} (h : |w.im| ≤ 1) :
    P.bandDevelop i w = (P.bendCenter i : ℂ) - I +
      ((P.bendRadius i + w.re : ℝ) : ℂ) * exp ((π * (3 + w.im) / 2 : ℝ) * I) := by
  obtain ⟨h₁, h₂⟩ := abs_le.1 h
  rw [bandDevelop, bendAngle, min_eq_right h₂, max_eq_right h₁,
    max_eq_left (show |w.im| - 1 ≤ 0 by linarith)]
  simp

theorem injOn_bandDevelop (i : Fin n) : InjOn (P.bandDevelop i) handleBand := by
  have hR := P.bendRadius_pos i
  -- the bend lies at height at most `-1`, the legs above
  have hmid : ∀ v ∈ handleBand, |v.im| ≤ 1 → (P.bandDevelop i v).im ≤ -1 := fun v hv h => by
    obtain ⟨h₁, h₂⟩ := abs_le.1 h
    have : 0 < v.re := hv.1.1
    rw [bandDevelop_im, max_eq_left (show |v.im| - 1 ≤ 0 by linarith)]
    have : Real.sin (bendAngle v.im) ≤ 0 := by
      rw [← Real.sin_sub_two_pi]
      refine Real.sin_nonpos_of_nonpos_of_neg_pi_le ?_ ?_ <;>
        rw [bendAngle, min_eq_right h₂, max_eq_right h₁] <;> nlinarith [Real.pi_pos]
    nlinarith
  intro w hw v hv h
  obtain ⟨⟨hw₁, hw₂⟩, -⟩ := id hw
  obtain ⟨⟨hv₁, hv₂⟩, -⟩ := id hv
  have key : ∀ u : ℂ, u ∈ handleBand → u.im < -1 ∨ 1 < u.im → -1 < (P.bandDevelop i u).im :=
    fun u _ hu => by
      rcases hu with hu | hu
      · rw [P.bandDevelop_of_le_neg_one i hu.le]
        simp [lowerEnd]
        linarith
      · rw [P.bandDevelop_of_one_le i hu.le]
        simp [upperEnd]
        linarith
  rcases le_or_gt |w.im| 1 with a | a <;> rcases le_or_gt |v.im| 1 with b | b
  · have hnorm := h
    rw [P.bandDevelop_of_abs_le_one i a, P.bandDevelop_of_abs_le_one i b, add_right_inj] at hnorm
    have er : w.re = v.re := by
      have := congrArg (‖·‖) hnorm
      simp only [norm_mul, norm_real, Real.norm_eq_abs, norm_exp_ofReal_mul_I, mul_one,
        abs_of_pos (show 0 < P.bendRadius i + w.re by linarith),
        abs_of_pos (show 0 < P.bendRadius i + v.re by linarith)] at this
      linarith
    have ec := congrArg Complex.re hnorm
    rw [re_ofReal_mul, re_ofReal_mul, exp_ofReal_mul_I_re, exp_ofReal_mul_I_re, er] at ec
    have ec' := mul_left_cancel₀ (show P.bendRadius i + v.re ≠ 0 by linarith) ec
    rw [← Real.cos_two_pi_sub, ← Real.cos_two_pi_sub (π * (3 + v.im) / 2)] at ec'
    obtain ⟨a₁, a₂⟩ := abs_le.1 a
    obtain ⟨b₁, b₂⟩ := abs_le.1 b
    have := Real.injOn_cos ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩ ec'
    exact Complex.ext er (by nlinarith [Real.pi_pos])
  · have := key v hv (by rcases lt_abs.1 b with b | b; exacts [.inr b, .inl (by linarith)])
    have := hmid w hw a
    linarith [congrArg Complex.im h]
  · have := key w hw (by rcases lt_abs.1 a with a | a; exacts [.inr a, .inl (by linarith)])
    have := hmid v hv b
    linarith [congrArg Complex.im h]
  · rcases lt_abs.1 a with a | a <;> rcases lt_abs.1 b with b | b
    · rw [P.bandDevelop_of_one_le i a.le, P.bandDevelop_of_one_le i b.le] at h
      simpa [upperEnd] using h
    all_goals
      have er := congrArg Complex.re h
      rw [bandDevelop_re, bandDevelop_re] at er
    · rw [bendAngle, bendAngle, min_eq_left a.le, min_eq_right (show v.im ≤ 1 by linarith),
        max_eq_right (show (-1 : ℝ) ≤ 1 by norm_num),
        max_eq_left (show v.im ≤ -1 by linarith)] at er
      norm_num [show π * 4 / 2 = 2 * π by ring] at er
      linarith
    · rw [bendAngle, bendAngle, min_eq_left b.le, min_eq_right (show w.im ≤ 1 by linarith),
        max_eq_right (show (-1 : ℝ) ≤ 1 by norm_num),
        max_eq_left (show w.im ≤ -1 by linarith)] at er
      norm_num [show π * 4 / 2 = 2 * π by ring] at er
      linarith
    · rw [P.bandDevelop_of_le_neg_one i (by linarith),
        P.bandDevelop_of_le_neg_one i (by linarith)] at h
      simpa [lowerEnd] using h

/-- The developing map: the disc stays and each band is bent under its two legs. -/
def develop : C(P.Surface, ℂ) where
  toFun := Quot.lift (Sum.elim (fun z => (z : ℂ)) fun p => P.bandDevelop p.1 p.2) <| by
    rintro _ _ ⟨i, w, z, rfl, rfl, ⟨hw, hz⟩ | ⟨hw, hz⟩⟩
    · simpa [P.bandDevelop_of_le_neg_one i hw.le] using hz.symm
    · simpa [P.bandDevelop_of_one_le i hw.le] using hz.symm
  continuous_toFun := continuous_quot_lift _ (continuous_subtype_val.sumElim
    (continuous_prod_of_discrete_left.2 fun i =>
      (P.continuous_bandDevelop i).comp continuous_subtype_val))

@[simp]
theorem develop_discMap (z : gluingDisc n) : P.develop (P.discMap z) = z :=
  rfl

@[simp]
theorem develop_bandMap (p : Fin n × handleBand) :
    P.develop (P.bandMap p) = P.bandDevelop p.1 p.2 :=
  rfl

theorem isOpenEmbedding_bandDevelop (i : Fin n) :
    IsOpenEmbedding fun w : handleBand => P.bandDevelop i w :=
  .of_continuous_injective_isOpenMap ((P.continuous_bandDevelop i).comp continuous_subtype_val)
    (fun v w h => Subtype.ext (P.injOn_bandDevelop i v.2 w.2 h)) fun U hU => by
      rw [← image_image (P.bandDevelop i) Subtype.val]
      exact isOpen_image_of_continuousOn_injOn
        (isOpen_handleBand.isOpenEmbedding_subtypeVal.isOpenMap _ hU)
        (P.continuous_bandDevelop i).continuousOn
        ((P.injOn_bandDevelop i).mono (Subtype.coe_image_subset _ U))

/-- The developing map is a local homeomorphism. -/
theorem isLocalHomeomorph_develop : IsLocalHomeomorph P.develop := by
  refine isLocalHomeomorph_iff_isOpenEmbedding_restrict.2 fun x => ?_
  have key : ∀ {Y : Type} [TopologicalSpace Y] {g : Y → P.Surface}, IsOpenEmbedding g →
      IsOpenEmbedding (P.develop ∘ g) → IsOpenEmbedding ((range g).domRestrict P.develop) := by
    intro Y _ g hg hd
    convert hd.comp hg.isEmbedding.toHomeomorph.symm.isOpenEmbedding using 1
    ext ⟨_, y, rfl⟩
    have : hg.isEmbedding.toHomeomorph.symm ⟨g y, y, rfl⟩ = y := by
      rw [Homeomorph.symm_apply_eq]
      rfl
    simp [this]
  rcases P.exists_discMap_or_bandMap x with ⟨z, rfl⟩ | ⟨i, w, rfl⟩
  · exact ⟨_, P.isOpenEmbedding_discMap.isOpen_range.mem_nhds (mem_range_self z),
      key P.isOpenEmbedding_discMap (isOpen_gluingDisc n).isOpenEmbedding_subtypeVal⟩
  · exact ⟨_, (P.isOpenEmbedding_band i).isOpen_range.mem_nhds ⟨w, rfl⟩,
      key (P.isOpenEmbedding_band i) (P.isOpenEmbedding_bandDevelop i)⟩

/-- In every chart the developing map preserves the orientation of the plane. -/
theorem isPlaneOrientationPreservingAt_develop : ∀ e ∈ P.orientation.charts, ∀ x ∈ e.source,
    IsPlaneOrientationPreservingAt (P.develop ∘ e.symm) (e x) := by
  rintro e (rfl | ⟨i, rfl⟩) x hx <;> simp only [discChart, bandChart, planeChart_source] at hx
  · obtain ⟨z, rfl⟩ := hx
    rw [discChart, planeChart_apply]
    refine (isPlaneOrientationPreservingAt_id _).congr ?_
    filter_upwards [(isOpen_gluingDisc n).eventually_mem z.2] with u hu
    show u = P.develop (P.discChart.symm u)
    rw [P.discChart_symm_apply ⟨u, hu⟩]
    rfl
  · obtain ⟨w, rfl⟩ := hx
    rw [bandChart, planeChart_apply]
    have hp : ((1 / 2 : ℝ) : ℂ) - (3 / 2 : ℝ) * I ∈ handleBand := by
      simp [handleBand, mem_reProdIm]
      norm_num
    have hlow : IsPlaneOrientationPreservingAt (P.bandDevelop i)
        (((1 / 2 : ℝ) : ℂ) - (3 / 2 : ℝ) * I) :=
      (isPlaneOrientationPreservingAt_affine (neg_ne_zero.2 one_ne_zero)
        ((2 * (P.fst i : ℕ) + 1 : ℝ) - 2 * I) _).congr <| by
        filter_upwards [(isOpen_lt continuous_im continuous_const).eventually_mem
          (show (((1 / 2 : ℝ) : ℂ) - (3 / 2 : ℝ) * I).im < -1 by simp; norm_num)] with u hu
        exact (P.bandDevelop_of_le_neg_one i (le_of_lt hu)).symm
    refine (hlow.of_isPreconnected isOpen_handleBand
      (isPreconnected_reProdIm_Ioo _ _ _ _)
      (P.continuous_bandDevelop i).continuousOn (P.injOn_bandDevelop i) hp w.2).congr ?_
    filter_upwards [isOpen_handleBand.eventually_mem w.2] with u hu
    show P.bandDevelop i u = P.develop ((P.bandChart i).symm u)
    rw [P.bandChart_symm_apply i ⟨u, hu⟩]
    rfl

end Canon.GluingPattern

end
