import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Placement
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# From the pushed disc to the bowl

In the coordinates of a pair the pushed disc is the plateau at the height of radius `1 / 2` with
the cylinder over its rim up to the height of radius `1`. Lowering that plateau to `y = -1` and
conjugating the corner map by a stretch of the heights above the middle ones gives a bijection that
carries it onto the bowl and fixes everything above the collar's radius and outside a box.

## Main definitions

* `Canon.DottedModel.discMap`: the bijection;
* `Canon.DottedModel.discHeight`: the height of the plateau.

## Main results

* `Canon.DottedModel.discMap_mem_bowl_iff`: the disc, continued upwards, goes onto the bowl;
* `Canon.DottedModel.discMap_eq_self`: it is the identity outside a box.
-/

noncomputable section

open Set Filter Real
open scoped ContDiff Topology Manifold

namespace Canon.DottedBirth

/-- Above the middle heights the bowl is the cylinder over its rim. -/
theorem mem_bowl_iff_of_high {R : ℝ} (hR : 0 < R) {p : Space} (hy : 0 ≤ p.1) (hy5 : 5 ≤ p.1 ^ 2) :
    p ∈ bowl R ↔ p.2.1 = 0 ∧ ‖p.2.2‖ = rimRadius R := by
  rw [mem_bowl_iff_profile R hR]
  constructor
  · rintro (rfl | ⟨hz, t, ht, hv⟩)
    · norm_num at hy
    · exact ⟨hz, hv.trans (profileRadius_eq_rimRadius R hR (ht ▸ hy) (ht ▸ hy5))⟩
  · rintro ⟨hz, hv⟩
    obtain ⟨T, hT, hT0⟩ := ((tendsto_profileHeight R hR).eventually_ge_atTop p.1 |>.and
      (eventually_ge_atTop 0)).exists
    obtain ⟨u, -, hu⟩ :=
        intermediate_value_Icc hT0 (contDiff_profileHeight R).continuous.continuousOn
      (show p.1 ∈ Icc (profileHeight R 0) _ from
        ⟨by linarith [(profile_of_nonpos R hR.le (le_refl (0 : ℝ))).1], hT⟩)
    exact .inr ⟨hz, u, hu.symm,
      hv.trans (profileRadius_eq_rimRadius R hR (hu ▸ hy) (hu ▸ hy5)).symm⟩

end Canon.DottedBirth

namespace Canon.DottedModel

open DottedBirth (Space shiftWidth exists_slope_bound slopeBound_pos)

/-- The height of the pushed disc: the radius `1 / 2`. -/
def discHeight : ℝ := 3 - log 2

theorem discHeight_mem : 23 / 10 ≤ discHeight ∧ discHeight ≤ 231 / 100 := by
  constructor <;> unfold discHeight <;> linarith [log_two_gt_d9, log_two_lt_d9]

/-- One at the height of the disc, with a gentle rise below it and a drop above it. -/
def dropProfile (y : ℝ) : ℝ :=
  smoothTransition ((y + 8 * exists_slope_bound.choose + 2) / (8 * exists_slope_bound.choose)) *
    smoothTransition ((51 / 20 - y) / (24 / 100))

/-- One over the disc. -/
def dropWidth (p : Space) : ℝ :=
  smoothTransition (5 - p.2.1 ^ 2) * smoothTransition (pairRadius ^ 2 + 3 - Complex.normSq p.2.2)

/-- The height to which `y` is lowered with the weight `w`. -/
def lower (w y : ℝ) : ℝ := y - w * ((discHeight + 1) * dropProfile y)

/-- The amount added to the heights above the middle ones. -/
def stretchAmount : ℝ := (6 + shiftWidth) / 2 + 10

/-- The stretch of the heights above the middle ones. -/
def stretch (y : ℝ) : ℝ := y + stretchAmount * smoothTransition ((y - 226 / 100) / (29 / 100))

theorem exists_hasDerivAt_lower {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) (y : ℝ) :
    ∃ d, 1 / 2 ≤ d ∧ HasDerivAt (lower w) d y := by
  set L := exists_slope_bound.choose
  have hL : 0 < L := slopeBound_pos
  set u := (y + 8 * L + 2) / (8 * L)
  set v := (51 / 20 - y) / (24 / 100)
  have hu : HasDerivAt (fun y => smoothTransition ((y + 8 * L + 2) / (8 * L)))
      (deriv smoothTransition u * (1 / (8 * L))) y :=
    HasDerivAt.comp (h₂ := smoothTransition) y (hasDerivAt_smoothTransition u)
      ((((hasDerivAt_id y).add_const (8 * L)).add_const 2).div_const (8 * L))
  have hv : HasDerivAt (fun y => smoothTransition ((51 / 20 - y) / (24 / 100)))
      (deriv smoothTransition v * (-1 / (24 / 100))) y :=
    HasDerivAt.comp (h₂ := smoothTransition) y (hasDerivAt_smoothTransition v)
      (((hasDerivAt_id y).const_sub _).div_const _)
  refine ⟨_, ?_, (hasDerivAt_id y).sub (((hu.mul hv).const_mul (discHeight + 1)).const_mul w)⟩
  have h1 : deriv smoothTransition u * (1 / (8 * L)) ≤ 1 / 8 := by
    have := (abs_le.1 (exists_slope_bound.choose_spec.2 u)).2
    calc deriv smoothTransition u * (1 / (8 * L)) ≤ L * (1 / (8 * L)) := by gcongr
      _ = 1 / 8 := by field_simp
  have h2 : deriv smoothTransition v * (-1 / (24 / 100)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos smoothTransition.monotone.deriv_nonneg (by norm_num)
  have h3 := mul_le_of_le_one_right (mul_nonneg smoothTransition.monotone.deriv_nonneg
    (show 0 ≤ 1 / (8 * L) by positivity)) (smoothTransition.le_one v)
        (a := deriv smoothTransition u * (1 / (8 * L)))
  have h4 := mul_nonpos_of_nonneg_of_nonpos (smoothTransition.nonneg u) h2
  have h5 : w * ((discHeight + 1) * (deriv smoothTransition u * (1 / (8 * L)) * smoothTransition v +
      smoothTransition u * (deriv smoothTransition v * (-1 / (24 / 100))))) ≤ 1 *
          (4 * (1 / 8)) := by
    have hd := discHeight_mem
    rcases le_or_gt 0 (deriv smoothTransition u * (1 / (8 * L)) * smoothTransition v +
        smoothTransition u * (deriv smoothTransition v * (-1 / (24 / 100)))) with h | h
    · refine mul_le_mul hw1 (mul_le_mul (by linarith) ?_ h (by norm_num))
        (mul_nonneg (by linarith) h) zero_le_one
      linarith
    · exact (mul_nonpos_of_nonneg_of_nonpos hw0
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) h.le)).trans (by norm_num)
  simp only [u, v] at *
  linarith

theorem strictMono_lower {w : ℝ} (hw0 : 0 ≤ w) (hw1 : w ≤ 1) : StrictMono (lower w) :=
  strictMono_of_deriv_pos fun y => by
    obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_lower hw0 hw1 y
    rw [hD.deriv]
    linarith

theorem exists_hasDerivAt_stretch (y : ℝ) : ∃ d, 1 ≤ d ∧ HasDerivAt stretch d y := by
  refine ⟨_, ?_, (hasDerivAt_id y).add
    ((HasDerivAt.comp (h₂ := smoothTransition) y (hasDerivAt_smoothTransition _)
      (((hasDerivAt_id y).sub_const (226 / 100)).div_const (29 / 100))).const_mul stretchAmount)⟩
  have : 0 ≤ stretchAmount := by unfold stretchAmount; linarith [shiftWidth_pos]
  simp only [le_add_iff_nonneg_right]
  exact mul_nonneg this (mul_nonneg smoothTransition.monotone.deriv_nonneg (by norm_num))

theorem strictMono_stretch : StrictMono stretch :=
  strictMono_of_deriv_pos fun y => by
    obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_stretch y
    rw [hD.deriv]
    linarith

theorem stretch_eq_self {y : ℝ} (hy : y ≤ 226 / 100) : stretch y = y := by
  simp [stretch, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (show y - 226 / 100 ≤ 0 by linarith) (show (0 : ℝ) ≤ 29 / 100 by norm_num))]

theorem stretch_eq_add {y : ℝ} (hy : 255 / 100 ≤ y) : stretch y = y + stretchAmount := by
  rw [stretch, smoothTransition.one_of_one_le (by rw [le_div_iff₀ (by norm_num)]; linarith),
    mul_one]

theorem continuous_stretch : Continuous stretch :=
  continuous_id.add (continuous_const.mul (smoothTransition.continuous.comp (by fun_prop)))

theorem surjective_stretch : Function.Surjective stretch := by
  refine continuous_stretch.surjective
    (tendsto_atTop_mono' _ ((eventually_ge_atTop (255 / 100)).mono fun y hy =>
      (stretch_eq_add hy).symm.le) (tendsto_atTop_add_const_right _ _ tendsto_id))
    (tendsto_id.congr' ((eventually_le_atBot (226 / 100)).mono fun y hy =>
      (stretch_eq_self hy).symm))

/-- The inverse of the stretch. -/
def squash : ℝ ≃ₜ ℝ :=
  (StrictMono.orderIsoOfSurjective _ strictMono_stretch surjective_stretch).toHomeomorph.symm

theorem squash_stretch (y : ℝ) : squash (stretch y) = y :=
  squash.apply_symm_apply y

theorem stretch_squash (y : ℝ) : stretch (squash y) = y :=
  squash.symm_apply_apply y

theorem contDiff_squash : ContDiff ℝ ∞ squash := by
  have h : ∀ y, HasDerivAt stretch (deriv stretch y) y ∧ deriv stretch y ≠ 0 := fun y => by
    obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_stretch y
    exact ⟨hD.differentiableAt.hasDerivAt, by rw [hD.deriv]; linarith⟩
  refine (squash.symm).contDiff_symm_deriv (f' := deriv stretch) (fun y => (h y).2)
    (fun y => (h y).1) ?_
  exact contDiff_id.add (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))

/-- Lower the plateau and stretch. -/
def prepare (p : Space) : Space := (stretch (lower (dropWidth p) p.1), p.2)

/-- The map carrying the pushed disc onto the bowl. -/
def discMap (p : Space) : Space :=
  (squash (DottedBirth.cornerMap pairRadius (prepare p)).1,
    (DottedBirth.cornerMap pairRadius (prepare p)).2)

theorem dropWidth_mem (p : Space) : 0 ≤ dropWidth p ∧ dropWidth p ≤ 1 :=
  ⟨mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _),
    mul_le_one₀ (smoothTransition.le_one _) (smoothTransition.nonneg _) (smoothTransition.le_one _)⟩

theorem dropWidth_eq_one {p : Space} (hz : p.2.1 = 0) (hv : ‖p.2.2‖ ≤ rim) : dropWidth p = 1 := by
  have h := DottedBirth.rimRadius_sq_le pairRadius pairRadius_pos
  have h2 : Complex.normSq p.2.2 ≤ pairRadius ^ 2 + 1 := by
    rw [Complex.normSq_eq_norm_sq]
    exact (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans h
  rw [dropWidth, hz, smoothTransition.one_of_one_le (by norm_num),
    smoothTransition.one_of_one_le (by linarith), one_mul]

theorem lower_discHeight : lower 1 discHeight = -1 := by
  have := discHeight_mem
  rw [lower, dropProfile, smoothTransition.one_of_one_le, smoothTransition.one_of_one_le]
  · ring
  · rw [le_div_iff₀ (by norm_num)]; linarith
  · rw [one_le_div (mul_pos (by norm_num) slopeBound_pos)]; linarith

theorem lower_eq_self_of_ge {w y : ℝ} (hy : 51 / 20 ≤ y) : lower w y = y := by
  simp [lower, dropProfile, smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (show 51 / 20 - y ≤ 0 by linarith)
      (show (0 : ℝ) ≤ 24 / 100 by norm_num))]

theorem lower_eq_self_of_le {w y : ℝ} (hy : y ≤ -(8 * exists_slope_bound.choose) - 2) :
    lower w y = y := by
  simp [lower, dropProfile, smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
    (show y + 8 * exists_slope_bound.choose + 2 ≤ 0 by linarith)
    (show 0 ≤ 8 * exists_slope_bound.choose by linarith [slopeBound_pos]))]

theorem continuous_lower (w : ℝ) : Continuous (lower w) :=
  continuous_iff_continuousAt.2 fun y => by
    unfold lower dropProfile
    exact continuousAt_id.sub (continuousAt_const.mul (continuousAt_const.mul
      (((smoothTransition.continuous.comp ((continuous_id.add continuous_const |>.add
        continuous_const).div_const _)).mul (smoothTransition.continuous.comp
          ((continuous_const.sub continuous_id).div_const _))).continuousAt)))

theorem bijective_prepare : Function.Bijective prepare := by
  refine ⟨fun p q h => ?_, fun q => ?_⟩
  · have h2 : (prepare p).2 = (prepare q).2 := congrArg (fun u : Space => u.2) h
    change p.2 = q.2 at h2
    have hw : dropWidth p = dropWidth q := by unfold dropWidth; rw [h2]
    have h1 := strictMono_stretch.injective (congrArg Prod.fst h)
    rw [hw] at h1
    exact Prod.ext ((strictMono_lower (dropWidth_mem q).1 (dropWidth_mem q).2).injective h1) h2
  · obtain ⟨y, hy⟩ := surjective_stretch q.1
    obtain ⟨x, hx⟩ := (continuous_lower (dropWidth q)).surjective
      (tendsto_id.congr' ((eventually_ge_atTop (51 / 20)).mono fun y hy =>
        (lower_eq_self_of_ge hy).symm))
      (tendsto_id.congr' ((eventually_le_atBot _).mono fun y hy =>
        (lower_eq_self_of_le hy).symm)) y
    exact ⟨(x, q.2), Prod.ext (show stretch (lower (dropWidth q) x) = q.1 by rw [hx, hy]) rfl⟩

theorem bijective_discMap : Function.Bijective discMap := by
  have hb : Function.Bijective fun p : Space => ((squash p.1, p.2) : Space) :=
    ⟨fun p q h => Prod.ext (squash.injective (congrArg Prod.fst h :)) (congrArg Prod.snd h :),
      fun q => ⟨(squash.symm q.1, q.2), Prod.ext (squash.apply_symm_apply _) rfl⟩⟩
  exact hb.comp ((DottedBirth.cornerMap_bijective pairRadius_pos shiftWidth_le).comp
    bijective_prepare)

/-- A point keeps its place in the bowl when its height is stretched. -/
theorem stretch_mem_bowl_iff (p : Space) :
    ((stretch p.1, p.2) : Space) ∈ DottedBirth.bowl pairRadius ↔
      p ∈ DottedBirth.bowl pairRadius := by
  rcases le_or_gt p.1 (226 / 100) with h | h
  · rw [stretch_eq_self h]
  · have h' : 226 / 100 ≤ stretch p.1 := by
      rw [← stretch_eq_self (le_refl (226 / 100 : ℝ))]
      exact strictMono_stretch.monotone h.le
    rw [DottedBirth.mem_bowl_iff_of_high pairRadius_pos (show 0 ≤ stretch p.1 by linarith)
      (show 5 ≤ stretch p.1 ^ 2 by nlinarith),
      DottedBirth.mem_bowl_iff_of_high pairRadius_pos (show 0 ≤ p.1 by linarith)
        (show 5 ≤ p.1 ^ 2 by nlinarith)]

/-- The disc continued upwards goes onto the bowl. -/
theorem discMap_mem_bowl_iff (p : Space) : discMap p ∈ DottedBirth.bowl pairRadius ↔
    p.2.1 = 0 ∧ (p.1 = discHeight ∧ ‖p.2.2‖ ≤ rim ∨ ‖p.2.2‖ = rim ∧ discHeight ≤ p.1) := by
  rw [← stretch_mem_bowl_iff, discMap, stretch_squash]
  refine (DottedBirth.cornerMap_mem_bowl_iff pairRadius_pos shiftWidth_le _).trans ?_
  refine and_congr_right fun hz => ?_
  have hz' : p.2.1 = 0 := hz
  have hd := discHeight_mem
  have hv : ∀ {v : ℂ}, v = p.2.2 → ‖v‖ ≤ rim → lower (dropWidth p) discHeight = -1 := by
    rintro _ rfl hv
    rw [dropWidth_eq_one hz' hv, lower_discHeight]
  change (stretch (lower (dropWidth p) p.1) = -1 ∧ ‖p.2.2‖ ≤ rim ∨
    ‖p.2.2‖ = rim ∧ -1 ≤ stretch (lower (dropWidth p) p.1)) ↔ _
  have hs1 : stretch (-1) = -1 := stretch_eq_self (by norm_num)
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine .inl ⟨(strictMono_lower (dropWidth_mem p).1 (dropWidth_mem p).2).injective ?_, h2⟩
      rw [hv rfl h2, ← strictMono_stretch.injective.eq_iff, h1, hs1]
    · refine .inr ⟨h1, (strictMono_lower (dropWidth_mem p).1 (dropWidth_mem p).2).le_iff_le.1 ?_⟩
      rwa [hv rfl h1.le, ← strictMono_stretch.le_iff_le, hs1]
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact .inl ⟨by rw [h1, hv rfl h2, hs1], h2⟩
    · refine .inr ⟨h1, hs1.symm.le.trans (strictMono_stretch.monotone ?_)⟩
      rw [← hv rfl h1.le]
      exact (strictMono_lower (dropWidth_mem p).1 (dropWidth_mem p).2).monotone h2

/-- The heights the map can move. -/
def lowLimit : ℝ :=
  min (-(8 * exists_slope_bound.choose) - 2) (-(6 + shiftWidth) / 2 - 2)

/-- Outside a box the map is the identity. -/
theorem discMap_eq_self {p : Space} (h : (shiftWidth + 3) ^ 2 ≤ p.2.1 ^ 2 ∨
    rim + shiftWidth + 8 ≤ ‖p.2.2‖ ∨ p.1 ≤ lowLimit ∨ 51 / 20 ≤ p.1) : discMap p = p := by
  have hW := shiftWidth_pos
  have hl : lower (dropWidth p) p.1 = p.1 := by
    rcases h with h | h | h | h
    · have : dropWidth p = 0 := by
        simp [dropWidth, smoothTransition.zero_of_nonpos (show 5 - p.2.1 ^ 2 ≤ 0 by nlinarith)]
      simp [lower, this]
    · have : dropWidth p = 0 := by
        have := pairRadius_le_rim
        have := pairRadius_pos
        have hn : pairRadius ^ 2 + 3 ≤ Complex.normSq p.2.2 := by
          rw [Complex.normSq_eq_norm_sq]
          nlinarith [norm_nonneg p.2.2]
        simp [dropWidth, smoothTransition.zero_of_nonpos
          (show pairRadius ^ 2 + 3 - Complex.normSq p.2.2 ≤ 0 by linarith)]
      simp [lower, this]
    · exact lower_eq_self_of_le (h.trans (min_le_left _ _))
    · exact lower_eq_self_of_ge h
  have hS : DottedBirth.cornerShift pairRadius (prepare p) = 0 := by
    by_contra hne
    have hz := mt (DottedBirth.shift_eq_zero (DottedBirth.bowlGraph pairRadius)
      (a := DottedBirth.diagA pairRadius (prepare p))
      (b := DottedBirth.diagB pairRadius (prepare p))
      (z := (prepare p).2.1)) hne
    simp only [not_or, not_le] at hz
    obtain ⟨ha1, ha2⟩ := abs_lt.1 hz.1
    obtain ⟨hb1, hb2⟩ := abs_lt.1 (abs_lt_of_sq_lt_sq
      (show DottedBirth.diagB pairRadius (prepare p) ^ 2 < shiftWidth ^ 2 by nlinarith) hW.le)
    simp only [DottedBirth.diagA, DottedBirth.diagB, prepare, hl] at ha1 ha2 hb1 hb2
    rcases h with h | h | h | h
    · have := hz.2
      simp only [prepare] at this
      nlinarith
    · simp only [rim] at h
      linarith
    · have hlow := h.trans (min_le_right _ _)
      rw [stretch_eq_self (by linarith)] at ha1 hb1
      linarith
    · rw [stretch_eq_add (by linarith), stretchAmount] at ha2 hb2
      linarith
  rw [discMap, DottedBirth.cornerMap_eq_self hS]
  exact Prod.ext (show squash (stretch (lower (dropWidth p) p.1)) = p.1 by rw [squash_stretch, hl])
    rfl

/-- The map is smooth with injective differential off the edge of the disc. -/
def discEdge : Set Space := {p | p.1 = discHeight ∧ p.2.1 = 0 ∧ ‖p.2.2‖ = rim}

theorem contDiff_prepare : ContDiff ℝ ∞ prepare := by
  have hn : ContDiff ℝ ∞ fun p : Space => Complex.normSq p.2.2 := by
    simp only [Complex.normSq_eq_norm_sq]
    exact contDiff_snd.snd.norm_sq ℝ
  have hw : ContDiff ℝ ∞ dropWidth :=
    (smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_snd.fst.pow 2))).mul
      (smoothTransition.contDiff.comp (contDiff_const.sub hn))
  have hl : ContDiff ℝ ∞ fun p : Space => lower (dropWidth p) p.1 :=
    contDiff_fst.sub (hw.mul (contDiff_const.mul ((smoothTransition.contDiff.comp
      (((contDiff_fst.add contDiff_const).add contDiff_const).div_const _)).mul
        (smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_fst).div_const _)))))
  exact ((contDiff_id.add (contDiff_const.mul (smoothTransition.contDiff.comp
    ((contDiff_id.sub contDiff_const).div_const _)))).comp hl).prodMk contDiff_snd

theorem prepare_notMem_cornerCircle {p : Space} (hp : p ∉ discEdge) :
    prepare p ∉ DottedBirth.cornerCircle pairRadius := fun ⟨h1, h2, h3⟩ => by
  refine hp ⟨(strictMono_lower (dropWidth_mem p).1 (dropWidth_mem p).2).injective ?_, h2, h3⟩
  have h1' : stretch (lower (dropWidth p) p.1) = -1 := h1
  rw [← stretch_eq_self (show (-1 : ℝ) ≤ 226 / 100 by norm_num)] at h1'
  rw [strictMono_stretch.injective h1', dropWidth_eq_one (p := p) h2 h3.le, lower_discHeight]

theorem contDiffAt_discMap {p : Space} (hp : p ∉ discEdge) : ContDiffAt ℝ ∞ discMap p :=
  ((contDiff_squash.comp contDiff_fst).prodMk contDiff_snd).contDiffAt.comp p
    ((DottedBirth.contDiffAt_cornerMap pairRadius_pos shiftWidth_le
      (prepare_notMem_cornerCircle hp)).comp p contDiff_prepare.contDiffAt)

theorem injective_fderiv_prepare (p : Space) : Function.Injective (fderiv ℝ prepare p) := by
  refine (injective_iff_map_eq_zero _).2 fun w hw => ?_
  have hF : HasFDerivAt prepare (fderiv ℝ prepare p) p :=
    (contDiff_prepare.differentiable (by simp) p).hasFDerivAt
  have h2 := DFunLike.congr_fun (hF.snd.unique (hasFDerivAt_snd (p := p))) w
  simp [hw] at h2
  obtain ⟨d, hd, hD⟩ := exists_hasDerivAt_lower (dropWidth_mem p).1 (dropWidth_mem p).2 p.1
  obtain ⟨e, he, hE⟩ := exists_hasDerivAt_stretch (lower (dropWidth p) p.1)
  have hline : HasDerivAt (fun t : ℝ => ((p.1 + t * w.1, p.2) : Space)) w 0 := by
    have h : HasDerivAt (fun t : ℝ => ((p.1 + t * w.1, p.2) : Space)) (w.1, 0) 0 :=
      (by simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add p.1 :
        HasDerivAt (fun t : ℝ => p.1 + t * w.1) w.1 0).prodMk (hasDerivAt_const (0 : ℝ) p.2)
    rwa [show w = (w.1, (0 : ℝ × ℂ)) from Prod.ext rfl h2.symm] at h ⊢
  have h1 := (HasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hF hline (by simp)).fst
  rw [hw] at h1
  have h3 : HasDerivAt (fun t : ℝ => stretch (lower (dropWidth p) (p.1 + t * w.1)))
      (e * (d * w.1)) 0 := by
    refine HasDerivAt.comp_of_eq (h₂ := stretch) 0 hE
        (HasDerivAt.comp_of_eq (h₂ := lower (dropWidth p))
      0 hD ?_ (by simp)) (by simp)
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const w.1).const_add p.1
  have h4 : e * (d * w.1) = 0 := h3.unique h1
  have : w.1 = 0 := by
    rcases mul_eq_zero.1 h4 with h | h
    · linarith
    · exact (mul_eq_zero.1 h).resolve_left (by linarith)
  exact Prod.ext this h2.symm

theorem injective_fderiv_discMap {p : Space} (hp : p ∉ discEdge) :
    Function.Injective (fderiv ℝ discMap p) := by
  set c := DottedBirth.cornerMap pairRadius
  set s : Space → Space := fun q => (squash q.1, q.2)
  have hc := ((DottedBirth.contDiffAt_cornerMap pairRadius_pos shiftWidth_le
    (prepare_notMem_cornerCircle hp)).differentiableAt (by simp)).hasFDerivAt
  have hs : HasFDerivAt s (fderiv ℝ s (c (prepare p))) (c (prepare p)) :=
    ((((contDiff_squash.comp contDiff_fst).prodMk contDiff_snd)).differentiable (by simp)
      _).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ s (c (prepare p))) := by
    set t : Space → Space := fun q => (stretch q.1, q.2)
    have ht : DifferentiableAt ℝ t (s (c (prepare p))) := by
      obtain ⟨d, -, hD⟩ := exists_hasDerivAt_stretch (s (c (prepare p))).1
      exact (hD.differentiableAt.comp _ differentiableAt_fst).prodMk differentiableAt_snd
    have hts : HasFDerivAt (t ∘ s) (ContinuousLinearMap.id ℝ Space) (c (prepare p)) := by
      rw [show t ∘ s = id from funext fun q => Prod.ext (stretch_squash q.1) rfl]
      exact hasFDerivAt_id _
    intro v w h
    have h1 := DFunLike.congr_fun ((ht.hasFDerivAt.comp _ hs).unique hts) v
    have h2 := DFunLike.congr_fun ((ht.hasFDerivAt.comp _ hs).unique hts) w
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, h]
  rw [show discMap = s ∘ c ∘ prepare from rfl,
    (hs.comp p (hc.comp p (contDiff_prepare.differentiable (by simp) p).hasFDerivAt)).fderiv]
  exact hinj.comp ((DottedBirth.injective_fderiv_cornerMap pairRadius_pos shiftWidth_le
    (prepare_notMem_cornerCircle hp)).comp (injective_fderiv_prepare p))

end Canon.DottedModel

end
