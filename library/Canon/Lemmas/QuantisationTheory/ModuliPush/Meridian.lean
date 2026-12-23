/-
Two segments on either side of a point bound a small circle round it.
-/
import Canon.Lemmas.QuantisationTheory.ModuliPush.Slide
import Canon.Lemmas.Surface.PunctureLoop
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# A segment and its slide

The segment from `(-L, 0)` to `(L, 0)` passes above the foot `(0, -1)` of the slide and its
preimage under the last slide passes below.  The loop of the two is homotopic, in the plane less
the foot, to an ellipse round the foot, which is the boundary circle of a disc.

## Main results

* `QuantisationTheory.ModuliPush.exists_disc_slid_segment`: the disc, in a space into which the plane
  is openly embedded.
-/

open Set Metric Topology
open scoped unitInterval Real

noncomputable section

namespace QuantisationTheory.ModuliPush

/-- The segment from `(-L, 0)` to `(L, 0)`. -/
def segment (L : ℝ) : C(I, ℝ × ℝ) :=
  ⟨fun t => (2 * L * t - L, 0), by fun_prop⟩

/-- The segment moved back by the last slide. -/
def slidSegment (L : ℝ) : C(I, ℝ × ℝ) :=
  ((slide 1).symm : C(ℝ × ℝ, ℝ × ℝ)).comp (segment L)

theorem segment_ne_foot (L : ℝ) (t : I) : segment L t ≠ foot :=
  fun h => by simpa [segment, foot] using congrArg Prod.snd h

theorem fst_slidSegment (L : ℝ) (t : I) : (slidSegment L t).1 = 2 * L * t - L :=
  fst_symm_slide _ _

theorem snd_slidSegment_lt {L : ℝ} {t : I} (h : 2 * L * (t : ℝ) - L = 0) :
    (slidSegment L t).2 < -1 := by
  change ((slide 1).symm (2 * L * t - L, 0)).2 < -1
  rw [h]
  exact snd_symm_slide_lt

theorem slidSegment_ne_foot (L : ℝ) (t : I) : slidSegment L t ≠ foot := fun h => by
  have h1 := fst_slidSegment L t
  rw [h] at h1
  have := snd_slidSegment_lt (t := t) h1.symm
  rw [h] at this
  simp [foot] at this

theorem three_le_dist_foot {L : ℝ} (hL : 4 ≤ |L|) : 3 ≤ dist ((L, 0) : ℝ × ℝ) foot := by
  rw [Prod.dist_eq]
  refine le_max_of_le_left ?_
  simp only [foot, Real.dist_eq, sub_zero]
  linarith

theorem slidSegment_of_le {L : ℝ} {t : I} (hL : 4 ≤ |2 * L * (t : ℝ) - L|) :
    slidSegment L t = segment L t :=
  slide_symm_of_le 1 (three_le_dist_foot hL)

theorem slidSegment_zero {L : ℝ} (hL : 4 ≤ L) : slidSegment L 0 = segment L 0 :=
  slidSegment_of_le (by simpa [abs_of_pos (show (0 : ℝ) < L by linarith)] using hL)

theorem slidSegment_one {L : ℝ} (hL : 4 ≤ L) : slidSegment L 1 = segment L 1 := by
  refine slidSegment_of_le ?_
  rw [show 2 * L * ((1 : I) : ℝ) - L = L by simp; ring, abs_of_pos (by linarith)]
  exact hL

/-- The ellipse round the foot through `(-L, 0)`. -/
def ellipse (L : ℝ) (v : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  (-L * v 0, v 0 - v 1 - 1)

theorem isOpenEmbedding_ellipse {L : ℝ} (hL : L ≠ 0) : IsOpenEmbedding (ellipse L) := by
  let e : EuclideanSpace ℝ (Fin 2) ≃ₜ ℝ × ℝ :=
    { toFun := ellipse L
      invFun := fun w => !₂[-w.1 / L, -w.1 / L - w.2 - 1]
      left_inv := fun v => by
        ext i
        fin_cases i
        · simp [ellipse]; field_simp
        · simp [ellipse]; field_simp; ring
      right_inv := fun w => by
        simp only [ellipse, Matrix.cons_val_zero, Matrix.cons_val_one]
        exact Prod.ext (by field_simp) (by ring)
      continuous_toFun := by unfold ellipse; fun_prop
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        fin_cases i <;> (simp; fun_prop)) }
  exact e.isOpenEmbedding

theorem segment_trans_ne {L : ℝ} (hL : 4 ≤ L) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {a b : ℝ}
    (ha : (t < 1 / 4 ∨ 3 / 4 < t → a < 0) ∧ (1 / 4 < t ∧ t < 3 / 4 → 0 < a))
    (hb : (t = 1 / 4 → a = 0 ∧ b < -1) ∧ (t = 3 / 4 → a = 0 ∧ b = 0)) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 - s) • ((a, b) : ℝ × ℝ) + s • ((-L * Real.cos (2 * π * t),
      Real.cos (2 * π * t) - Real.sin (2 * π * t) - 1) : ℝ × ℝ) ≠ foot := by
  intro h
  have h1 : (1 - s) * a + s * (-L * Real.cos (2 * π * t)) = 0 := by
    simpa [foot] using congrArg Prod.fst h
  have h2 : (1 - s) * b + s * (Real.cos (2 * π * t) - Real.sin (2 * π * t) - 1) = -1 := by
    simpa [foot] using congrArg Prod.snd h
  rcases eq_or_ne t (1 / 4) with h4 | h4
  · obtain ⟨rfl, hb'⟩ := hb.1 h4
    rw [h4, show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two,
      Real.sin_pi_div_two] at h2
    rcases hs.2.lt_or_eq with hs' | rfl
    · nlinarith [mul_lt_mul_of_pos_left hb' (show (0 : ℝ) < 1 - s by linarith), hs.1]
    · linarith
  rcases eq_or_ne t (3 / 4) with h5 | h5
  · obtain ⟨rfl, rfl⟩ := hb.2 h5
    rw [h5, show 2 * π * (3 / 4) = π + π / 2 by ring, Real.cos_add, Real.sin_add] at h2
    simp at h2
  by_cases hm : 1 / 4 < t ∧ t < 3 / 4
  · have hc : Real.cos (2 * π * t) < 0 :=
      Real.cos_neg_of_pi_div_two_lt_of_lt (by nlinarith [Real.pi_pos]) (by nlinarith [Real.pi_pos])
    have := ha.2 hm
    rcases hs.1.lt_or_eq with hs' | rfl
    · nlinarith [mul_pos hs' (mul_pos (show (0 : ℝ) < L by linarith) (neg_pos.2 hc)),
        mul_nonneg (sub_nonneg.2 hs.2) this.le]
    · linarith
  · have ht' : t < 1 / 4 ∨ 3 / 4 < t := by
      rcases not_and_or.1 hm with h6 | h6
      · exact Or.inl ((not_lt.1 h6).lt_of_ne h4)
      · exact Or.inr ((not_lt.1 h6).lt_of_ne (Ne.symm h5))
    have hc : 0 < Real.cos (2 * π * t) := by
      rcases ht' with h6 | h6
      · exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos, ht.1],
          by nlinarith [Real.pi_pos]⟩
      · rw [← Real.cos_sub_two_pi]
        exact Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos],
          by nlinarith [Real.pi_pos, ht.2]⟩
    have := ha.1 ht'
    rcases hs.1.lt_or_eq with hs' | rfl
    · nlinarith [mul_pos hs' (mul_pos (show (0 : ℝ) < L by linarith) hc),
        mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.2 hs.2) this.le]
    · linarith

/-- The plane less the foot. -/
abbrev PuncturedPlane : Type := {v : ℝ × ℝ // v ≠ foot}

/-- The segment in the plane less the foot. -/
def segmentPath (L : ℝ) : Path (⟨segment L 0, segment_ne_foot L 0⟩ : PuncturedPlane)
    ⟨segment L 1, segment_ne_foot L 1⟩ where
  toFun t := ⟨segment L t, segment_ne_foot L t⟩
  continuous_toFun := (segment L).continuous.subtype_mk _
  source' := rfl
  target' := rfl

/-- The slid segment in the plane less the foot. -/
def slidPath {L : ℝ} (hL : 4 ≤ L) : Path (⟨segment L 0, segment_ne_foot L 0⟩ : PuncturedPlane)
    ⟨segment L 1, segment_ne_foot L 1⟩ where
  toFun t := ⟨slidSegment L t, slidSegment_ne_foot L t⟩
  continuous_toFun := (slidSegment L).continuous.subtype_mk _
  source' := Subtype.ext (slidSegment_zero hL)
  target' := Subtype.ext (slidSegment_one hL)

theorem coe_segmentPath_symm (L : ℝ) (t : I) :
    ((segmentPath L).symm t : ℝ × ℝ) = (2 * L * (1 - (t : ℝ)) - L, 0) :=
  rfl

/-- The loop of the slid segment and the segment is homotopic to the ellipse. -/
theorem slidPath_trans_homotopic {L : ℝ} (hL : 4 ≤ L)
    (E : Path (⟨segment L 0, segment_ne_foot L 0⟩ : PuncturedPlane)
      ⟨segment L 0, segment_ne_foot L 0⟩)
    (hE : ∀ t, (E t : ℝ × ℝ) = (-L * Real.cos (2 * π * t),
      Real.cos (2 * π * t) - Real.sin (2 * π * t) - 1)) :
    ((slidPath hL).trans (segmentPath L).symm).Homotopic E := by
  set w := (slidPath hL).trans (segmentPath L).symm with hw
  have hne : ∀ st : I × I,
      (1 - (st.1 : ℝ)) • (w st.2 : ℝ × ℝ) + (st.1 : ℝ) • (E st.2 : ℝ × ℝ) ≠ foot := by
    rintro ⟨s, t⟩
    rw [hE]
    have hp : ((w t : ℝ × ℝ).1, (w t : ℝ × ℝ).2) = (w t : ℝ × ℝ) := rfl
    rw [← hp]
    refine segment_trans_ne hL t.2 ?_ ?_ s.2
    all_goals (rw [hw, Path.trans_apply]; split_ifs with h)
    · refine ⟨fun h' => ?_, fun h' => ?_⟩ <;>
        simp only [slidPath, Path.coe_mk', ContinuousMap.coe_mk, fst_slidSegment]
      · rcases h' with h' | h' <;> nlinarith
      · nlinarith [h'.1]
    · refine ⟨fun h' => ?_, fun h' => ?_⟩ <;> rw [coe_segmentPath_symm] <;> simp only
      · rcases h' with h' | h' <;> nlinarith
      · nlinarith [h'.2]
    · refine ⟨fun h' => ?_, fun h' => absurd (h' ▸ h) (by norm_num)⟩
      simp only [slidPath, Path.coe_mk', ContinuousMap.coe_mk]
      have e : 2 * L * ((2 * (t : ℝ))) - L = 0 := by rw [h']; ring
      exact ⟨(fst_slidSegment L _).trans e, snd_slidSegment_lt e⟩
    · refine ⟨fun h' => absurd h (by rw [h']; norm_num), fun h' => ?_⟩
      rw [coe_segmentPath_symm]
      exact ⟨by simp only [h']; ring, rfl⟩
  refine ⟨{
    toFun := fun st => ⟨_, hne st⟩
    continuous_toFun := by
      refine Continuous.subtype_mk ?_ _
      exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
        (continuous_subtype_val.comp (w.continuous.comp continuous_snd))).add
          ((continuous_subtype_val.comp continuous_fst).smul
            (continuous_subtype_val.comp (E.continuous.comp continuous_snd)))
    map_zero_left := fun t => Subtype.ext (by simp)
    map_one_left := fun t => Subtype.ext (by simp)
    prop' := fun s t ht => by
      rcases ht with rfl | rfl <;> refine Subtype.ext ?_ <;>
        simp only [Path.coe_toContinuousMap, Path.source, Path.target, ContinuousMap.coe_mk,
          ← add_smul, sub_add_cancel, one_smul] }⟩

variable {X : Type*} [TopologicalSpace X] {ψ : ℝ × ℝ → X}

/-- In a space into which the plane is openly embedded the loop of the slid segment and the
segment is the boundary loop of a disc about the image of the foot. -/
theorem exists_disc_slid_segment (hψ : IsOpenEmbedding ψ) {L : ℝ} (hL : 4 ≤ L)
    (j : C(PuncturedPlane, ({ψ foot}ᶜ : Set X))) (hj : ∀ v, (j v : X) = ψ v) :
    ∃ (D : EuclideanSpace ℝ (Fin 2) → X) (c : C(Circle, ({ψ foot}ᶜ : Set X)))
      (δ : Path (c 1) (j ⟨segment L 0, segment_ne_foot L 0⟩)),
      IsOpenEmbedding D ∧ D 0 = ψ foot ∧ (∀ z, (c z : X) = D (Surface.circlePlane z)) ∧
        FundamentalGroup.Concat.mk
            (((slidPath hL).map j.continuous).trans ((segmentPath L).map j.continuous).symm) =
          Surface.PunctureMarking.loopClass c δ := by
  have hE := isOpenEmbedding_ellipse (L := L) (by linarith)
  have hc : ∀ z, ellipse L (Surface.circlePlane z) ≠ foot := fun z h => by
    have h0 : ellipse L 0 = foot := by simp [ellipse, foot]
    have h1 := congrArg norm (hE.injective (h.trans h0.symm))
    rw [Surface.norm_circlePlane, norm_zero] at h1
    exact one_ne_zero h1
  let c₀ : C(Circle, PuncturedPlane) := ⟨fun z => ⟨_, hc z⟩,
    (hE.continuous.comp Surface.continuous_circlePlane).subtype_mk _⟩
  have h1 : c₀ 1 = ⟨segment L 0, segment_ne_foot L 0⟩ := Subtype.ext (by
    simp [c₀, ellipse, segment, Surface.circlePlane])
  refine ⟨ψ ∘ ellipse L, j.comp c₀, (Path.refl _).cast (congrArg j h1) rfl, hψ.comp hE,
    by simp [ellipse, foot], fun z => hj _, ?_⟩
  have h2 := slidPath_trans_homotopic hL ((FundamentalGroup.circleLoop c₀).cast h1.symm h1.symm)
    fun t => by
      simp only [FundamentalGroup.circleLoop, ContinuousMap.coe_mk, c₀, ellipse,
        Surface.circlePlane, Circle.coe_exp, PiLp.toLp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
      rfl
  rw [Path.map_symm, ← Path.map_trans]
  refine Eq.trans (Homeomorph.concatMk_eq_concatMk (Quotient.sound (h2.map j))) ?_
  have gen : ∀ {x y : ({ψ foot}ᶜ : Set X)} (hxy : x = y) (l : Path x x),
      FundamentalGroup.Concat.mk (l.cast hxy.symm hxy.symm) =
        MulOpposite.op (FundamentalGroup.fundamentalGroupMulEquivOfPath
          ((Path.refl y).cast hxy rfl)
          (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l))) := by
    rintro x y rfl l
    refine congrArg MulOpposite.op ?_
    exact (FundamentalGroup.fundamentalGroupMulEquivOfPath_refl _).symm
  refine Eq.trans ?_ (gen (congrArg j h1) (FundamentalGroup.circleLoop (j.comp c₀)))
  rfl

end QuantisationTheory.ModuliPush
