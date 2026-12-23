import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.BandPicture

/-!
# The view of a plat from the side

In the coordinates of `pictureMap` a plat of a twist word is, from below upwards, two cups, one
band of half twists for each entry and two caps. Its shadow has double points only inside the
bands, at the crossings of the two turning strands, and none triple.

## Main definitions

* `Canon.PlatModel.lowerView`
* `Canon.PlatModel.doubledSet`
-/

noncomputable section

open scoped ContDiff
open Real Set

namespace Canon.PlatModel

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The four points in the order of the ends of a tangle: `(-1, 1)`, `(-1, -1)`, `(1, -1)`,
`(1, 1)`. -/
def endPt : Fin 4 → ℝ × ℝ := ![(-1, 1), (-1, -1), (1, -1), (1, 1)]

lemma mem_endPoints_iff_exists {p : ℝ × ℝ} : p ∈ endPoints ↔ ∃ i, endPt i = p := by
  obtain ⟨x, y⟩ := p
  constructor
  · rintro ⟨hx, hy⟩
    rcases sq_eq_one_iff.1 hx with rfl | rfl <;> rcases sq_eq_one_iff.1 hy with rfl | rfl
    exacts [⟨3, rfl⟩, ⟨2, rfl⟩, ⟨0, rfl⟩, ⟨1, rfl⟩]
  · rintro ⟨i, hi⟩
    rw [← hi]
    fin_cases i <;> simp [endPt, endPoints]

lemma endPt_mem (i : Fin 4) : endPt i ∈ endPoints := mem_endPoints_iff_exists.2 ⟨i, rfl⟩

lemma viewX_endPt_injective : Function.Injective fun i => viewX (endPt i) := by
  have e : exp (-(1 : ℝ) / 4) < exp (1 / 4) := exp_lt_exp.2 (by norm_num)
  have e₀ := exp_pos (-(1 : ℝ) / 4)
  intro i j
  fin_cases i <;> fin_cases j <;> simp [viewX, endPt] <;> norm_num <;> linarith

lemma viewX_eq_imp {p q : ℝ × ℝ} (hp : p ∈ endPoints) (hq : q ∈ endPoints)
    (h : viewX p = viewX q) : p = q := by
  obtain ⟨i, rfl⟩ := mem_endPoints_iff_exists.1 hp
  obtain ⟨j, rfl⟩ := mem_endPoints_iff_exists.1 hq
  rw [viewX_endPt_injective h]

/-- The end at which the band of an entry starts its first strand. -/
def firstEnd (h : Bool) : Fin 4 := if h then 1 else 2

/-- The end at which the band of an entry starts its second strand. -/
def secondEnd (h : Bool) : Fin 4 := if h then 2 else 3

/-- The two ends that are fixed by the band of an entry. -/
def fixedEnds (h : Bool) : Finset (Fin 4) := if h then {0, 3} else {0, 1}

lemma turnPoint_zero (h : Bool) : turnPoint h 0 = endPt (firstEnd h) := by
  cases h <;> simp [turnPoint, firstEnd, endPt]

lemma turnPoint_pi (h : Bool) : turnPoint h π = endPt (secondEnd h) := by
  cases h <;> simp [turnPoint, secondEnd, endPt]

lemma eq_end_or_mem_fixedEnds (h : Bool) (i : Fin 4) :
    i = firstEnd h ∨ i = secondEnd h ∨ i ∈ fixedEnds h := by
  revert h i; decide

lemma twistTurn_fixedEnds {h : Bool} {i : Fin 4} (hi : i ∈ fixedEnds h) (θ : ℝ) :
    twistTurn (bandCentre h) θ (endPt i) = endPt i := by
  have e : twistCutoff (((endPt i).1 - (bandCentre h).1) ^ 2 +
      ((endPt i).2 - (bandCentre h).2) ^ 2) = 0 := by
    refine smoothTransition.zero_of_nonpos ?_
    cases h <;> fin_cases i <;> simp [fixedEnds] at hi <;>
      norm_num [endPt, bandCentre]
  simp [twistTurn, e]

/-- The turning strands are seen strictly between the two fixed ends. -/
lemma viewX_turnPoint_ne {h : Bool} {i : Fin 4} (hi : i ∈ fixedEnds h) (θ : ℝ) :
    viewX (turnPoint h θ) ≠ viewX (endPt i) := by
  have hs := sin_le_one θ
  have hs' := neg_one_le_sin θ
  cases h with
  | true =>
    have h1 : 0 ≤ (1 + sin θ) * exp (cos θ / 4) := mul_nonneg (by linarith) (exp_pos _).le
    have h2 := exp_pos ((1 : ℝ) / 4)
    have h3 := exp_pos (-(1 : ℝ) / 4)
    fin_cases i <;> simp [fixedEnds] at hi <;>
      simp [viewX, turnPoint, endPt] <;> norm_num <;> intro e <;> nlinarith
  | false =>
    have h1 : exp (-(1 + sin θ) / 4) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h2 : |cos θ * exp (-(1 + sin θ) / 4)| ≤ 1 := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      exact mul_le_one₀ (abs_cos_le_one θ) (exp_pos _).le h1
    have h3 : 1 < exp ((1 : ℝ) / 4) := one_lt_exp_iff.2 (by norm_num)
    rw [abs_le] at h2
    fin_cases i <;> simp [fixedEnds] at hi <;>
      simp [viewX, turnPoint, endPt] <;> ring_nf at * <;> intro e <;> nlinarith

lemma turnPoint_ne_opposite (h : Bool) (θ : ℝ) : turnPoint h θ ≠ turnPoint h (θ + π) := by
  intro e
  have := sin_sq_add_cos_sq θ
  cases h <;> simp [turnPoint] at e <;> nlinarith [e.1, e.2]

/-- The straightened point of a point of the circles. -/
def cupPoint (b : E) : ℝ × ℝ := (straighten b 0, b 1)

/-- The height of a point of the circles after the vertical stretch below the plane. -/
def cupHeight (b : E) : ℝ := b 2 * cupDepth (b 1)

lemma abs_le_of_cupHeight_mem {b : E} (hz : cupHeight b ∈ Icc (bandBottom 0) 0) :
    |b 2| ≤ 1 / 4 := by
  have h9 := (cupDepth_mem (b 1)).1
  have hb : bandBottom 0 = -(1 / 5) := by norm_num [bandBottom]
  rw [cupHeight, hb] at hz
  rw [abs_le]
  constructor <;> nlinarith [hz.1, hz.2]

/-- The points of the circles whose stretched height is `z`, for `z` just below zero, lie over
the four points, one over each. -/
lemma exists_cups_iff {z : ℝ} (hz : z ∈ Icc (bandBottom 0) 0) (p : ℝ × ℝ) :
    (∃ b ∈ cups, cupHeight b = z ∧ cupPoint b = p) ↔ p ∈ endPoints := by
  constructor
  · rintro ⟨b, hb, rfl, rfl⟩
    exact (straighten_mem_endPoints (abs_le_of_cupHeight_mem hz)).2 hb
  · intro hp
    set b := straighten.symm !₂[p.1, p.2, z / cupDepth p.2] with hb
    have hb' : straighten b = !₂[p.1, p.2, z / cupDepth p.2] := straighten.apply_symm_apply _
    have h1 : b 1 = p.2 := by rw [← straighten_apply_one b, hb']; rfl
    have h2 : b 2 = z / cupDepth p.2 := by rw [← straighten_apply_two b, hb']; rfl
    have hz' : cupHeight b = z := by
      rw [cupHeight, h1, h2, div_mul_cancel₀ _ (cupDepth_pos _).ne']
    have hc : cupPoint b = p := by simp [cupPoint, hb', h1]
    refine ⟨b, (straighten_mem_endPoints (abs_le_of_cupHeight_mem (hz'.symm ▸ hz))).1 ?_, hz', hc⟩
    rw [straighten_apply_one]
    show cupPoint b ∈ endPoints
    rwa [hc]

lemma wordMotion_of_le : ∀ (h : Bool) (l : List ℤ) {z : ℝ}, z ≤ bandBottom 0 → ∀ p,
    wordMotion h l z p = baseTurn (wordBase h l) p
  | h, [], _, _, p => rfl
  | h, a :: l, z, hz, p => by
    rw [wordMotion, wordMotion_of_le (!h) l hz, bandAngle,
      bandPhase_of_le (hz.trans (monotone_bandBottom (Nat.zero_le _))), mul_zero, twistTurn_zero,
      wordBase]

lemma wordMotion_cons_of_le (h : Bool) (a : ℤ) (l : List ℤ) {z : ℝ} (hz : z ≤ bandBottom l.length)
    (p : ℝ × ℝ) : wordMotion h (a :: l) z p = wordMotion (!h) l z p := by
  rw [wordMotion, bandAngle, bandPhase_of_le hz, mul_zero, twistTurn_zero]

/-- The point seen of a point of the circles below the plane. -/
def lowerPoint (h : Bool) (l : List ℤ) (b : E) : E :=
  sideView (wordMotion h l (cupHeight b) (cupPoint b)) (cupHeight b)

/-- The view of the plat below the top of the band of the first entry. -/
def lowerView (h : Bool) (l : List ℤ) : Set E :=
  lowerPoint h l '' (cups ∩ {b | cupHeight b ≤ bandBottom l.length})

lemma lowerView_apply_one_le {h : Bool} {l : List ℤ} {q : E} (hq : q ∈ lowerView h l) :
    q 1 ≤ bandBottom l.length := by
  obtain ⟨b, ⟨-, hb⟩, rfl⟩ := hq
  exact hb

/-- At a height of the bands the view is made of the four points moved. -/
lemma mem_lowerView_iff (h : Bool) (l : List ℤ) {q : E}
    (hz : q 1 ∈ Icc (bandBottom 0) (bandBottom l.length)) :
    q ∈ lowerView h l ↔ ∃ p ∈ endPoints, sideView (wordMotion h l (q 1) p) (q 1) = q := by
  have hz' : q 1 ∈ Icc (bandBottom 0) 0 := ⟨hz.1, hz.2.trans (bandBottom_neg _).le⟩
  constructor
  · rintro ⟨b, ⟨hb, -⟩, rfl⟩
    exact ⟨cupPoint b, (exists_cups_iff hz' _).1 ⟨b, hb, rfl, rfl⟩, rfl⟩
  · rintro ⟨p, hp, e⟩
    obtain ⟨b, hb, hbz, rfl⟩ := (exists_cups_iff hz' p).2 hp
    exact ⟨b, ⟨hb, show cupHeight b ≤ _ from hbz ▸ hz.2⟩, by rw [lowerPoint, hbz]; exact e⟩

/-- At the top of the view are the four points. -/
lemma mem_lowerView_top (h : Bool) (l : List ℤ) {q : E} (hz : q 1 = bandBottom l.length) :
    q ∈ lowerView h l ↔ ∃ i, sideView (endPt i) (q 1) = q := by
  rw [mem_lowerView_iff h l ⟨hz ▸ monotone_bandBottom (Nat.zero_le _), hz.le⟩]
  simp only [wordMotion_of_ge h l hz.ge]
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨i, hi⟩ := mem_endPoints_iff_exists.1
      ((mem_endPoints_iff (twistWord_image h l) p).2 hp)
    exact ⟨i, hi ▸ e⟩
  · rintro ⟨i, e⟩
    refine ⟨(twistWord h l).symm (endPt i), ?_, by rwa [Diffeomorph.apply_symm_apply]⟩
    rw [← mem_endPoints_iff (twistWord_image h l), Diffeomorph.apply_symm_apply]
    exact endPt_mem i

lemma mem_lowerView_cons_of_le (h : Bool) (a : ℤ) (l : List ℤ) {q : E}
    (hz : q 1 ≤ bandBottom l.length) : q ∈ lowerView h (a :: l) ↔ q ∈ lowerView (!h) l := by
  constructor <;> rintro ⟨b, ⟨hb, hb'⟩, rfl⟩
  · change cupHeight b ≤ _ at hz
    exact ⟨b, ⟨hb, hz⟩, by simp only [lowerPoint]; rw [wordMotion_cons_of_le h a l hz]⟩
  · exact ⟨b, ⟨hb, hb'.trans (monotone_bandBottom (Nat.le_succ _))⟩, by
      simp only [lowerPoint]; rw [wordMotion_cons_of_le h a l hb']⟩

/-- In the band of an entry the view is made of the two strands and the two fixed ends. -/
lemma mem_lowerView_cons_iff (h : Bool) (a : ℤ) (l : List ℤ) {q : E}
    (hz : q 1 ∈ Icc (bandBottom l.length) (bandBottom (l.length + 1))) :
    q ∈ lowerView h (a :: l) ↔
      (∃ η : ℝ, (η = 0 ∨ η = π) ∧ strand h (bandAngle h a l.length) η (q 1) = q) ∨
        ∃ i ∈ fixedEnds h, sideView (endPt i) (q 1) = q := by
  rw [mem_lowerView_iff h (a :: l) ⟨(monotone_bandBottom (Nat.zero_le _)).trans hz.1, hz.2⟩]
  have hmot : ∀ p, wordMotion h (a :: l) (q 1) p =
      twistTurn (bandCentre h) (bandAngle h a l.length (q 1)) (twistWord (!h) l p) := fun p => by
    rw [wordMotion, wordMotion_of_ge (!h) l hz.1]
  simp only [hmot]
  have hmem := mem_endPoints_iff (twistWord_image (!h) l)
  constructor
  · rintro ⟨p, hp, e⟩
    obtain ⟨i, hi⟩ := mem_endPoints_iff_exists.1 ((hmem p).2 hp)
    rw [← hi] at e
    rcases eq_end_or_mem_fixedEnds h i with rfl | rfl | hi'
    · rw [← turnPoint_zero, twistTurn_turnPoint] at e
      exact .inl ⟨0, .inl rfl, e⟩
    · rw [← turnPoint_pi, twistTurn_turnPoint] at e
      exact .inl ⟨π, .inr rfl, e⟩
    · rw [twistTurn_fixedEnds hi'] at e
      exact .inr ⟨i, hi', e⟩
  · have key : ∀ i, sideView (twistTurn (bandCentre h) (bandAngle h a l.length (q 1)) (endPt i))
        (q 1) = q → ∃ p ∈ endPoints, sideView (twistTurn (bandCentre h)
          (bandAngle h a l.length (q 1)) (twistWord (!h) l p)) (q 1) = q := fun i e =>
      ⟨(twistWord (!h) l).symm (endPt i),
        by rw [← hmem, Diffeomorph.apply_symm_apply]; exact endPt_mem i,
        by rwa [Diffeomorph.apply_symm_apply]⟩
    rintro (⟨η, rfl | rfl, e⟩ | ⟨i, hi, e⟩)
    · exact key (firstEnd h) (by rw [← turnPoint_zero, twistTurn_turnPoint]; exact e)
    · exact key (secondEnd h) (by rw [← turnPoint_pi, twistTurn_turnPoint]; exact e)
    · exact key i (by rwa [twistTurn_fixedEnds hi])

/-- The points of a set with another point of it over the same point of the plane. -/
def doubledSet (A : Set E) : Set E := {q | ∃ q' ∈ A, q' ≠ q ∧ q' 0 = q 0 ∧ q' 1 = q 1}

lemma sideView_inj {p p' : ℝ × ℝ} {z : ℝ} (e : sideView p z = sideView p' z) : p = p' := by
  rw [← sideUnview_sideView p z, e, sideUnview_sideView]

/-- Two points of a band over one point of the plane are the two strands at a crossing. -/
lemma strands_of_shadow_eq (h : Bool) (a : ℤ) (l : List ℤ) {q q' : E}
    (hq : q ∈ lowerView h (a :: l)) (hq' : q' ∈ lowerView h (a :: l))
    (hz : bandBottom l.length ≤ q 1) (hne : q' ≠ q) (h0 : q' 0 = q 0) (h1 : q' 1 = q 1) :
    sideGap h (bandAngle h a l.length (q 1)) = 0 ∧
      ∃ η : ℝ, (η = 0 ∨ η = π) ∧ strand h (bandAngle h a l.length) η (q 1) = q := by
  have hz' : q 1 ∈ Icc (bandBottom l.length) (bandBottom (l.length + 1)) :=
    ⟨hz, lowerView_apply_one_le hq⟩
  rcases (mem_lowerView_cons_iff h a l hz').1 hq with ⟨η, hη, e⟩ | ⟨i, hi, e⟩ <;>
    rcases (mem_lowerView_cons_iff h a l (h1.symm ▸ hz')).1 hq' with
      ⟨η', hη', e'⟩ | ⟨j, hj, e'⟩ <;> rw [h1] at e' <;> rw [← e, ← e'] at h0 hne <;>
    simp only [strand, sideView_apply_zero] at h0 hne
  · refine ⟨?_, η, hη, e⟩
    rcases hη with rfl | rfl <;> rcases hη' with rfl | rfl
    · exact absurd rfl hne
    · rw [add_zero] at h0
      exact sub_eq_zero.2 h0
    · rw [add_zero] at h0
      exact sub_eq_zero.2 h0.symm
    · exact absurd rfl hne
  · exact absurd h0.symm (viewX_turnPoint_ne hj _)
  · exact absurd h0 (viewX_turnPoint_ne hi _)
  · exact absurd (congrArg (sideView · (q 1)) (viewX_eq_imp (endPt_mem j) (endPt_mem i) h0)) hne

lemma heightCutoff_sub_mono {s s' : ℝ} (h : 0 ≤ s) (hss : s ≤ s') (h' : s' ≤ 1) :
    (1 - s') * (1 - heightCutoff s) ≤ (1 - s) * (1 - heightCutoff s') := by
  have hσ : smoothTransition ((1 / 4 - s') / (1 / 4 - 1 / 16)) ≤
      smoothTransition ((1 / 4 - s) / (1 / 4 - 1 / 16)) :=
    smoothTransition.monotone (div_le_div_of_nonneg_right (by linarith) (by norm_num))
  have h₀ : (1 - s') * s ≤ (1 - s) * s' := by nlinarith
  have h₁ : smoothTransition ((1 / 4 - s) / (1 / 4 - 1 / 16)) ≤ 1 := smoothTransition.le_one _
  unfold heightCutoff
  nlinarith [mul_le_mul h₀ (sub_le_sub_left hσ 1) (sub_nonneg.2 h₁)
    (mul_nonneg (show (0 : ℝ) ≤ 1 - s by linarith) (h.trans hss))]

lemma straighten_zero_sq {b : E} (hb : b ∈ cups) :
    straighten b 0 ^ 2 * (1 - heightCutoff (b 2 ^ 2)) = 1 - b 2 ^ 2 := by
  rw [straighten_apply]
  simp only [Matrix.cons_val_zero]
  rw [verticalStretch, mul_pow, inv_pow, Real.sq_sqrt (one_sub_heightCutoff_pos _).le,
    mul_right_comm, inv_mul_cancel₀ (one_sub_heightCutoff_pos _).ne', one_mul]
  linarith [hb.1]

/-- The straightened circles get narrower away from the plane. -/
lemma straighten_zero_sq_antitone {b b' : E} (hb : b ∈ cups) (hb' : b' ∈ cups)
    (h : b 2 ^ 2 ≤ b' 2 ^ 2) : straighten b' 0 ^ 2 ≤ straighten b 0 ^ 2 := by
  have h' : b' 2 ^ 2 ≤ 1 := by nlinarith [hb'.1, sq_nonneg (b' 0)]
  have key := heightCutoff_sub_mono (sq_nonneg _) h h'
  rw [← straighten_zero_sq hb, ← straighten_zero_sq hb'] at key
  have := mul_pos (one_sub_heightCutoff_pos (b 2)) (one_sub_heightCutoff_pos (b' 2))
  nlinarith

lemma eq_of_cupPoint_eq {b b' : E} (h0 : straighten b 0 = straighten b' 0) (h1 : b 1 = b' 1)
    (h2 : b 2 = b' 2) : b = b' :=
  straighten.injective (by ext i; fin_cases i <;> simp [h0, h1, h2])

/-- Below all bands no two points of the circles are seen at one point. -/
lemma baseView_injective (h : Bool) {b b' : E} (hb : b ∈ cups) (hb' : b' ∈ cups)
    (hle : cupHeight b ≤ bandBottom 0) (hz : cupHeight b' = cupHeight b)
    (hu : viewX (baseTurn h (cupPoint b')) = viewX (baseTurn h (cupPoint b))) : b' = b := by
  have key : ∀ {b b' : E}, b ∈ cups → b' ∈ cups → b 1 = b' 1 → cupHeight b = cupHeight b' →
      straighten b 0 = straighten b' 0 → b = b' := fun {b b'} _ _ h1 hh h0 => by
    refine eq_of_cupPoint_eq h0 h1 ?_
    rw [cupHeight, cupHeight, h1] at hh
    exact mul_right_cancel₀ (cupDepth_pos _).ne' hh
  by_cases e : b 1 = b' 1
  · refine key hb' hb e.symm hz ?_
    cases h <;> rcases sq_eq_one_iff.1 hb'.2 with e' | e' <;>
      simp [baseTurn, cupPoint, viewX, e, e'] at hu <;> linarith
  exfalso
  cases h with
  | true =>
    have := exp_pos (-straighten b 0 / 4)
    have := exp_pos (-straighten b' 0 / 4)
    rcases sq_eq_one_iff.1 hb.2 with e₁ | e₁ <;> rcases sq_eq_one_iff.1 hb'.2 with e₂ | e₂ <;>
      simp [e₁, e₂] at e <;> simp [baseTurn, cupPoint, viewX, e₁, e₂] at hu <;> linarith
  | false =>
    wlog hb1 : b 1 = -1 generalizing b b' with H
    · have h1 : b 1 = 1 := (sq_eq_one_iff.1 hb.2).resolve_right hb1
      have h1' : b' 1 = -1 := (sq_eq_one_iff.1 hb'.2).resolve_left fun h => e (h1.trans h.symm)
      exact H hb' hb (hz ▸ hle) hz.symm (Ne.symm e) hu.symm h1'
    have hb1' : b' 1 = 1 := (sq_eq_one_iff.1 hb'.2).resolve_right fun h => e (hb1.trans h.symm)
    simp only [cupHeight, cupDepth, hb1, hb1'] at hz hle
    norm_num at hz hle
    have hneg : bandBottom 0 < 0 := bandBottom_neg 0
    have hsq : b' 2 ^ 2 ≤ b 2 ^ 2 := by nlinarith
    have hx := straighten_zero_sq_antitone hb' hb hsq
    simp [baseTurn, cupPoint, viewX, hb1, hb1'] at hu
    have he : exp (1 / 4 : ℝ) * exp (-1 / 4) = 1 := by rw [← exp_add]; norm_num
    have h1 : 1 < exp (1 / 4 : ℝ) := one_lt_exp_iff.2 (by norm_num)
    have hx' : straighten b' 0 * exp (1 / 4 : ℝ) * exp (1 / 4 : ℝ) = straighten b 0 := by
      have hu' : straighten b' 0 * exp (1 / 4 : ℝ) = straighten b 0 * exp (-1 / 4) := by
        ring_nf at hu ⊢
        linarith
      rw [hu', mul_assoc, mul_comm (exp (-1 / 4 : ℝ)), he, mul_one]
    have hz0 : straighten b' 0 = 0 := by
      by_contra hne
      have hpos : 0 < straighten b' 0 ^ 2 := by positivity
      have h4 : (1 : ℝ) < exp (1 / 4) ^ 4 := one_lt_pow₀ h1 (by norm_num)
      have : straighten b 0 ^ 2 = straighten b' 0 ^ 2 * exp (1 / 4) ^ 4 := by rw [← hx']; ring
      nlinarith
    have hz0' : straighten b 0 = 0 := by rw [← hx', hz0]; ring
    have e1 := straighten_zero_sq hb
    have e2 := straighten_zero_sq hb'
    rw [hz0'] at e1
    rw [hz0] at e2
    have h3 : b' 2 ^ 2 = b 2 ^ 2 := by linarith
    nlinarith

/-- Below the first band no point of a view is doubled. -/
lemma shadow_inj_of_le (h : Bool) (l : List ℤ) {q q' : E} (hq : q ∈ lowerView h l)
    (hq' : q' ∈ lowerView h l) (hz : q 1 ≤ bandBottom 0) (h0 : q' 0 = q 0) (h1 : q' 1 = q 1) :
    q' = q := by
  obtain ⟨b, ⟨hb, -⟩, rfl⟩ := hq
  obtain ⟨b', ⟨hb', -⟩, rfl⟩ := hq'
  change cupHeight b' = cupHeight b at h1
  change cupHeight b ≤ _ at hz
  have h0' : viewX (wordMotion h l (cupHeight b') (cupPoint b')) =
      viewX (wordMotion h l (cupHeight b) (cupPoint b)) := h0
  rw [wordMotion_of_le h l (h1.trans_le hz), wordMotion_of_le h l hz] at h0'
  rw [baseView_injective _ hb hb' hz h1 h0']

/-- No three points of a view lie over one point of the plane. -/
theorem lowerView_no_triple : ∀ (h : Bool) (l : List ℤ) {q q' q'' : E}, q ∈ lowerView h l →
    q' ∈ lowerView h l → q'' ∈ lowerView h l → q' 0 = q 0 → q' 1 = q 1 → q'' 0 = q 0 →
    q'' 1 = q 1 → q = q' ∨ q = q'' ∨ q' = q''
  | h, [], q, q', _, hq, hq', _, h0, h1, _, _ =>
    .inl (shadow_inj_of_le h [] hq hq' (lowerView_apply_one_le hq) h0 h1).symm
  | h, a :: l, q, q', q'', hq, hq', hq'', h0, h1, h0', h1' => by
    rcases le_total (q 1) (bandBottom l.length) with hz | hz
    · rw [mem_lowerView_cons_of_le h a l hz] at hq
      rw [mem_lowerView_cons_of_le h a l (h1.trans_le hz)] at hq'
      rw [mem_lowerView_cons_of_le h a l (h1'.trans_le hz)] at hq''
      exact lowerView_no_triple (!h) l hq hq' hq'' h0 h1 h0' h1'
    · by_contra hne
      simp only [not_or] at hne
      obtain ⟨-, η, hη, e⟩ := strands_of_shadow_eq h a l hq hq' hz (Ne.symm hne.1) h0 h1
      obtain ⟨-, η', hη', e'⟩ := strands_of_shadow_eq h a l hq' hq (h1.symm ▸ hz) hne.1
        h0.symm h1.symm
      obtain ⟨-, η'', hη'', e''⟩ := strands_of_shadow_eq h a l hq'' hq (h1'.symm ▸ hz) hne.2.1
        h0'.symm h1'.symm
      rw [h1] at e'
      rw [h1'] at e''
      rw [← e, ← e', ← e''] at hne
      rcases hη with rfl | rfl <;> rcases hη' with rfl | rfl <;> rcases hη'' with rfl | rfl <;>
        simp at hne

end Canon.PlatModel

end
