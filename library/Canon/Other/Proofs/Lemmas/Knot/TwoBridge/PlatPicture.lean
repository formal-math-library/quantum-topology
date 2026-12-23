import Canon.Other.Proofs.Lemmas.Knot.Tangle.PictureProjection
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.PlatViewTop

/-!
# The picture of a rational tangle in a plat

The view of a plat of a twist word is a picture of the rational tangle of its continued fraction
with its denominator closed, and so a link on that view has a diagram with the code of that
closure.

## Main results

* `Canon.PlatModel.exists_lowerPicture`
* `Canon.PlatModel.exists_isProjectionOf_viewSet`
-/

noncomputable section

open scoped ContDiff
open Real Set

namespace Canon.PlatModel

open UnorientedVirtualTangleDiagram

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- The point at height `w` of the half circle on the side of an end point. -/
def circlePoint (p : ℝ × ℝ) (w : ℝ) : E := !₂[p.1 * √(1 - w ^ 2), p.2, w]

lemma circlePoint_mem {p : ℝ × ℝ} (hp : p ∈ endPoints) {w : ℝ} (hw : w ∈ Icc (-1 : ℝ) 1) :
    circlePoint p w ∈ cups := by
  refine ⟨?_, by simpa [circlePoint] using hp.2⟩
  have : (0 : ℝ) ≤ 1 - w ^ 2 := by nlinarith [hw.1, hw.2]
  simp [circlePoint, mul_pow, hp.1, Real.sq_sqrt this]

lemma exists_circlePoint_eq {b : E} (hb : b ∈ cups) :
    ∃ p ∈ endPoints, b 2 ∈ Icc (-1 : ℝ) 1 ∧ circlePoint p (b 2) = b := by
  have h2 : b 2 ∈ Icc (-1 : ℝ) 1 := ⟨by nlinarith [hb.1, sq_nonneg (b 0)],
    by nlinarith [hb.1, sq_nonneg (b 0)]⟩
  have hs : √(1 - b 2 ^ 2) = |b 0| := by
    rw [show 1 - b 2 ^ 2 = b 0 ^ 2 by linarith [hb.1], Real.sqrt_sq_eq_abs]
  rcases le_total 0 (b 0) with h | h
  · refine ⟨(1, b 1), ⟨one_pow 2, hb.2⟩, h2, ?_⟩
    ext i
    fin_cases i <;> simp [circlePoint, hs, abs_of_nonneg h]
  · refine ⟨(-1, b 1), ⟨by norm_num, hb.2⟩, h2, ?_⟩
    ext i
    fin_cases i <;> simp [circlePoint, hs, abs_of_nonpos h]

lemma cupPoint_circlePoint (p : ℝ × ℝ) {w : ℝ} (hw : |w| ≤ 1 / 4) :
    cupPoint (circlePoint p w) = p := by
  have h : verticalStretch w * √(1 - w ^ 2) = 1 := by
    have h0 : 0 ≤ 1 - w ^ 2 := by nlinarith [sq_abs w, abs_nonneg w]
    rw [← sq_eq_sq₀ (mul_nonneg (verticalStretch_pos w).le (Real.sqrt_nonneg _)) zero_le_one,
      mul_pow, Real.sq_sqrt h0, one_pow, verticalStretch_sq hw]
  simp [cupPoint, circlePoint, straighten_apply]
  rw [mul_left_comm, h, mul_one]

lemma circlePoint_of_sq_eq_one {p q : ℝ × ℝ} (h : p.2 = q.2) {w : ℝ} (hw : w ^ 2 = 1) :
    circlePoint p w = circlePoint q w := by simp [circlePoint, hw, h]

lemma continuous_circlePoint (p : ℝ × ℝ) : Continuous (circlePoint p) := by
  unfold circlePoint; fun_prop

lemma continuous_cupPoint : Continuous cupPoint :=
  ((PiLp.continuous_apply 2 _ 0).comp straighten.continuous).prodMk (PiLp.continuous_apply 2 _ 1)

lemma continuous_lowerPoint (h : Bool) (l : List ℤ) : Continuous (lowerPoint h l) := by
  have hz : Continuous cupHeight := by
    have := contDiff_cupDepth.continuous
    unfold cupHeight; fun_prop
  have hp := continuous_cupPoint
  exact contDiff_sideView.continuous.comp
    (f := fun b => (wordMotion h l (cupHeight b) (cupPoint b), cupHeight b))
    (((contDiff_wordMotion h l).continuous.comp (f := fun b => (cupHeight b, cupPoint b))
      (hz.prodMk hp)).prodMk hz)

/-- A vertical segment over an end point. -/
def segmentPath (i : Fin 4) (z₀ z₁ t : ℝ) : E := sideView (endPt i) (z₀ + (z₁ - z₀) * t)

lemma continuous_segmentPath (i : Fin 4) (z₀ z₁ : ℝ) : Continuous (segmentPath i z₀ z₁) :=
  contDiff_sideView.continuous.comp (f := fun t => (endPt i, z₀ + (z₁ - z₀) * t)) (by fun_prop)

lemma segmentPath_mem {z₀ z₁ t : ℝ} (h : z₀ ≤ z₁) (ht : t ∈ Icc (0 : ℝ) 1) :
    z₀ + (z₁ - z₀) * t ∈ Icc z₀ z₁ :=
  ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩

lemma exists_segmentPath_eq (i : Fin 4) {z₀ z₁ z : ℝ} (h : z₀ < z₁) (hz : z ∈ Icc z₀ z₁) :
    ∃ t ∈ Icc (0 : ℝ) 1, segmentPath i z₀ z₁ t = sideView (endPt i) z := by
  refine ⟨(z - z₀) / (z₁ - z₀), ⟨div_nonneg (by linarith [hz.1]) (by linarith),
    (div_le_one (by linarith)).2 (by linarith [hz.2])⟩, ?_⟩
  rw [segmentPath, mul_div_cancel₀ _ (sub_ne_zero.2 h.ne'), add_sub_cancel]

/-- The two cups of the innermost level picture the tangle `∞` or `0`. -/
theorem exists_basePicture (h : Bool) {dbl : Set E}
    (hdbl : ∀ q ∈ lowerView h [], q ∉ dbl) :
    ∃ P : (rationalTangleAux h []).Picture (lowerView h []) dbl,
      ∀ i, P.pos (.inr i) = sideView (endPt i) (bandBottom 0) := by
  have hb0 : bandBottom 0 = -(1 / 5) := by norm_num [bandBottom]
  set p : Fin 4 → ℝ × ℝ := fun i => (baseTurn h).symm (endPt i) with hp'
  have hp : ∀ i, p i ∈ endPoints := fun i => by
    rw [← mem_endPoints_iff (baseTurn_image h), hp', Diffeomorph.apply_symm_apply]
    exact endPt_mem i
  set β : Fin 4 → ℝ := fun i => bandBottom 0 / cupDepth (p i).2 with hβ
  have hβmem : ∀ i, β i ∈ Icc (-(1 / 4) : ℝ) 0 := fun i => by
    have := (cupDepth_mem (p i).2).1
    have := cupDepth_pos (p i).2
    simp only [hβ, hb0]
    constructor
    · rw [le_div_iff₀ (cupDepth_pos _)]; linarith
    · exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (cupDepth_pos _).le
  set bottom : ℝ → E := fun y => lowerPoint h [] (circlePoint (1, y) (-1)) with hbot
  set γ : Fin 4 → ℝ → E := fun i t => lowerPoint h [] (circlePoint (p i) (-1 + (1 + β i) * t))
    with hγ
  have hmem : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, γ i t ∈ lowerView h [] := fun i t ht => by
    obtain ⟨h1, h2⟩ := hβmem i
    refine ⟨_, ⟨circlePoint_mem (hp i) ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩, ?_⟩, rfl⟩
    show (-1 + (1 + β i) * t) * cupDepth (p i).2 ≤ bandBottom 0
    rw [← le_div_iff₀ (cupDepth_pos _)]
    show _ ≤ β i
    nlinarith [ht.2]
  have hγ0 : ∀ i, γ i 0 = bottom (p i).2 := fun i => by
    simp only [hγ, hbot, mul_zero, add_zero]
    rw [circlePoint_of_sq_eq_one (q := (1, (p i).2)) (p := p i) rfl (show ((-1 : ℝ)) ^ 2 = 1 by norm_num)]
  have hbmem : ∀ i, bottom (p i).2 ∈ lowerView h [] := fun i => hγ0 i ▸ hmem i 0 (by simp)
  obtain ⟨P, hP⟩ : ∃ P : (rationalTangleAux h []).Picture
      (⋃ i, {bottom (p i).2}) dbl, ∀ i, P.pos (.inr i) = bottom (p i).2 := by
    have hy : ∀ i, (p i).2 = if h then (endPt i).2 else -(endPt i).1 := by cases h <;> intro i <;> rfl
    cases h
    · have h01 : ∀ i, (p i).2 = ![(p 0).2, (p 0).2, (p 2).2, (p 2).2] i := fun i => by
        fin_cases i <;> simp [hy, endPt]
      refine ⟨(Picture.ofPoints (bottom (p 0).2) (bottom (p 2).2) (hdbl _ (hbmem 0))
        (hdbl _ (hbmem 2))).congrSet ?_, fun i => ?_⟩
      · ext q
        simp only [mem_iUnion, mem_singleton_iff, mem_insert_iff]
        constructor
        · rintro (rfl | rfl)
          exacts [⟨0, rfl⟩, ⟨2, rfl⟩]
        · rintro ⟨i, rfl⟩
          rw [h01 i]
          fin_cases i <;> simp
      · show (Picture.ofPoints _ _ (hdbl _ (hbmem 0)) (hdbl _ (hbmem 2))).pos (.inr i) = _
        rw [h01 i]
        fin_cases i <;> rfl
    · have h01 : ∀ i, (p i).2 = ![(p 3).2, (p 1).2, (p 1).2, (p 3).2] i := fun i => by
        fin_cases i <;> simp [hy, endPt]
      refine ⟨((Picture.ofPoints (bottom (p 1).2) (bottom (p 3).2) (hdbl _ (hbmem 1))
        (hdbl _ (hbmem 3))).renumber (Equiv.addRight 1)).congrSet ?_, fun i => ?_⟩
      · ext q
        simp only [mem_iUnion, mem_singleton_iff, mem_insert_iff]
        constructor
        · rintro (rfl | rfl)
          exacts [⟨1, rfl⟩, ⟨3, rfl⟩]
        · rintro ⟨i, rfl⟩
          rw [h01 i]
          fin_cases i <;> simp
      · show ((Picture.ofPoints _ _ (hdbl _ (hbmem 1)) (hdbl _ (hbmem 3))).renumber
          (Equiv.addRight (1 : Fin 4))).pos (.inr i) = _
        rw [h01 i, Picture.renumber_pos_inr]
        fin_cases i <;> rfl
  obtain ⟨R, hR⟩ := P.exists_extendFinset γ Finset.univ (fun i _ => (hγ0 i).trans (hP i).symm)
    (fun i _ => ((continuous_lowerPoint h []).comp ((continuous_circlePoint _).comp
      (by fun_prop))).continuousOn)
    fun i _ t ht => hdbl _ (hmem i t (Ioc_subset_Icc_self ht))
  refine ⟨R.congrSet ?_, fun i => ?_⟩
  · ext q
    simp only [mem_union, mem_iUnion, mem_singleton_iff, Finset.mem_univ, exists_const, mem_image]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, t, ht, rfl⟩)
      exacts [hbmem i, hmem i t ht]
    · rintro ⟨b, ⟨hb, hz⟩, rfl⟩
      obtain ⟨u, hu, hw, e⟩ := exists_circlePoint_eq hb
      obtain ⟨i, hi⟩ : ∃ i, p i = u := by
        obtain ⟨i, hi⟩ := mem_endPoints_iff_exists.1 ((mem_endPoints_iff (baseTurn_image h) u).2 hu)
        exact ⟨i, by simp [hp', hi]⟩
      have hy : b 1 = (p i).2 := by rw [← e, hi]; rfl
      have hle : b 2 ≤ β i := by
        rw [hβ, le_div_iff₀ (cupDepth_pos _), ← hy]
        exact hz
      have hpos : 0 < 1 + β i := by linarith [(hβmem i).1]
      refine .inr ⟨i, (b 2 + 1) / (1 + β i), ⟨div_nonneg (by linarith [hw.1]) hpos.le,
        (div_le_one hpos).2 (by linarith)⟩, ?_⟩
      simp only [hγ, mul_div_cancel₀ _ hpos.ne', neg_add_cancel_comm_assoc, hi, e]
  · show R.pos (.inr i) = _
    rw [hR, if_pos (Finset.mem_univ i)]
    have e : cupHeight (circlePoint (p i) (β i)) = bandBottom 0 :=
      div_mul_cancel₀ _ (cupDepth_pos _).ne'
    simp only [hγ, mul_one, neg_add_cancel_left, lowerPoint, e]
    rw [cupPoint_circlePoint _ (abs_le.2 ⟨(hβmem i).1, by linarith [(hβmem i).2]⟩)]
    simp [wordMotion, hp']

section Entry

variable {h : Bool} {a : ℤ} {l : List ℤ} {dbl : Set E}
  (hdbl : ∀ q ∈ lowerView h (a :: l), (q ∈ dbl ↔ q ∈ doubledSet (lowerView h (a :: l))))
include hdbl

lemma strand_mem_dbl_iff {z : ℝ}
    (hz : z ∈ Icc (bandBottom l.length) (bandBottom (l.length + 1))) {η : ℝ}
    (hη : η = 0 ∨ η = π) :
    strand h (bandAngle h a l.length) η z ∈ dbl ↔ sideGap h (bandAngle h a l.length z) = 0 := by
  have hmem : ∀ η : ℝ, (η = 0 ∨ η = π) →
      strand h (bandAngle h a l.length) η z ∈ lowerView h (a :: l) := fun η hη =>
    (mem_lowerView_cons_iff h a l (q := strand h (bandAngle h a l.length) η z) hz).2
      (.inl ⟨η, hη, rfl⟩)
  rw [hdbl _ (hmem η hη)]
  constructor
  · rintro ⟨q', hq', hne, h0, h1⟩
    exact (strands_of_shadow_eq h a l (hmem η hη) hq' hz.1 hne h0 h1).1
  · intro hg
    rw [sideGap, sub_eq_zero] at hg
    have hne := turnPoint_ne_opposite h (bandAngle h a l.length z)
    rcases hη with rfl | rfl
    · refine ⟨_, hmem π (.inr rfl), fun e => hne ?_, by simpa [strand] using hg, rfl⟩
      simpa using (sideView_inj e).symm
    · refine ⟨_, hmem 0 (.inl rfl), fun e => hne ?_, by simpa [strand] using hg.symm, rfl⟩
      simpa using sideView_inj e

lemma fixedEnd_notMem {i : Fin 4} (hi : i ∈ fixedEnds h) {z : ℝ}
    (hz : z ∈ Icc (bandBottom l.length) (bandBottom (l.length + 1))) :
    sideView (endPt i) z ∉ dbl := by
  have hmem : sideView (endPt i) z ∈ lowerView h (a :: l) :=
    (mem_lowerView_cons_iff h a l (q := sideView (endPt i) z) hz).2 (.inr ⟨i, hi, rfl⟩)
  rw [hdbl _ hmem]
  rintro ⟨q', hq', hne, h0, h1⟩
  obtain ⟨-, η, -, e⟩ := strands_of_shadow_eq h a l hmem hq' hz.1 hne h0 h1
  exact viewX_turnPoint_ne hi _ (congrArg viewX (sideView_inj e))

/-- The band of an entry, added to a picture of the rest. -/
theorem exists_entryPicture {T : UnorientedVirtualTangleDiagram 4}
    (P : T.Picture (lowerView (!h) l) dbl)
    (h₁ : P.pos (.inr 1) = sideView (endPt (firstEnd h)) (bandBottom l.length))
    (h₂ : P.pos (.inr 2) = sideView (endPt (secondEnd h)) (bandBottom l.length))
    (hall : ∀ q ∈ lowerView (!h) l, q 1 = bandBottom l.length → q ∉ dbl)
    {m : ℤ} (hm : bandPower h a = -m) (hfree : (T.sum (integerTangle m)).numFreeCircles = 0) :
    ∃ R : (T.sum (integerTangle m)).Picture (lowerView (!h) l ∪
        bandSet h (bandAngle h a l.length) (bandBottom l.length) (bandBottom (l.length + 1))) dbl,
      (fun i => R.pos (.inr i)) = ![P.pos (.inr 0),
        sideView (endPt (firstEnd h)) (bandBottom (l.length + 1)),
        sideView (endPt (secondEnd h)) (bandBottom (l.length + 1)), P.pos (.inr 3)] := by
  have hle := numFreeCircles_add_le_sum T (integerTangle m)
  obtain ⟨Q, hQ⟩ := exists_bandPicture h m l.length (dbl := dbl)
    (φ := bandAngle h a l.length) (fun z => by rw [bandAngle, hm, Int.cast_neg])
    (fun z hz η hη => strand_mem_dbl_iff hdbl hz hη) (by omega)
  have hne : ∀ x y, P.pos (.inl x) ≠ Q.pos (.inl y) := by
    intro x y e
    have hP := P.pos_mem_carrier (.inl x)
    obtain ⟨z, hz, η, -, hq⟩ := Q.pos_mem_carrier (.inl y)
    have hz' : P.pos (.inl x) 1 = z := by rw [e, ← hq]; rfl
    exact hall _ hP (le_antisymm (lowerView_apply_one_le hP) (hz' ▸ hz.1)) (P.pos_mem x)
  obtain ⟨R, hR⟩ := P.exists_sum Q hne
    (h₂.trans (by rw [congrFun hQ 3, ← turnPoint_pi]; rfl))
    (h₁.trans (by rw [congrFun hQ 0, ← turnPoint_zero]; rfl)) hfree
  refine ⟨R, ?_⟩
  rw [hR, congrFun hQ 1, congrFun hQ 2, ← turnPoint_zero, ← turnPoint_pi]
  rfl

/-- The two fixed ends, lengthened to the top of the band. -/
theorem exists_entryExtension {T : UnorientedVirtualTangleDiagram 4}
    (R : T.Picture (lowerView (!h) l ∪
      bandSet h (bandAngle h a l.length) (bandBottom l.length) (bandBottom (l.length + 1))) dbl)
    (hR : ∀ i, R.pos (.inr i) = sideView (endPt i)
      (if i ∈ fixedEnds h then bandBottom l.length else bandBottom (l.length + 1))) :
    ∃ P : T.Picture (lowerView h (a :: l)) dbl,
      ∀ i, P.pos (.inr i) = sideView (endPt i) (bandBottom (l.length + 1)) := by
  have hlt := bandBottom_lt_succ l.length
  set γ : Fin 4 → ℝ → E :=
    fun i => segmentPath i (bandBottom l.length) (bandBottom (l.length + 1))
  obtain ⟨P, hP⟩ := R.exists_extendFinset γ (fixedEnds h)
    (fun i hi => by simp [γ, segmentPath, hR, hi])
    (fun i _ => (continuous_segmentPath _ _ _).continuousOn)
    fun i hi t ht => fixedEnd_notMem hdbl hi (segmentPath_mem hlt.le (Ioc_subset_Icc_self ht))
  refine ⟨P.congrSet ?_, fun i => ?_⟩
  · ext q
    simp only [mem_union, mem_iUnion, mem_image]
    constructor
    · rintro ((hq | ⟨z, hz, η, hη, rfl⟩) | ⟨i, hi, t, ht, rfl⟩)
      · exact (mem_lowerView_cons_of_le h a l (lowerView_apply_one_le hq)).2 hq
      · exact (mem_lowerView_cons_iff h a l (q := strand h (bandAngle h a l.length) η z) hz).2
          (.inl ⟨η, hη, rfl⟩)
      · exact (mem_lowerView_cons_iff h a l (q := γ i t) (segmentPath_mem hlt.le ht)).2
          (.inr ⟨i, hi, rfl⟩)
    · intro hq
      rcases le_total (q 1) (bandBottom l.length) with hz | hz
      · exact .inl (.inl ((mem_lowerView_cons_of_le h a l hz).1 hq))
      have hz' : q 1 ∈ Icc (bandBottom l.length) (bandBottom (l.length + 1)) :=
        ⟨hz, lowerView_apply_one_le hq⟩
      rcases (mem_lowerView_cons_iff h a l hz').1 hq with ⟨η, hη, e⟩ | ⟨i, hi, e⟩
      · exact .inl (.inr ⟨q 1, hz', η, hη, e⟩)
      · obtain ⟨t, ht, et⟩ := exists_segmentPath_eq i hlt hz'
        exact .inr ⟨i, hi, t, ht, et.trans e⟩
  · show P.pos (.inr i) = _
    rw [hP]
    split_ifs with hi
    · simp [γ, segmentPath]
    · rw [hR, if_neg hi]

end Entry

/-- The lower view is a picture of the rational tangle. -/
theorem exists_lowerPicture : ∀ (h : Bool) (l : List ℤ) {dbl : Set E},
    (∀ q ∈ lowerView h l, (q ∈ dbl ↔ q ∈ doubledSet (lowerView h l))) →
    (rationalTangleAux h l).numFreeCircles = 0 →
    ∃ P : (rationalTangleAux h l).Picture (lowerView h l) dbl,
      ∀ i, P.pos (.inr i) = sideView (endPt i) (bandBottom l.length)
  | h, [], dbl, hdbl, _ => exists_basePicture h fun q hq hmem => by
    obtain ⟨q', hq', hne, h0, h1⟩ := (hdbl q hq).1 hmem
    exact hne (shadow_inj_of_le h [] hq hq' (lowerView_apply_one_le hq) h0 h1)
  | h, a :: l, dbl, hdbl, hfree => by
    have hsub : ∀ q ∈ lowerView (!h) l, q ∈ lowerView h (a :: l) := fun q hq =>
      (mem_lowerView_cons_of_le h a l (lowerView_apply_one_le hq)).2 hq
    have hdbl' : ∀ q ∈ lowerView (!h) l, (q ∈ dbl ↔ q ∈ doubledSet (lowerView (!h) l)) := by
      intro q hq
      rw [hdbl q (hsub q hq)]
      exact ⟨fun ⟨q', hq', hne, h0, h1⟩ => ⟨q', (mem_lowerView_cons_of_le h a l
          (h1.trans_le (lowerView_apply_one_le hq))).1 hq', hne, h0, h1⟩,
        fun ⟨q', hq', hne, h0, h1⟩ => ⟨q', hsub q' hq', hne, h0, h1⟩⟩
    have hall : ∀ q ∈ lowerView (!h) l, q 1 = bandBottom l.length → q ∉ dbl := by
      intro q hq hz hmem
      obtain ⟨i, e⟩ := (mem_lowerView_top _ _ hz).1 hq
      obtain ⟨q', hq', hne, h0, h1⟩ := (hdbl' q hq).1 hmem
      obtain ⟨j, e'⟩ := (mem_lowerView_top _ _ (h1.trans hz)).1 hq'
      rw [h1] at e'
      rw [← e, ← e'] at h0 hne
      exact hne (congrArg (sideView · (q 1)) (viewX_eq_imp (endPt_mem j) (endPt_mem i) h0))
    cases h with
    | true =>
      have hle : _ ≤ (rationalTangleAux true (a :: l)).numFreeCircles :=
        numFreeCircles_add_le_sum (rationalTangleAux false l) (integerTangle a)
      obtain ⟨P, hP⟩ := exists_lowerPicture false l hdbl' (by omega)
      obtain ⟨R, hR⟩ := exists_entryPicture hdbl P (hP 1) (hP 2) hall
        (m := a) (by simp [bandPower]) hfree
      obtain ⟨P', hP'⟩ := exists_entryExtension hdbl R fun i => by
        rw [congrFun hR i]
        fin_cases i <;> simp [fixedEnds, firstEnd, secondEnd, hP]
      exact ⟨P', hP'⟩
    | false =>
      have hle : _ ≤ (rationalTangleAux false (a :: l)).numFreeCircles :=
        numFreeCircles_add_le_sum (rationalTangleAux true l).quarterTurnBack (integerTangle (-a))
      have h0' : (rationalTangleAux true l).quarterTurnBack.numFreeCircles =
        (rationalTangleAux true l).numFreeCircles := rfl
      obtain ⟨P, hP⟩ := exists_lowerPicture true l hdbl' (by omega)
      obtain ⟨R, hR⟩ := exists_entryPicture hdbl (P.renumber (Equiv.addRight (-1 : Fin 4)))
        ((P.renumber_pos_inr _ 1).trans (hP _)) ((P.renumber_pos_inr _ 2).trans (hP _)) hall
        (m := -a) (by simp [bandPower]) hfree
      obtain ⟨P', hP'⟩ := exists_entryExtension hdbl (R.renumber (Equiv.addRight (1 : Fin 4)))
        fun i => by
          rw [Picture.renumber_pos_inr, congrFun hR]
          fin_cases i <;> simp [fixedEnds, firstEnd, secondEnd, hP, Picture.renumber_pos_inr] <;>
            rfl
      exact ⟨P', hP'⟩

/-- The path from the end on the plane over the top of a cap. -/
def capPath (h : Bool) (l : List ℤ) (i : Fin 4) (t : ℝ) : E :=
  upperPoint h l (circlePoint (endPt i) t)

lemma continuous_capPath (h : Bool) (l : List ℤ) (i : Fin 4) :
    Continuous (capPath h l i) := by
  have hb := continuous_circlePoint (endPt i)
  have hp : Continuous fun t => cupPoint (circlePoint (endPt i) t) := continuous_cupPoint.comp hb
  have hg := (contDiff_depthFactor h l).continuous.comp hp
  exact contDiff_sideView.continuous.comp
    (f := fun t => (cupPoint (circlePoint (endPt i) t),
      circlePoint (endPt i) t 2 * depthFactor h l (cupPoint (circlePoint (endPt i) t))))
    (hp.prodMk (((PiLp.continuous_apply 2 _ 2).comp hb).mul hg))

/-- A picture whose ends meet two by two, closed up. -/
lemma exists_joinedPicture {T : UnorientedVirtualTangleDiagram 4} {A dbl : Set E}
    (R : T.Picture A dbl) (h₂ : R.pos (.inr 2) = R.pos (.inr 3))
    (h₀ : R.pos (.inr 0) = R.pos (.inr 1))
    (hfree : ((T.joinLastEnds (b := 2)).joinLastEnds).numFreeCircles = 0) :
    Nonempty (((T.joinLastEnds (b := 2)).joinLastEnds (b := 0)).Picture A dbl) := by
  have hfree₁ : (T.joinLastEnds (b := 2)).numFreeCircles = 0 :=
    Nat.eq_zero_of_le_zero (hfree ▸ numFreeCircles_le_joinLastEnds (b := 0) _)
  have e₁ := edge_ne_of_numFreeCircles_joinLastEnds (b := 2) T hfree₁
  refine ⟨(R.joinLast (b := 2) h₂ e₁).joinLast (b := 0) ?_
    (edge_ne_of_numFreeCircles_joinLastEnds _ hfree)⟩
  rw [Picture.joinLast_pos_inr, Picture.joinLast_pos_inr]
  exact h₀

/-- A link on the view of the plat of a continued fraction has a diagram with the code of the
denominator closure of its rational tangle. -/
theorem exists_isProjectionOf_viewSet (l : List ℤ) (L : Link) (hL : L.image = viewSet true l)
    (hfree : (denominatorClosure (rationalTangle l)).numFreeCircles = 0) :
    ∃ D : LinkDiagram, D.IsProjectionOf L ∧
      D.toUnorientedDiagram.IsIso (denominatorClosure (rationalTangle l)) := by
  set e : Fin 4 ≃ Fin 4 :=
    { toFun := ![0, 2, 3, 1]
      invFun := ![0, 3, 1, 2]
      left_inv := by decide
      right_inv := by decide } with he
  set T := rationalTangleAux true l with hT
  have hfree' : ((T.renumberEnds e).joinLastEnds (b := 2)).joinLastEnds.numFreeCircles = 0 := hfree
  have hfree₁ : ((T.renumberEnds e).joinLastEnds (b := 2)).numFreeCircles = 0 :=
    Nat.eq_zero_of_le_zero (hfree' ▸ numFreeCircles_le_joinLastEnds (b := 0) _)
  have hfree₀ : T.numFreeCircles = 0 :=
    Nat.eq_zero_of_le_zero (hfree₁ ▸ numFreeCircles_le_joinLastEnds (b := 2) (T.renumberEnds e))
  set V := viewSet true l
  set N := bandBottom l.length with hN
  have hN0 : N < 0 := bandBottom_neg _
  set dbl := doubledSet V
  have hlow : ∀ q ∈ lowerView true l, (q ∈ dbl ↔ q ∈ doubledSet (lowerView true l)) := by
    intro q hq
    exact ⟨fun ⟨q', hq', hne, h0, h1⟩ => ⟨q', mem_lowerView_of_shadow_eq true l hq'
        (lowerView_subset_viewSet true l hq) hne.symm h0.symm h1.symm, hne, h0, h1⟩,
      fun ⟨q', hq', hne, h0, h1⟩ => ⟨q', lowerView_subset_viewSet true l hq', hne, h0, h1⟩⟩
  have hnot : ∀ q ∈ V, N < q 1 → q ∉ dbl := fun q hq hz ⟨q', hq', hne, h0, h1⟩ =>
    (lowerView_apply_one_le (mem_lowerView_of_shadow_eq true l hq hq' hne h0 h1)).not_gt hz
  have hcap : ∀ i, ∀ t ∈ Icc (0 : ℝ) 1, capPath true l i t ∈ V := fun i t ht =>
    upperPoint_mem_viewSet true l (circlePoint_mem (endPt_mem i) ⟨by linarith [ht.1], ht.2⟩) ht.1
  have hcap0 : ∀ i, capPath true l i 0 = sideView (endPt i) 0 := fun i => by
    simp only [capPath, upperPoint, cupPoint_circlePoint (endPt i) (w := 0) (by norm_num)]
    simp [circlePoint]
  have hcap1 : ∀ i j, (endPt i).2 = (endPt j).2 → capPath true l i 1 = capPath true l j 1 :=
    fun i j h => congrArg (upperPoint true l) (circlePoint_of_sq_eq_one h (one_pow 2))
  obtain ⟨P, hP⟩ := exists_lowerPicture true l hlow hfree₀
  obtain ⟨P₁, hP₁⟩ := P.exists_extendFinset (fun i => segmentPath i N 0) Finset.univ
    (fun i _ => by simp [segmentPath, hP, hN]) (fun i _ => (continuous_segmentPath _ _ _).continuousOn)
    fun i _ t ht => hnot _ (segment_mem_viewSet true l i
      (segmentPath_mem hN0.le (Ioc_subset_Icc_self ht))) (by
        show N < N + (0 - N) * t
        nlinarith [ht.1])
  obtain ⟨P₂, hP₂⟩ := P₁.exists_extendFinset (capPath true l) Finset.univ
    (fun i _ => by simp [hP₁, hcap0, segmentPath])
    (fun i _ => (continuous_capPath _ _ _).continuousOn)
    fun i _ t ht => hnot _ (hcap i t (Ioc_subset_Icc_self ht)) (by
      show N < t * depthFactor true l _
      exact hN0.trans (mul_pos ht.1 (cupDepth_pos _)))
  have hP₃ : ∀ i, (P₂.renumber e).pos (.inr i) = capPath true l (e.symm i) 1 := fun i => by
    rw [Picture.renumber_pos_inr, hP₂, if_pos (Finset.mem_univ _)]
  have hV : V = lowerView true l ∪ (⋃ i ∈ Finset.univ, (fun i => segmentPath i N 0) i '' Icc 0 1) ∪
      ⋃ i ∈ Finset.univ, capPath true l i '' Icc 0 1 := by
    ext q
    simp only [mem_union, mem_iUnion, mem_image, Finset.mem_univ, exists_const]
    constructor
    · intro hq
      rcases mem_viewSet_cases true l hq with hA | ⟨hz, i, hi⟩ | ⟨b, hb, hpos, rfl⟩
      · exact .inl (.inl hA)
      · obtain ⟨t, ht, et⟩ := exists_segmentPath_eq i hN0 (Ioc_subset_Icc_self hz)
        exact .inl (.inr ⟨i, t, ht, et.trans hi⟩)
      · obtain ⟨p, hp, hw, eb⟩ := exists_circlePoint_eq hb
        obtain ⟨i, rfl⟩ := mem_endPoints_iff_exists.1 hp
        exact .inr ⟨i, b 2, ⟨hpos.le, hw.2⟩, congrArg (upperPoint true l) eb⟩
    · rintro ((hq | ⟨i, t, ht, rfl⟩) | ⟨i, t, ht, rfl⟩)
      exacts [lowerView_subset_viewSet true l hq,
        segment_mem_viewSet true l i (segmentPath_mem hN0.le ht), hcap i t ht]
  obtain ⟨P₅⟩ := exists_joinedPicture ((P₂.renumber e).congrSet (hV.symm.trans hL.symm))
    ((hP₃ 2).trans ((hcap1 1 2 rfl).trans (hP₃ 3).symm))
    ((hP₃ 0).trans ((hcap1 0 3 rfl).trans (hP₃ 1).symm)) hfree'
  refine P₅.exists_isProjectionOf hfree' (fun i t => ?_)
    (fun q _ q' hq' hne h0 h1 => ⟨q', hL.subset hq', hne, h0, h1⟩)
    fun q hq q' hq' q'' hq'' => viewSet_no_triple true l (hL.subset hq) (hL.subset hq') (hL.subset hq'')
  exact deriv_shadow_ne_zero true l ((L.smooth i).differentiable (by simp))
    (fun s => hL.subset (mem_iUnion.2 ⟨i, s, rfl⟩)) (L.deriv_ne_zero i t)

end Canon.PlatModel

end
