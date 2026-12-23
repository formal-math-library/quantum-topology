/-
Deck transformations which are long as counted by marked points, and the windows of their turns.
-/
import Canon.Lemmas.StandardForms.CurveGraph.Cuts
import Canon.Lemmas.StandardForms.CurveGraph.Turn
import Canon.Lemmas.Surface.FlatCover.Crossing.Assembly

/-!
# Long as counted by marked points

A deck transformation is long by marks when it separates two vertical leaves through points of a
complete horizontal leaf with two marked points strictly between them.  This does not change
under a stretch, follows from being long by some length and makes long by some other length.  A
transformation which is not long by marks turns inside a window of four consecutive crossings on
every leaf that it separates.

* `StandardForms.CurveGraph.MLong`, `TwoMarked`, `IsWindow`: the notions.
* `StandardForms.CurveGraph.exists_mLong_of_hLong`, `exists_hLong_of_mLong`, `MLong.stretch`.
* `StandardForms.CurveGraph.exists_window`: the window of the turn.
-/

open Complex Filter Topology Set
open Surface Surface.FlatCover

namespace StandardForms.CurveGraph

variable {G X : Type*} [Group G] [MulAction G X] [TopologicalSpace X] {D : FlatCover G X}
  {γ : G} {l : ℝ → X}

/-- Two marked points of the leaf lie strictly between the parameters. -/
def TwoMarked (D : FlatCover G X) (l : ℝ → X) (x x' : ℝ) : Prop :=
  ∃ u₁ u₂, x < u₁ ∧ u₁ < u₂ ∧ u₂ < x' ∧ l u₁ ∈ marked D ∧ l u₂ ∈ marked D

/-- The deck transformation separates two vertical leaves through points of a complete horizontal
leaf with two marked points between them. -/
def MLong (D : FlatCover G X) (γ : G) : Prop :=
  ∃ l m₀ m₁ a, D.IsHSeg l univ ∧ D.IsVSeg m₀ univ ∧ D.IsVSeg m₁ univ ∧ m₀ 0 = l 0 ∧
    m₁ 0 = l a ∧ Separates γ (range m₀) ∧ Separates γ (range m₁) ∧ TwoMarked D l 0 a

/-- Four consecutive crossings of a leaf: five marked parameters in increasing order with no
marked one between two neighbours. -/
def IsWindow (D : FlatCover G X) (l : ℝ → X) (h : Fin 5 → ℝ) : Prop :=
  (∀ i, l (h i) ∈ marked D) ∧ ∀ i : Fin 4, h i.castSucc < h i.succ ∧
    ∀ x ∈ Ioo (h i.castSucc) (h i.succ), l x ∉ marked D

/-- A stretch map keeps long by marks. -/
theorem MLong.stretch [T2Space X] {Φ : X ≃ₜ X} {θ : G ≃* G} {c : ℝ} (hc : 1 ≤ c)
    (hΦ : D.IsStretch Φ θ c) (hΦ' : D.IsStretch Φ.symm θ.symm c⁻¹) (h : MLong D γ) :
    MLong D (θ γ) := by
  have hc0 : 0 < c := one_pos.trans_le hc
  obtain ⟨l, m₀, m₁, a, hl, hm₀, hm₁, e₀, e₁, s₀, s₁, u₁, u₂, h1, h12, h2, hu₁, hu₂⟩ := h
  have hline : D.IsHSeg (fun t => Φ (l (t / c))) univ := by
    have e : (c * ·) '' (univ : Set ℝ) = univ :=
      eq_univ_of_forall fun t => ⟨t / c, trivial, mul_div_cancel₀ t hc0.ne'⟩
    exact e ▸ hl.stretch hΦ
  have key : ∀ m : ℝ → X, range (fun t => Φ (m (t * c))) = Φ '' range m := fun m => by
    rw [← range_comp]
    exact Function.Surjective.range_comp (f := fun t : ℝ => t * c)
      (fun t => ⟨t / c, div_mul_cancel₀ t hc0.ne'⟩) (Φ ∘ m)
  refine ⟨_, _, _, c * a, hline, hm₀.stretch_univ hΦ hc0.ne', hm₁.stretch_univ hΦ hc0.ne',
    by simp [e₀], by simp [e₁, mul_div_cancel_left₀ a hc0.ne'], ?_, ?_, c * u₁, c * u₂,
    mul_pos hc0 h1, by gcongr, by gcongr, ?_, ?_⟩
  · rw [key]; exact s₀.stretch hΦ
  · rw [key]; exact s₁.stretch hΦ
  · simpa [mul_div_cancel_left₀ u₁ hc0.ne'] using stretch_mem_marked hc hΦ hΦ' hu₁
  · simpa [mul_div_cancel_left₀ u₂ hc0.ne'] using stretch_mem_marked hc hΦ hΦ' hu₂

variable [T2Space X] [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] [Nonempty D.Special]
  {κ κ' : Type*} [Finite κ] [Finite κ'] {r : κ → ℝ → X} {w : κ' → ℝ → X}

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Long intervals contain two marked points.** -/
theorem exists_twoMarked (P : D.IsIrreducible) (hr : IsProngBasis D r) :
    ∃ R > 0, ∀ l, D.IsHSeg l univ → ∀ x x', x + R ≤ x' → TwoMarked D l x x' := by
  obtain ⟨H, hH, hlong⟩ := exists_long_hit P hr
  refine ⟨2 * H + 3, by linarith, fun l hl x x' hx => ?_⟩
  have hhit : ∀ b, ∃ u ∈ Icc b (b + H), l u ∈ marked D := fun b => by
    obtain ⟨s, hs, hm, -⟩ := hlong _ (hl.comp_add_const b (mapsTo_univ _ _))
    exact ⟨s + b, ⟨by linarith [hs.1], by linarith [hs.2]⟩, hm⟩
  obtain ⟨u₁, hu₁, m₁⟩ := hhit (x + 1)
  obtain ⟨u₂, hu₂, m₂⟩ := hhit (x + H + 2)
  exact ⟨u₁, u₂, by linarith [hu₁.1], by linarith [hu₁.2, hu₂.1], by linarith [hu₂.2], m₁, m₂⟩

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- **Long by some length is long by marks.** -/
theorem exists_mLong_of_hLong (P : D.IsIrreducible) (hr : IsProngBasis D r) :
    ∃ R, ∀ γ : G, D.HLong γ R → MLong D γ := by
  obtain ⟨R, hR, h⟩ := exists_twoMarked P hr
  refine ⟨R, fun γ hγ => ?_⟩
  obtain ⟨l, m₀, m₁, a, ha, hl, hm₀, hm₁, e₀, e₁, s₀, s₁⟩ := hγ.exists_leaf hR.le
  exact ⟨l, m₀, m₁, a, hl, hm₀, hm₁, e₀, e₁, s₀, s₁, h l hl 0 a (by linarith)⟩

/-- **The next marked point.** -/
theorem exists_next (P : D.IsIrreducible) (hr : IsProngBasis D r) (hw : IsProngBasis D.rotate w)
    (hl : D.IsHSeg l univ) (x : ℝ) :
    ∃ y > x, l y ∈ marked D ∧ ∀ z ∈ Ioo x y, l z ∉ marked D := by
  obtain ⟨R, hR, h⟩ := exists_twoMarked P hr
  obtain ⟨u, -, hxu, -, -, hu, -⟩ := h l hl x (x + R) le_rfl
  obtain ⟨y, ⟨⟨hy, hym⟩, hxy⟩, hmin⟩ := exists_min_image
    ({v ∈ Icc x u | l v ∈ marked D} ∩ Ioi x) id
    ((finite_marked_inter P hw (hl.mono (subset_univ _))).subset inter_subset_left)
    ⟨u, ⟨⟨hxu.le, le_rfl⟩, hu⟩, hxu⟩
  exact ⟨y, hxy, hym, fun z hz hzm =>
    (hmin z ⟨⟨⟨hz.1.le, hz.2.le.trans hy.2⟩, hzm⟩, hz.1⟩).not_gt hz.2⟩

/-- **Long by marks is long by some length.** -/
theorem exists_hLong_of_mLong (P : D.IsIrreducible) (hr : IsProngBasis D r)
    (hw : IsProngBasis D.rotate w) : ∃ ε > 0, ∀ γ : G, MLong D γ → D.HLong γ ε := by
  obtain ⟨S, hS, -, hSl, hcover⟩ := exists_crossing_reps P hr hw
  obtain ⟨ε, hε, hεS⟩ : ∃ ε > 0, ∀ p ∈ S, ε ≤ p.2 := by
    rcases S.eq_empty_or_nonempty with rfl | hne
    · exact ⟨1, one_pos, fun p hp => hp.elim⟩
    obtain ⟨p, hp, hmin⟩ := exists_min_image S (fun p => p.2) hS hne
    exact ⟨p.2, (linked_spec P.noSaddle_rotate (hSl p hp)).1, hmin⟩
  refine ⟨ε, hε, fun γ ⟨l, m₀, m₁, a, hl, hm₀, hm₁, e₀, e₁, s₀, s₁, u₁, u₂, h1, h12, h2, hu₁,
    hu₂⟩ => ⟨l, a, m₀, m₁, ?_, hl.mono (subset_univ _), hm₀, hm₁, e₀, e₁, s₀, s₁⟩⟩
  obtain ⟨y, hy, hym, hno⟩ := exists_next P hr hw hl u₁
  have hyu : y ≤ u₂ := le_of_not_gt fun hlt => hno u₂ ⟨h12, hlt⟩ hu₂
  obtain ⟨p, hp, hpa, -⟩ := hcover (fun x => l (x + u₁)) (y - u₁) (linked_of_segment P hr hw
    (sub_pos.2 hy) (hl.comp_add_const u₁ (mapsTo_univ _ _)) (by simpa using hu₁)
    (by simpa using hym) (notMem_shortSet_of_leaf hl _) (notMem_shortSet_of_leaf hl _)
    fun x hx => hno _ ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  linarith [hεS p hp]

omit [SimplyConnectedSpace X] [LocallyPathConnectedSpace X] in
/-- The previous marked point. -/
theorem exists_prev (P : D.IsIrreducible) (hr : IsProngBasis D r) (hl : D.IsHSeg l univ)
    (hfin : ∀ a b, {v ∈ Icc a b | l v ∈ marked D}.Finite) (x : ℝ) :
    ∃ y < x, l y ∈ marked D ∧ ∀ z ∈ Ioo y x, l z ∉ marked D := by
  obtain ⟨R, hR, h⟩ := exists_twoMarked P hr
  obtain ⟨u, u', hu, hu', hu'x, hum, -⟩ := h l hl (x - R) x (by linarith)
  have hux : u < x := hu'.trans hu'x
  obtain ⟨y, ⟨⟨hy, hym⟩, hxy⟩, hmax⟩ := exists_max_image
    ({v ∈ Icc u x | l v ∈ marked D} ∩ Iio x) id ((hfin u x).subset inter_subset_left)
    ⟨u, ⟨⟨le_rfl, hux.le⟩, hum⟩, hux⟩
  exact ⟨y, hxy, hym, fun z hz hzm =>
    (hmax z ⟨⟨⟨hy.1.trans hz.1.le, hz.2.le⟩, hzm⟩, hz.2⟩).not_gt hz.1⟩

variable [ContinuousConstSMul G X]

/-- **The window of a turn.** If `γ` separates a leaf and is not long by marks, then both its
ends are between two vertical leaves in the first and in the last crossing of a window. -/
theorem exists_window (P : D.IsIrreducible) (hr : IsProngBasis D r)
    (hw : IsProngBasis D.rotate w) (hγ : ¬ IsOfFinOrder γ) (hl : D.IsHSeg l univ)
    (hsep : Separates γ (range l)) (hno : ¬ MLong D γ) :
    ∃ p mn mp h bn bp, D.IsHSeg p univ ∧ Separates γ (range p) ∧ IsWindow D p h ∧
      bn ∈ Ioo (h 0) (h 1) ∧ bp ∈ Ioo (h 3) (h 4) ∧ bn < 0 ∧ 0 < bp ∧
      D.IsVSeg mn univ ∧ mn 0 = p bn ∧ D.IsVSeg mp univ ∧ mp 0 = p bp ∧
      EndsBeside γ (range mn) (p 0) ∧ EndsBeside γ (range mp) (p 0) := by
  obtain ⟨R, -, hR⟩ := exists_twoMarked P hr
  obtain ⟨u, hu⟩ := exists_turn_of P hl hγ (TwoMarked D l) (hR l hl)
    (fun x x' ⟨u₁, u₂, h1, h2⟩ => ⟨u₁, h1, fun z hz => ⟨u₁, u₂, hz.2, h2⟩⟩)
    fun x x' m m' hm e hs hm' e' hs' ⟨u₁, u₂, h1, h12, h2, hu₁, hu₂⟩ => hno
      ⟨fun t => l (t + x), m, m', x' - x, hl.comp_add_const x (mapsTo_univ _ _), hm, hm',
        by simpa using e, by simpa using e', hs, hs', u₁ - x, u₂ - x, by linarith, by linarith,
        by linarith, by simpa using hu₁, by simpa using hu₂⟩
  set p : ℝ → X := fun t => l (t + u)
  have hp : D.IsHSeg p univ := hl.comp_add_const u (mapsTo_univ _ _)
  obtain ⟨h₀, hn₀, hm₀, hi₀⟩ := exists_prev P hr hp
    (fun a b => finite_marked_inter P hw (hp.mono (subset_univ _))) 0
  obtain ⟨h₁, hn₁, hm₁, hi₁⟩ := exists_next P hr hw hp h₀
  obtain ⟨h₂, hn₂, hm₂, hi₂⟩ := exists_next P hr hw hp h₁
  obtain ⟨h₃, hn₃, hm₃, hi₃⟩ := exists_next P hr hw hp h₂
  obtain ⟨h₄, hn₄, hm₄, hi₄⟩ := exists_next P hr hw hp h₃
  have h10 : (0 : ℝ) ≤ h₁ := le_of_not_gt fun hlt => hi₀ h₁ ⟨hn₁, hlt⟩ hm₁
  obtain ⟨bn, hbn, mn, hmn, emn⟩ := hp.exists_complete (show h₀ < min 0 h₁ from lt_min hn₀ hn₁)
    (subset_univ _)
  obtain ⟨bp, hbp, mp, hmp, emp⟩ := hp.exists_complete hn₄ (subset_univ _)
  have hbn0 : bn < 0 := hbn.2.trans_le (min_le_left _ _)
  have hp0 : p 0 = l u := by simp [p]
  refine ⟨p, mn, mp, ![h₀, h₁, h₂, h₃, h₄], bn, bp, hp, ?_, ⟨?_, ?_⟩,
    ⟨hbn.1, hbn.2.trans_le (min_le_right _ _)⟩, hbp, hbn0, by linarith [hbp.1], hmn, emn, hmp,
    emp, ?_, ?_⟩
  · rwa [show range p = range l from hp.range_eq hl ⟨p 0, ⟨0, rfl⟩, u, hp0.symm⟩]
  · intro i
    fin_cases i <;> assumption
  · intro i
    fin_cases i <;> first | exact ⟨hn₁, hi₁⟩ | exact ⟨hn₂, hi₂⟩ | exact ⟨hn₃, hi₃⟩ |
      exact ⟨hn₄, hi₄⟩
  · rw [hp0]
    exact hu (bn + u) mn hmn emn (Or.inl (by linarith))
  · rw [hp0]
    refine hu (bp + u) mp hmp emp (Or.inr ⟨by linarith [hbp.1], h₂ + u, h₃ + u, by linarith,
      by linarith, by linarith [hbp.1], hm₂, hm₃⟩)

end StandardForms.CurveGraph
