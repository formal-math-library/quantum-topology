/-
Shaded annular diagrams are closed under composition, reflection and Dehn twists.
-/
import Canon.PlanarAlgebra.AnnularTL.Shaded
import Canon.Lemmas.PlanarAlgebra.Annular.Shading.Crossing

/-!
# Shaded diagrams form a category

A diagram is shaded exactly when the curves between the circles keep the shading on their left and
the crossing parity is the sum of the shadings of the two intervals in front of the points
numbered zero: a radial line between exposed intervals, or along a curve between the circles,
meets only the closed curves.

## Main results

* `AnnularTL.Diagram.isShaded_iff`: the criterion.
* `AnnularTL.Diagram.IsShaded.comp`, `IsShaded.adjoint`, `IsShaded.twist`.
-/

namespace AnnularTL

/-- A shading as a residue modulo two: `1` for shaded. -/
def shadeBit (b : Bool) : ZMod 2 := if b then 1 else 0

namespace ShadedObj

/-- The shading of an interval is that of the interval in front of the point zero, moved by the
number of the interval if the circle has points. -/
theorem shadeBit_gapShade (x : ShadedObj) (j : ℤ) :
    shadeBit (x.gapShade j) = shadeBit (x.gapShade 0) + if x.size = 0 then 0 else (j : ZMod 2) := by
  rcases x with s | k
  · simp [gapShade, size, weight]
  · have hk : ShadedObj.size (.marked k) ≠ 0 := by
      simp [size, weight]
    rw [if_neg hk]
    rcases Int.even_or_odd j with h | h
    · have h0 : j % 2 = 0 := Int.even_iff.1 h
      rw [(ZMod.intCast_eq_zero_iff_even).2 h]
      simp [gapShade, shadeBit, h0]
    · have h0 : j % 2 = 1 := Int.odd_iff.1 h
      rw [(ZMod.intCast_eq_one_iff_odd).2 h]
      simp [gapShade, shadeBit, h0]

/-- The number of points of an object is even. -/
theorem size_cast (x : ShadedObj) : ((x.size : ℤ) : ZMod 2) = 0 := by
  rw [ZMod.intCast_eq_zero_iff_even]
  exact ⟨(x.weight : ℤ), by simp [size]; ring⟩

end ShadedObj

namespace Diagram

variable {n p : ℕ}

/-- Summed over one period, the numbers of periods up to the interval in front of `i` add up to
`-i`. -/
theorem sum_sub_ediv (hn : 0 < n) (i : ℤ) :
    ∑ k : Fin n, ((k.val : ℤ) - i) / n = -i := by
  rw [Fin.sum_univ_eq_sum_range fun k => ((k : ℤ) - i) / n]
  have hstep : ∀ i : ℤ, ∑ k ∈ Finset.range n, ((k : ℤ) - (i + 1)) / n =
      ∑ k ∈ Finset.range n, ((k : ℤ) - i) / n - 1 := by
    intro i
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ _ m]
    have e : ((m : ℤ) - i) / ((m + 1 : ℕ) : ℤ) = (((0 : ℕ) : ℤ) - (i + 1)) / ((m + 1 : ℕ) : ℤ) + 1 := by
      rw [← Int.add_mul_ediv_right (((0 : ℕ) : ℤ) - (i + 1)) 1 (by positivity)]
      congr 1
      push_cast
      ring
    rw [e]
    have e2 : ∀ k : ℕ, ((k + 1 : ℕ) : ℤ) - (i + 1) = (k : ℤ) - i := fun k => by push_cast; ring
    simp only [e2]
    ring
  induction i using Int.induction_on with
  | zero =>
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [sub_zero]
    exact Int.ediv_eq_zero_of_lt (by positivity) (by exact_mod_cast Finset.mem_range.1 hk)
  | succ m ih => rw [hstep, ih]; ring
  | pred m ih =>
    have := hstep (-(m : ℤ) - 1)
    rw [show -(m : ℤ) - 1 + 1 = -m by ring, ih] at this
    omega

/-- A lifted point lies to the right of the inner cut `i` or of the outer cut `j`. -/
def RightOfCut (i j : ℤ) : Boundary n p → Prop
  | Sum.inl a => i ≤ a.pos
  | Sum.inr b => j ≤ b.pos

/-- The number of the period, counted from the cuts, in which a lifted point lies. -/
def cutPeriod (i j : ℤ) : Boundary n p → ℤ
  | Sum.inl a => (a.pos - i) / n
  | Sum.inr b => (b.pos - j) / p

/-- A lifted point lies `m` periods to the right of the cuts or more exactly when its translate
back by `m` periods lies to their right. -/
theorem le_cutPeriod_iff (i j m : ℤ) (v : Boundary n p) :
    m ≤ cutPeriod i j v ↔ RightOfCut i j (v.translate (-m)) := by
  rcases v with a | b
  · simp only [cutPeriod, RightOfCut, Boundary.translate, Sum.map_inl, Point.pos_translate]
    rw [Int.le_ediv_iff_mul_le (by exact_mod_cast Fin.pos a.2)]
    constructor <;> intro h <;> linarith
  · simp only [cutPeriod, RightOfCut, Boundary.translate, Sum.map_inr, Point.pos_translate]
    rw [Int.le_ediv_iff_mul_le (by exact_mod_cast Fin.pos b.2)]
    constructor <;> intro h <;> linarith

/-- A radial line from the inner interval `i` to the outer interval `j` that meets no curve with
two ends has, up to parity, as many crossings as the two intervals are away from zero. -/
theorem crossParity_of_uncut (D : Diagram n p) (i j : ℤ)
    (h : ∀ v, RightOfCut i j v → RightOfCut i j (D.arc v)) :
    Winding.crossParity (Winding.wind D) =
      (if n = 0 then 0 else (i : ZMod 2)) + if p = 0 then 0 else (j : ZMod 2) := by
  have hle : ∀ v, cutPeriod i j v ≤ cutPeriod i j (D.arc v) := fun v => by
    rw [le_cutPeriod_iff, ← D.arc_translate]
    exact h _ ((le_cutPeriod_iff i j _ v).1 le_rfl)
  have heq : ∀ v, cutPeriod i j (D.arc v) = cutPeriod i j v := fun v =>
    le_antisymm (by simpa [D.arc_arc] using hle (D.arc v)) (hle v)
  let φ : Fin n ⊕ Fin p → ℤ :=
    Sum.elim (fun k => ((k.val : ℤ) - i) / n) fun k => ((k.val : ℤ) - j) / p
  have hlift : ∀ q z, cutPeriod i j (Winding.lift q z : Boundary n p) = q + φ z := by
    intro q z
    rcases z with k | k <;>
    · show ((q * _ + (k.val : ℤ)) - _) / _ = _
      rw [add_sub_assoc, add_comm, Int.add_mul_ediv_right _ _ (by
        have := Fin.pos k; omega)]
      simp [φ, add_comm]
  have hzero : ∀ x, (Winding.wind D x).2 + φ (Winding.wind D x).1 - φ x = 0 := by
    intro x
    have h1 := heq (Winding.lift 0 x)
    rw [Winding.arc_lift, hlift, hlift] at h1
    omega
  have hg := Winding.crossParity_gauge (Winding.isPartial_wind D) φ
  have h0 : Winding.crossParity (fun x => ((Winding.wind D x).1,
      (Winding.wind D x).2 + φ (Winding.wind D x).1 - φ x)) = 0 := by
    simp [Winding.crossParity, hzero]
  rw [h0, Fintype.sum_sum_type] at hg
  simp only [φ, Sum.elim_inl, Sum.elim_inr] at hg
  have hn : (∑ k : Fin n, ((((k.val : ℤ) - i) / n : ℤ) : ZMod 2)) =
      if n = 0 then 0 else (i : ZMod 2) := by
    split_ifs with h0
    · subst h0; simp
    · rw [← Int.cast_sum, sum_sub_ediv (Nat.pos_of_ne_zero h0)]
      simp
  have hp : (∑ k : Fin p, ((((k.val : ℤ) - j) / p : ℤ) : ZMod 2)) =
      if p = 0 then 0 else (j : ZMod 2) := by
    split_ifs with h0
    · subst h0; simp
    · rw [← Int.cast_sum, sum_sub_ediv (Nat.pos_of_ne_zero h0)]
      simp
  rw [hn, hp] at hg
  exact CharTwo.add_eq_zero.1 hg.symm

/-- The radial line along a curve between the two circles meets no curve with two ends. -/
theorem rightOfCut_arc_of_through (D : Diagram n p) {a : Point n} {b : Point p}
    (hab : D.arc (Sum.inl a) = Sum.inr b) {v : Boundary n p}
    (hv : RightOfCut a.pos b.pos v) : RightOfCut a.pos b.pos (D.arc v) := by
  have hba : D.arc (Sum.inr b) = Sum.inl a := by rw [← hab, D.arc_arc]
  rcases hw : D.arc v with c | c <;> simp only [RightOfCut]
  · by_contra hlt
    have hw' : D.arc (Sum.inl c) = v := by rw [← hw, D.arc_arc]
    rcases v with d | d <;> simp only [RightOfCut] at hv
    · rcases eq_or_lt_of_le hv with he | hlt'
      · rw [← Point.pos_injective he, hab] at hw
        cases hw
      · exact D.noncrossing (Sum.inl c) (Sum.inl a) (by show c.pos < a.pos; omega)
          (by rw [hw']; exact hlt') (by rw [hw', hab]; exact trivial)
    · rcases eq_or_lt_of_le hv with he | hlt'
      · rw [← Point.pos_injective he, hba] at hw
        rw [Sum.inl.inj hw] at hlt
        exact hlt le_rfl
      · exact D.noncrossing (Sum.inl c) (Sum.inl a) (by show c.pos < a.pos; omega)
          (by rw [hw']; exact trivial) (by rw [hw', hab]; exact hlt')
  · by_contra hlt
    have hw' : D.arc (Sum.inr c) = v := by rw [← hw, D.arc_arc]
    rcases v with d | d <;> simp only [RightOfCut] at hv
    · rcases eq_or_lt_of_le hv with he | hlt'
      · rw [← Point.pos_injective he, hab] at hw
        rw [Sum.inr.inj hw] at hlt
        exact hlt le_rfl
      · exact D.noncrossing (Sum.inl a) (Sum.inl d) hlt' (by rw [hab]; exact trivial)
          (by rw [hw, hab]; show c.pos < b.pos; omega)
    · rcases eq_or_lt_of_le hv with he | hlt'
      · rw [← Point.pos_injective he, hba] at hw
        cases hw
      · exact D.noncrossing (Sum.inl a) (Sum.inr d) trivial (by rw [hab]; exact hlt')
          (by rw [hw, hab]; show c.pos < b.pos; omega)

/-- If no curve joins the circles, the radial line between two exposed intervals meets no curve
with two ends. -/
theorem rightOfCut_arc_of_exposed (D : Diagram n p) (hD : ∀ a, (D.arc (Sum.inl a)).isLeft)
    {i j : ℤ} (hi : D.InnerGapExposed i) (hj : D.OuterGapExposed j) {v : Boundary n p}
    (hv : RightOfCut i j v) : RightOfCut i j (D.arc v) := by
  rcases v with a | b <;> simp only [RightOfCut] at hv
  · obtain ⟨c, hc⟩ := Sum.isLeft_iff.1 (hD a)
    rw [hc]
    show i ≤ c.pos
    by_contra hlt
    exact hi c a (by rw [← hc, D.arc_arc]) ⟨by omega, hv⟩
  · rcases hb : D.arc (Sum.inr b) with c | c
    · have := hD c
      rw [← hb, D.arc_arc] at this
      simp at this
    · show j ≤ c.pos
      by_contra hlt
      exact hj c b (by rw [← hb, D.arc_arc]) ⟨by omega, hv⟩

/-- Some inner interval is exposed, if no curve joins the circles. -/
theorem exists_innerGapExposed (D : Diagram n p) (hD : ∀ a, (D.arc (Sum.inl a)).isLeft) :
    ∃ i, D.InnerGapExposed i := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, fun a => a.2.elim0⟩
  have hex : ∀ a, ∃ b, D.arc (Sum.inl a) = Sum.inl b := fun a => Sum.isLeft_iff.1 (hD a)
  choose f hf using hex
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  obtain ⟨k, -, hk⟩ := Finset.univ.exists_max_image
    (fun k : Fin n => |(f (0, k)).pos - Point.pos ((0, k) : Point n)|) Finset.univ_nonempty
  have hper : ∀ a, |(f a).pos - a.pos| = |(f (0, a.2)).pos - Point.pos ((0, a.2) : Point n)| := by
    intro a
    have h := D.arc_translate a.1 (Sum.inl (0, a.2))
    rw [hf] at h
    have e : (Boundary.translate a.1 (Sum.inl (0, a.2)) : Boundary n p) = Sum.inl a := by
      simp [Boundary.translate, Point.translate]
    rw [e, hf] at h
    have e2 : Point.translate a.1 ((0, a.2) : Point n) = a := by simp [Point.translate]
    rw [Sum.inl.inj h]
    conv_lhs => arg 1; arg 2; rw [← e2]
    simp [Point.pos_translate]
  have hinv : ∀ a, f (f a) = a := fun a => by
    have := D.arc_arc (Sum.inl a)
    rw [hf, hf] at this
    exact Sum.inl.inj this
  refine ⟨min (Point.pos ((0, k) : Point n)) (f (0, k)).pos, fun a b hab hlt => ?_⟩
  set x : Point n := (0, k)
  have hb : b = f a := Sum.inl.inj (hab.symm.trans (hf a))
  subst hb
  have hwide := (hper a).trans_le (hk a.2 (Finset.mem_univ _))
  obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y : Point n, min x.pos (f x).pos = y.pos ∧
      |(f y).pos - y.pos| = |(f x).pos - x.pos| ∧ y.pos ≤ (f y).pos := by
    rcases le_total x.pos (f x).pos with h | h
    · exact ⟨x, min_eq_left h, rfl, h⟩
    · exact ⟨f x, min_eq_right h, by rw [hinv, abs_sub_comm], by rwa [hinv]⟩
  rw [hy1] at hlt
  rw [← hy2] at hwide
  rcases eq_or_lt_of_le hlt.2 with he | hlt'
  · have := Point.pos_injective he
    rw [this, hinv] at hy3
    omega
  · have hb := D.between_arc (v := Sum.inl a) (u := Sum.inl y) hlt.1 (by rw [hab]; exact hlt')
    rw [hf, hab] at hb
    have hb' : a.pos < (f y).pos ∧ (f y).pos < (f a).pos := hb
    rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)] at hwide
    omega

/-- Some outer interval is exposed, if no curve joins the circles. -/
theorem exists_outerGapExposed (D : Diagram n p) (hD : ∀ a, (D.arc (Sum.inl a)).isLeft) :
    ∃ j, D.OuterGapExposed j := by
  obtain ⟨j, hj⟩ := D.adjoint.exists_innerGapExposed fun b => by
    rcases hb : D.arc (Sum.inr b) with a | c
    · have := hD a
      rw [← hb, D.arc_arc] at this
      simp at this
    · simp [adjoint, hb]
  exact ⟨j, fun a b hab => hj a b (by simp [adjoint, hab])⟩

/-- Two shadings are equal exactly when their residues sum to zero, and different when to one. -/
theorem beq_eq_decide_iff (a b : Bool) (l : ℕ) :
    ((a == b) = decide (l % 2 = 0)) ↔ shadeBit a + shadeBit b = (l : ZMod 2) := by
  rcases Nat.even_or_odd l with h | h
  · rw [(ZMod.natCast_eq_zero_iff_even).2 h, Nat.even_iff.1 h]
    cases a <;> cases b <;> decide
  · rw [(ZMod.natCast_eq_one_iff_odd).2 h, Nat.odd_iff.1 h]
    cases a <;> cases b <;> decide

/-- **The criterion for shadedness:** the curves between the circles keep the shading on their
left, and the crossing parity is the sum of the shadings in front of the points numbered zero. -/
theorem isShaded_iff {x y : ShadedObj} (D : Diagram x.size y.size) :
    D.IsShaded x y ↔ (∀ a b, D.arc (Sum.inl a) = Sum.inr b → x.gapShade a.pos = y.gapShade b.pos) ∧
      D.crossingParity = shadeBit (x.gapShade 0) + shadeBit (y.gapShade 0) := by
  refine and_congr_right fun hthrough => ?_
  by_cases hD : ∀ a, (D.arc (Sum.inl a)).isLeft
  · have key : ∀ i j, D.InnerGapExposed i → D.OuterGapExposed j →
        (((x.gapShade i == y.gapShade j) = decide (D.loops % 2 = 0)) ↔
          D.crossingParity = shadeBit (x.gapShade 0) + shadeBit (y.gapShade 0)) := by
      intro i j hi hj
      rw [beq_eq_decide_iff, x.shadeBit_gapShade i, y.shadeBit_gapShade j, crossingParity,
        crossParity_of_uncut D i j fun v => rightOfCut_arc_of_exposed D hD hi hj]
      generalize (if x.size = 0 then 0 else (i : ZMod 2)) = a
      generalize (if y.size = 0 then 0 else (j : ZMod 2)) = b
      generalize shadeBit (x.gapShade 0) = c
      generalize shadeBit (y.gapShade 0) = d
      generalize (D.loops : ZMod 2) = l
      revert a b c d l
      decide
    obtain ⟨i, hi⟩ := D.exists_innerGapExposed hD
    obtain ⟨j, hj⟩ := D.exists_outerGapExposed hD
    exact ⟨fun h => (key i j hi hj).1 (h hD i j hi hj), fun h _ i' j' hi' hj' =>
      (key i' j' hi' hj').2 h⟩
  · refine iff_of_true (fun h => absurd h hD) ?_
    obtain ⟨a, ha⟩ := not_forall.1 hD
    obtain ⟨b, hb⟩ : ∃ b, D.arc (Sum.inl a) = Sum.inr b := by
      rcases h : D.arc (Sum.inl a) with c | c
      · simp [h] at ha
      · exact ⟨c, rfl⟩
    have hg := congrArg shadeBit (hthrough a b hb)
    rw [x.shadeBit_gapShade a.pos, y.shadeBit_gapShade b.pos] at hg
    rw [crossingParity, D.loops_eq_zero a (by rw [hb]; rfl),
      crossParity_of_uncut D a.pos b.pos fun v => rightOfCut_arc_of_through D hb,
      Nat.cast_zero, zero_add]
    generalize (if x.size = 0 then 0 else (a.pos : ZMod 2)) = u at hg ⊢
    generalize (if y.size = 0 then 0 else (b.pos : ZMod 2)) = v at hg ⊢
    generalize shadeBit (x.gapShade 0) = c at hg ⊢
    generalize shadeBit (y.gapShade 0) = d at hg ⊢
    revert u v c d
    decide

/-- Along a curve that returns to a marked circle the shading changes. -/
theorem shadeBit_of_returns {x y : ShadedObj} (D : Diagram x.size y.size) {a b : Point x.size}
    (h : D.arc (Sum.inl a) = Sum.inl b) :
    shadeBit (x.gapShade b.pos) = shadeBit (x.gapShade a.pos) + 1 := by
  rcases Nat.eq_zero_or_pos x.size with h0 | h0
  · exact absurd (Fin.pos a.2) (by omega)
  rw [x.shadeBit_gapShade b.pos, x.shadeBit_gapShade a.pos, if_neg h0.ne', if_neg h0.ne',
    show b.pos = a.pos + (b.pos - a.pos) by ring, Int.cast_add,
    ZMod.intCast_eq_one_iff_odd.2 (D.odd_pos_sub h)]
  ring

/-- The shading on the left of a glued curve, read at a middle state. -/
def stateShade (y : ShadedObj) (u : Gluing.State y.size) : ZMod 2 :=
  shadeBit (y.gapShade u.1.pos) + if u.2 then 0 else 1

/-- **The composite of shaded diagrams is shaded.** -/
theorem IsShaded.comp {x y z : ShadedObj} {E : Diagram y.size z.size}
    {D : Diagram x.size y.size} (hE : E.IsShaded y z) (hD : D.IsShaded x y) :
    IsShaded x z (E.comp D) := by
  have hD' := (isShaded_iff D).1 hD
  have hE' := (isShaded_iff E).1 hE
  refine (isShaded_iff _).2 ⟨fun a t h => ?_, ?_⟩
  · have key : ∀ k, Sum.elim
        (fun v => ∀ t, v = Sum.inr t → shadeBit (z.gapShade t.pos) = shadeBit (x.gapShade a.pos))
        (fun u => stateShade y u = shadeBit (x.gapShade a.pos))
        (Gluing.walk E D k (Gluing.start E D (Sum.inl a))) := by
      intro k
      induction k with
      | zero =>
        rcases hb : D.arc (Sum.inl a) with b | b
        · simp [Gluing.walk_zero, Gluing.start, hb]
        · simp [Gluing.walk_zero, Gluing.start, hb, stateShade, hD'.1 a b hb]
      | succ k ih =>
        rw [Gluing.walk_succ]
        rcases hw : Gluing.walk E D k (Gluing.start E D (Sum.inl a)) with v | ⟨v, sd⟩ <;>
          rw [hw] at ih <;> simp only [Sum.elim_inl, Sum.elim_inr] at ih ⊢
        · exact ih
        · rcases sd with _ | _
          · rcases hv : D.arc (Sum.inr v) with b | w
            · simp [Gluing.step, hv]
            · have := shadeBit_of_returns D.adjoint (a := v) (b := w) (by simp [adjoint, hv])
              simp only [Gluing.step, hv, Sum.elim_inr, stateShade] at ih ⊢
              rw [this]
              simpa using ih
          · rcases hv : E.arc (Sum.inl v) with w | t
            · have := shadeBit_of_returns E (a := v) (b := w) hv
              simp only [Gluing.step, hv, Sum.elim_inr, stateShade] at ih ⊢
              rw [this]
              simpa [add_assoc, CharTwo.add_self_eq_zero] using ih
            · simp only [Gluing.step, hv, Sum.elim_inl, stateShade] at ih ⊢
              intro t' ht'
              cases ht'
              rw [← hE'.1 v t hv]
              simpa using ih
    have hfin := key (2 * y.size)
    rw [Gluing.walk_start] at hfin
    have := hfin t h
    revert this
    cases x.gapShade a.pos <;> cases z.gapShade t.pos <;> decide
  · rw [crossingParity_comp, hD'.2, hE'.2]
    generalize shadeBit (x.gapShade 0) = a
    generalize shadeBit (y.gapShade 0) = b
    generalize shadeBit (z.gapShade 0) = c
    revert a b c
    decide

/-- **The reflection of a shaded diagram is shaded.** -/
theorem IsShaded.adjoint {x y : ShadedObj} {D : Diagram x.size y.size} (hD : D.IsShaded x y) :
    IsShaded y x D.adjoint := by
  have hD' := (isShaded_iff D).1 hD
  refine (isShaded_iff _).2 ⟨fun b a h => ?_, by rw [crossingParity_adjoint, hD'.2, add_comm]⟩
  refine (hD'.1 a b ?_).symm
  have h' : (D.arc (Sum.inr b)).swap = Sum.inr a := h
  rcases hb : D.arc (Sum.inr b) with c | c <;> rw [hb] at h'
  · obtain rfl : c = a := Sum.inr.inj h'
    rw [← hb, D.arc_arc]
  · cases h'

/-- **A Dehn twist of a shaded diagram is shaded.** -/
theorem IsShaded.twist {x y : ShadedObj} {D : Diagram x.size y.size} (hD : D.IsShaded x y)
    (c : ℤ) : IsShaded x y (D.twist c) := by
  have hD' := (isShaded_iff D).1 hD
  refine (isShaded_iff _).2 ⟨fun a b h => ?_, ?_⟩
  · have h' : (D.arc (Sum.inl (a.shift (c * x.size)))).shiftInner (-(c * x.size)) = Sum.inr b := h
    have hb : D.arc (Sum.inl (a.shift (c * x.size))) = Sum.inr b := by
      rcases hw : D.arc (Sum.inl (a.shift (c * x.size))) with v | v <;> rw [hw] at h'
      · exact absurd h' nofun
      · exact h'
    rw [← hD'.1 _ b hb, Point.pos_shift]
    rcases x with s | k
    · rfl
    · simp [ShadedObj.gapShade, ShadedObj.size, Int.add_emod, Int.mul_emod]
  · rw [crossingParity_twist, hD'.2, Int.cast_mul, x.size_cast, mul_zero, add_zero]

end Diagram

end AnnularTL
