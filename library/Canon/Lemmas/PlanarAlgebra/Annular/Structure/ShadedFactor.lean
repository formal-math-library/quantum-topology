/-
A shaded diagram with a curve returning to the inner circle factors through a smaller boundary.
-/
import Canon.PlanarAlgebra.AnnularTL.Compose
import Canon.PlanarAlgebra.AnnularTL.Shaded
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Cap

/-!
# Factorisation of shaded diagrams

## Main results

* `AnnularTL.ShadedDiagram.exists_factor`: a shaded diagram not all of whose inner points are
  joined to the outer circle is, without erased circles, a composite through a boundary with fewer
  points.
* `AnnularTL.ShadedDiagram.exists_factor_singleLoop`: a shaded diagram from an empty boundary
  with a closed curve is a composite through the other empty boundary.
-/

namespace AnnularTL

namespace Diagram

variable {n p : ℕ}

/-- A diagram with its outer circle turned by `r` marked points. -/
def shiftOuter (r : ℤ) (D : Diagram n p) : Diagram n p :=
  (D.adjoint.shiftInner r).adjoint

/-- The curves of a diagram with turned outer circle. -/
theorem shiftOuter_arc (r : ℤ) (D : Diagram n p) (x : Boundary n p) :
    (D.shiftOuter r).arc x =
      Sum.map id (Point.shift (-r)) (D.arc (Sum.map id (Point.shift r) x)) := by
  rcases x with a | b
  · rcases h : D.arc (Sum.inl a) with c | c <;>
      simp [shiftOuter, adjoint, shiftInner, Boundary.shiftInner, h]
  · rcases h : D.arc (Sum.inr (b.shift r)) with c | c <;>
      simp [shiftOuter, adjoint, shiftInner, Boundary.shiftInner, h]

/-- Exposed inner gaps of a diagram with turned inner circle. -/
theorem innerGapExposed_shiftInner {D : Diagram n p} {c i : ℤ} :
    (D.shiftInner c).InnerGapExposed i ↔ D.InnerGapExposed (i + c) := by
  constructor
  · intro h a b hab hlt
    refine h (a.shift (-c)) (b.shift (-c)) ?_ ?_
    · show (D.arc (Sum.inl ((a.shift (-c)).shift c))).shiftInner (-c) = _
      rw [Point.shift_shift, neg_add_cancel, Point.shift_zero, hab]
      rfl
    · rw [Point.pos_shift, Point.pos_shift]
      omega
  · intro h a b hab hlt
    refine h (a.shift c) (b.shift c) ?_ ?_
    · have := congrArg (Boundary.shiftInner c) hab
      rw [show (D.shiftInner c).arc (Sum.inl a) =
        (D.arc (Sum.inl (a.shift c))).shiftInner (-c) from rfl,
        Boundary.shiftInner_shiftInner, neg_add_cancel, Boundary.shiftInner_zero] at this
      exact this
    · rw [Point.pos_shift, Point.pos_shift]
      omega

/-- Exposed outer gaps of a diagram with turned inner circle. -/
theorem outerGapExposed_shiftInner {D : Diagram n p} {c j : ℤ} :
    (D.shiftInner c).OuterGapExposed j ↔ D.OuterGapExposed j := by
  have key : ∀ a b, (D.shiftInner c).arc (Sum.inr a) = Sum.inr b ↔
      D.arc (Sum.inr a) = Sum.inr b := fun a b => by
    rcases h : D.arc (Sum.inr a) with u | u <;> simp [shiftInner, Boundary.shiftInner, h]
  simp only [OuterGapExposed, key]

/-- A through curve of a diagram with turned inner circle. -/
theorem shiftInner_arc_inl_eq_inr {D : Diagram n p} {c : ℤ} {a : Point n} {b : Point p} :
    (D.shiftInner c).arc (Sum.inl a) = Sum.inr b ↔ D.arc (Sum.inl (a.shift c)) = Sum.inr b := by
  rcases h : D.arc (Sum.inl (a.shift c)) with u | u <;>
    simp [shiftInner, Boundary.shiftInner, h]

end Diagram

namespace Gluing

variable {n p s : ℕ} (E : Diagram p s) (C : Diagram n p) (r : ℤ)

/-- A walk, seen on a turned middle circle. -/
theorem walk_shiftMiddle (k : ℕ) (z : Boundary n s ⊕ State p) :
    walk (E.shiftInner r) (C.shiftOuter r) k
        (Sum.map id (fun v => (v.1.shift (-r), v.2)) z) =
      Sum.map id (fun v => (v.1.shift (-r), v.2)) (walk E C k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rcases z with x | ⟨u, _ | _⟩
    · rw [Sum.map_inl, walk_inl, walk_inl]
      rfl
    all_goals
      rw [Sum.map_inr, walk_succ', walk_succ', ← ih]
      congr 1
    · rcases h : C.arc (Sum.inr u) with b | b <;>
        simp [step, Diagram.shiftOuter_arc, Point.shift_shift, Point.shift_zero, h]
    · rcases h : E.arc (Sum.inl u) with b | b <;>
        simp [step, Diagram.shiftInner, Boundary.shiftInner, Point.shift_shift, Point.shift_zero, h]

/-- A glued curve does not depend on how the middle circle is turned. -/
theorem arc_shiftMiddle (x : Boundary n s) :
    arc (E.shiftInner r) (C.shiftOuter r) x = arc E C x := by
  have hs : start (E.shiftInner r) (C.shiftOuter r) x =
      Sum.map id (fun v => (v.1.shift (-r), v.2)) (start E C x) := by
    rcases x with a | t
    · rcases h : C.arc (Sum.inl a) with b | b <;> simp [start, Diagram.shiftOuter_arc, h]
    · rcases h : E.arc (Sum.inr t) with b | b <;>
        simp [start, Diagram.shiftInner, Boundary.shiftInner, h]
  simp only [arc, hs, walk_shiftMiddle]
  rcases walk E C (2 * p) (start E C x) with y | y <;> rfl

/-- If every curve through a middle point leaves, no closed curve is formed. -/
theorem circles_eq_zero_of_isLeft
    (h : ∀ v, (walk E C (2 * p) (Sum.inr v)).isLeft) :
    contractibleCircles E C = 0 ∧ essentialCircles E C = 0 := by
  have hc : ∀ i, ¬ IsClosedAt E C i := fun i hi => by
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (h ((0, i), true))
    rw [IsClosedAt, hy] at hi
    exact absurd hi nofun
  constructor <;>
    exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => hc i hi.1)

end Gluing

namespace Diagram

variable {n p : ℕ}

/-- The gluing of the cap below the diagram without its last curve, with both inner circles and
the middle one turned, is that diagram with turned inner circle. -/
theorem comp_removeLast (E : Diagram (n + 2) p)
    (h : E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate 0)) (a r : ℤ) :
    ((E.removeLast h).shiftInner r).comp (((lastCap n).shiftOuter r).shiftInner a) =
        E.shiftInner a ∧
      ((E.removeLast h).shiftInner r).circles (((lastCap n).shiftOuter r).shiftInner a) = 0 := by
  have hw : ∀ v, (Gluing.walk ((E.removeLast h).shiftInner r) ((lastCap n).shiftOuter r) (2 * n)
      (Sum.inr v)).isLeft := by
    intro v
    obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 2 := ⟨2 * n - 2, by have := v.1.2.pos; omega⟩
    have e : (Sum.inr v : Boundary (n + 2) p ⊕ Gluing.State n) =
        Sum.map id (fun w => (w.1.shift (-r), w.2)) (Sum.inr (v.1.shift r, v.2)) := by
      simp [Point.shift_shift, Point.shift_zero]
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (E.isLeft_walk_two h (v.1.shift r, v.2))
    rw [e, Gluing.walk_shiftMiddle, hm, Gluing.walk_add, hy, Gluing.walk_inl]
    rfl
  obtain ⟨hc, he⟩ := Gluing.circles_eq_zero_of_isLeft _ _ hw
  obtain ⟨hc', he'⟩ := Gluing.circles_shiftInner ((E.removeLast h).shiftInner r)
    ((lastCap n).shiftOuter r) a
  refine ⟨Diagram.ext (funext fun x => ?_) ?_, hc'.trans hc⟩
  · show Gluing.arc _ _ x = _
    rw [Gluing.arc_shiftInner, Gluing.arc_shiftMiddle, arc_gluing_removeLast]
    rfl
  · show 0 + E.loops + Gluing.essentialCircles _ _ = E.loops
    rw [he', he, zero_add, add_zero]

end Diagram

namespace Diagram

variable {n p : ℕ}

section removeLast

variable (E : Diagram (n + 2) p)
  (h : E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate 0))

include h in
/-- The curve between the last two points of each period. -/
theorem arc_penultimate (q : ℤ) :
    E.arc (Sum.inl (Point.penultimate q)) = Sum.inl (Point.ultimate q) ∧
      E.arc (Sum.inl (Point.ultimate q)) = Sum.inl (Point.penultimate q) := by
  have hq : E.arc (Sum.inl (Point.penultimate q)) = Sum.inl (Point.ultimate q) := by
    have := E.arc_translate q (Sum.inl (Point.penultimate 0))
    rw [h] at this
    simpa [Boundary.translate, Point.translate, Point.penultimate, Point.ultimate] using this
  exact ⟨hq, by rw [← hq, E.arc_arc]⟩

/-- The curves without the last two inner points, as curves of the diagram. -/
theorem arc_addTwo_inl {u : Point n} {y : Boundary n p}
    (hu : (E.removeLast h).arc (Sum.inl u) = y) : E.arc (Sum.inl u.addTwo) = y.addTwo := by
  rw [← hu, addTwo_removeLast_arc]
  rfl

/-- Without curves between the circles after removing the last curve there are none before. -/
theorem isLeft_of_removeLast (hall : ∀ a, ((E.removeLast h).arc (Sum.inl a)).isLeft)
    (a : Point (n + 2)) : (E.arc (Sum.inl a)).isLeft := by
  rcases a.addTwo_cases with ⟨u, rfl⟩ | ha | ha
  · obtain ⟨w, hw⟩ := Sum.isLeft_iff.1 (hall u)
    rw [arc_addTwo_inl E h hw]
    rfl
  · rw [ha, (arc_penultimate E h _).1]
    rfl
  · rw [ha, (arc_penultimate E h _).2]
    rfl

/-- An exposed inner gap stays exposed when the last curve is put back. -/
theorem innerGapExposed_addTwo {u : Point n} (hu : (E.removeLast h).InnerGapExposed u.pos) :
    E.InnerGapExposed u.addTwo.pos := by
  intro a b hab hlt
  have hiff : ∀ v w : Point n, v.addTwo.pos < w.addTwo.pos ↔ v.pos < w.pos := fun v w => by
    simp [Point.pos_lt_pos_iff, Point.addTwo]
  have hnext : ∀ q, (Point.penultimate (n := n) q).pos + 1 = (Point.ultimate q).pos := fun q => by
    simp [Point.pos, Point.penultimate, Point.ultimate]; ring
  rcases a.addTwo_cases with ⟨a', rfl⟩ | ha | ha
  · rcases ha' : (E.removeLast h).arc (Sum.inl a') with b' | b' <;>
      rw [arc_addTwo_inl E h ha'] at hab
    · obtain rfl : b'.addTwo = b := Sum.inl.inj hab
      refine hu a' b' ha' ?_
      have h₂ := hiff a' u
      have h₃ := hiff b' u
      omega
    · exact absurd hab nofun
  · rw [ha] at hab hlt
    obtain rfl : b = Point.ultimate a.1 :=
      Sum.inl.inj (hab.symm.trans (arc_penultimate E h a.1).1)
    have := hnext a.1
    have he : u.addTwo = Point.ultimate a.1 := Point.pos_injective (by omega)
    have h₄ := congrArg (fun v => v.2.val) he
    simp [Point.addTwo, Point.ultimate] at h₄
    omega
  · rw [ha] at hab hlt
    obtain rfl : b = Point.penultimate a.1 :=
      Sum.inl.inj (hab.symm.trans (arc_penultimate E h a.1).2)
    have := hnext a.1
    omega

/-- An exposed outer gap stays exposed when the last inner curve is put back. -/
theorem outerGapExposed_of_removeLast {j : ℤ} (hj : (E.removeLast h).OuterGapExposed j) :
    E.OuterGapExposed j := by
  intro a b hab
  refine hj a b ?_
  have h₁ := E.addTwo_removeLast_arc h (Sum.inr a)
  rw [show E.arc (Boundary.addTwo (Sum.inr a)) = Sum.inr b from hab] at h₁
  exact Boundary.addTwo_injective h₁

end removeLast

/-- The inner interval in front of the point numbered `0` is exposed for two inner points joined
within each period. -/
theorem innerGapExposed_zero (E : Diagram (0 + 2) p)
    (h : E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate 0)) :
    E.InnerGapExposed 0 := by
  intro a b hab hlt
  rcases a.addTwo_cases with ⟨u, -⟩ | ha | ha
  · exact u.2.elim0
  · obtain rfl : b = Point.ultimate a.1 := Sum.inl.inj
      ((ha ▸ hab).symm.trans (arc_penultimate E h a.1).1)
    rw [ha] at hlt
    simp [Point.pos, Point.penultimate, Point.ultimate] at hlt
    omega
  · obtain rfl : b = Point.penultimate a.1 := Sum.inl.inj
      ((ha ▸ hab).symm.trans (arc_penultimate E h a.1).2)
    rw [ha] at hlt
    simp [Point.pos, Point.penultimate, Point.ultimate] at hlt
    omega

/-- A checkerboard shading agrees with shadings `g` and `g'` of the gaps on the two circles. -/
def Agrees (g g' : ℤ → Bool) (D : Diagram n p) : Prop :=
  (∀ a b, D.arc (Sum.inl a) = Sum.inr b → g a.pos = g' b.pos) ∧
    ((∀ a, (D.arc (Sum.inl a)).isLeft) → ∀ i j, D.InnerGapExposed i → D.OuterGapExposed j →
      (g i == g' j) = decide (D.loops % 2 = 0))

/-- Splitting a cap off a diagram whose shading alternates on the inner circle. -/
theorem exists_agrees_factor {g' : ℤ → Bool} (hn : Even n) (D : Diagram (n + 2) p)
    (hD : D.Agrees (fun i => decide (i % 2 ≠ 0)) g') {u : Point (n + 2)}
    (hu : D.arc (Sum.inl u) = Sum.inl (u.shift 1)) :
    ∃ (g : ℤ → Bool) (C : Diagram (n + 2) n) (E : Diagram n p),
      (0 < n → g = fun i => decide (i % 2 ≠ 0)) ∧ (n = 0 → ∃ s, g = fun _ => s) ∧
      C.Agrees (fun i => decide (i % 2 ≠ 0)) g ∧ E.Agrees g g' ∧
      E.comp C = D ∧ E.circles C = 0 := by
  obtain ⟨m, rfl⟩ := hn
  set c : ℤ := u.pos - (m + m : ℕ) with hcdef
  have h : (D.shiftInner c).arc (Sum.inl (Point.penultimate 0)) =
      Sum.inl (Point.ultimate 0) := by
    show (D.arc (Sum.inl ((Point.penultimate 0).shift c))).shiftInner (-c) = _
    rw [show (Point.penultimate (n := m + m) 0).shift c = u from Point.pos_injective
      (by rw [Point.pos_shift]; simp [Point.penultimate, Point.pos, hcdef]), hu]
    refine congrArg Sum.inl (Point.pos_injective ?_)
    rw [Point.pos_shift, Point.pos_shift]
    simp [Point.ultimate, Point.pos, hcdef]
    ring
  obtain ⟨hcomp, hcirc⟩ := (D.shiftInner c).comp_removeLast h (-c) (-c)
  rw [shiftInner_shiftInner, add_neg_cancel, shiftInner_zero] at hcomp
  have hpar : ∀ v : Point (m + m), v.addTwo.pos % 2 = v.pos % 2 := fun v => by
    rw [show v.addTwo.pos = v.pos + 2 * v.1 by simp [Point.addTwo, Point.pos]; ring]
    omega
  have hleft : ∀ hall : (∀ a, ((((D.shiftInner c).removeLast h).shiftInner (-c)).arc
      (Sum.inl a)).isLeft), ∀ a, (D.arc (Sum.inl a)).isLeft := by
    intro hall a
    rcases ha : D.arc (Sum.inl a) with b | b
    · rfl
    · have := isLeft_of_removeLast (D.shiftInner c) h (fun v => by
        rcases hv : ((D.shiftInner c).removeLast h).arc (Sum.inl v) with w | w
        · rfl
        · have h₁ := hall (v.shift c)
          rw [(shiftInner_arc_inl_eq_inr (b := w)).2 (by
            rw [Point.shift_shift, add_neg_cancel, Point.shift_zero, hv])] at h₁
          exact absurd h₁ nofun) (a.shift (-c))
      rw [(shiftInner_arc_inl_eq_inr (b := b)).2 (by
        rw [Point.shift_shift, neg_add_cancel, Point.shift_zero, ha])] at this
      exact absurd this nofun
  have hout : ∀ {j : ℤ}, (((D.shiftInner c).removeLast h).shiftInner (-c)).OuterGapExposed j →
      D.OuterGapExposed j := fun hj =>
    outerGapExposed_shiftInner.1 (outerGapExposed_of_removeLast _ h
      (outerGapExposed_shiftInner.1 hj))
  rcases Nat.eq_zero_or_pos (m + m) with h0 | hpos
  · refine ⟨fun _ => decide (c % 2 ≠ 0), _, _, fun hlt => absurd h0 hlt.ne', fun _ => ⟨_, rfl⟩,
      ?_, ?_, hcomp, hcirc⟩
    · refine ⟨fun a b => absurd b.2.pos (by omega), fun _ i j hi _ => ?_⟩
      rw [innerGapExposed_shiftInner] at hi
      have heven : (i + -c) % 2 = 0 := by
        by_contra hodd
        refine hi (Point.penultimate ((i + -c - 1) / 2)) (Point.ultimate ((i + -c - 1) / 2)) ?_ ?_
        · rw [shiftOuter_arc]
          simp [lastCap, Point.penultimate]
        · simp [Point.pos, Point.penultimate, Point.ultimate, show m = 0 by omega]
          omega
      show (decide (i % 2 ≠ 0) == decide (c % 2 ≠ 0)) = decide ((0 : ℕ) % 2 = 0)
      rw [decide_eq_true (show (0 : ℕ) % 2 = 0 from rfl), beq_iff_eq, decide_eq_decide]
      omega
    · refine ⟨fun a => absurd a.2.pos (by omega), fun hall i j _ hj => ?_⟩
      obtain rfl : m = 0 := by omega
      have hin := innerGapExposed_zero (D.shiftInner c) h
      rw [innerGapExposed_shiftInner, Int.zero_add] at hin
      exact hD.2 (hleft hall) c j hin (hout hj)
  refine ⟨fun i => decide (i % 2 ≠ 0), _, _, fun _ => rfl, fun h0 => absurd h0 hpos.ne',
    ?_, ?_, hcomp, hcirc⟩
  · refine ⟨fun a b hab => ?_, fun hall => ?_⟩
    · rw [shiftInner_arc_inl_eq_inr, shiftOuter_arc, Sum.map_inl, id_eq, neg_neg] at hab
      rcases (a.shift (-c)).addTwo_cases with ⟨v, hv⟩ | hv | hv
      · simp [hv, lastCap, Point.addTwo] at hab
        subst hab
        have h₁ := congrArg Point.pos hv
        have h₂ := hpar v
        rw [Point.pos_shift] at h₁
        simp only [decide_eq_decide, Point.pos_shift]
        omega
      · rw [hv] at hab
        simp [lastCap, Point.penultimate] at hab
      · rw [hv] at hab
        simp [lastCap, Point.ultimate] at hab
    · let v : Point (m + m) := (0, ⟨0, hpos⟩)
      have hi := hall (v.addTwo.shift c)
      rw [show ((((lastCap (m + m)).shiftOuter (-c)).shiftInner (-c)).arc
          (Sum.inl (v.addTwo.shift c))) = Sum.inr (v.shift c) by
        rw [shiftInner_arc_inl_eq_inr, shiftOuter_arc, Sum.map_inl, id_eq, neg_neg,
          Point.shift_shift, add_neg_cancel, Point.shift_zero]
        have hm : 0 < m + m := hpos
        simp [lastCap, v, Point.addTwo, hm]] at hi
      exact absurd hi nofun
  · refine ⟨fun v b hb => ?_, fun hall i j hi hj => ?_⟩
    · rw [shiftInner_arc_inl_eq_inr] at hb
      have h₁ := shiftInner_arc_inl_eq_inr.1 (arc_addTwo_inl (D.shiftInner c) h hb)
      refine Eq.trans ?_ (hD.1 _ _ h₁)
      have := hpar (v.shift (-c))
      simp only [decide_eq_decide, Point.pos_shift] at this ⊢
      omega
    · obtain ⟨v, hv⟩ : ∃ v : Point (m + m), v.pos = i + -c :=
        ⟨Point.shift (i + -c) (0, ⟨0, hpos⟩), by rw [Point.pos_shift]; simp [Point.pos]⟩
      rw [innerGapExposed_shiftInner, ← hv] at hi
      have hin := innerGapExposed_addTwo (D.shiftInner c) h hi
      rw [innerGapExposed_shiftInner] at hin
      beta_reduce
      rw [show (decide (i % 2 ≠ 0)) = decide ((v.addTwo.pos + c) % 2 ≠ 0) by
        have := hpar v
        rw [decide_eq_decide]
        omega]
      exact hD.2 (hleft hall) _ j hin (hout hj)

end Diagram

namespace ShadedDiagram

open ShadedObj

/-- A shaded diagram not all of whose inner points are joined to the outer circle is a composite,
without erased circles, through a boundary with fewer points. -/
theorem exists_factor {x y : ShadedObj} (D : ShadedDiagram x y)
    (h : D.1.throughCount ≠ x.size) :
    ∃ z, z.size < x.size ∧ ∃ (C : ShadedDiagram x z) (E : ShadedDiagram z y),
      E.1.comp C.1 = D.1 ∧ E.1.circles C.1 = 0 := by
  obtain ⟨u, hu⟩ := D.1.exists_arc_eq_shift_one_of_throughCount_ne h
  rcases x with s | ⟨_ | j, hk⟩
  · exact (u.2 : Fin 0).elim0
  · exact absurd hk (lt_irrefl 0)
  obtain ⟨g, C, E, hg, hg0, hC, hE, h₁, h₂⟩ :=
    Diagram.exists_agrees_factor (n := 2 * j) (even_two_mul j) D.1 D.2 hu
  rcases j with _ | i
  · obtain ⟨s, rfl⟩ := hg0 rfl
    exact ⟨.empty s, Nat.mul_lt_mul_of_pos_left Nat.one_pos Nat.two_pos, ⟨C, hC⟩, ⟨E, hE⟩, h₁, h₂⟩
  · obtain rfl := hg (Nat.mul_pos Nat.two_pos (Nat.succ_pos i))
    exact ⟨.marked ⟨i + 1, Nat.succ_pos _⟩, Nat.mul_lt_mul_of_pos_left (Nat.lt_succ_self _) Nat.two_pos,
      ⟨C, hC⟩, ⟨E, hE⟩, h₁, h₂⟩

/-- A shaded diagram from an empty boundary with a closed curve is one loop followed by the
diagram with one loop fewer. -/
theorem exists_factor_singleLoop {s : Bool} {y : ShadedObj} (D : ShadedDiagram (.empty s) y)
    (h : D.1.loops ≠ 0) :
    ∃ E : ShadedDiagram (.empty !s) y, E.1.loops + 1 = D.1.loops ∧
      E.1.comp (singleLoop s).1 = D.1 ∧ E.1.circles (singleLoop s).1 = 0 := by
  obtain ⟨e, he⟩ := Nat.exists_eq_succ_of_ne_zero h
  let E : Diagram 0 y.size :=
    { D.1 with loops := e, loops_eq_zero := fun a => a.2.elim0 }
  have hE : E.IsShaded (.empty !s) y := by
    refine ⟨fun a => a.2.elim0, fun hall i j hi hj => ?_⟩
    have := D.2.2 hall i j hi hj
    rw [he] at this
    change (s == y.gapShade j) = decide (e.succ % 2 = 0) at this
    show ((!s) == y.gapShade j) = decide (e % 2 = 0)
    generalize y.gapShade j = b at this ⊢
    cases s <;> cases b <;> simp [Nat.succ_mod_two_eq_zero_iff] at this ⊢ <;> omega
  refine ⟨⟨E, hE⟩, he.symm, Diagram.ext (funext fun x => ?_) ?_, rfl⟩
  · rcases x with a | t
    · exact a.2.elim0
    · show Gluing.arc E _ (Sum.inr t) = D.1.arc (Sum.inr t)
      rcases ht : D.1.arc (Sum.inr t) with a | t'
      · exact a.2.elim0
      · have hE' : E.arc (Sum.inr t) = Sum.inr t' := ht
        simp [Gluing.arc, Gluing.walk, Gluing.start, hE']
  · show 1 + e + 0 = D.1.loops
    omega

end ShadedDiagram

end AnnularTL
