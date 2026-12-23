/-
A diagram with a short curve on the inner circle is a cap followed by a smaller diagram.
-/
import Canon.Lemmas.PlanarAlgebra.Annular.Gluing
import Canon.Lemmas.PlanarAlgebra.Annular.Structure.Basic

/-!
# Splitting off a cap

A diagram from `n + 2` points with a curve between neighbouring inner points is the gluing of a
cap from `n + 2` to `n` points and the diagram with that curve removed, and the gluing makes no
closed curve.

## Main results

* `AnnularTL.Diagram.arc_gluing_removeLast`: the statement when the curve joins the last two
  points of the fundamental period.
* `AnnularTL.Diagram.exists_cap_factorisation`: the general statement.
-/

namespace AnnularTL

namespace Point

variable {n : ℕ}

/-- A lifted point among `n` as one of the first `n` among `n + 2` in the same period. -/
def addTwo (x : Point n) : Point (n + 2) :=
  (x.1, x.2.castAdd 2)

/-- The lift in period `q` of the last but one of `n + 2` points. -/
def penultimate (q : ℤ) : Point (n + 2) :=
  (q, ⟨n, by omega⟩)

/-- The lift in period `q` of the last of `n + 2` points. -/
def ultimate (q : ℤ) : Point (n + 2) :=
  (q, ⟨n + 1, by omega⟩)

/-- A point among `n + 2` is one of the first `n` or one of the last two. -/
theorem addTwo_cases (x : Point (n + 2)) :
    (∃ y : Point n, x = y.addTwo) ∨ x = penultimate x.1 ∨ x = ultimate x.1 := by
  obtain ⟨q, i⟩ := x
  by_cases h : i.val < n
  · exact Or.inl ⟨(q, ⟨i, h⟩), rfl⟩
  · rcases (show i.val = n ∨ i.val = n + 1 by omega) with h' | h'
    · exact Or.inr (Or.inl (Prod.ext rfl (Fin.ext h')))
    · exact Or.inr (Or.inr (Prod.ext rfl (Fin.ext h')))

end Point

namespace Boundary

variable {n p : ℕ}

/-- A boundary point of a diagram from `n` points among those of one from `n + 2`. -/
def addTwo : Boundary n p → Boundary (n + 2) p :=
  Sum.map Point.addTwo id

/-- Adding two inner points renumbers without repetition. -/
theorem addTwo_injective : Function.Injective (addTwo (n := n) (p := p)) := by
  refine Function.Injective.sumMap (fun x y h => ?_) Function.injective_id
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  exact Prod.ext h₁ (Fin.castAdd_injective _ _ h₂)

/-- Translations commute with adding two inner points. -/
theorem translate_addTwo (c : ℤ) (x : Boundary n p) :
    translate c x.addTwo = (translate c x).addTwo := by
  rcases x with x | x <;> rfl

/-- Adding two inner points keeps the order of the boundary points. -/
theorem before_addTwo {x y : Boundary n p} : Before x.addTwo y.addTwo ↔ Before x y := by
  rcases x with x | x <;> rcases y with y | y <;>
    simp [Before, addTwo, Point.addTwo, Point.pos_lt_pos_iff]

/-- The boundary point among those of a diagram from `n` points, for those that have one. -/
def dropTwo (x₀ : Boundary n p) : Boundary (n + 2) p → Boundary n p
  | Sum.inl (q, i) => if h : i.val < n then Sum.inl (q, ⟨i, h⟩) else x₀
  | Sum.inr y => Sum.inr y

/-- Dropping the two added points undoes adding them. -/
theorem dropTwo_addTwo (x₀ x : Boundary n p) : dropTwo x₀ x.addTwo = x := by
  rcases x with x | x
  · simp [addTwo, Point.addTwo, dropTwo]
  · rfl

end Boundary

namespace Diagram

variable {n p : ℕ}

/-- Turning the inner circle twice is turning it once by the sum. -/
theorem shiftInner_shiftInner (a b : ℤ) (D : Diagram n p) :
    (D.shiftInner a).shiftInner b = D.shiftInner (a + b) := by
  ext x
  · show ((D.arc ((x.shiftInner b).shiftInner a)).shiftInner (-a)).shiftInner (-b) = _
    rw [Boundary.shiftInner_shiftInner, Boundary.shiftInner_shiftInner, ← neg_add, add_comm b a]
    rfl
  · rfl

/-- Turning the inner circle by nothing changes nothing. -/
theorem shiftInner_zero (D : Diagram n p) : D.shiftInner 0 = D := by
  ext x
  · show (D.arc (x.shiftInner 0)).shiftInner (-0) = _
    rw [neg_zero, Boundary.shiftInner_zero, Boundary.shiftInner_zero]
  · rfl

/-- The diagram from `n + 2` to `n` points with a curve between the last two inner points and
radial curves at the others. -/
def lastCap (n : ℕ) : Diagram (n + 2) n where
  arc
    | Sum.inl (q, i) =>
      if h : i.val < n then Sum.inr (q, ⟨i, h⟩)
      else if i.val = n then Sum.inl (Point.ultimate q) else Sum.inl (Point.penultimate q)
    | Sum.inr y => Sum.inl y.addTwo
  arc_arc x := by
    rcases x with ⟨q, i⟩ | y
    · by_cases h : i.val < n
      · simp [h, Point.addTwo]
      · rcases (show i.val = n ∨ i.val = n + 1 by omega) with h' | h'
        · have e : i = ⟨n, by omega⟩ := Fin.ext h'
          simp [e, Point.ultimate, Point.penultimate]
        · have e : i = ⟨n + 1, by omega⟩ := Fin.ext h'
          simp [e, Point.ultimate, Point.penultimate]
    · simp [Point.addTwo]
  arc_ne x := by
    rcases x with ⟨q, i⟩ | y
    · by_cases h : i.val < n
      · simp [h]
      · rcases (show i.val = n ∨ i.val = n + 1 by omega) with h' | h' <;>
          simp [h', Point.ultimate, Point.penultimate, Fin.ext_iff]
    · exact nofun
  arc_translate c x := by
    rcases x with ⟨q, i⟩ | y
    · by_cases h : i.val < n
      · simp [h, Boundary.translate, Point.translate]
      · by_cases h' : i.val = n <;>
          simp [h', h, Boundary.translate, Point.translate, Point.ultimate, Point.penultimate]
    · rfl
  noncrossing x y := by
    rcases x with ⟨q, i⟩ | ⟨q, i⟩ <;> rcases y with ⟨r, j⟩ | ⟨r, j⟩ <;> dsimp only <;>
      (try split_ifs) <;>
      simp [Boundary.Before, Point.pos_lt_pos_iff, Point.addTwo, Point.ultimate,
        Point.penultimate] <;>
      omega
  loops := 0
  loops_eq_zero _ _ := rfl

variable (E : Diagram (n + 2) p)
  (h : E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate 0))

include h in
/-- The curves at the first `n` inner points and at the outer ones avoid the last two inner
points. -/
theorem exists_addTwo_eq_arc (x : Boundary n p) : ∃ y, Boundary.addTwo y = E.arc x.addTwo := by
  have hq : ∀ q, E.arc (Sum.inl (Point.penultimate q)) = Sum.inl (Point.ultimate q) := by
    intro q
    have := E.arc_translate q (Sum.inl (Point.penultimate 0))
    rw [h] at this
    simpa [Boundary.translate, Point.translate, Point.penultimate, Point.ultimate] using this
  rcases hx : E.arc x.addTwo with z | z
  · rcases z.addTwo_cases with ⟨y, rfl⟩ | hz | hz
    · exact ⟨Sum.inl y, rfl⟩
    all_goals
      exfalso
      have := congrArg E.arc hx
      rw [E.arc_arc, hz] at this
    · rw [hq] at this
      rcases x with ⟨q, i⟩ | y
      · have h1 := congrArg Fin.val (Prod.ext_iff.1 (Sum.inl.inj this)).2
        simp [Point.ultimate, Point.addTwo] at h1
        omega
      · exact absurd this nofun
    · have h2 := congrArg E.arc (hq z.1)
      rw [E.arc_arc] at h2
      rw [← h2] at this
      rcases x with ⟨q, i⟩ | y
      · have h1 := congrArg Fin.val (Prod.ext_iff.1 (Sum.inl.inj this)).2
        simp [Point.penultimate, Point.addTwo] at h1
        omega
      · exact absurd this nofun
  · exact ⟨Sum.inr z, rfl⟩

/-- The diagram with the curve between the last two inner points, and these points, removed. -/
def removeLast : Diagram n p where
  arc x := Boundary.dropTwo x (E.arc x.addTwo)
  arc_arc x := by
    obtain ⟨y, hy⟩ := E.exists_addTwo_eq_arc h x
    rw [← hy, Boundary.dropTwo_addTwo, hy, E.arc_arc, Boundary.dropTwo_addTwo]
  arc_ne x hx := by
    obtain ⟨y, hy⟩ := E.exists_addTwo_eq_arc h x
    rw [← hy, Boundary.dropTwo_addTwo] at hx
    rw [hx] at hy
    exact E.arc_ne _ hy.symm
  arc_translate c x := by
    obtain ⟨y, hy⟩ := E.exists_addTwo_eq_arc h x
    rw [← Boundary.translate_addTwo, E.arc_translate, ← hy, Boundary.translate_addTwo,
      Boundary.dropTwo_addTwo, Boundary.dropTwo_addTwo]
  noncrossing x y h₁ h₂ h₃ := by
    obtain ⟨x', hx⟩ := E.exists_addTwo_eq_arc h x
    obtain ⟨y', hy⟩ := E.exists_addTwo_eq_arc h y
    rw [← hx, Boundary.dropTwo_addTwo] at h₂ h₃
    rw [← hy, Boundary.dropTwo_addTwo] at h₃
    refine E.noncrossing x.addTwo y.addTwo (Boundary.before_addTwo.2 h₁) ?_ ?_
    · rw [← hx]
      exact Boundary.before_addTwo.2 h₂
    · rw [← hx, ← hy]
      exact Boundary.before_addTwo.2 h₃
  loops := E.loops
  loops_eq_zero x hx := by
    refine E.loops_eq_zero x.addTwo ?_
    obtain ⟨y, hy⟩ := E.exists_addTwo_eq_arc h (Sum.inl x)
    rw [← hy, Boundary.dropTwo_addTwo] at hx
    obtain ⟨t, rfl⟩ := Sum.isRight_iff.1 hx
    show (E.arc (Boundary.addTwo (Sum.inl x))).isRight
    rw [← hy]
    rfl

/-- The curves of the diagram without the last two inner points are those of the diagram. -/
theorem addTwo_removeLast_arc (x : Boundary n p) :
    ((E.removeLast h).arc x).addTwo = E.arc x.addTwo := by
  obtain ⟨y, hy⟩ := E.exists_addTwo_eq_arc h x
  show (Boundary.dropTwo x (E.arc x.addTwo)).addTwo = _
  rw [← hy, Boundary.dropTwo_addTwo]

end Diagram

namespace Gluing

variable {n p s : ℕ} (E : Diagram p s) (C : Diagram n p)

/-- One step of a walk taken first. -/
theorem walk_succ' (k : ℕ) (v : State p) :
    walk E C (k + 1) (Sum.inr v) = walk E C k (step E C v) :=
  rfl

variable (a : ℤ)

/-- The next stop, seen on a turned inner circle. -/
theorem step_shiftInner (v : State p) :
    step E (C.shiftInner a) v = Sum.map (Boundary.shiftInner (-a)) id (step E C v) := by
  rcases v with ⟨u, _ | _⟩
  · rcases hb : C.arc (Sum.inr u) with b | b <;>
      simp [step, Diagram.shiftInner, Boundary.shiftInner, hb]
  · rcases hb : E.arc (Sum.inl u) with b | b <;> simp [step, Boundary.shiftInner, hb]

/-- The first stop, seen on a turned inner circle. -/
theorem start_shiftInner (x : Boundary n s) :
    start E (C.shiftInner a) x =
      Sum.map (Boundary.shiftInner (-a)) id (start E C (x.shiftInner a)) := by
  rcases x with b | t
  · rcases hb : C.arc (Sum.inl (b.shift a)) with b' | b' <;>
      simp [start, Diagram.shiftInner, Boundary.shiftInner, hb]
  · rcases hb : E.arc (Sum.inr t) with b | b <;> simp [start, Boundary.shiftInner, hb]

/-- A walk, seen on a turned inner circle. -/
theorem walk_shiftInner (k : ℕ) (z : Boundary n s ⊕ State p) :
    walk E (C.shiftInner a) k (Sum.map (Boundary.shiftInner (-a)) id z) =
      Sum.map (Boundary.shiftInner (-a)) id (walk E C k z) := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rcases z with x | v
    · rw [Sum.map_inl, walk_inl, walk_inl, Sum.map_inl]
    · rw [Sum.map_inr, walk_succ', walk_succ', ← ih, id_eq, step_shiftInner]

/-- A glued curve, seen on a turned inner circle. -/
theorem arc_shiftInner (x : Boundary n s) :
    arc E (C.shiftInner a) x = (arc E C (x.shiftInner a)).shiftInner (-a) := by
  simp only [arc, start_shiftInner, walk_shiftInner]
  rcases walk E C (2 * p) (start E C (x.shiftInner a)) with y | y
  · rfl
  · show x = (x.shiftInner a).shiftInner (-a)
    rw [Boundary.shiftInner_shiftInner, add_neg_cancel, Boundary.shiftInner_zero]

/-- The closed curves made by a gluing do not change when the inner circle turns. -/
theorem circles_shiftInner :
    contractibleCircles E (C.shiftInner a) = contractibleCircles E C ∧
      essentialCircles E (C.shiftInner a) = essentialCircles E C := by
  have hw : ∀ k v, walk E (C.shiftInner a) k (Sum.inr v) =
      Sum.map (Boundary.shiftInner (-a)) id (walk E C k (Sum.inr v)) :=
    fun k v => walk_shiftInner E C a k (Sum.inr v)
  have hc : ∀ i, IsClosedAt E (C.shiftInner a) i ↔ IsClosedAt E C i := fun i => by
    simp only [IsClosedAt, hw, Sum.isRight_map]
  have hr : ∀ i, ReturnsAt E (C.shiftInner a) i ↔ ReturnsAt E C i := fun i => by
    simp only [ReturnsAt, hw]
    refine exists_congr fun k => ?_
    rcases walk E C (k + 1) (Sum.inr ((0, i), true)) with y | y <;> simp
  have hf : ∀ i, IsFirstAt E (C.shiftInner a) i ↔ IsFirstAt E C i := fun i => by
    simp only [IsFirstAt, hw]
    refine forall_congr' fun k => ?_
    rcases walk E C k (Sum.inr ((0, i), true)) with y | y <;> simp
  constructor <;>
    refine congrArg Finset.card (Finset.filter_congr fun i _ => ?_) <;> rw [hc, hr, hf]

end Gluing

namespace Diagram

variable {n p : ℕ} (E : Diagram (n + 2) p)
  (h : E.arc (Sum.inl (Point.penultimate 0)) = Sum.inl (Point.ultimate 0))

/-- A curve through a middle point of the gluing leaves after two steps. -/
theorem isLeft_walk_two (v : Gluing.State n) :
    (Gluing.walk (E.removeLast h) (lastCap n) 2 (Sum.inr v)).isLeft := by
  rcases v with ⟨u, _ | _⟩
  · rfl
  · rw [Gluing.walk_succ']
    rcases hu : (E.removeLast h).arc (Sum.inl u) with y | y <;>
      simp [Gluing.step, hu, Gluing.walk, lastCap]

/-- Gluing the cap under the diagram with its last inner curve removed gives the diagram. -/
theorem arc_gluing_removeLast (x : Boundary (n + 2) p) :
    Gluing.arc (E.removeLast h) (lastCap n) x = E.arc x := by
  have key : ∀ y : Boundary n p, Sum.elim id (fun _ => y.addTwo)
      (Gluing.walk (E.removeLast h) (lastCap n) (2 * n)
        (Gluing.start (E.removeLast h) (lastCap n) y.addTwo)) = E.arc y.addTwo := by
    intro y
    rw [← E.addTwo_removeLast_arc h y]
    rcases y with ⟨q, i⟩ | t
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.pos; omega⟩
      rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
      have hi : i.val ≤ m := Nat.lt_succ_iff.1 i.isLt
      rcases hy : (E.removeLast h).arc (Sum.inl (q, i)) with y' | y' <;>
        simp [Gluing.start, Boundary.addTwo, Point.addTwo, lastCap, Gluing.walk_succ',
          Gluing.step, hy, hi, Gluing.walk_inl]
    · rcases hy : (E.removeLast h).arc (Sum.inr t) with y' | y'
      · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := y'.2.pos; omega⟩
        rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring]
        simp [Gluing.start, Boundary.addTwo, Point.addTwo, lastCap, Gluing.walk_succ',
          Gluing.step, hy, Gluing.walk_inl]
      · simp [Gluing.start, Boundary.addTwo, hy, Gluing.walk_inl]
  have hq : ∀ q, E.arc (Sum.inl (Point.penultimate q)) = Sum.inl (Point.ultimate q) := by
    intro q
    have := E.arc_translate q (Sum.inl (Point.penultimate 0))
    rw [h] at this
    simpa [Boundary.translate, Point.translate, Point.penultimate, Point.ultimate] using this
  rcases x with z | z
  · rcases z.addTwo_cases with ⟨y, rfl⟩ | hz | hz
    · exact key (Sum.inl y)
    · rw [hz, hq]
      simp [Gluing.arc, Gluing.start, lastCap, Point.penultimate, Gluing.walk_inl]
    · rw [hz]
      have := congrArg E.arc (hq z.1)
      rw [E.arc_arc] at this
      rw [← this]
      simp [Gluing.arc, Gluing.start, lastCap, Point.ultimate, Gluing.walk_inl]
  · exact key (Sum.inr z)

/-- The gluing of the cap makes no closed curve. -/
theorem circles_gluing_removeLast :
    Gluing.contractibleCircles (E.removeLast h) (lastCap n) = 0 ∧
      Gluing.essentialCircles (E.removeLast h) (lastCap n) = 0 := by
  have hc : ∀ i, ¬ Gluing.IsClosedAt (E.removeLast h) (lastCap n) i := by
    intro i hi
    obtain ⟨m, hm⟩ : ∃ m, 2 * n = m + 2 := ⟨2 * n - 2, by have := i.pos; omega⟩
    obtain ⟨y, hy⟩ := Sum.isLeft_iff.1 (E.isLeft_walk_two h ((0, i), true))
    rw [Gluing.IsClosedAt, hm] at hi
    have e : Gluing.walk (E.removeLast h) (lastCap n) (m + 2) (Sum.inr ((0, i), true)) =
        Gluing.walk (E.removeLast h) (lastCap n) m
          (Gluing.walk (E.removeLast h) (lastCap n) 2 (Sum.inr ((0, i), true))) :=
      Function.iterate_add_apply _ m 2 _
    rw [e, hy, Gluing.walk_inl] at hi
    exact absurd hi nofun
  constructor <;>
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i _ hi => hc i hi.1)

/-- A diagram with a curve between neighbouring inner points is the gluing, without closed
curves, of a turned cap and the diagram with that curve removed. -/
theorem exists_cap_factorisation (D : Diagram (n + 2) p) {u : Point (n + 2)}
    (hu : D.arc (Sum.inl u) = Sum.inl (u.shift 1)) :
    ∃ (a : ℤ) (E : Diagram n p), (∀ x, Gluing.arc E ((lastCap n).shiftInner a) x = D.arc x) ∧
      Gluing.contractibleCircles E ((lastCap n).shiftInner a) = 0 ∧
      Gluing.essentialCircles E ((lastCap n).shiftInner a) = 0 ∧
      ((lastCap n).shiftInner a).loops = 0 ∧ E.loops = D.loops := by
  set c : ℤ := u.pos - n with hcdef
  have h₀ : (Point.penultimate (n := n) 0).shift c = u :=
    Point.pos_injective (by rw [Point.pos_shift]; simp [Point.penultimate, Point.pos, hcdef])
  have h₁ : (u.shift 1).shift (-c) = Point.ultimate 0 := Point.pos_injective (by
    rw [Point.pos_shift, Point.pos_shift]; simp [Point.ultimate, Point.pos, hcdef]; ring)
  have hE : (D.shiftInner c).arc (Sum.inl (Point.penultimate 0)) =
      Sum.inl (Point.ultimate 0) := by
    show (D.arc (Sum.inl ((Point.penultimate 0).shift c))).shiftInner (-c) = _
    rw [h₀, hu]
    exact congrArg Sum.inl h₁
  refine ⟨-c, (D.shiftInner c).removeLast hE, fun x => ?_, ?_, ?_, rfl, rfl⟩
  · rw [Gluing.arc_shiftInner, arc_gluing_removeLast]
    show (((D.shiftInner c).shiftInner (-c)).arc x) = D.arc x
    rw [shiftInner_shiftInner, add_neg_cancel, shiftInner_zero]
  · rw [(Gluing.circles_shiftInner _ _ _).1]
    exact (circles_gluing_removeLast _ hE).1
  · rw [(Gluing.circles_shiftInner _ _ _).2]
    exact (circles_gluing_removeLast _ hE).2

end Diagram

end AnnularTL
