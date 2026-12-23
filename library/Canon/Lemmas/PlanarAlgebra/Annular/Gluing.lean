/-
Gluing two annular diagrams gives an annular diagram: the traced curves form a pairing without
crossings, and a curve between the two circles excludes closed curves around the hole.
-/
import Canon.PlanarAlgebra.AnnularTL.Gluing
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Ring.Parity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Gluing annular diagrams

The curve through a boundary point `x` of the glued annulus reaches the boundary within `2 * p`
steps. Its middle points, with `x` and its other end `y`, form for each of the two diagrams a
finite set of lifted points closed under the pairing, so the number of these points before a
point has the same parity at the two ends of every other curve. At the middle line the two
parities agree; at the outer boundary they are those for the set `{x, y}`, so no curve
interlaces `{x, y}`, and if `{x, y}` joins the two circles then no closed curve goes around the
hole.

## Main results

* `AnnularTL.Gluing.arc_arc`, `arc_ne`, `arc_translate`, `noncrossing`: the traced curves
  form a diagram.
* `AnnularTL.Gluing.loops_eq_zero`: a traced curve between the two circles excludes
  curves around the hole.
-/

namespace AnnularTL

namespace Boundary

variable {n p : ℕ}

/-- No point lies before itself. -/
theorem before_irrefl (x : Boundary n p) : ¬ Before x x := by
  rcases x with x | x <;> simp [Before]

/-- The order along the boundary is transitive. -/
theorem before_trans {x y z : Boundary n p} (h : Before x y) (h' : Before y z) : Before x z := by
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp only [Before] at h h' ⊢ <;> omega

/-- Of two distinct points one lies before the other. -/
theorem before_or_before {x y : Boundary n p} (h : x ≠ y) : Before x y ∨ Before y x := by
  rcases x with x | x <;> rcases y with y | y <;> simp only [Before, true_or, or_true]
  · exact lt_or_gt_of_ne fun e => h (congrArg Sum.inl (Point.pos_injective e))
  · exact (lt_or_gt_of_ne fun e => h (congrArg Sum.inr (Point.pos_injective e))).symm

end Boundary

/-- A finite set with a fixed point free involution has an even number of elements. -/
theorem even_card_of_free_involution {α : Type*} (S : Finset α) (f : α → α) (hf : ∀ a, f (f a) = a)
    (hne : ∀ a, f a ≠ a) (hS : ∀ a ∈ S, f a ∈ S) : Even S.card := by
  have h : ∑ _a ∈ S, (1 : ZMod 2) = 0 :=
    Finset.sum_involution (fun a _ => f a) (fun _ _ => by decide) (fun a _ _ => hne a) hS
      fun a _ => hf a
  rw [Finset.sum_const, nsmul_one] at h
  exact (ZMod.natCast_eq_zero_iff_even).1 h

namespace Diagram

variable {n p : ℕ}

/-- A point strictly inside an arc has its partner strictly inside it. -/
theorem between_arc (D : Diagram n p) {v u : Boundary n p} (h₁ : Boundary.Before v u)
    (h₂ : Boundary.Before u (D.arc v)) :
    Boundary.Before v (D.arc u) ∧ Boundary.Before (D.arc u) (D.arc v) := by
  constructor
  · rcases Boundary.before_or_before (x := v) (y := D.arc u) (fun e => by
      rw [e, D.arc_arc] at h₂
      exact Boundary.before_irrefl _ h₂) with h | h
    · exact h
    · exact (D.noncrossing (D.arc u) v h (by rwa [D.arc_arc]) (by rwa [D.arc_arc])).elim
  · rcases Boundary.before_or_before (x := D.arc u) (y := D.arc v) (fun e => by
      have := congrArg D.arc e
      rw [D.arc_arc, D.arc_arc] at this
      exact Boundary.before_irrefl _ (this ▸ h₁)) with h | h
    · exact h
    · exact (D.noncrossing v u h₁ h₂ h).elim

/-- The parity of the number of points of `P` before a point. -/
def parityBefore (P : Finset (Boundary n p)) (v : Boundary n p) : ZMod 2 :=
  (P.filter fun u => Boundary.Before u v).card

/-- If a finite set is closed under the pairing, the parity of its points before a point outside
it is the same at both ends of the arc through that point. -/
theorem parityBefore_arc (D : Diagram n p) (P : Finset (Boundary n p))
    (hP : ∀ u ∈ P, D.arc u ∈ P) {v : Boundary n p} (hv : v ∉ P) :
    parityBefore P (D.arc v) = parityBefore P v := by
  have key : ∀ v, v ∉ P → Boundary.Before v (D.arc v) →
      parityBefore P (D.arc v) = parityBefore P v := by
    intro v hv hlt
    let M := P.filter fun u => Boundary.Before v u ∧ Boundary.Before u (D.arc v)
    have hM : Even M.card :=
      even_card_of_free_involution M D.arc D.arc_arc D.arc_ne fun u hu => by
        simp only [M, Finset.mem_filter] at hu ⊢
        exact ⟨hP u hu.1, D.between_arc hu.2.1 hu.2.2⟩
    have hsplit : P.filter (fun u => Boundary.Before u (D.arc v)) =
        P.filter (fun u => Boundary.Before u v) ∪ M := by
      ext u
      simp only [M, Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hu, h⟩
        rcases Boundary.before_or_before (x := u) (y := v) (fun e => hv (e ▸ hu)) with h' | h'
        · exact Or.inl ⟨hu, h'⟩
        · exact Or.inr ⟨hu, h', h⟩
      · rintro (⟨hu, h⟩ | ⟨hu, -, h⟩)
        · exact ⟨hu, Boundary.before_trans h hlt⟩
        · exact ⟨hu, h⟩
    have hdisj : Disjoint (P.filter fun u => Boundary.Before u v) M := by
      rw [Finset.disjoint_left]
      simp only [M, Finset.mem_filter]
      exact fun u h h' => Boundary.before_irrefl _ (Boundary.before_trans h.2 h'.2.1)
    rw [parityBefore, parityBefore, hsplit, Finset.card_union_of_disjoint hdisj, Nat.cast_add,
      ZMod.natCast_eq_zero_iff_even.2 hM, add_zero]
  rcases Boundary.before_or_before (D.arc_ne v) with h | h
  · have := key (D.arc v) (fun hm => hv (D.arc_arc v ▸ hP _ hm)) (by rwa [D.arc_arc])
    rw [D.arc_arc] at this
    exact this.symm
  · exact key v hv h

end Diagram

namespace Gluing

variable {n p s : ℕ} (E : Diagram p s) (D : Diagram n p)

/-- The state with the direction of travel reversed. -/
def flip (u : State p) : State p := (u.1, !u.2)

/-- A state moved by `c` periods. -/
def translateState (c : ℤ) (u : State p) : State p := (u.1.translate c, u.2)

/-- Reversing the direction twice gives back the state. -/
theorem flip_flip (u : State p) : flip (flip u) = u := by simp [flip]

variable {E D}

/-- A step to a middle point can be retraced. -/
theorem step_flip_of_step_inr {u u' : State p} (h : step E D u = Sum.inr u') :
    step E D (flip u') = Sum.inr (flip u) := by
  obtain ⟨v, _ | _⟩ := u <;> simp only [step] at h <;> split at h <;> cases h
  · rename_i v' e
    have := congrArg D.arc e
    rw [D.arc_arc] at this
    simp [flip, step, ← this]
  · rename_i v' e
    have := congrArg E.arc e
    rw [E.arc_arc] at this
    simp [flip, step, ← this]

/-- A step to the boundary is the first step from there, reversed. -/
theorem start_of_step_inl {u : State p} {y : Boundary n s} (h : step E D u = Sum.inl y) :
    start E D y = Sum.inr (flip u) := by
  obtain ⟨v, _ | _⟩ := u <;> simp only [step] at h <;> split at h <;> cases h
  · rename_i b e
    have := congrArg D.arc e
    rw [D.arc_arc] at this
    simp [flip, start, ← this]
  · rename_i t e
    have := congrArg E.arc e
    rw [E.arc_arc] at this
    simp [flip, start, ← this]

/-- The first step from the boundary is retraced as a step to the boundary. -/
theorem step_flip_of_start_inr {x : Boundary n s} {u : State p} (h : start E D x = Sum.inr u) :
    step E D (flip u) = Sum.inl x := by
  rcases x with b | t <;> simp only [start] at h <;> split at h <;> cases h
  · rename_i v e
    have := congrArg D.arc e
    rw [D.arc_arc] at this
    simp [flip, step, ← this]
  · rename_i v e
    have := congrArg E.arc e
    rw [E.arc_arc] at this
    simp [flip, step, ← this]

/-- An arc that stays on one side is seen from both of its ends. -/
theorem start_of_start_inl {x y : Boundary n s} (h : start E D x = Sum.inl y) :
    start E D y = Sum.inl x ∧ y ≠ x := by
  rcases x with b | t <;> simp only [start] at h <;> split at h <;> cases h
  · rename_i b' e
    refine ⟨?_, fun h => D.arc_ne _ (e.trans (congrArg Sum.inl (Sum.inl.inj h)))⟩
    have := congrArg D.arc e
    rw [D.arc_arc] at this
    simp [start, ← this]
  · rename_i t' e
    refine ⟨?_, fun h => E.arc_ne _ (e.trans (congrArg Sum.inr (Sum.inr.inj h)))⟩
    have := congrArg E.arc e
    rw [E.arc_arc] at this
    simp [start, ← this]

variable (E D)

/-- Steps commute with translations. -/
theorem step_translate (c : ℤ) (u : State p) :
    step E D (translateState c u) =
      Sum.map (Boundary.translate c) (translateState c) (step E D u) := by
  obtain ⟨v, _ | _⟩ := u
  · have h := D.arc_translate c (Sum.inr v)
    have e : (Boundary.translate c (Sum.inr v : Boundary n p)) = Sum.inr (v.translate c) := rfl
    rw [e] at h
    rcases hv : D.arc (Sum.inr v) with b | w <;>
      simp [step, translateState, h, hv, Boundary.translate]
  · have h := E.arc_translate c (Sum.inl v)
    have e : (Boundary.translate c (Sum.inl v : Boundary p s)) = Sum.inl (v.translate c) := rfl
    rw [e] at h
    rcases hv : E.arc (Sum.inl v) with b | w <;>
      simp [step, translateState, h, hv, Boundary.translate]

/-- The first step commutes with translations. -/
theorem start_translate (c : ℤ) (x : Boundary n s) :
    start E D (x.translate c) =
      Sum.map (Boundary.translate c) (translateState c) (start E D x) := by
  rcases x with v | v
  · have h := D.arc_translate c (Sum.inl v)
    have e : (Boundary.translate c (Sum.inl v : Boundary n p)) = Sum.inl (v.translate c) := rfl
    rw [e] at h
    rcases hv : D.arc (Sum.inl v) with b | w <;>
      simp [start, translateState, h, hv, Boundary.translate]
  · have h := E.arc_translate c (Sum.inr v)
    have e : (Boundary.translate c (Sum.inr v : Boundary p s)) = Sum.inr (v.translate c) := rfl
    rw [e] at h
    rcases hv : E.arc (Sum.inr v) with b | w <;>
      simp [start, translateState, h, hv, Boundary.translate]

/-- No further step changes nothing. -/
theorem walk_zero (z : Boundary n s ⊕ State p) : walk E D 0 z = z := rfl

/-- One more step of a walk. -/
theorem walk_succ (k : ℕ) (z : Boundary n s ⊕ State p) :
    walk E D (k + 1) z = Sum.elim Sum.inl (step E D) (walk E D k z) :=
  Function.iterate_succ_apply' _ k z

/-- A walk is continued by walking. -/
theorem walk_add (j k : ℕ) (z : Boundary n s ⊕ State p) :
    walk E D (j + k) z = walk E D j (walk E D k z) :=
  Function.iterate_add_apply _ j k z

/-- A walk that has reached the boundary stays. -/
theorem walk_inl (k : ℕ) (y : Boundary n s) : walk E D k (Sum.inl y) = Sum.inl y := by
  induction k with
  | zero => rfl
  | succ k ih => rw [walk_succ, ih]; rfl

/-- Walks commute with translations. -/
theorem walk_translate (c : ℤ) (k : ℕ) (z : Boundary n s ⊕ State p) :
    walk E D k (Sum.map (Boundary.translate c) (translateState c) z) =
      Sum.map (Boundary.translate c) (translateState c) (walk E D k z) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [walk_succ, walk_succ, ih]
    rcases walk E D k z with y | u
    · rfl
    · exact step_translate E D c u

variable {E D}

/-- A walk through middle points can be retraced. -/
theorem walk_flip {k : ℕ} {u u' : State p} (h : walk E D k (Sum.inr u) = Sum.inr u') :
    walk E D k (Sum.inr (flip u')) = Sum.inr (flip u) := by
  induction k generalizing u' with
  | zero => cases h; rfl
  | succ k ih =>
    rw [walk_succ] at h
    rcases hk : walk E D k (Sum.inr u) with y | w
    · rw [hk] at h; cases h
    · rw [hk] at h
      rw [walk_add, walk_succ, walk_zero]
      rw [show Sum.elim Sum.inl (step E D) (Sum.inr (flip u')) = Sum.inr (flip w) from
        step_flip_of_step_inr h]
      exact ih hk

/-- A walk that is among middle points after `k` steps was among them before. -/
theorem exists_walk_eq_inr {j k : ℕ} (hjk : j ≤ k) {z : Boundary n s ⊕ State p} {u : State p}
    (h : walk E D k z = Sum.inr u) : ∃ w, walk E D j z = Sum.inr w := by
  rcases hj : walk E D j z with y | w
  · rw [← Nat.sub_add_cancel hjk, walk_add, hj, walk_inl] at h
    cases h
  · exact ⟨w, rfl⟩

/-- Among `2 * p + 1` successive states two are translates of each other, and then the first one
is met again up to translation. -/
theorem exists_translate_of_walk {u : State p} {w : State p}
    (h : walk E D (2 * p) (Sum.inr u) = Sum.inr w) :
    ∃ (j : ℕ) (a : ℤ), 0 < j ∧ j ≤ 2 * p ∧
      walk E D j (Sum.inr u) = Sum.inr (translateState a u) := by
  have hex : ∀ i : Fin (2 * p + 1), ∃ v, walk E D i (Sum.inr u) = Sum.inr v :=
    fun i => exists_walk_eq_inr (Nat.le_of_lt_succ i.2) h
  choose v hv using hex
  obtain ⟨i, j, hne, hij⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => ((v i).1.2, (v i).2))
    (by rw [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin, Fintype.card_fin]; omega)
  wlog hlt : (i : ℕ) < j generalizing i j
  · exact this j i hne.symm hij.symm
      (lt_of_le_of_ne (not_lt.1 hlt) fun e => hne (Fin.ext e.symm))
  simp only [Prod.mk.injEq] at hij
  have htr : v j = translateState ((v j).1.1 - (v i).1.1) (v i) := by
    refine Prod.ext (Prod.ext ?_ ?_) hij.2.symm
    · simp [translateState, Point.translate]
    · simpa [translateState, Point.translate] using hij.1.symm
  have hback := walk_flip (hv i)
  refine ⟨j - i, (v j).1.1 - (v i).1.1, by omega, by omega, ?_⟩
  obtain ⟨m, hm⟩ := exists_walk_eq_inr (Nat.sub_le j i) (hv j)
  rw [hm]
  have h1 : walk E D i (Sum.inr m) = Sum.inr (v j) := by
    rw [← hm, ← walk_add, Nat.add_sub_cancel' hlt.le, hv j]
  have h2 := walk_flip h1
  rw [htr, show flip (translateState ((v j).1.1 - (v i).1.1) (v i)) =
    translateState ((v j).1.1 - (v i).1.1) (flip (v i)) from rfl] at h2
  have h3 := walk_translate E D ((v j).1.1 - (v i).1.1) i (Sum.inr (flip (v i)))
  rw [Sum.map_inr, hback, h2, Sum.map_inr] at h3
  have h4 := congrArg flip (Sum.inr.inj h3)
  rw [flip_flip] at h4
  rw [h4, show flip (translateState ((v j).1.1 - (v i).1.1) (flip u)) =
    translateState ((v j).1.1 - (v i).1.1) (flip (flip u)) from rfl, flip_flip]

/-- The walk from a boundary point reaches the boundary within `2 * p` steps. -/
theorem walk_start (x : Boundary n s) :
    walk E D (2 * p) (start E D x) = Sum.inl (arc E D x) := by
  suffices h : ∃ y, walk E D (2 * p) (start E D x) = Sum.inl y by
    obtain ⟨y, hy⟩ := h
    simp [arc, hy]
  rcases hx : start E D x with y | u
  · exact ⟨y, walk_inl E D _ y⟩
  rcases hw : walk E D (2 * p) (Sum.inr u) with y | w
  · exact ⟨y, rfl⟩
  obtain ⟨j, a, hj, -, hja⟩ := exists_translate_of_walk hw
  obtain ⟨m, hm⟩ := exists_walk_eq_inr (Nat.sub_le j 1) hja
  have h1 : step E D m = Sum.inr (translateState a u) := by
    have := walk_succ E D (j - 1) (Sum.inr u)
    rw [Nat.sub_add_cancel hj, hja, hm] at this
    exact this.symm
  have h2 := step_flip_of_step_inr h1
  rw [show flip (translateState a u) = translateState a (flip u) from rfl, step_translate,
    step_flip_of_start_inr hx, Sum.map_inl] at h2
  cases h2

/-- A walk from a boundary point that reaches the boundary ends at the traced partner. -/
theorem eq_arc_of_walk {x y : Boundary n s} {k : ℕ} (h : walk E D k (start E D x) = Sum.inl y) :
    y = arc E D x := by
  have h1 := walk_start (E := E) (D := D) x
  rcases le_total k (2 * p) with hk | hk
  · rw [← Nat.sub_add_cancel hk, walk_add, h, walk_inl] at h1
    exact Sum.inl.inj h1
  · rw [← Nat.sub_add_cancel hk, walk_add, h1, walk_inl] at h
    exact (Sum.inl.inj h).symm

/-- A curve through at least one middle point: its last state and the number of steps to it. -/
theorem exists_last {x : Boundary n s} {u : State p} (hx : start E D x = Sum.inr u) :
    ∃ (k : ℕ) (w : State p), walk E D k (Sum.inr u) = Sum.inr w ∧
      step E D w = Sum.inl (arc E D x) := by
  by_contra hc
  have hall : ∀ k, ∃ w, walk E D k (Sum.inr u) = Sum.inr w := by
    intro k
    induction k with
    | zero => exact ⟨u, rfl⟩
    | succ k ih =>
      obtain ⟨w, hw⟩ := ih
      rcases hs : step E D w with y | w'
      · refine (hc ⟨k, w, hw, hs.trans (congrArg _ ?_)⟩).elim
        exact eq_arc_of_walk (k := k + 1) (by rw [walk_succ, hx, hw]; exact hs)
      · exact ⟨w', by rw [walk_succ, hw]; exact hs⟩
  obtain ⟨w, hw⟩ := hall (2 * p)
  have := walk_start (E := E) (D := D) x
  rw [hx, hw] at this
  cases this

/-- **The traced pairing is an involution.** -/
theorem arc_arc (E : Diagram p s) (D : Diagram n p) (x : Boundary n s) : arc E D (arc E D x) = x := by
  rcases hx : start E D x with y | u
  · have hy : y = arc E D x := eq_arc_of_walk (k := 0) hx
    rw [← hy]
    exact (eq_arc_of_walk (k := 0) (start_of_start_inl hx).1).symm
  · obtain ⟨k, w, hw, hs⟩ := exists_last hx
    refine (eq_arc_of_walk (k := k + 1) ?_).symm
    rw [walk_succ, start_of_step_inl hs, walk_flip hw]
    exact step_flip_of_start_inr hx

/-- **The traced pairing has no fixed point.** -/
theorem arc_ne (E : Diagram p s) (D : Diagram n p) (x : Boundary n s) : arc E D x ≠ x := by
  rcases hx : start E D x with y | u
  · rw [← eq_arc_of_walk (k := 0) hx]
    exact (start_of_start_inl hx).2
  · intro he
    obtain ⟨k, w, hw, hs⟩ := exists_last hx
    rw [he] at hs
    have hwu : flip w = u := Sum.inr.inj ((start_of_step_inl hs).symm.trans hx)
    have hsym : ∀ i, i ≤ k → ∀ a b, walk E D i (Sum.inr u) = Sum.inr a →
        walk E D (k - i) (Sum.inr u) = Sum.inr b → b = flip a := by
      intro i hi a b ha hb
      have h1 : walk E D (k - i) (Sum.inr a) = Sum.inr w := by
        rw [← ha, ← walk_add, Nat.sub_add_cancel hi, hw]
      have h2 := walk_flip h1
      rw [hwu, hb] at h2
      exact Sum.inr.inj h2
    rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
    · obtain ⟨a, ha⟩ := exists_walk_eq_inr (show m ≤ k by omega) hw
      have h := hsym m (by omega) a a ha (by rw [hm, Nat.add_sub_cancel]; exact ha)
      have := congrArg Prod.snd h
      simp [flip] at this
    · obtain ⟨a, ha⟩ := exists_walk_eq_inr (show m ≤ k by omega) hw
      obtain ⟨b, hb⟩ := exists_walk_eq_inr (show m + 1 ≤ k by omega) hw
      have h := hsym m (by omega) a b ha (by rw [show k - m = m + 1 by omega]; exact hb)
      rw [walk_succ, ha, h] at hb
      obtain ⟨v, _ | _⟩ := a <;> simp only [Sum.elim_inr, step] at hb <;> split at hb
      · cases hb
      · rename_i v' e
        cases hb
        exact D.arc_ne _ e
      · rename_i v' e
        cases hb
        exact E.arc_ne _ e
      · cases hb

/-- **The traced pairing commutes with translations.** -/
theorem arc_translate (E : Diagram p s) (D : Diagram n p) (c : ℤ) (x : Boundary n s) :
    arc E D (x.translate c) = (arc E D x).translate c := by
  refine (eq_arc_of_walk (k := 2 * p) ?_).symm
  rw [start_translate, walk_translate, walk_start]
  rfl

/-- The middle points passed by the curve through a boundary point. -/
def passed (E : Diagram p s) (D : Diagram n p) (x : Boundary n s) : Finset (Point p) :=
  (Finset.range (2 * p + 1)).biUnion fun k =>
    Sum.elim (fun _ => ∅) (fun u => {u.1}) (walk E D k (start E D x))

/-- The passed middle points are those of the states of the walk. -/
theorem mem_passed {x : Boundary n s} {v : Point p} :
    v ∈ passed E D x ↔ ∃ (k : ℕ) (b : Bool), walk E D k (start E D x) = Sum.inr (v, b) := by
  simp only [passed, Finset.mem_biUnion, Finset.mem_range]
  constructor
  · rintro ⟨k, -, hk⟩
    rcases hw : walk E D k (start E D x) with y | u
    · simp [hw] at hk
    · simp only [hw, Sum.elim_inr, Finset.mem_singleton] at hk
      exact ⟨k, u.2, by rw [hk]; exact hw⟩
  · rintro ⟨k, b, hk⟩
    refine ⟨k, ?_, by simp [hk]⟩
    by_contra hlt
    rw [← Nat.sub_add_cancel (show 2 * p ≤ k by omega), walk_add, walk_start, walk_inl] at hk
    cases hk

/-- Either step from a passed middle point leads to an end or to a passed middle point. -/
theorem step_of_mem_passed {x : Boundary n s} {u : State p} (hu : u.1 ∈ passed E D x) :
    step E D u = Sum.inl x ∨ step E D u = Sum.inl (arc E D x) ∨
      ∃ u', step E D u = Sum.inr u' ∧ u'.1 ∈ passed E D x := by
  obtain ⟨k, b, hk⟩ := mem_passed.1 hu
  by_cases hb : b = u.2
  · subst hb
    rcases hs : step E D u with y | u'
    · refine Or.inr (Or.inl (congrArg _ (eq_arc_of_walk (k := k + 1) ?_)))
      rw [walk_succ, hk]
      exact hs
    · refine Or.inr (Or.inr ⟨u', rfl, mem_passed.2 ⟨k + 1, u'.2, ?_⟩⟩)
      rw [walk_succ, hk]
      exact hs
  · have hb' : flip (u.1, b) = u := by
      refine Prod.ext rfl ?_
      simp only [flip]
      cases b <;> cases h : u.2 <;> simp_all
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · refine Or.inl ?_
      rw [← hb']
      exact step_flip_of_start_inr hk
    · refine Or.inr (Or.inr ?_)
      obtain ⟨m, hm⟩ := exists_walk_eq_inr (Nat.sub_le k 1) hk
      have h1 : step E D m = Sum.inr (u.1, b) := by
        have := walk_succ E D (k - 1) (start E D x)
        rw [Nat.sub_add_cancel hpos, hk, hm] at this
        exact this.symm
      refine ⟨flip m, ?_, mem_passed.2 ⟨k - 1, m.2, hm⟩⟩
      rw [← hb']
      exact step_flip_of_step_inr h1

/-- The passed points and ends of a curve that lie on the inner diagram. -/
def innerSet (E : Diagram p s) (D : Diagram n p) (x : Boundary n s) :
    Finset (Boundary n p) :=
  ({x, arc E D x} : Finset (Boundary n s)).toLeft.disjSum (passed E D x)

/-- The passed points and ends of a curve that lie on the outer diagram. -/
def outerSet (E : Diagram p s) (D : Diagram n p) (x : Boundary n s) :
    Finset (Boundary p s) :=
  (passed E D x).disjSum ({x, arc E D x} : Finset (Boundary n s)).toRight

/-- The inner set is closed under the pairing of the inner diagram. -/
theorem arc_mem_innerSet {x : Boundary n s} {z : Boundary n p} (hz : z ∈ innerSet E D x) :
    D.arc z ∈ innerSet E D x := by
  simp only [innerSet] at hz ⊢
  rcases z with b | v
  · simp only [Finset.inl_mem_disjSum, Finset.mem_toLeft] at hz
    rcases hb : start E D (Sum.inl b : Boundary n s) with y | u
    · simp only [start] at hb
      split at hb <;> cases hb
      rename_i b' e
      rw [e, Finset.inl_mem_disjSum, Finset.mem_toLeft]
      have hb' : (Sum.inl b' : Boundary n s) = arc E D (Sum.inl b) :=
        eq_arc_of_walk (k := 0) (by simp [walk_zero, start, e])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with h | h
      · exact Or.inr (hb'.trans (congrArg _ h))
      · exact Or.inl (hb'.trans (by rw [h, arc_arc]))
    · have hs := hb
      simp only [start] at hb
      split at hb <;> cases hb
      rename_i v e
      rw [e, Finset.inr_mem_disjSum]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · exact mem_passed.2 ⟨0, true, by rw [← h]; exact hs⟩
      · obtain ⟨k, w, hw, hlast⟩ := exists_last hs
        refine mem_passed.2 ⟨k, false, ?_⟩
        rw [show x = arc E D (Sum.inl b) by rw [h, arc_arc], start_of_step_inl hlast]
        exact walk_flip hw
  · simp only [Finset.inr_mem_disjSum] at hz
    rcases hv : D.arc (Sum.inr v) with b | v'
    · rw [Finset.inl_mem_disjSum, Finset.mem_toLeft]
      rcases step_of_mem_passed (u := (v, false)) hz with h | h | ⟨u', h, -⟩ <;>
        simp only [step, hv, Sum.inl.injEq, reduceCtorEq] at h <;> simp [h]
    · rw [Finset.inr_mem_disjSum]
      rcases step_of_mem_passed (u := (v, false)) hz with h | h | ⟨u', h, hu'⟩ <;>
        simp only [step, hv] at h <;> cases h
      exact hu'

/-- The outer set is closed under the pairing of the outer diagram. -/
theorem arc_mem_outerSet {x : Boundary n s} {z : Boundary p s} (hz : z ∈ outerSet E D x) :
    E.arc z ∈ outerSet E D x := by
  simp only [outerSet] at hz ⊢
  rcases z with v | t
  · simp only [Finset.inl_mem_disjSum] at hz
    rcases hv : E.arc (Sum.inl v) with v' | t
    · rw [Finset.inl_mem_disjSum]
      rcases step_of_mem_passed (u := (v, true)) hz with h | h | ⟨u', h, hu'⟩ <;>
        simp only [step, hv] at h <;> cases h
      exact hu'
    · rw [Finset.inr_mem_disjSum, Finset.mem_toRight]
      rcases step_of_mem_passed (u := (v, true)) hz with h | h | ⟨u', h, -⟩ <;>
        simp only [step, hv, Sum.inl.injEq, reduceCtorEq] at h <;> simp [h]
  · simp only [Finset.inr_mem_disjSum, Finset.mem_toRight] at hz
    rcases hb : start E D (Sum.inr t : Boundary n s) with y | u
    · simp only [start] at hb
      split at hb <;> cases hb
      rename_i t' e
      rw [e, Finset.inr_mem_disjSum, Finset.mem_toRight]
      have ht' : (Sum.inr t' : Boundary n s) = arc E D (Sum.inr t) :=
        eq_arc_of_walk (k := 0) (by simp [walk_zero, start, e])
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      rcases hz with h | h
      · exact Or.inr (ht'.trans (congrArg _ h))
      · exact Or.inl (ht'.trans (by rw [h, arc_arc]))
    · have hs := hb
      simp only [start] at hb
      split at hb <;> cases hb
      rename_i v e
      rw [e, Finset.inl_mem_disjSum]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · exact mem_passed.2 ⟨0, false, by rw [← h]; exact hs⟩
      · obtain ⟨k, w, hw, hlast⟩ := exists_last hs
        refine mem_passed.2 ⟨k, true, ?_⟩
        rw [show x = arc E D (Sum.inr t) by rw [h, arc_arc], start_of_step_inl hlast]
        exact walk_flip hw

/-- The two diagrams see the same parity at a middle point off the curve. -/
theorem parityBefore_middle {x : Boundary n s} {v : Point p} (hv : v ∉ passed E D x) :
    Diagram.parityBefore (outerSet E D x) (Sum.inl v) =
      Diagram.parityBefore (innerSet E D x) (Sum.inr v) := by
  have hE : ((outerSet E D x).filter fun u => Boundary.Before u (Sum.inl v)) =
      ((passed E D x).filter fun w => w.pos < v.pos).disjSum ∅ := by
    ext (w | t) <;> rw [Finset.mem_filter] <;> simp [outerSet, Boundary.Before]
  have hD : ((innerSet E D x).filter fun u => Boundary.Before u (Sum.inr v)) =
      (({x, arc E D x} : Finset (Boundary n s)).toLeft).disjSum
        ((passed E D x).filter fun w => ¬ w.pos < v.pos) := by
    ext (b | w) <;> rw [Finset.mem_filter]
    · simp [innerSet, Boundary.Before]
    · simp only [Finset.mem_filter, Finset.inr_mem_disjSum, innerSet, Boundary.Before]
      constructor
      · exact fun h => ⟨h.1, not_lt.2 h.2.le⟩
      · exact fun h => ⟨h.1, lt_of_le_of_ne (not_lt.1 h.2)
          fun e => hv (Point.pos_injective e ▸ h.1)⟩
  have htot : ((innerSet E D x).card : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.2
      (even_card_of_free_involution _ D.arc D.arc_arc D.arc_ne fun _ => arc_mem_innerSet)
  have hsplit := Finset.card_filter_add_card_filter_not (s := passed E D x)
    (fun w => w.pos < v.pos)
  rw [innerSet, Finset.card_disjSum, ← hsplit] at htot
  simp only [Diagram.parityBefore, hE, hD, Finset.card_disjSum, Finset.card_empty, add_zero]
  push_cast at htot ⊢
  generalize ((({x, arc E D x} : Finset (Boundary n s)).toLeft).card : ZMod 2) = a at htot ⊢
  generalize (((passed E D x).filter fun w => w.pos < v.pos).card : ZMod 2) = b at htot ⊢
  generalize (((passed E D x).filter fun w => ¬ w.pos < v.pos).card : ZMod 2) = c at htot ⊢
  revert a b c
  decide

/-- The parity attached to a stop of a walk: at a boundary point, that of the ends of the curve
of `x` before it; at a middle point, that of the inner set. -/
def stopParity (E : Diagram p s) (D : Diagram n p) (x : Boundary n s) :
    Boundary n s ⊕ State p → ZMod 2 :=
  Sum.elim (Diagram.parityBefore {x, arc E D x})
    fun u => Diagram.parityBefore (innerSet E D x) (Sum.inr u.1)

/-- The parity at an inner point is that seen by the inner diagram. -/
theorem parityBefore_inl (x : Boundary n s) (b : Point n) :
    Diagram.parityBefore (innerSet E D x) (Sum.inl b) =
      Diagram.parityBefore {x, arc E D x} (Sum.inl b) := by
  have h : ((innerSet E D x).filter fun u => Boundary.Before u (Sum.inl b)) =
      ((({x, arc E D x} : Finset (Boundary n s)).filter
        fun u => Boundary.Before u (Sum.inl b)).toLeft).disjSum ∅ := by
    ext (a | w) <;> rw [Finset.mem_filter]
    · rw [Finset.inl_mem_disjSum, Finset.mem_toLeft, Finset.mem_filter]
      simp [innerSet, Boundary.Before]
    · simp [innerSet, Boundary.Before]
  have h' : ((({x, arc E D x} : Finset (Boundary n s)).filter
        fun u => Boundary.Before u (Sum.inl b)).toRight) = ∅ := by
    ext a
    rw [Finset.mem_toRight, Finset.mem_filter]
    simp [Boundary.Before]
  simp only [Diagram.parityBefore, h, Finset.card_disjSum, Finset.card_empty, add_zero]
  rw [← Finset.card_toLeft_add_card_toRight
    (u := ({x, arc E D x} : Finset (Boundary n s)).filter fun u => Boundary.Before u (Sum.inl b)),
    h', Finset.card_empty, add_zero]

/-- The parity at an outer point is that seen by the outer diagram. -/
theorem parityBefore_inr (x : Boundary n s) (t : Point s) :
    Diagram.parityBefore (outerSet E D x) (Sum.inr t) =
      Diagram.parityBefore {x, arc E D x} (Sum.inr t) := by
  have h : ((outerSet E D x).filter fun u => Boundary.Before u (Sum.inr t)) =
      (passed E D x).disjSum ((({x, arc E D x} : Finset (Boundary n s)).filter
        fun u => Boundary.Before u (Sum.inr t)).toRight) := by
    ext (a | w) <;> rw [Finset.mem_filter]
    · simp [outerSet, Boundary.Before]
    · rw [Finset.inr_mem_disjSum, Finset.mem_toRight, Finset.mem_filter]
      simp [outerSet, Boundary.Before]
  have h' : ((({x, arc E D x} : Finset (Boundary n s)).filter
        fun u => Boundary.Before u (Sum.inr t)).toLeft) =
      ({x, arc E D x} : Finset (Boundary n s)).toLeft := by
    ext a
    rw [Finset.mem_toLeft, Finset.mem_filter, Finset.mem_toLeft]
    simp [Boundary.Before]
  have htot : ((innerSet E D x).card : ZMod 2) = 0 :=
    ZMod.natCast_eq_zero_iff_even.2
      (even_card_of_free_involution _ D.arc D.arc_arc D.arc_ne fun _ => arc_mem_innerSet)
  rw [innerSet, Finset.card_disjSum, Nat.cast_add] at htot
  simp only [Diagram.parityBefore, h, Finset.card_disjSum]
  rw [← Finset.card_toLeft_add_card_toRight
    (u := ({x, arc E D x} : Finset (Boundary n s)).filter fun u => Boundary.Before u (Sum.inr t)),
    h', Nat.cast_add, Nat.cast_add]
  generalize ((({x, arc E D x} : Finset (Boundary n s)).toLeft).card : ZMod 2) = a at htot ⊢
  generalize ((passed E D x).card : ZMod 2) = b at htot ⊢
  generalize ((({x, arc E D x} : Finset (Boundary n s)).filter
    fun u => Boundary.Before u (Sum.inr t)).toRight.card : ZMod 2) = c
  revert a b c
  decide

/-- A step between stops off the curve of `x` keeps the parity. -/
theorem stopParity_step {x : Boundary n s} {u : State p} (hu : u.1 ∉ passed E D x) :
    stopParity E D x (step E D u) = stopParity E D x (Sum.inr u) := by
  obtain ⟨v, _ | _⟩ := u
  · have hv : (Sum.inr v : Boundary n p) ∉ innerSet E D x := by simpa [innerSet] using hu
    have h := Diagram.parityBefore_arc D _ (fun _ => arc_mem_innerSet) hv
    rcases hb : D.arc (Sum.inr v) with b | w <;> rw [hb] at h
    · simpa [stopParity, step, hb, parityBefore_inl] using h
    · simpa [stopParity, step, hb] using h
  · have hv : (Sum.inl v : Boundary p s) ∉ outerSet E D x := by simpa [outerSet] using hu
    have h := Diagram.parityBefore_arc E _ (fun _ => arc_mem_outerSet) hv
    rcases hb : E.arc (Sum.inl v) with w | t <;> rw [hb] at h
    · have hw : w ∉ passed E D x := fun hw => hv (by
        have := arc_mem_outerSet (E := E) (D := D) (x := x) (z := Sum.inl w)
          (by simpa [outerSet] using hw)
        rwa [← hb, E.arc_arc] at this)
      simpa [stopParity, step, hb, ← parityBefore_middle hu, ← parityBefore_middle hw] using h
    · simpa [stopParity, step, hb, ← parityBefore_middle hu, ← parityBefore_inr] using h

/-- The first step from a boundary point off the curve of `x` keeps the parity. -/
theorem stopParity_start {x c : Boundary n s} (hc : c ≠ x ∧ c ≠ arc E D x) :
    stopParity E D x (start E D c) = stopParity E D x (Sum.inl c) := by
  rcases c with b | t
  · have hv : (Sum.inl b : Boundary n p) ∉ innerSet E D x := by
      simp [innerSet, hc.1, hc.2]
    have h := Diagram.parityBefore_arc D _ (fun _ => arc_mem_innerSet) hv
    rcases hb : D.arc (Sum.inl b) with b' | w <;> rw [hb] at h <;>
      simpa [stopParity, start, hb, ← parityBefore_inl] using h
  · have hv : (Sum.inr t : Boundary p s) ∉ outerSet E D x := by
      simp [outerSet, hc.1, hc.2]
    have h := Diagram.parityBefore_arc E _ (fun _ => arc_mem_outerSet) hv
    rcases hb : E.arc (Sum.inr t) with w | t' <;> rw [hb] at h
    · have hw : w ∉ passed E D x := fun hw => hv (by
        have := arc_mem_outerSet (E := E) (D := D) (x := x) (z := Sum.inl w)
          (by simpa [outerSet] using hw)
        rwa [← hb, E.arc_arc] at this)
      simpa [stopParity, start, hb, ← parityBefore_middle hw, ← parityBefore_inr] using h
    · simpa [stopParity, start, hb, ← parityBefore_inr] using h

/-- A state from which the curve of `x` is off stays off for one step. -/
theorem not_mem_passed_of_step {x : Boundary n s} {u u' : State p} (hu : u.1 ∉ passed E D x)
    (h : step E D u = Sum.inr u') : u'.1 ∉ passed E D x := fun hu' => by
  rcases step_of_mem_passed (u := flip u') hu' with e | e | ⟨w, e, hw⟩ <;>
    rw [step_flip_of_step_inr h] at e <;> cases e
  exact hu hw

/-- **The traced pairing has no crossings.** -/
theorem noncrossing (E : Diagram p s) (D : Diagram n p) (x c : Boundary n s) (h₁ : Boundary.Before x c)
    (h₂ : Boundary.Before c (arc E D x)) (h₃ : Boundary.Before (arc E D x) (arc E D c)) :
    False := by
  have hc : c ≠ x ∧ c ≠ arc E D x :=
    ⟨fun e => Boundary.before_irrefl _ (e ▸ h₁), fun e => Boundary.before_irrefl _ (e ▸ h₂)⟩
  have hinv : ∀ k, stopParity E D x (walk E D k (start E D c)) = stopParity E D x (Sum.inl c) ∧
      ∀ u, walk E D k (start E D c) = Sum.inr u → u.1 ∉ passed E D x := by
    intro k
    induction k with
    | zero =>
      refine ⟨stopParity_start hc, fun u hu hmem => ?_⟩
      rcases step_of_mem_passed (u := flip u) hmem with e | e | ⟨w, e, -⟩ <;>
        rw [step_flip_of_start_inr hu] at e <;> cases e
      · exact hc.1 rfl
      · exact hc.2 rfl
    | succ k ih =>
      rw [walk_succ]
      rcases hk : walk E D k (start E D c) with y | u <;> rw [hk] at ih
      · exact ⟨ih.1, nofun⟩
      · exact ⟨(stopParity_step (ih.2 u rfl)).trans ih.1,
          fun u' h => not_mem_passed_of_step (ih.2 u rfl) h⟩
  have h := (hinv (2 * p)).1
  rw [walk_start] at h
  have hne : x ≠ arc E D x := (arc_ne E D x).symm
  have e1 : ({x, arc E D x} : Finset (Boundary n s)).filter (fun u => Boundary.Before u c) = {x} := by
    rw [Finset.filter_insert, if_pos h₁, Finset.filter_singleton,
      if_neg fun h => Boundary.before_irrefl _ (Boundary.before_trans h h₂)]
    rfl
  have e2 : ({x, arc E D x} : Finset (Boundary n s)).filter
      (fun u => Boundary.Before u (arc E D c)) = {x, arc E D x} := by
    refine Finset.filter_true_of_mem fun u hu => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact Boundary.before_trans h₁ (Boundary.before_trans h₂ h₃)
    · exact h₃
  simp only [stopParity, Sum.elim_inl, Diagram.parityBefore, e1, e2, Finset.card_pair hne,
    Finset.card_singleton] at h
  exact absurd h (by decide)

/-- A traced curve between the two circles excludes closed curves around the hole that are
formed by the gluing. -/
theorem essentialCircles_eq_zero {b : Point n} {t : Point s}
    (hbt : arc E D (Sum.inl b) = Sum.inr t) : essentialCircles E D = 0 := by
  rw [essentialCircles, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro i - ⟨hclosed, hret, -⟩
  let x : Boundary n s := Sum.inl b
  obtain ⟨w, hw⟩ := Sum.isRight_iff.1 hclosed
  obtain ⟨j, a, hj, hj2, hja⟩ := exists_translate_of_walk hw
  have ha : a ≠ 0 := by
    rintro rfl
    refine hret ⟨⟨j - 1, by omega⟩, ?_⟩
    simp only [Nat.sub_add_cancel hj]
    rw [hja]
    simp [translateState, Point.translate]
  let u0 : State p := ((0, i), true)
  have hper : ∀ m : ℕ, walk E D (m * j) (Sum.inr u0) = Sum.inr (translateState (m * a) u0) := by
    intro m
    induction m with
    | zero => simp [walk_zero, translateState, Point.translate]
    | succ m ih =>
      rw [Nat.succ_mul, walk_add, hja,
        ← Sum.map_inr (Boundary.translate a) (translateState (p := p) a) u0, walk_translate, ih,
        Sum.map_inr]
      simp only [translateState, Point.translate, Sum.inr.injEq, Prod.mk.injEq, and_true, Nat.cast_succ]
      ring
  have hall : ∀ k, ∃ u, walk E D k (Sum.inr u0) = Sum.inr u := fun k =>
    exists_walk_eq_inr (Nat.le_mul_of_pos_right k hj) (hper k)
  have hoff : ∀ k u, walk E D k (Sum.inr u0) = Sum.inr u → u.1 ∉ passed E D x := by
    intro k u hu hmem
    have hstay : ∀ m u', walk E D (m + k) (Sum.inr u0) = Sum.inr u' → u'.1 ∈ passed E D x := by
      intro m
      induction m with
      | zero => intro u' h; rw [zero_add, hu] at h; cases h; exact hmem
      | succ m ih =>
        intro u' h
        rw [Nat.succ_add, walk_succ] at h
        obtain ⟨u'', h''⟩ := hall (m + k)
        rw [h''] at h
        rcases step_of_mem_passed (ih u'' h'') with e | e | ⟨w, e, hw⟩ <;>
          rw [show step E D u'' = Sum.inr u' from h] at e <;> cases e
        exact hw
    have hinj : Set.InjOn (fun m : ℕ => Point.translate ((m + k : ℕ) * a) (0, i)) Set.univ := by
      intro m _ m' _ e
      simpa [Point.translate, ha] using e
    refine (Set.infinite_univ.image hinj) ((passed E D x).finite_toSet.subset ?_)
    rintro _ ⟨m, -, rfl⟩
    have hle : k ≤ (m + k) * j := le_trans (Nat.le_add_left k m) (Nat.le_mul_of_pos_right _ hj)
    exact hstay ((m + k) * j - k) _ (by rw [Nat.sub_add_cancel hle, hper])
  have hpar : ∀ k, stopParity E D x (walk E D k (Sum.inr u0)) =
      stopParity E D x (Sum.inr u0) := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      obtain ⟨u, hu⟩ := hall k
      rw [walk_succ, ← ih, hu]
      exact stopParity_step (hoff k u hu)
  -- the middle points of the curve of `x` are odd in number
  have hodd : ((passed E D x).card : ZMod 2) = 1 := by
    have htot : ((innerSet E D x).card : ZMod 2) = 0 :=
      ZMod.natCast_eq_zero_iff_even.2
        (even_card_of_free_involution _ D.arc D.arc_arc D.arc_ne fun _ => arc_mem_innerSet)
    have hL : ({x, arc E D x} : Finset (Boundary n s)).toLeft = {b} := by
      ext c; simp [x, hbt]
    rw [innerSet, Finset.card_disjSum, hL, Finset.card_singleton, Nat.cast_add] at htot
    generalize ((passed E D x).card : ZMod 2) = c at htot ⊢
    revert c
    decide
  -- a curve around the hole would see both parities
  obtain ⟨R, hR⟩ : ∃ R : ℤ, ∀ v ∈ passed E D x, |v.pos| < R :=
    ⟨(∑ v ∈ passed E D x, |v.pos|) + 1, fun v hv => by
      have := Finset.single_le_sum (f := fun v : Point p => |v.pos|) (fun v _ => abs_nonneg _) hv
      omega⟩
  have hp : (0 : ℤ) < p := by exact_mod_cast Fin.pos i
  have hm : ∀ m : ℕ, Diagram.parityBefore (outerSet E D x)
      (Sum.inl (Point.translate (m * a) (0, i))) =
        Diagram.parityBefore (outerSet E D x) (Sum.inl ((0, i) : Point p)) := by
    intro m
    rw [parityBefore_middle (v := (0, i)) (hoff 0 u0 rfl),
      parityBefore_middle (show Point.translate (m * a) (0, i) ∉ passed E D x from
        hoff _ _ (hper m))]
    have := hpar (m * j)
    rw [hper m] at this
    exact this
  have hlow : ∀ v : Point p, v.pos ≤ -R →
      Diagram.parityBefore (outerSet E D x) (Sum.inl v) = 0 := by
    intro v hv
    rw [Diagram.parityBefore, Finset.filter_eq_empty_iff.2, Finset.card_empty, Nat.cast_zero]
    rintro (u | u) hu h
    · simp only [outerSet, Finset.inl_mem_disjSum] at hu
      have := abs_lt.1 (hR u hu)
      simp only [Boundary.Before] at h
      omega
    · simp [Boundary.Before] at h
  have hhigh : ∀ v : Point p, R ≤ v.pos →
      Diagram.parityBefore (outerSet E D x) (Sum.inl v) = 1 := by
    intro v hv
    have : ((outerSet E D x).filter fun u => Boundary.Before u (Sum.inl v)) =
        (passed E D x).disjSum ∅ := by
      ext (u | u) <;> rw [Finset.mem_filter]
      · simp only [outerSet, Finset.inl_mem_disjSum, Boundary.Before]
        exact ⟨And.left, fun h => ⟨h, by have := abs_lt.1 (hR u h); omega⟩⟩
      · simp [outerSet, Boundary.Before]
    rw [Diagram.parityBefore, this, Finset.card_disjSum, Finset.card_empty, add_zero, hodd]
  -- reduce to translations in both directions
  obtain ⟨N, hN⟩ : ∃ N : ℕ, R + i.val + p ≤ (N : ℤ) :=
    ⟨(R + i.val + p).toNat, Int.self_le_toNat _⟩
  have hback : Diagram.parityBefore (outerSet E D x)
      (Sum.inl (Point.translate (-(N * a)) (0, i))) =
        Diagram.parityBefore (outerSet E D x) (Sum.inl ((0, i) : Point p)) := by
    have hw : walk E D (N * j) (Sum.inr (translateState (-(N * a)) u0)) = Sum.inr u0 := by
      rw [← Sum.map_inr (Boundary.translate (-(N * a : ℤ))) (translateState (p := p) (-(N * a)))
        u0, walk_translate, hper N, Sum.map_inr]
      simp [translateState, Point.translate, u0]
    have hw' := walk_flip hw
    have hoff' : ((translateState (-(N * a : ℤ)) u0).1) ∉ passed E D x := by
      intro hmem
      have hstay : ∀ m u', walk E D m (Sum.inr (translateState (-(N * a : ℤ)) u0)) = Sum.inr u' →
          u'.1 ∈ passed E D x := by
        intro m
        induction m with
        | zero => intro u' h; cases h; exact hmem
        | succ m ih =>
          intro u' h
          rw [walk_succ] at h
          rcases hu : walk E D m (Sum.inr (translateState (-(N * a : ℤ)) u0)) with y | u''
          · rw [hu] at h; cases h
          · rw [hu] at h
            rcases step_of_mem_passed (ih u'' hu) with e | e | ⟨w, e, hw⟩ <;>
              rw [show step E D u'' = Sum.inr u' from h] at e <;> cases e
            exact hw
      exact hoff 0 u0 rfl (hstay _ _ hw)
    have hpar' : ∀ m u', walk E D m (Sum.inr (translateState (-(N * a : ℤ)) u0)) = Sum.inr u' →
        u'.1 ∉ passed E D x ∧ stopParity E D x (Sum.inr u') =
          stopParity E D x (Sum.inr (translateState (-(N * a : ℤ)) u0)) := by
      intro m
      induction m with
      | zero => intro u' h; cases h; exact ⟨hoff', rfl⟩
      | succ m ih =>
        intro u' h
        rw [walk_succ] at h
        rcases hu : walk E D m (Sum.inr (translateState (-(N * a : ℤ)) u0)) with y | u''
        · rw [hu] at h; cases h
        · rw [hu] at h
          refine ⟨not_mem_passed_of_step (ih u'' hu).1 h, ?_⟩
          rw [← h]
          exact (stopParity_step (ih u'' hu).1).trans (ih u'' hu).2
    have := (hpar' _ _ hw).2
    rw [parityBefore_middle (v := (0, i)) (hoff 0 u0 rfl)]
    rw [show Point.translate (-(N * a : ℤ)) (0, i) =
      (translateState (-(N * a : ℤ)) u0).1 from rfl, parityBefore_middle hoff']
    exact this.symm
  have hfwd := hm N
  have hN' : (N : ℤ) ≤ N * |a| := le_mul_of_one_le_right (by positivity) (Int.one_le_abs ha)
  have hpos : ∀ c : ℤ, (Point.translate c ((0, i) : Point p)).pos = c * p + i.val := fun c => by
    simp [Point.pos, Point.translate]
  rcases lt_or_gt_of_ne ha with hneg | hposa
  · rw [abs_of_neg hneg] at hN'
    rw [hlow _ (by rw [hpos]; nlinarith)] at hfwd
    rw [hhigh _ (by rw [hpos]; nlinarith), ← hfwd] at hback
    exact absurd hback (by decide)
  · rw [abs_of_pos hposa] at hN'
    rw [hhigh _ (by rw [hpos]; nlinarith)] at hfwd
    rw [hlow _ (by rw [hpos]; nlinarith), ← hfwd] at hback
    exact absurd hback (by decide)

/-- **A glued curve between the two circles excludes all closed curves around the hole.** -/
theorem loops_eq_zero (E : Diagram p s) (D : Diagram n p) (b : Point n)
    (h : (arc E D (Sum.inl b)).isRight) :
    D.loops + E.loops + essentialCircles E D = 0 := by
  obtain ⟨t, ht⟩ := Sum.isRight_iff.1 h
  rw [essentialCircles_eq_zero ht, add_zero]
  have hD : (D.arc (Sum.inl b)).isRight := by
    rcases hb : D.arc (Sum.inl b) with b' | v
    · rw [← eq_arc_of_walk (k := 0) (y := Sum.inl b') (by simp [walk_zero, start, hb])] at ht
      cases ht
    · rfl
  have hE : (E.adjoint.arc (Sum.inl t)).isRight := by
    rcases hv : E.arc (Sum.inr t) with v | t'
    · simp [Diagram.adjoint, hv]
    · have := eq_arc_of_walk (E := E) (D := D) (x := Sum.inr t) (k := 0) (y := Sum.inr t')
        (by simp [walk_zero, start, hv])
      rw [← ht, arc_arc] at this
      cases this
  rw [D.loops_eq_zero b hD, zero_add]
  exact E.adjoint.loops_eq_zero t hE

end Gluing

end AnnularTL
