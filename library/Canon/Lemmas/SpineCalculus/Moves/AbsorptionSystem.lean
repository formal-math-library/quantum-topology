/-
Elimination of free vertices from sequences of moves.
-/
import Mathlib.Logic.Relation
import Mathlib.Order.Basic

/-!
# Absorption systems

The combinatorial induction that makes triangulations with a Hamiltonian link connected by
H-moves, stated over abstract states.

A state stands for a triangulation with a set of edges forming a link; its level is the number of
its vertices off the link. A marked state is a state with one chosen such vertex. Growing the star
of the chosen vertex by a 2–3 move brings it next to an edge of the link, and reducing then
reroutes that edge through it, which lowers the level by one. Adding puts a new free vertex into a
tetrahedron. The axioms of `SpineCalculus.AbsorptionSystem` speak about single steps only.

## Main definitions

* `SpineCalculus.AbsorptionSystem`: states, moves, growing, reducing and adding, with their
  one-step properties.
* `SpineCalculus.AbsorptionSystem.Lands`: the states of level zero reached by growing and reducing.

## Main statements

* `SpineCalculus.AbsorptionSystem.eqvGen_move_of_eqvGen_free`: two states of level zero that moves
  and additions join are joined by moves alone.
-/

namespace SpineCalculus

open Relation

universe u

/-- A state is reached from a marked state by growing it some number of times and then reducing
it. -/
def Reaches {P : Type u} {S : Type u} (G : P → P → Prop) (R : P → S → Prop) (p : P) (x : S) :
    Prop :=
  ∃ q, ReflTransGen G p q ∧ R q x

/-- What is reached from a grown state is reached from the state before. -/
theorem Reaches.of_desc {P : Type u} {S : Type u} {G : P → P → Prop} {R : P → S → Prop}
    {p q : P} {x : S} (h : ReflTransGen G p q) (hx : Reaches G R q x) : Reaches G R p x :=
  let ⟨r, hr, hx⟩ := hx
  ⟨r, h.trans hr, hx⟩

/-- States with levels, marked states, and the steps between them, with the one-step properties
from which free vertices can be eliminated from any chain of steps. -/
structure AbsorptionSystem where
  /-- The states. -/
  State : Type u
  /-- The marked states. -/
  Pt : Type u
  /-- The state beneath a marked state. -/
  state : Pt → State
  /-- The number of free vertices. -/
  level : State → ℕ
  /-- The measure that growing lowers. -/
  outside : Pt → ℕ
  /-- The moves within one level. -/
  Move : State → State → Prop
  /-- Growing the star of the marked vertex. -/
  Grow : Pt → Pt → Prop
  /-- Absorbing the marked vertex into the link. -/
  Red : Pt → State → Prop
  /-- A move together with the place of the marked vertex after it. -/
  MarkedMove : Pt → Pt → Prop
  /-- Adding a free vertex to a state, the new vertex being marked. -/
  Add : State → Pt → Prop
  /-- An old marked vertex before and after the addition of another free vertex. -/
  AddOther : Pt → Pt → Prop
  level_move : ∀ {s s'}, Move s s' → level s = level s'
  exists_pt : ∀ {s}, 0 < level s → ∃ P, state P = s
  outside_grow : ∀ {P Q}, Grow P Q → outside Q < outside P
  grow_move : ∀ {P Q}, Grow P Q → Move (state P) (state Q)
  markedMove_move : ∀ {P Q}, MarkedMove P Q → Move (state P) (state Q)
  move_lift : ∀ {P s'}, Move (state P) s' → ∃ P', state P' = s' ∧ MarkedMove P P'
  move_lift_back : ∀ {s P'}, Move s (state P') → ∃ P, state P = s ∧ MarkedMove P P'
  level_red : ∀ {P x}, Red P x → level (state P) = level x + 1
  level_add : ∀ {x P}, Add x P → level (state P) = level x + 1
  exists_grow : ∀ {P}, (∀ x, ¬ Red P x) → ∃ Q, Grow P Q
  red_grow : ∀ {P Q x}, Red P x → Grow P Q → ∃ y, Red Q y ∧ EqvGen Move x y
  red_red : ∀ {P x y}, Red P x → Red P y → EqvGen Move x y ∨ ∃ Q, Grow P Q
  grow_grow : ∀ {P Q₁ Q₂}, (∀ x, ¬ Red P x) → Grow P Q₁ → Grow P Q₂ →
    ReflTransGen (fun Q Q' => Grow P Q ∧ Grow P Q' ∧ ∃ R, Grow Q R ∧ Grow Q' R) Q₁ Q₂
  markedMove_step : ∀ {P P'}, MarkedMove P P' →
    (∃ x x', Reaches Grow Red P x ∧ Reaches Grow Red P' x' ∧ EqvGen Move x x') ∨
      ∃ Q Q', ReflTransGen Grow P Q ∧ ReflTransGen Grow P' Q' ∧ MarkedMove Q Q' ∧
        outside Q < outside P
  add_red : ∀ {x P}, Add x P → ∃ P' y,
    EqvGen (fun Q Q' => MarkedMove Q Q' ∨ Grow Q Q') P P' ∧ Red P' y ∧ EqvGen Move x y
  exists_add : ∀ P, ∃ x P', EqvGen (fun Q Q' => MarkedMove Q Q' ∨ Grow Q Q') P P' ∧ Add x P'
  add_other : ∀ {x P P'}, Add x P → state P' = state P →
    P' = P ∨ ∃ Q, state Q = x ∧ AddOther Q P'
  addOther_step : ∀ {Q P}, AddOther Q P →
    (∃ y P', Reaches Grow Red Q y ∧ Reaches Grow Red P (state P') ∧ Add y P') ∨
      ∃ Q' P', ReflTransGen Grow Q Q' ∧
        EqvGen (fun R R' => MarkedMove R R' ∨ Grow R R') P P' ∧ AddOther Q' P' ∧
          outside Q' < outside Q

namespace AbsorptionSystem

variable {A : AbsorptionSystem.{u}}

/-- Marked states joined by moves that carry the mark and by growing. -/
def Joined (A : AbsorptionSystem.{u}) : A.Pt → A.Pt → Prop :=
  EqvGen fun Q Q' => A.MarkedMove Q Q' ∨ A.Grow Q Q'

/-- States joined by moves have the same level. -/
theorem level_eq_of_eqvGen {s s' : A.State} (h : EqvGen A.Move s s') :
    A.level s = A.level s' := by
  induction h with
  | rel _ _ h => exact A.level_move h
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- Every marked state reaches a state by growing and reducing. -/
theorem exists_reaches : ∀ P : A.Pt, ∃ x, Reaches A.Grow A.Red P x := by
  suffices h : ∀ (m : ℕ) (P : A.Pt), A.outside P = m → ∃ x, Reaches A.Grow A.Red P x from
    fun P => h _ P rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro P hm
    by_cases hP : ∃ x, A.Red P x
    · obtain ⟨x, hx⟩ := hP
      exact ⟨x, P, .refl, hx⟩
    · simp only [not_exists] at hP
      obtain ⟨Q, hQ⟩ := A.exists_grow hP
      obtain ⟨x, hx⟩ := ih _ (hm ▸ A.outside_grow hQ) Q rfl
      exact ⟨x, hx.of_desc (.single hQ)⟩

/-- Growing and reducing a marked state gives one state up to moves. -/
theorem reaches_unique : ∀ (P : A.Pt) {x y : A.State},
    Reaches A.Grow A.Red P x → Reaches A.Grow A.Red P y → EqvGen A.Move x y := by
  suffices h : ∀ (m : ℕ) (P : A.Pt), A.outside P = m → ∀ {x y : A.State},
      Reaches A.Grow A.Red P x → Reaches A.Grow A.Red P y → EqvGen A.Move x y from
    fun P => h _ P rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro P hm x y hx hy
    have ihQ : ∀ {Q : A.Pt}, A.Grow P Q → ∀ {a b : A.State},
        Reaches A.Grow A.Red Q a → Reaches A.Grow A.Red Q b → EqvGen A.Move a b :=
      fun hQ => ih _ (hm ▸ A.outside_grow hQ) _ rfl
    by_cases hP : ∃ z, A.Red P z
    · obtain ⟨z, hz⟩ := hP
      have key : ∀ {w : A.State}, Reaches A.Grow A.Red P w → EqvGen A.Move z w := by
        rintro w ⟨R, hR, hw⟩
        obtain rfl | ⟨Q, hPQ, hQR⟩ := hR.cases_head
        · obtain h | ⟨Q, hQ⟩ := A.red_red hz hw
          · exact h
          · obtain ⟨z', hz', hzz'⟩ := A.red_grow hz hQ
            obtain ⟨w', hw', hww'⟩ := A.red_grow hw hQ
            exact hzz'.trans _ _ _ ((ihQ hQ ⟨Q, .refl, hz'⟩ ⟨Q, .refl, hw'⟩).trans _ _ _
              (hww'.symm _ _))
        · obtain ⟨z', hz', hzz'⟩ := A.red_grow hz hPQ
          exact hzz'.trans _ _ _ (ihQ hPQ ⟨Q, .refl, hz'⟩ ⟨R, hQR, hw⟩)
      exact ((key hx).symm _ _).trans _ _ _ (key hy)
    · simp only [not_exists] at hP
      obtain ⟨R, hR, hRx⟩ := hx
      obtain ⟨R', hR', hRy⟩ := hy
      obtain rfl | ⟨Q₁, h₁, h₁'⟩ := hR.cases_head
      · exact absurd hRx (hP x)
      obtain rfl | ⟨Q₂, h₂, h₂'⟩ := hR'.cases_head
      · exact absurd hRy (hP y)
      suffices h : ∀ {Q : A.Pt}, ReflTransGen (fun Q Q' => A.Grow P Q ∧ A.Grow P Q' ∧
          ∃ R, A.Grow Q R ∧ A.Grow Q' R) Q₁ Q →
          ∀ {w : A.State}, Reaches A.Grow A.Red Q w → EqvGen A.Move x w from
        h (A.grow_grow hP h₁ h₂) ⟨R', h₂', hRy⟩
      intro Q hQ
      induction hQ with
      | refl => exact fun hw => ihQ h₁ ⟨R, h₁', hRx⟩ hw
      | tail _ hstep ih₁ =>
        obtain ⟨hB, hC, S, hS, hS'⟩ := hstep
        intro w hw
        obtain ⟨z, hz⟩ := exists_reaches S
        exact (ih₁ (hz.of_desc (.single hS))).trans _ _ _ (ihQ hC (hz.of_desc (.single hS')) hw)

/-- A marked move does not change, up to moves, what is reached. -/
theorem reaches_markedMove : ∀ {P P' : A.Pt}, A.MarkedMove P P' → ∀ {x x' : A.State},
    Reaches A.Grow A.Red P x → Reaches A.Grow A.Red P' x' → EqvGen A.Move x x' := by
  suffices h : ∀ (m : ℕ) (P P' : A.Pt), A.outside P = m → A.MarkedMove P P' → ∀ {x x' : A.State},
      Reaches A.Grow A.Red P x → Reaches A.Grow A.Red P' x' → EqvGen A.Move x x' from
    fun {P P'} => h _ P P' rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro P P' hm hPP' x x' hx hx'
    obtain ⟨y, y', hy, hy', h⟩ | ⟨Q, Q', hQ, hQ', hQQ', hlt⟩ := A.markedMove_step hPP'
    · exact (reaches_unique P hx hy).trans _ _ _ (h.trans _ _ _ (reaches_unique P' hy' hx'))
    · obtain ⟨y, hy⟩ := exists_reaches Q
      obtain ⟨y', hy'⟩ := exists_reaches Q'
      exact (reaches_unique P hx (hy.of_desc hQ)).trans _ _ _
        ((ih _ (hm ▸ hlt) Q Q' rfl hQQ' hy hy').trans _ _ _
          (reaches_unique P' (hy'.of_desc hQ') hx'))

/-- Joined marked states reach the same states up to moves. -/
theorem Joined.eqvGen_reaches {P P' : A.Pt} (h : A.Joined P P') {x x' : A.State}
    (hx : Reaches A.Grow A.Red P x) (hx' : Reaches A.Grow A.Red P' x') :
    EqvGen A.Move x x' := by
  induction h generalizing x x' with
  | rel _ _ h =>
    obtain h | h := h
    · exact reaches_markedMove h hx hx'
    · exact reaches_unique _ hx (Reaches.of_desc (.single h) hx')
  | refl => exact reaches_unique _ hx hx'
  | symm _ _ _ ih => exact (ih hx' hx).symm _ _
  | trans _ Q _ _ _ ih ih' =>
    obtain ⟨y, hy⟩ := exists_reaches Q
    exact (ih hx hy).trans _ _ _ (ih' hy hx')

/-- Joined marked states lie over states joined by moves. -/
theorem Joined.eqvGen_state {P P' : A.Pt} (h : A.Joined P P') :
    EqvGen A.Move (A.state P) (A.state P') := by
  induction h with
  | rel _ _ h => exact .rel _ _ (h.elim A.markedMove_move A.grow_move)
  | refl => exact .refl _
  | symm _ _ _ ih => exact ih.symm _ _
  | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'

/-- Any mark can be carried along states joined by moves. -/
theorem exists_joined_of_eqvGen {s s' : A.State} (h : EqvGen A.Move s s') :
    (∀ P, A.state P = s → ∃ P', A.state P' = s' ∧ A.Joined P P') ∧
      ∀ P', A.state P' = s' → ∃ P, A.state P = s ∧ A.Joined P' P := by
  induction h with
  | rel _ _ h =>
    constructor
    · rintro P rfl
      obtain ⟨P', hP', hm⟩ := A.move_lift h
      exact ⟨P', hP', .rel _ _ (.inl hm)⟩
    · rintro P' rfl
      obtain ⟨P, hP, hm⟩ := A.move_lift_back h
      exact ⟨P, hP, .symm _ _ (.rel _ _ (.inl hm))⟩
  | refl => exact ⟨fun P hP => ⟨P, hP, .refl _⟩, fun P hP => ⟨P, hP, .refl _⟩⟩
  | symm _ _ _ ih => exact ⟨ih.2, ih.1⟩
  | trans _ _ _ _ _ ih ih' =>
    constructor
    · intro P hP
      obtain ⟨Q, hQ, hPQ⟩ := ih.1 P hP
      obtain ⟨R, hR, hQR⟩ := ih'.1 Q hQ
      exact ⟨R, hR, hPQ.trans _ _ _ hQR⟩
    · intro P hP
      obtain ⟨Q, hQ, hPQ⟩ := ih'.2 P hP
      obtain ⟨R, hR, hQR⟩ := ih.2 Q hQ
      exact ⟨R, hR, hPQ.trans _ _ _ hQR⟩

/-- A state of level zero lands on itself; another one lands where a reduced growth of one of
its marks lands. -/
inductive Lands (A : AbsorptionSystem.{u}) : A.State → A.State → Prop
  | zero {s : A.State} : A.level s = 0 → Lands A s s
  | step {P : A.Pt} {x a : A.State} : Reaches A.Grow A.Red P x → Lands A x a →
      Lands A (A.state P) a

/-- The level of a reached state is one less. -/
theorem level_of_reaches {P : A.Pt} {x : A.State} (h : Reaches A.Grow A.Red P x) :
    A.level (A.state P) = A.level x + 1 := by
  obtain ⟨Q, hQ, hx⟩ := h
  have hPQ : EqvGen A.Move (A.state P) (A.state Q) := by
    clear hx
    induction hQ with
    | refl => exact .refl _
    | tail _ h ih => exact ih.trans _ _ _ (.rel _ _ (A.grow_move h))
  exact (level_eq_of_eqvGen hPQ).trans (A.level_red hx)

/-- Every state lands. -/
theorem exists_lands : ∀ (n : ℕ) (s : A.State), A.level s = n → ∃ a, A.Lands s a := by
  intro n
  induction n with
  | zero => exact fun s hs => ⟨s, .zero hs⟩
  | succ n ih =>
    intro s hs
    obtain ⟨P, rfl⟩ := A.exists_pt (s := s) (hs ▸ n.succ_pos)
    obtain ⟨x, hx⟩ := exists_reaches P
    obtain ⟨a, ha⟩ := ih x (Nat.succ.inj ((level_of_reaches hx).symm.trans hs))
    exact ⟨a, .step hx ha⟩

/-- The landings of states of level at most `n` are unique up to moves, invariant under moves
and invariant under adding a vertex. -/
private structure GoodBelow (A : AbsorptionSystem.{u}) (n : ℕ) : Prop where
  move : ∀ {s s' : A.State}, A.level s < n → EqvGen A.Move s s' → ∀ {a b : A.State},
    A.Lands s a → A.Lands s' b → EqvGen A.Move a b
  add : ∀ {x : A.State} {P : A.Pt}, A.level x + 1 < n → A.Add x P → ∀ {a b : A.State},
    A.Lands x a → A.Lands (A.state P) b → EqvGen A.Move a b

/-- An old mark reaches, after another vertex is added, a state that lands where the old state
lands. -/
private theorem lands_addOther {n : ℕ} (hn : GoodBelow A n) : ∀ {Q P : A.Pt}, A.AddOther Q P →
    A.level (A.state Q) < n → A.level (A.state P) = n → ∀ {y y' a b : A.State},
      Reaches A.Grow A.Red Q y → Reaches A.Grow A.Red P y' → A.Lands y a → A.Lands y' b →
        EqvGen A.Move a b := by
  suffices h : ∀ (m : ℕ) (Q P : A.Pt), A.outside Q = m → A.AddOther Q P →
      A.level (A.state Q) < n → A.level (A.state P) = n → ∀ {y y' a b : A.State},
        Reaches A.Grow A.Red Q y → Reaches A.Grow A.Red P y' → A.Lands y a → A.Lands y' b →
          EqvGen A.Move a b from
    fun {Q P} => h _ Q P rfl
  intro m
  induction m using Nat.strongRecOn with
  | _ m ih =>
    intro Q P hm hQP hlQ hlP y y' a b hy hy' ha hb
    have hy₁ := level_of_reaches hy
    have hy₁' := level_of_reaches hy'
    obtain ⟨z, P', hz, hz', hadd⟩ | ⟨Q', P', hQ', hP', hQP', hlt⟩ := A.addOther_step hQP
    · obtain ⟨c, hc⟩ := exists_lands _ z rfl
      obtain ⟨c', hc'⟩ := exists_lands _ (A.state P') rfl
      have hz₁ := level_of_reaches hz
      have hz₁' := level_of_reaches hz'
      have hadd₁ := A.level_add hadd
      exact (hn.move (by omega) (reaches_unique Q hy hz) ha hc).trans _ _ _
        ((hn.add (by omega) hadd hc hc').trans _ _ _
          (hn.move (by omega) (reaches_unique P hz' hy') hc' hb))
    · obtain ⟨z, hz⟩ := exists_reaches Q'
      obtain ⟨z', hz'⟩ := exists_reaches P'
      obtain ⟨c, hc⟩ := exists_lands _ z rfl
      obtain ⟨c', hc'⟩ := exists_lands _ z' rfl
      have hQQ' : EqvGen A.Move (A.state Q) (A.state Q') := by
        clear hlt hz hQP'
        induction hQ' with
        | refl => exact .refl _
        | tail _ h ih => exact ih.trans _ _ _ (.rel _ _ (A.grow_move h))
      have hl := level_eq_of_eqvGen hQQ'
      have hl' := level_eq_of_eqvGen (Joined.eqvGen_state hP')
      have hz₁' := level_of_reaches hz'
      exact (hn.move (by omega) (reaches_unique Q hy (hz.of_desc hQ')) ha hc).trans _ _ _
        ((ih _ (hm ▸ hlt) Q' P' rfl hQP' (by omega) (by omega) hz hz' hc hc').trans _ _ _
          (hn.move (by omega) (Joined.eqvGen_reaches (hP'.symm _ _) hz' hy') hc' hb))

/-- Whatever vertex is absorbed first, a state lands in one class; adding a vertex does not
change it. -/
private theorem goodBelow : ∀ n : ℕ, GoodBelow A n := by
  intro n
  induction n with
  | zero => exact ⟨fun h => absurd h (Nat.not_lt_zero _), fun h => absurd h (Nat.not_lt_zero _)⟩
  | succ n hn =>
    have unique : ∀ {s a b : A.State}, A.level s = n → A.Lands s a → A.Lands s b →
        EqvGen A.Move a b := by
      intro s a b hs ha hb
      cases ha with
      | zero h0 =>
        cases hb with
        | zero => exact .refl _
        | @step P z _ hz hl =>
          have := level_of_reaches hz
          omega
      | @step P x _ hx hxa =>
        generalize hs' : A.state P = s' at hb
        have := congrArg A.level hs'
        cases hb with
        | zero h0 =>
          have := level_of_reaches hx
          omega
        | @step P' x' _ hx' hxb =>
          have hlx := level_of_reaches hx
          have hlx' := level_of_reaches hx'
          obtain ⟨w, P₂, hPP₂, hadd⟩ := A.exists_add P
          obtain ⟨P₂', hP₂', hJ⟩ := (exists_joined_of_eqvGen (Joined.eqvGen_state hPP₂)).1 P'
            hs'.symm
          obtain ⟨z, hz⟩ := exists_reaches P₂'
          obtain ⟨c, hc⟩ := exists_lands _ z rfl
          have hxz := Joined.eqvGen_reaches hJ hx' hz
          refine EqvGen.trans _ c _ ?_ ((hn.move (by omega) hxz hxb hc).symm _ _)
          obtain rfl | ⟨Q, hQ, hQP⟩ := A.add_other hadd hP₂'
          · exact hn.move (by omega) (Joined.eqvGen_reaches hPP₂ hx hz) hxa hc
          · obtain ⟨R, r, hR, hr, hwr⟩ := A.add_red hadd
            have hxw : EqvGen A.Move x w :=
              (Joined.eqvGen_reaches (hPP₂.trans _ _ _ hR) hx ⟨R, .refl, hr⟩).trans _ _ _
                (hwr.symm _ _)
            obtain ⟨y, hy⟩ := exists_reaches Q
            obtain ⟨d, hd⟩ := exists_lands _ y rfl
            have hwd : A.Lands w d := hQ ▸ Lands.step hy hd
            have hl₂ := level_eq_of_eqvGen (Joined.eqvGen_state hPP₂)
            have := A.level_add hadd
            exact (hn.move (by omega) hxw hxa hwd).trans _ _ _
              (lands_addOther hn hQP (by rw [hQ]; omega) (by rw [hP₂']; omega) hy hz hd hc)
    have move : ∀ {s s' : A.State}, A.level s < n + 1 → EqvGen A.Move s s' → ∀ {a b : A.State},
        A.Lands s a → A.Lands s' b → EqvGen A.Move a b := by
      intro s s' hl hss' a b ha hb
      obtain hl | hl := Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hl)
      · exact hn.move hl hss' ha hb
      cases ha with
      | zero h0 =>
        cases hb with
        | zero => exact hss'
        | @step P z _ hz _ =>
          have := level_of_reaches hz
          have := level_eq_of_eqvGen hss'
          omega
      | @step P x _ hx hxa =>
        obtain ⟨P', rfl, hJ⟩ := (exists_joined_of_eqvGen hss').1 P rfl
        obtain ⟨y, hy⟩ := exists_reaches P'
        obtain ⟨c, hc⟩ := exists_lands _ y rfl
        have hlx := level_of_reaches hx
        exact (hn.move (by omega) (Joined.eqvGen_reaches hJ hx hy) hxa hc).trans _ _ _
          (unique (by rw [← level_eq_of_eqvGen hss', hl]) (.step hy hc) hb)
    refine ⟨move, fun {x P} hl hadd {a b} ha hb => ?_⟩
    have hlP := A.level_add hadd
    obtain ⟨R, r, hR, hr, hxr⟩ := A.add_red hadd
    obtain ⟨y, hy⟩ := exists_reaches P
    obtain ⟨c, hc⟩ := exists_lands _ y rfl
    have hxy : EqvGen A.Move x y :=
      hxr.trans _ _ _ ((Joined.eqvGen_reaches hR hy ⟨R, .refl, hr⟩).symm _ _)
    exact (move (by omega) hxy ha hc).trans _ _ _
      (move (by omega) (.refl _) (Lands.step hy hc) hb)

/-- Two states of level zero that are joined by moves and by additions and removals of free
vertices are joined by moves alone. -/
theorem eqvGen_move_of_eqvGen_free {a b : A.State}
    (h : EqvGen (fun s s' => A.Move s s' ∨ ∃ P, A.Add s P ∧ A.state P = s') a b)
    (ha : A.level a = 0) (hb : A.level b = 0) : EqvGen A.Move a b := by
  suffices key : ∀ {a' b' : A.State}, A.Lands a a' → A.Lands b b' → EqvGen A.Move a' b' from
    key (.zero ha) (.zero hb)
  clear ha hb
  induction h with
  | rel s s' h =>
    intro a' b' ha hb
    obtain h | ⟨P, hP, rfl⟩ := h
    · exact (goodBelow (A.level s + 1)).move (Nat.lt_succ_self _) (.rel _ _ h) ha hb
    · exact (goodBelow (A.level s + 2)).add (Nat.lt_succ_self _) hP ha hb
  | refl s => exact fun {a' b'} ha hb =>
      (goodBelow (A.level s + 1)).move (Nat.lt_succ_self _) (.refl _) ha hb
  | symm _ _ _ ih => exact fun {a' b'} ha hb => (ih hb ha).symm _ _
  | trans _ y _ _ _ ih ih' =>
    intro a' b' ha hb
    obtain ⟨c, hc⟩ := exists_lands _ y rfl
    exact (ih ha hc).trans _ _ _ (ih' hc hb)

end AbsorptionSystem

end SpineCalculus
