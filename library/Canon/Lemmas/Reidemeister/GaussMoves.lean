/-
Removing crossings from a signed Gauss code; kinks, bigons and triangles of a signed Gauss code.
-/
import Canon.Lemmas.Reidemeister.GaussCode
import Mathlib.GroupTheory.Perm.Basic

/-!
# Local configurations of signed Gauss codes

The three Reidemeister moves read on signed Gauss codes in permutation form
(`Reidemeister.GaussCode`).

* `Reidemeister.GaussCode.kill G x`: the code `G` in which the crossing `x` has been removed from
  the components through it: the two passages of `x` are skipped by the successor permutation and
  become fixed points, and a component that met no other crossing becomes a component without
  crossings.  The set of crossings is kept, so that several crossings can be removed in a row
  (`Reidemeister.GaussCode.killList`).
* `Reidemeister.GaussCode.Embeds G₀ G f`: the code `G₀` is the code `G` read on the crossings in
  the range of the injection `f`.
* `Reidemeister.GaussCode.IsKink G x`: the two passages of `x` follow each other.
* `Reidemeister.GaussCode.IsBigon G x y`: one strand passes over another one at `x` and then at
  `y`, the two passages of the lower strand follow each other as well, and the crossings have
  opposite signs.
* `Reidemeister.GaussCode.IsTriangle G x y z dT dM dB`: three strands, top, middle and bottom,
  cross pairwise at `x` (top over middle), `y` (top over bottom), `z` (middle over bottom), the
  two passages of each strand follow each other, in the orders told by the three bits, and the
  signs are those of three lines in the plane that bound a triangle.
* `Reidemeister.GaussCode.triangleFlip G x y z`: the code in which, along each of the three
  strands, the two passages have changed places.
-/

namespace Reidemeister

/-! ### Removing a point from a cycle of a permutation -/

/-- The permutation `σ` with the point `q` taken out of its cycle: the point before `q` is sent to
the point after `q`, and `q` becomes a fixed point. -/
def skipPoint {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (q : α) : Equiv.Perm α :=
  Equiv.swap q (σ q) * σ

/-- The skipped point is a fixed point. -/
theorem skipPoint_self {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (q : α) :
    skipPoint σ q q = q := by
  simp [skipPoint]

/-- The predecessor of the skipped point is sent to its successor. -/
theorem skipPoint_apply_of_eq {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q p : α}
    (h : σ p = q) : skipPoint σ q p = σ q := by
  simp [skipPoint, h]

/-- Away from the skipped point and its predecessor nothing changes. -/
theorem skipPoint_apply_of_ne {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q p : α}
    (h : σ p ≠ q) (hp : p ≠ q) : skipPoint σ q p = σ p := by
  have h2 : σ p ≠ σ q := fun h' => hp (σ.injective h')
  simp [skipPoint, Equiv.swap_apply_of_ne_of_ne h h2]

/-- The point `q` is fixed by `skipPoint σ q' ` exactly when `σ` fixes it or exchanges it with
`q'`. -/
theorem skipPoint_eq_self_iff {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q q' : α}
    (h : q ≠ q') : skipPoint σ q' q = q ↔ σ q = q ∨ (σ q = q' ∧ σ q' = q) := by
  by_cases h1 : σ q = q'
  · rw [skipPoint_apply_of_eq σ h1]
    constructor
    · intro h2
      exact Or.inr ⟨h1, h2⟩
    · rintro (h2 | ⟨_, h2⟩)
      · exact absurd (h2.symm.trans h1) h
      · exact h2
  · rw [skipPoint_apply_of_ne σ h1 h]
    constructor
    · exact Or.inl
    · rintro (h2 | ⟨h2, _⟩)
      · exact h2
      · exact absurd h2 h1

/-- Taking two different points out of the cycles of a permutation. -/
def skipTwo {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (q q' : α) : Equiv.Perm α :=
  skipPoint (skipPoint σ q) q'

/-- The second skipped point is a fixed point. -/
theorem skipTwo_right {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) (q q' : α) :
    skipTwo σ q q' q' = q' :=
  skipPoint_self _ _

/-- The first skipped point is a fixed point. -/
theorem skipTwo_left {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q q' : α} (h : q ≠ q') :
    skipTwo σ q q' q = q := by
  have h1 : skipPoint σ q q = q := skipPoint_self σ q
  unfold skipTwo
  rw [skipPoint_apply_of_ne _ _ h, h1]
  rw [h1]
  exact h

/-- A point other than the two removed points is sent by `skipTwo` to the first of its three
successive images that is not a removed point. -/
theorem skipTwo_apply {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q q' p : α} (h : q ≠ q')
    (hp : p ≠ q) (hp' : p ≠ q') :
    skipTwo σ q q' p =
      if σ p ≠ q ∧ σ p ≠ q' then σ p
      else if σ (σ p) ≠ q ∧ σ (σ p) ≠ q' then σ (σ p) else σ (σ (σ p)) := by
  unfold skipTwo
  by_cases h1 : σ p = q
  · -- the first image is `q`
    have e1 : skipPoint σ q p = σ q := skipPoint_apply_of_eq σ h1
    have hσq : σ q ≠ q := fun h' => hp (σ.injective (h1.trans h'.symm))
    rw [if_neg (fun hc => hc.1 h1), h1]
    by_cases h2 : σ q = q'
    · -- the second image is `q'`
      have e2 : skipPoint σ q q' = σ q' := by
        refine skipPoint_apply_of_ne σ ?_ (Ne.symm h)
        intro h'
        exact hp' (σ.injective (h1.trans h'.symm))
      rw [skipPoint_apply_of_eq _ (e1.trans h2), e2, if_neg (fun hc => hc.2 h2), h2]
    · have hne : skipPoint σ q p ≠ q' := by rw [e1]; exact h2
      rw [skipPoint_apply_of_ne _ hne hp', e1, if_pos ⟨hσq, h2⟩]
  · by_cases h2 : σ p = q'
    · -- the first image is `q'`
      have e1 : skipPoint σ q p = q' := (skipPoint_apply_of_ne σ h1 hp).trans h2
      rw [skipPoint_apply_of_eq _ e1, if_neg (fun hc => hc.2 h2), h2]
      have hσq' : σ q' ≠ q' := fun h' => hp' (σ.injective (h2.trans h'.symm))
      by_cases h3 : σ q' = q
      · rw [skipPoint_apply_of_eq σ h3, if_neg (fun hc => hc.1 h3), h3]
      · rw [skipPoint_apply_of_ne σ h3 (Ne.symm h), if_pos ⟨h3, hσq'⟩]
    · have e1 : skipPoint σ q p = σ p := skipPoint_apply_of_ne σ h1 hp
      have hne : skipPoint σ q p ≠ q' := by rw [e1]; exact h2
      rw [skipPoint_apply_of_ne _ hne hp', e1, if_pos ⟨h1, h2⟩]

/-- Removing two different points from the cycles of a permutation in either order gives the same
permutation. -/
theorem skipTwo_comm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {q q' : α} (h : q ≠ q') :
    skipTwo σ q q' = skipTwo σ q' q := by
  ext p
  by_cases hp : p = q
  · subst hp
    rw [skipTwo_left σ h, skipTwo_right]
  by_cases hp' : p = q'
  · subst hp'
    rw [skipTwo_right, skipTwo_left σ (Ne.symm h)]
  rw [skipTwo_apply σ h hp hp', skipTwo_apply σ (Ne.symm h) hp' hp]
  by_cases h1 : σ p ≠ q ∧ σ p ≠ q'
  · have h1' : σ p ≠ q' ∧ σ p ≠ q := h1.symm
    rw [if_pos h1, if_pos h1']
  · have h1' : ¬ (σ p ≠ q' ∧ σ p ≠ q) := fun hc => h1 hc.symm
    rw [if_neg h1, if_neg h1']
    by_cases h2 : σ (σ p) ≠ q ∧ σ (σ p) ≠ q'
    · have h2' : σ (σ p) ≠ q' ∧ σ (σ p) ≠ q := h2.symm
      rw [if_pos h2, if_pos h2']
    · have h2' : ¬ (σ (σ p) ≠ q' ∧ σ (σ p) ≠ q) := fun hc => h2 hc.symm
      rw [if_neg h2, if_neg h2']

/-- The number of fixed points met when two different points are removed one after the other
from the cycles of a permutation does not depend on the order. -/
theorem ite_add_ite_skipPoint_comm {α : Type*} [DecidableEq α] (τ : Equiv.Perm α) {a b : α}
    (h : a ≠ b) :
    (if τ a = a then 1 else 0) + (if skipPoint τ a b = b then 1 else 0) =
      (if τ b = b then 1 else 0) + (if skipPoint τ b a = a then (1 : ℕ) else 0) := by
  simp only [skipPoint_eq_self_iff τ h.symm, skipPoint_eq_self_iff τ h]
  by_cases ha : τ a = a <;> by_cases hb : τ b = b
  · simp [ha, hb]
  · have h' : τ b ≠ a := fun h' => h (τ.injective (ha.trans h'.symm))
    simp [ha, hb, h']
  · have h' : τ a ≠ b := fun h' => h (τ.injective (h'.trans hb.symm))
    simp [ha, hb, h']
  · simp [ha, hb, and_comm]

/-- The permutation `σ` with the points of a list removed from its cycles, the last entry of the
list first. -/
def skipList {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) : List α → Equiv.Perm α
  | [] => σ
  | q :: l => skipPoint (skipList σ l) q

/-- The number of points of a list that are fixed points at the moment of their removal, when the
points of the list are removed from the cycles of `σ` one after the other, the last entry of the
list first. -/
def skipCount {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) : List α → ℕ
  | [] => 0
  | q :: l => skipCount σ l + (if skipList σ l q = q then 1 else 0)

/-- Removing the points of a list without repetition from the cycles of a permutation does not
depend on the order of the list, and neither does the number of fixed points met on the way. -/
theorem skipList_perm {α : Type*} [DecidableEq α] (σ : Equiv.Perm α) {l l' : List α}
    (h : l.Perm l') (hnd : l.Nodup) :
    skipList σ l = skipList σ l' ∧ skipCount σ l = skipCount σ l' := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | cons x _ ih =>
    obtain ⟨e1, e2⟩ := ih (List.nodup_cons.1 hnd).2
    constructor
    · change skipPoint (skipList σ _) x = skipPoint (skipList σ _) x
      rw [e1]
    · change skipCount σ _ + (if skipList σ _ x = x then 1 else 0) =
        skipCount σ _ + (if skipList σ _ x = x then 1 else 0)
      rw [e1, e2]
  | swap x y l =>
    have hxy : y ≠ x := fun h' => by
      rw [h'] at hnd
      exact (List.nodup_cons.1 hnd).1 List.mem_cons_self
    constructor
    · exact skipTwo_comm (skipList σ l) (Ne.symm hxy)
    · change skipCount σ l + (if skipList σ l x = x then 1 else 0) +
          (if skipPoint (skipList σ l) x y = y then 1 else 0) =
        skipCount σ l + (if skipList σ l y = y then 1 else 0) +
          (if skipPoint (skipList σ l) y x = x then 1 else 0)
      rw [add_assoc, add_assoc, ite_add_ite_skipPoint_comm (skipList σ l) (Ne.symm hxy)]
  | trans h1 _ ih1 ih2 =>
    obtain ⟨e1, e2⟩ := ih1 hnd
    obtain ⟨e3, e4⟩ := ih2 (h1.nodup_iff.1 hnd)
    exact ⟨e1.trans e3, e2.trans e4⟩

namespace GaussCode

variable {C C₀ : Type*}

/-! ### Removing crossings -/

section Kill

variable [DecidableEq C]

/-- The signed Gauss code `G` with the crossing `x` removed from the components through it.  The
two passages of `x` are skipped and become fixed points of the successor permutation; every
component that passes through `x` and through no other crossing is counted as a component without
crossings: one if the lower passage at `x` is alone on its component, one more if the upper
passage is alone on its component or if the two passages of `x` form a component. -/
def kill (G : GaussCode C) (x : C) : GaussCode C where
  nxt := skipTwo G.nxt (x, false) (x, true)
  sgn := G.sgn
  loops := G.loops + (if G.nxt (x, false) = (x, false) then 1 else 0) +
    (if skipPoint G.nxt (x, false) (x, true) = (x, true) then 1 else 0)

/-- Removing a crossing keeps the signs. -/
@[simp] theorem kill_sgn (G : GaussCode C) (x : C) : (G.kill x).sgn = G.sgn := rfl

/-- The removed crossing is isolated: its passages are fixed points. -/
theorem kill_nxt_self (G : GaussCode C) (x : C) (b : Bool) : (G.kill x).nxt (x, b) = (x, b) := by
  have hne : ((x, false) : C × Bool) ≠ (x, true) := by simp
  cases b
  · exact skipTwo_left _ hne
  · exact skipTwo_right _ _ _

/-- The number of components without crossings after the removal of `x`, in terms of the original
successor permutation. -/
theorem kill_loops (G : GaussCode C) (x : C) :
    (G.kill x).loops = G.loops + (if G.nxt (x, false) = (x, false) then 1 else 0) +
      (if G.nxt (x, true) = (x, true) ∨
        (G.nxt (x, true) = (x, false) ∧ G.nxt (x, false) = (x, true)) then 1 else 0) := by
  have hne : ((x, true) : C × Bool) ≠ (x, false) := by simp
  have h := skipPoint_eq_self_iff G.nxt hne
  simp only [kill, h]

/-- The signed Gauss code `G` with the crossings of the list `cs` removed, the last entry of the
list first. -/
def killList (G : GaussCode C) : List C → GaussCode C
  | [] => G
  | c :: cs => (G.killList cs).kill c

/-- Removing no crossing changes nothing. -/
@[simp] theorem killList_nil (G : GaussCode C) : G.killList [] = G := rfl

/-- Removing the crossings of a list, the head last. -/
@[simp] theorem killList_cons (G : GaussCode C) (c : C) (cs : List C) :
    G.killList (c :: cs) = (G.killList cs).kill c := rfl

/-- Removing crossings keeps the signs. -/
@[simp] theorem killList_sgn (G : GaussCode C) (cs : List C) : (G.killList cs).sgn = G.sgn := by
  induction cs with
  | nil => rfl
  | cons c cs ih => rw [killList_cons, kill_sgn, ih]

/-- The passages of the crossings of a list. -/
def passagesOf (cs : List C) : List (C × Bool) := cs.flatMap fun c => [(c, true), (c, false)]

/-- The successor permutation of a code with the crossings of a list removed is the successor
permutation with the passages of these crossings removed from its cycles. -/
theorem killList_nxt (G : GaussCode C) (cs : List C) :
    (G.killList cs).nxt = skipList G.nxt (passagesOf cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change skipTwo (G.killList cs).nxt (c, false) (c, true) = _
    rw [ih]
    rfl

/-- The components without crossings gained by the removal of the crossings of a list are
counted by the passages that are alone on their component at the moment of their removal. -/
theorem killList_loops (G : GaussCode C) (cs : List C) :
    (G.killList cs).loops = G.loops + skipCount G.nxt (passagesOf cs) := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    change (G.killList cs).loops +
        (if (G.killList cs).nxt (c, false) = (c, false) then 1 else 0) +
        (if skipPoint (G.killList cs).nxt (c, false) (c, true) = (c, true) then 1 else 0) = _
    rw [ih, killList_nxt]
    change _ = G.loops + (skipCount G.nxt (passagesOf cs) +
        (if skipList G.nxt (passagesOf cs) (c, false) = (c, false) then 1 else 0) +
        (if skipPoint (skipList G.nxt (passagesOf cs)) (c, false) (c, true) = (c, true)
          then 1 else 0))
    ring

/-- Removing the crossings of a list without repetition does not depend on the order of the
list. -/
theorem killList_perm (G : GaussCode C) {cs cs' : List C} (h : cs.Perm cs') (hnd : cs.Nodup) :
    G.killList cs = G.killList cs' := by
  have hp : (passagesOf cs).Perm (passagesOf cs') := List.Perm.flatMap_right _ h
  have hn : (passagesOf cs).Nodup := by
    unfold passagesOf
    rw [List.nodup_flatMap]
    refine ⟨fun c _ => by simp, hnd.imp fun {a b} hab => ?_⟩
    simp [Function.onFun, Ne.symm hab]
  obtain ⟨e1, e2⟩ := skipList_perm G.nxt hp hn
  refine GaussCode.ext ?_ ?_ ?_
  · rw [killList_nxt, killList_nxt, e1]
  · rw [killList_sgn, killList_sgn]
  · rw [killList_loops, killList_loops, e2]

/-- Two different crossings can be removed in either order. -/
theorem kill_comm (G : GaussCode C) {x y : C} (h : x ≠ y) :
    (G.kill x).kill y = (G.kill y).kill x :=
  G.killList_perm (cs := [y, x]) (cs' := [x, y]) (List.Perm.swap x y [])
    (by simp [Ne.symm h])

end Kill

/-- The signed Gauss code `G₀` is the signed Gauss code `G` read on the crossings in the range of
the injection `f`: successors correspond, signs agree, and the two codes have the same number of
components without crossings. -/
def Embeds (G₀ : GaussCode C₀) (G : GaussCode C) (f : C₀ → C) : Prop :=
  Function.Injective f ∧ (∀ p, G.nxt (f p.1, p.2) = (f (G₀.nxt p).1, (G₀.nxt p).2)) ∧
    (∀ c, G.sgn (f c) = G₀.sgn c) ∧ G₀.loops = G.loops

/-- Predecessors correspond under an embedding of signed Gauss codes. -/
theorem Embeds.nxt_symm {G₀ : GaussCode C₀} {G : GaussCode C} {f : C₀ → C} (h : G₀.Embeds G f)
    (p : C₀ × Bool) :
    G.nxt.symm (f p.1, p.2) = (f (G₀.nxt.symm p).1, (G₀.nxt.symm p).2) := by
  rw [Equiv.symm_apply_eq, h.2.1, Equiv.apply_symm_apply]

/-! ### Kinks, bigons, triangles -/

section Local

variable [DecidableEq C]

/-- The crossing `x` is a kink: its two passages follow each other. -/
def IsKink (G : GaussCode C) (x : C) : Prop :=
  G.nxt (x, true) = (x, false) ∨ G.nxt (x, false) = (x, true)

/-- The crossings `x` and `y` bound a bigon: they are different and have opposite signs, the
passage of the upper strand at `x` is followed by its passage at `y`, and the two passages of the
lower strand follow each other, in one order or the other. -/
def IsBigon (G : GaussCode C) (x y : C) : Prop :=
  x ≠ y ∧ G.sgn x ≠ G.sgn y ∧ G.nxt (x, true) = (y, true) ∧
    (G.nxt (x, false) = (y, false) ∨ G.nxt (y, false) = (x, false))

/-- The crossings `x`, `y`, `z` bound a triangle.  The top strand passes over the middle strand at
`x` and over the bottom strand at `y`, the middle strand passes over the bottom strand at `z`.
Along each strand its two passages follow each other: on the top strand `x` comes first if `dT` is
false and `y` comes first otherwise; on the middle strand `x` comes first if `dM` is false; on the
bottom strand `y` comes first if `dB` is false.  The signs are related as for three straight lines
in the plane: the signs of `x` and `y` differ exactly when `dM` and `dB` differ, those of `x` and
`z` exactly when `dT` and `dB` differ. -/
def IsTriangle (G : GaussCode C) (x y z : C) (dT dM dB : Bool) : Prop :=
  x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
    (if dT then G.nxt (y, true) = (x, true) else G.nxt (x, true) = (y, true)) ∧
    (if dM then G.nxt (z, true) = (x, false) else G.nxt (x, false) = (z, true)) ∧
    (if dB then G.nxt (z, false) = (y, false) else G.nxt (y, false) = (z, false)) ∧
    ((G.sgn x != G.sgn y) = (dM != dB)) ∧ ((G.sgn x != G.sgn z) = (dT != dB))

/-- The exchange of passages in a triangle move: along each of the three strands through the
crossings `x` (top over middle), `y` (top over bottom), `z` (middle over bottom) the two passages
change places. -/
def triangleSwap (x y z : C) : Equiv.Perm (C × Bool) :=
  Equiv.swap (x, true) (y, true) * Equiv.swap (x, false) (z, true) *
    Equiv.swap (y, false) (z, false)

/-- The exchange of the two passages of the top strand commutes with that of the middle strand. -/
theorem commute_swap_top_middle {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Commute (Equiv.swap ((x, true) : C × Bool) (y, true)) (Equiv.swap (x, false) (z, true)) :=
  (Equiv.Perm.disjoint_swap_swap (by simp [hxy, hxz, hyz])).commute

/-- The exchange of the two passages of the top strand commutes with that of the bottom strand. -/
theorem commute_swap_top_bottom {x y z : C} (hxy : x ≠ y) (hyz : y ≠ z) :
    Commute (Equiv.swap ((x, true) : C × Bool) (y, true)) (Equiv.swap (y, false) (z, false)) :=
  (Equiv.Perm.disjoint_swap_swap (by simp [hxy, hyz])).commute

/-- The exchange of the two passages of the middle strand commutes with that of the bottom
strand. -/
theorem commute_swap_middle_bottom {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Commute (Equiv.swap ((x, false) : C × Bool) (z, true)) (Equiv.swap (y, false) (z, false)) :=
  (Equiv.Perm.disjoint_swap_swap (by simp [hxy, hxz, hyz])).commute

/-- The exchange of passages in a triangle move, with the strands taken in the order top, bottom,
middle. -/
theorem triangleSwap_eq_top_bottom_middle {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triangleSwap x y z = Equiv.swap (x, true) (y, true) * Equiv.swap (y, false) (z, false) *
      Equiv.swap (z, true) (x, false) := by
  unfold triangleSwap
  rw [Equiv.swap_comm (z, true) (x, false), mul_assoc, mul_assoc,
    (commute_swap_middle_bottom hxy hxz hyz).eq]

/-- The exchange of passages in a triangle move, with the strands taken in the order middle,
bottom, top. -/
theorem triangleSwap_eq_middle_bottom_top {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triangleSwap x y z = Equiv.swap (x, false) (z, true) * Equiv.swap (z, false) (y, false) *
      Equiv.swap (y, true) (x, true) := by
  unfold triangleSwap
  rw [Equiv.swap_comm (z, false) (y, false), Equiv.swap_comm (y, true) (x, true),
    ((commute_swap_top_middle hxy hxz hyz).symm.mul_left
      (commute_swap_top_bottom hxy hyz).symm).eq, mul_assoc]

/-- The exchange of passages in a triangle move, with the strands taken in the order bottom,
middle, top. -/
theorem triangleSwap_eq_bottom_middle_top {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    triangleSwap x y z = Equiv.swap (y, false) (z, false) * Equiv.swap (z, true) (x, false) *
      Equiv.swap (x, true) (y, true) := by
  unfold triangleSwap
  rw [Equiv.swap_comm (z, true) (x, false),
    ((commute_swap_top_bottom hxy hyz).symm.mul_left
      (commute_swap_top_middle hxy hxz hyz).symm).eq,
    (commute_swap_middle_bottom hxy hxz hyz).symm.eq, mul_assoc]

/-- The exchange of passages in a triangle move is an involution. -/
theorem triangleSwap_inv {x y z : C} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (triangleSwap x y z)⁻¹ = triangleSwap x y z := by
  unfold triangleSwap
  rw [mul_inv_rev, mul_inv_rev, Equiv.swap_inv, Equiv.swap_inv, Equiv.swap_inv,
    (commute_swap_top_middle hxy hxz hyz).symm.eq,
    ((commute_swap_top_bottom hxy hyz).symm.mul_right
      (commute_swap_middle_bottom hxy hxz hyz).symm).eq]

/-- The signed Gauss code after a triangle move at the crossings `x`, `y`, `z`: along each of the
three strands the two passages have changed places; the signs are kept. -/
def triangleFlip (G : GaussCode C) (x y z : C) : GaussCode C where
  nxt := triangleSwap x y z * G.nxt * triangleSwap x y z
  sgn := G.sgn
  loops := G.loops

end Local

end GaussCode

end Reidemeister
