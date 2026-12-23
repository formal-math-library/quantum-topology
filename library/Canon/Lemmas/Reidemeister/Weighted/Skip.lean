/-
Weights on the arcs of a permutation when points are taken out of its cycles.
-/
import Canon.Lemmas.Reidemeister.GaussMoves
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Multiset.MapFold
import Mathlib.Tactic.Abel

/-!
# Weights on cycles and the removal of points

Let `σ` be a permutation and let every point `p` carry a weight `ω p`, thought of as the weight
of the arc from `p` to `σ p`.  When a point is taken out of its cycle, the weights of the two
arcs at it are added (`Reidemeister.skipWeight`); a cycle that disappears leaves its weight
behind.  Both the weights and the multiset of the weights left behind do not depend on the
order in which points are taken out.

## Main definitions and results

* `Reidemeister.skipWeight`, `Reidemeister.skipListWeight`: the weights after the removal of a
  point and of a list of points.
* `Reidemeister.skipListLoopWeight`: the weights left behind by the cycles that disappear.
* `Reidemeister.skipListWeight_perm`, `Reidemeister.skipListLoopWeight_perm`: the order of the
  list does not matter.
* `Reidemeister.skipWeight_map`, `Reidemeister.skipListWeight_map`: removal commutes with
  homomorphisms of the weights.
* `Reidemeister.skipListWeight_comp`: removal commutes with injections of the points.
-/

namespace Reidemeister

variable {α A B : Type*} [DecidableEq α] [AddCommGroup A] [AddCommGroup B]

/-- The weights after the point `q` has been taken out of its cycle of `σ`: the arc into `q` and
the arc out of `q` are joined. -/
def skipWeight (σ : Equiv.Perm α) (ω : α → A) (q p : α) : A :=
  if p = q then 0 else if σ p = q then ω p + ω q else ω p

/-- The weight at the point taken out is zero. -/
theorem skipWeight_self (σ : Equiv.Perm α) (ω : α → A) (q : α) : skipWeight σ ω q q = 0 :=
  if_pos rfl

/-- The weight of the arc into the point taken out. -/
theorem skipWeight_of_eq (σ : Equiv.Perm α) (ω : α → A) {q p : α} (hp : p ≠ q) (h : σ p = q) :
    skipWeight σ ω q p = ω p + ω q := by
  rw [skipWeight, if_neg hp, if_pos h]

/-- The weight of an arc away from the point taken out. -/
theorem skipWeight_of_ne (σ : Equiv.Perm α) (ω : α → A) {q p : α} (hp : p ≠ q) (h : σ p ≠ q) :
    skipWeight σ ω q p = ω p := by
  rw [skipWeight, if_neg hp, if_neg h]

/-- Removal of a point commutes with homomorphisms of the weights. -/
theorem skipWeight_map (φ : A →+ B) (σ : Equiv.Perm α) (ω : α → A) (q p : α) :
    skipWeight σ (fun x => φ (ω x)) q p = φ (skipWeight σ ω q p) := by
  unfold skipWeight
  split_ifs <;> simp

/-- The weight of the arc out of `p` after two points have been taken out: the weights of the
arcs are added up to the first image of `p` that is not taken out. -/
theorem skipWeight_skipWeight_apply (σ : Equiv.Perm α) (ω : α → A) {q q' p : α} (h : q ≠ q')
    (hp : p ≠ q) (hp' : p ≠ q') :
    skipWeight (skipPoint σ q) (skipWeight σ ω q) q' p =
      if σ p ≠ q ∧ σ p ≠ q' then ω p
      else if σ (σ p) ≠ q ∧ σ (σ p) ≠ q' then ω p + ω (σ p)
      else ω p + ω (σ p) + ω (σ (σ p)) := by
  by_cases h1 : σ p = q
  · have hσq : σ q ≠ q := fun h' => hp (σ.injective (h1.trans h'.symm))
    rw [if_neg (fun hc => hc.1 h1), h1]
    by_cases h2 : σ q = q'
    · have n : σ q' ≠ q := fun h' => hp' (σ.injective (h1.trans h'.symm))
      rw [skipWeight_of_eq _ _ hp' ((skipPoint_apply_of_eq σ h1).trans h2),
        skipWeight_of_eq σ ω hp h1, skipWeight_of_ne σ ω h.symm n, if_neg (fun hc => hc.2 h2), h2]
    · have n : skipPoint σ q p ≠ q' := by rw [skipPoint_apply_of_eq σ h1]; exact h2
      rw [skipWeight_of_ne _ _ hp' n, skipWeight_of_eq σ ω hp h1, if_pos ⟨hσq, h2⟩]
  · by_cases h2 : σ p = q'
    · have hσq' : σ q' ≠ q' := fun h' => hp' (σ.injective (h2.trans h'.symm))
      rw [if_neg (fun hc => hc.2 h2), h2,
        skipWeight_of_eq _ _ hp' ((skipPoint_apply_of_ne σ h1 hp).trans h2),
        skipWeight_of_ne σ ω hp h1]
      by_cases h3 : σ q' = q
      · rw [skipWeight_of_eq σ ω h.symm h3, if_neg (fun hc => hc.1 h3), h3, add_assoc]
      · rw [skipWeight_of_ne σ ω h.symm h3, if_pos ⟨h3, hσq'⟩]
    · have n : skipPoint σ q p ≠ q' := by rw [skipPoint_apply_of_ne σ h1 hp]; exact h2
      rw [skipWeight_of_ne _ _ hp' n, skipWeight_of_ne σ ω hp h1, if_pos ⟨h1, h2⟩]

/-- Two different points can be taken out in either order. -/
theorem skipWeight_comm (σ : Equiv.Perm α) (ω : α → A) {q q' : α} (h : q ≠ q') :
    skipWeight (skipPoint σ q) (skipWeight σ ω q) q' =
      skipWeight (skipPoint σ q') (skipWeight σ ω q') q := by
  funext p
  have key : ∀ {a b : α}, a ≠ b → skipWeight (skipPoint σ a) (skipWeight σ ω a) b a = 0 := by
    intro a b hab
    rw [skipWeight_of_ne _ _ hab (by rw [skipPoint_self]; exact hab), skipWeight_self]
  by_cases hp : p = q
  · rw [hp, key h, skipWeight_self]
  by_cases hp' : p = q'
  · rw [hp', key h.symm, skipWeight_self]
  rw [skipWeight_skipWeight_apply σ ω h hp hp', skipWeight_skipWeight_apply σ ω h.symm hp' hp]
  simp only [and_comm]

/-- The weight left behind when the point `q` is taken out: that of its cycle if `q` is alone. -/
def skipLoopWeight (σ : Equiv.Perm α) (ω : α → A) (q : α) : Multiset A :=
  if σ q = q then {ω q} else 0

/-- The weights left behind by two different points do not depend on their order. -/
theorem skipLoopWeight_comm (σ : Equiv.Perm α) (ω : α → A) {q q' : α} (h : q ≠ q') :
    skipLoopWeight σ ω q + skipLoopWeight (skipPoint σ q) (skipWeight σ ω q) q' =
      skipLoopWeight σ ω q' + skipLoopWeight (skipPoint σ q') (skipWeight σ ω q') q := by
  unfold skipLoopWeight skipWeight
  simp only [skipPoint_eq_self_iff σ h.symm, skipPoint_eq_self_iff σ h, if_neg h, if_neg h.symm]
  by_cases ha : σ q = q <;> by_cases hb : σ q' = q'
  · simp [ha, hb, h, h.symm, add_comm]
  · have h' : σ q' ≠ q := fun h' => h (σ.injective (ha.trans h'.symm))
    simp [ha, hb, h, h']
  · have h' : σ q ≠ q' := fun h' => h (σ.injective (h'.trans hb.symm))
    simp [ha, hb, h.symm, h']
  · by_cases hc : σ q = q' <;> by_cases hd : σ q' = q <;>
      simp [ha, hb, hc, hd, h, h.symm, add_comm]

/-- The weights after the points of a list have been taken out, the last entry of the list
first. -/
def skipListWeight (σ : Equiv.Perm α) (ω : α → A) : List α → α → A
  | [] => ω
  | q :: l => skipWeight (skipList σ l) (skipListWeight σ ω l) q

/-- The weights left behind when the points of a list are taken out, the last entry of the list
first. -/
def skipListLoopWeight (σ : Equiv.Perm α) (ω : α → A) : List α → Multiset A
  | [] => 0
  | q :: l => skipListLoopWeight σ ω l + skipLoopWeight (skipList σ l) (skipListWeight σ ω l) q

/-- One weight is left behind for every cycle that disappears. -/
theorem card_skipListLoopWeight (σ : Equiv.Perm α) (ω : α → A) (l : List α) :
    (skipListLoopWeight σ ω l).card = skipCount σ l := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [skipListLoopWeight, skipCount, Multiset.card_add, ih, skipLoopWeight]
    split_ifs <;> simp

/-- The weights after the removal of a list of different points do not depend on the order of
the list. -/
theorem skipListWeight_perm (σ : Equiv.Perm α) (ω : α → A) {l l' : List α} (h : l.Perm l')
    (hnd : l.Nodup) : skipListWeight σ ω l = skipListWeight σ ω l' := by
  induction h with
  | nil => rfl
  | cons x h' ih =>
    rw [skipListWeight, skipListWeight, ih (List.nodup_cons.1 hnd).2,
      (skipList_perm σ h' (List.nodup_cons.1 hnd).2).1]
  | swap x y l =>
    have hxy : y ≠ x := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.mem_cons_self)
    exact skipWeight_comm (skipList σ l) (skipListWeight σ ω l) hxy.symm
  | trans h1 _ ih1 ih2 => rw [ih1 hnd, ih2 (h1.nodup_iff.1 hnd)]

/-- The weights left behind by a list of different points do not depend on the order of the
list. -/
theorem skipListLoopWeight_perm (σ : Equiv.Perm α) (ω : α → A) {l l' : List α} (h : l.Perm l')
    (hnd : l.Nodup) : skipListLoopWeight σ ω l = skipListLoopWeight σ ω l' := by
  induction h with
  | nil => rfl
  | cons x h' ih =>
    rw [skipListLoopWeight, skipListLoopWeight, ih (List.nodup_cons.1 hnd).2,
      skipListWeight_perm σ ω h' (List.nodup_cons.1 hnd).2,
      (skipList_perm σ h' (List.nodup_cons.1 hnd).2).1]
  | swap x y l =>
    have hxy : y ≠ x := fun e => (List.nodup_cons.1 hnd).1 (e ▸ List.mem_cons_self)
    simp only [skipListLoopWeight, skipListWeight, skipList, add_assoc]
    rw [skipLoopWeight_comm (skipList σ l) (skipListWeight σ ω l) hxy.symm]
  | trans h1 _ ih1 ih2 => rw [ih1 hnd, ih2 (h1.nodup_iff.1 hnd)]

/-- Points removed in two rounds: the successors. -/
theorem skipList_append (σ : Equiv.Perm α) (l l' : List α) :
    skipList σ (l ++ l') = skipList (skipList σ l') l := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.cons_append, skipList, skipList, ih]

/-- Points removed in two rounds: the weights. -/
theorem skipListWeight_append (σ : Equiv.Perm α) (ω : α → A) (l l' : List α) :
    skipListWeight σ ω (l ++ l') =
      skipListWeight (skipList σ l') (skipListWeight σ ω l') l := by
  induction l with
  | nil => rfl
  | cons q l ih => rw [List.cons_append, skipListWeight, skipListWeight, ih, skipList_append]

/-- Points removed in two rounds: the weights left behind. -/
theorem skipListLoopWeight_append (σ : Equiv.Perm α) (ω : α → A) (l l' : List α) :
    skipListLoopWeight σ ω (l ++ l') = skipListLoopWeight σ ω l' +
      skipListLoopWeight (skipList σ l') (skipListWeight σ ω l') l := by
  induction l with
  | nil => simp [skipListLoopWeight]
  | cons q l ih =>
    rw [List.cons_append, skipListLoopWeight, skipListLoopWeight, ih, skipList_append,
      skipListWeight_append, add_assoc]

/-- Removal of a list of points commutes with homomorphisms of the weights. -/
theorem skipListWeight_map (φ : A →+ B) (σ : Equiv.Perm α) (ω : α → A) (l : List α) :
    skipListWeight σ (fun x => φ (ω x)) l = fun p => φ (skipListWeight σ ω l p) := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    funext p
    rw [skipListWeight, skipListWeight, ih, skipWeight_map]

/-- The weights left behind commute with homomorphisms of the weights. -/
theorem skipListLoopWeight_map (φ : A →+ B) (σ : Equiv.Perm α) (ω : α → A) (l : List α) :
    skipListLoopWeight σ (fun x => φ (ω x)) l = (skipListLoopWeight σ ω l).map φ := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    rw [skipListLoopWeight, skipListLoopWeight, Multiset.map_add, ih, skipListWeight_map]
    congr 1
    unfold skipLoopWeight
    split_ifs <;> simp

/-- On a set of points that a permutation maps to itself the vanishing of the weights is kept by
the removal of points. -/
theorem skipListWeight_eq_zero {σ : Equiv.Perm α} {ω : α → A} {S : Set α}
    (hS : ∀ p ∈ S, σ p ∈ S) (hω : ∀ p ∈ S, ω p = 0) (l : List α) :
    ∀ p ∈ S, skipList σ l p ∈ S ∧ skipListWeight σ ω l p = 0 := by
  induction l with
  | nil => exact fun p hp => ⟨hS p hp, hω p hp⟩
  | cons q l ih =>
    intro p hp
    obtain ⟨h1, h2⟩ := ih p hp
    rw [skipList, skipListWeight]
    by_cases hpq : p = q
    · subst hpq
      exact ⟨by rw [skipPoint_self]; exact hp, skipWeight_self _ _ _⟩
    by_cases h : skipList σ l p = q
    · rw [h] at h1
      rw [skipPoint_apply_of_eq _ h, skipWeight_of_eq _ _ hpq h, h2, (ih q h1).2, add_zero]
      exact ⟨(ih q h1).1, rfl⟩
    · rw [skipPoint_apply_of_ne _ h hpq, skipWeight_of_ne _ _ hpq h]
      exact ⟨h1, h2⟩

variable {β : Type*} [DecidableEq β]

/-- Removal of points commutes with an injection that carries one permutation to the other. -/
theorem skipListWeight_comp {σ₀ : Equiv.Perm β} {σ : Equiv.Perm α} {g : β → α}
    (hg : Function.Injective g) (hσ : ∀ p, σ (g p) = g (σ₀ p)) (ω : α → A) (l : List β) :
    (∀ p, skipList σ (l.map g) (g p) = g (skipList σ₀ l p)) ∧
      (∀ p, skipListWeight σ ω (l.map g) (g p) = skipListWeight σ₀ (fun q => ω (g q)) l p) ∧
      skipListLoopWeight σ ω (l.map g) = skipListLoopWeight σ₀ (fun q => ω (g q)) l := by
  induction l with
  | nil => exact ⟨hσ, fun _ => rfl, rfl⟩
  | cons q l ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.map_cons, skipList, skipListWeight, skipListLoopWeight]
    refine ⟨fun p => ?_, fun p => ?_, ?_⟩
    · by_cases hpq : p = q
      · subst hpq
        rw [skipPoint_self, skipPoint_self]
      by_cases h : skipList σ₀ l p = q
      · rw [skipPoint_apply_of_eq _ ((h1 p).trans (congrArg g h)), skipPoint_apply_of_eq _ h, h1]
      · rw [skipPoint_apply_of_ne _ (by rw [h1]; exact fun e => h (hg e))
          (fun e => hpq (hg e)), skipPoint_apply_of_ne _ h hpq, h1]
    · simp only [skipWeight, h1, h2, hg.eq_iff]
    · rw [h3, skipLoopWeight, skipLoopWeight, h1, h2]
      simp only [hg.eq_iff]

/-- Taking out points of weight zero changes no other weight and leaves nothing behind. -/
theorem skipListWeight_of_eq_zero (σ : Equiv.Perm α) (ω : α → A) {l : List α}
    (h : ∀ q ∈ l, ω q = 0) :
    skipListWeight σ ω l = ω ∧ ∀ x ∈ skipListLoopWeight σ ω l, x = 0 := by
  induction l with
  | nil => exact ⟨rfl, by simp [skipListLoopWeight]⟩
  | cons q l ih =>
    obtain ⟨h1, h2⟩ := ih fun r hr => h r (List.mem_cons_of_mem _ hr)
    have hq : ω q = 0 := h q List.mem_cons_self
    constructor
    · funext p
      rw [skipListWeight, h1, skipWeight]
      by_cases hp : p = q
      · simp [hp, hq]
      · simp [hp, hq]
    · intro x hx
      rw [skipListLoopWeight, Multiset.mem_add] at hx
      rcases hx with hx | hx
      · exact h2 x hx
      · rw [skipLoopWeight, h1] at hx
        split_ifs at hx with hc
        · rw [Multiset.mem_singleton.1 hx, hq]
        · simp at hx

/-- Taking out two points that follow each other and have opposite weights changes no other
weight and leaves nothing but zero behind. -/
theorem skipWeight_pair (σ : Equiv.Perm α) (ω : α → A) {a b : α} (hab : a ≠ b) (h : σ a = b)
    (hw : ω a + ω b = 0) :
    (∀ p, p ≠ a → p ≠ b → skipWeight (skipPoint σ a) (skipWeight σ ω a) b p = ω p) ∧
      ∀ x ∈ skipLoopWeight σ ω a + skipLoopWeight (skipPoint σ a) (skipWeight σ ω a) b, x = 0 := by
  have ha : σ a ≠ a := by rw [h]; exact hab.symm
  constructor
  · intro p hpa hpb
    rw [skipWeight_skipWeight_apply σ ω hab hpa hpb]
    have hσp : σ p ≠ b := fun e => hpa (σ.injective (e.trans h.symm))
    by_cases h1 : σ p = a
    · rw [if_neg (fun hc => hc.1 h1), h1, if_neg (fun hc => hc.2 h), h, add_assoc, hw, add_zero]
    · rw [if_pos ⟨h1, hσp⟩]
  · intro x hx
    simp only [skipLoopWeight, if_neg ha, zero_add] at hx
    split_ifs at hx with hc
    · have hb : σ b = a := ((skipPoint_eq_self_iff σ hab.symm).1 hc).elim
        (fun e => absurd (σ.injective (h.trans e.symm)) hab) And.left
      rw [Multiset.mem_singleton.1 hx, skipWeight_of_eq σ ω hab.symm hb, add_comm, hw]
    · simp at hx

/-- An arc that meets none of the points taken out is left as it is. -/
theorem skipList_apply_of_notMem (σ : Equiv.Perm α) {l : List α} {p : α} (hp : p ∉ l)
    (hσ : σ p ∉ l) : skipList σ l p = σ p := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.mem_cons, not_or] at hp hσ
    rw [skipList, skipPoint_apply_of_ne _ (by rw [ih hp.2 hσ.2]; exact hσ.1) hp.1, ih hp.2 hσ.2]

/-- The weight of an arc that meets none of the points taken out is left as it is. -/
theorem skipListWeight_apply_of_notMem (σ : Equiv.Perm α) (ω : α → A) {l : List α} {p : α}
    (hp : p ∉ l) (hσ : σ p ∉ l) : skipListWeight σ ω l p = ω p := by
  induction l with
  | nil => rfl
  | cons q l ih =>
    simp only [List.mem_cons, not_or] at hp hσ
    rw [skipListWeight, skipWeight_of_ne _ _ hp.1
      (by rw [skipList_apply_of_notMem σ hp.2 hσ.2]; exact hσ.1), ih hp.2 hσ.2]

/-- The points taken out are fixed, with weight zero. -/
theorem skipList_apply_of_mem (σ : Equiv.Perm α) (ω : α → A) {l : List α} {p : α} (hp : p ∈ l) :
    skipList σ l p = p ∧ skipListWeight σ ω l p = 0 := by
  induction l with
  | nil => simp at hp
  | cons q l ih =>
    by_cases hpq : p = q
    · subst hpq
      exact ⟨skipPoint_self _ _, skipWeight_self _ _ _⟩
    · obtain ⟨h1, h2⟩ := ih ((List.mem_cons.1 hp).resolve_left hpq)
      have hne : skipList σ l p ≠ q := by rw [h1]; exact hpq
      rw [skipList, skipListWeight, skipPoint_apply_of_ne _ hne hpq, skipWeight_of_ne _ _ hpq hne]
      exact ⟨h1, h2⟩

/-- A weight on the arc into a kept point `a` and on the arc out of it stays such a weight. -/
theorem skipListWeight_add_indicator (σ : Equiv.Perm α) (ω : α → A) {a : α} (c d : A)
    {l : List α} (ha : a ∉ l) :
    (∀ p, p ∉ l → skipListWeight σ
        (fun p => ω p + (if σ p = a then c else 0) + (if p = a then d else 0)) l p =
      skipListWeight σ ω l p + (if skipList σ l p = a then c else 0) + (if p = a then d else 0)) ∧
    skipListLoopWeight σ
        (fun p => ω p + (if σ p = a then c else 0) + (if p = a then d else 0)) l =
      skipListLoopWeight σ ω l := by
  induction l with
  | nil => exact ⟨fun _ _ => rfl, rfl⟩
  | cons q l ih =>
    simp only [List.mem_cons, not_or] at ha
    obtain ⟨h1, h2⟩ := ih ha.2
    refine ⟨fun p hp => ?_, ?_⟩
    · simp only [List.mem_cons, not_or] at hp
      rw [skipListWeight, skipListWeight, skipList]
      by_cases h : skipList σ l p = q
      · have hq : q ∉ l := fun hq => hp.1 ((skipList σ l).injective
          (h.trans (skipList_apply_of_mem σ ω hq).1.symm))
        rw [skipWeight_of_eq _ _ hp.1 h, skipWeight_of_eq _ _ hp.1 h,
          skipPoint_apply_of_eq _ h, h1 p hp.2, h1 q hq, if_neg (h ▸ Ne.symm ha.1),
          if_neg (Ne.symm ha.1)]
        abel
      · rw [skipWeight_of_ne _ _ hp.1 h, skipWeight_of_ne _ _ hp.1 h,
          skipPoint_apply_of_ne _ h hp.1, h1 p hp.2]
    · rw [skipListLoopWeight, skipListLoopWeight, h2, skipLoopWeight, skipLoopWeight]
      congr 1
      by_cases hc : skipList σ l q = q
      · rw [if_pos hc, if_pos hc]
        by_cases hq : q ∈ l
        · rw [(skipList_apply_of_mem σ _ hq).2, (skipList_apply_of_mem σ _ hq).2]
        · rw [h1 q hq, if_neg (hc.symm ▸ Ne.symm ha.1), if_neg (Ne.symm ha.1), add_zero, add_zero]
      · rw [if_neg hc, if_neg hc]

/-- **The weight of a point taken out next to a kept one.**  If the points `a` and `r` follow
each other and `r` is taken out first, a weight at `r` becomes the same weight on the arc into
`a` if `r` comes first, and on the arc out of `a` if `a` comes first. -/
theorem skipListWeight_side (σ : Equiv.Perm α) (ω : α → A) {a r : α} (h : A) {l : List α}
    {d : Bool} (hd : if d then σ r = a else σ a = r) (har : a ≠ r) (ha : a ∉ l) :
    (∀ p, p ∉ l → p ≠ r →
      skipListWeight σ (fun p => ω p + if p = r then h else 0) (l ++ [r]) p =
        skipListWeight σ ω (l ++ [r]) p +
          if (if d then skipList σ (l ++ [r]) p = a else p = a) then h else 0) ∧
    skipListLoopWeight σ (fun p => ω p + if p = r then h else 0) (l ++ [r]) =
      skipListLoopWeight σ ω (l ++ [r]) := by
  have hone : ∀ w : α → A, skipListWeight σ w [r] = skipWeight σ w r := fun _ => rfl
  have hσ1 : skipList σ [r] = skipPoint σ r := rfl
  have hrr : σ r ≠ r := by
    cases d
    · exact fun e => har (σ.injective ((show σ a = r from hd).trans e.symm))
    · rw [show σ r = a from hd]
      exact har
  have hloop : ∀ w : α → A, skipListLoopWeight σ w [r] = 0 := fun w => by
    simp [skipListLoopWeight, skipLoopWeight, skipList, hrr]
  set c := if d then h else 0 with hc
  set d' := if d then 0 else h with hd'
  -- the weights once `r` is out
  have hfirst : skipWeight σ (fun p => ω p + if p = r then h else 0) r = fun p =>
      skipWeight σ ω r p + (if skipPoint σ r p = a then c else 0) + (if p = a then d' else 0) := by
    funext p
    by_cases hp : p = r
    · subst hp
      rw [skipWeight_self, skipWeight_self, skipPoint_self, if_neg har.symm, if_neg har.symm]
      simp
    cases d
    · have hr' : σ a = r := hd
      by_cases hσp : σ p = r
      · obtain rfl : p = a := σ.injective (hσp.trans hr'.symm)
        rw [skipWeight_of_eq _ _ hp hσp, skipWeight_of_eq _ _ hp hσp, hc, hd']
        simp [hp]
        abel
      · have hpa : p ≠ a := fun e => hσp (e ▸ hr')
        rw [skipWeight_of_ne _ _ hp hσp, skipWeight_of_ne _ _ hp hσp, hc, hd']
        simp [hp, hpa]
    · have hr' : σ r = a := hd
      by_cases hσp : σ p = r
      · rw [skipWeight_of_eq _ _ hp hσp, skipWeight_of_eq _ _ hp hσp,
          skipPoint_apply_of_eq _ hσp, hr', hc, hd']
        simp [hp]
        abel
      · have hne : σ p ≠ a := fun e => hp (σ.injective (e.trans hr'.symm))
        rw [skipWeight_of_ne _ _ hp hσp, skipWeight_of_ne _ _ hp hσp,
          skipPoint_apply_of_ne _ hσp hp, hc, hd']
        simp [hp, hne]
  obtain ⟨h1, h2⟩ := skipListWeight_add_indicator (skipPoint σ r) (skipWeight σ ω r) c d' ha
  simp only [skipListWeight_append, skipListLoopWeight_append, skipList_append, hσ1, hone,
    hloop, hfirst, zero_add]
  refine ⟨fun p hp _ => ?_, h2⟩
  rw [h1 p hp, hc, hd']
  cases d <;> simp

end Reidemeister
