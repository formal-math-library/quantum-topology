/-
Patterns whose arcs run along chosen edges.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Pattern
import Mathlib.GroupTheory.OrderOfElement

/-!
# Arcs along runs of edges

Let some darts be marked as band, and let points be marked near tails and near heads of other
darts, so that along every rim the first dart off the band after a point near a head has a point
near its tail, and backwards alike. Joining these two points along the run of band edges gives
disjoint arcs, and, if the marks agree from both sides of every edge, a pattern. Surfaces parallel
to parts of the boundary are of this form.

## Main definitions

* `firstReturn`: the first return of a permutation to a set of points.
* `PatternedComplex.IsRunMarking`: the marks of band edges and of points near tails and heads.
* `PatternedComplex.runPattern`: the pattern with its arcs along the runs.
-/

namespace NormalSurfaces

open Equiv

/-- Some positive power of a permutation of a finite type takes a point back into a set holding
it. -/
theorem exists_pow_succ_mem {α : Type*} [Finite α] (π : Perm α) (P : α → Prop) {a : α} (ha : P a) :
    ∃ k, P ((π ^ (k + 1)) a) :=
  ⟨orderOf π - 1, by rwa [Nat.sub_add_cancel (orderOf_pos π), pow_orderOf_eq_one]⟩

/-- The number of steps, less one, after which a point of a set returns to it. -/
noncomputable def returnTime {α : Type*} [Finite α] (π : Perm α) (P : α → Prop) (a : {a // P a}) :
    ℕ :=
  @Nat.find _ (Classical.decPred _) (exists_pow_succ_mem π P a.2)

/-- The first return of a permutation to a set. -/
noncomputable def firstReturn {α : Type*} [Finite α] (π : Perm α) (P : α → Prop) (a : {a // P a}) :
    {a // P a} :=
  ⟨(π ^ (returnTime π P a + 1)) a.1,
    @Nat.find_spec _ (Classical.decPred _) (exists_pow_succ_mem π P a.2)⟩

/-- Before the return the set is avoided. -/
theorem not_mem_of_le_returnTime {α : Type*} [Finite α] {π : Perm α} {P : α → Prop}
    {a : {a // P a}} {j : ℕ} (h0 : 0 < j) (hj : j ≤ returnTime π P a) : ¬ P ((π ^ j) a.1) := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
  exact @Nat.find_min _ (Classical.decPred _) (exists_pow_succ_mem π P a.2) i hj

/-- The return time is told by being a return without an earlier one. -/
theorem returnTime_eq {α : Type*} [Finite α] {π : Perm α} {P : α → Prop} {a : {a // P a}} {k : ℕ}
    (hk : P ((π ^ (k + 1)) a.1)) (hlt : ∀ j < k, ¬ P ((π ^ (j + 1)) a.1)) :
    returnTime π P a = k :=
  (@Nat.find_eq_iff k _ (Classical.decPred _) (exists_pow_succ_mem π P a.2)).2 ⟨hk, hlt⟩

/-- The first return of the inverse undoes the first return. -/
theorem firstReturn_inv_firstReturn {α : Type*} [Finite α] (π : Perm α) (P : α → Prop)
    (a : {a // P a}) : firstReturn π⁻¹ P (firstReturn π P a) = a := by
  have h : ∀ j ≤ returnTime π P a + 1, (π⁻¹ ^ j) (firstReturn π P a).1 =
      (π ^ (returnTime π P a + 1 - j)) a.1 := by
    intro j hj
    show (π⁻¹ ^ j) ((π ^ (returnTime π P a + 1)) a.1) = _
    rw [inv_pow, Perm.inv_eq_iff_eq, ← Perm.mul_apply, ← pow_add, Nat.add_sub_cancel' hj]
  have ht : returnTime π⁻¹ P (firstReturn π P a) = returnTime π P a := by
    refine returnTime_eq ?_ fun j hj => ?_
    · rw [h _ le_rfl, Nat.sub_self]
      exact a.2
    · rw [h _ (by omega)]
      exact not_mem_of_le_returnTime (by omega) (by omega)
  refine Subtype.ext ?_
  show (π⁻¹ ^ (returnTime π⁻¹ P (firstReturn π P a) + 1)) (firstReturn π P a).1 = a.1
  rw [ht, h _ le_rfl, Nat.sub_self]
  rfl

namespace Knottedness.PatternedComplex

variable {C : PatternedComplex}

/-- Going back along a rim is flipping after turning back at the corner. -/
theorem next_inv_apply (d : Fin C.size) : C.next⁻¹ d = C.flip (C.rot⁻¹ d) := by
  rw [Perm.inv_eq_iff_eq, next_apply, C.flip_flip]
  simp

/-- The third region at the head of a dart, seen along the rims of both of its sides. -/
theorem flip_next_inv_flip (d : Fin C.size) :
    C.flip (C.next⁻¹ (C.flip d)) = C.next (C.flip (C.next d)) := by
  rw [next_inv_apply, C.flip_flip, Perm.inv_eq_iff_eq]
  simp only [next_apply, C.flip_flip, C.rot_rot_rot]

/-- Glued rims run backwards. -/
theorem next_inv_glue {d : Fin C.size} (hd : C.kind d = .glued) :
    C.next⁻¹ (C.glue d) = C.glue (C.next d) := by
  rw [Perm.inv_eq_iff_eq]
  exact (C.next_glue_next d hd).symm

/-- Marks of band edges and of points near tails and heads of the other edges, from which arcs
along the runs of band edges can be drawn. -/
structure IsRunMarking (band tail head : Fin C.size → Prop) : Prop where
  /-- The point near a tail is off the band. -/
  not_band_of_tail {d} : tail d → ¬ band d
  /-- The point near a head is off the band. -/
  not_band_of_head {d} : head d → ¬ band d
  /-- A run that starts at a head ends at a tail. -/
  tail_firstReturn {d} (hd : head d) :
    tail (firstReturn C.next (fun e => ¬ band e) ⟨d, not_band_of_head hd⟩).1
  /-- A run that ends at a tail starts at a head. -/
  head_firstReturn {d} (hd : tail d) :
    head (firstReturn C.next⁻¹ (fun e => ¬ band e) ⟨d, not_band_of_tail hd⟩).1
  /-- The head of a dart is the tail of its flip. -/
  tail_flip (d) : tail (C.flip d) ↔ head d
  /-- The head of a glued dart is the tail of its partner. -/
  tail_glue {d} : C.kind d = .glued → (tail (C.glue d) ↔ head d)
  /-- The band is seen alike from glued regions. -/
  band_glue (d) : band (C.glue d) ↔ band d
  /-- Caps have no points near tails. -/
  not_tail_of_cap {d} : C.kind d = .cap → ¬ tail d
  /-- Caps have no points near heads. -/
  not_head_of_cap {d} : C.kind d = .cap → ¬ head d

/-- A marking in which the head of an edge is the tail seen from its other end, and in which every
run from a head ends at a tail, is a run marking: the runs then match the heads with all tails. -/
theorem isRunMarking_of_tail_firstReturn {band tail head : Fin C.size → Prop}
    (ht : ∀ {d}, tail d → ¬ band d) (hh : ∀ {d}, head d → ¬ band d)
    (hrun : ∀ {d} (hd : head d), tail (firstReturn C.next (fun e => ¬ band e) ⟨d, hh hd⟩).1)
    (hflip : ∀ d, tail (C.flip d) ↔ head d)
    (hglue : ∀ {d}, C.kind d = .glued → (tail (C.glue d) ↔ head d))
    (hband : ∀ d, band (C.glue d) ↔ band d) (hct : ∀ {d}, C.kind d = .cap → ¬ tail d)
    (hch : ∀ {d}, C.kind d = .cap → ¬ head d) : C.IsRunMarking band tail head where
  not_band_of_tail := ht
  not_band_of_head := hh
  tail_firstReturn := hrun
  head_firstReturn := by
    intro t hd
    classical
    let F : {d // head d} → {d // tail d} := fun d => ⟨_, hrun d.2⟩
    have hinj : Function.Injective F := fun a b hab => by
      have ha := firstReturn_inv_firstReturn C.next (fun e => ¬ band e) ⟨a.1, hh a.2⟩
      have hb := firstReturn_inv_firstReturn C.next (fun e => ¬ band e) ⟨b.1, hh b.2⟩
      have he : firstReturn C.next (fun e => ¬ band e) ⟨a.1, hh a.2⟩ =
          firstReturn C.next (fun e => ¬ band e) ⟨b.1, hh b.2⟩ :=
        Subtype.ext (congrArg (fun x : {d // tail d} => x.1) hab)
      rw [he, hb] at ha
      exact Subtype.ext (congrArg (fun x => x.1) ha.symm)
    have hcard : Fintype.card {d // head d} = Fintype.card {d // tail d} := by
      refine Fintype.card_congr (Equiv.subtypeEquiv
        ⟨C.flip, C.flip, C.flip_flip, C.flip_flip⟩ fun d => ?_)
      exact (hflip d).symm
    obtain ⟨a, ha⟩ := (Fintype.bijective_iff_injective_and_card F).2 ⟨hinj, hcard⟩ |>.2 ⟨t, hd⟩
    have he : (⟨t, ht hd⟩ : {d // ¬ band d}) =
        firstReturn C.next (fun e => ¬ band e) ⟨a.1, hh a.2⟩ :=
      Subtype.ext (congrArg (fun x : {d // tail d} => x.1) ha).symm
    rw [he, firstReturn_inv_firstReturn]
    exact a.2
  tail_flip := hflip
  tail_glue := hglue
  band_glue := hband
  not_tail_of_cap := hct
  not_head_of_cap := hch

variable {band tail head : Fin C.size → Prop}

/-- The numbers of points. -/
noncomputable def markCount (tail head : Fin C.size → Prop) (d : Fin C.size) : ℕ :=
  open Classical in
  (if tail d then 1 else 0) + if head d then 1 else 0

/-- An edge without marks has no points. -/
theorem markCount_eq_zero {d : Fin C.size} (ht : ¬ tail d) (hh : ¬ head d) :
    markCount tail head d = 0 := by
  simp [markCount, ht, hh]

/-- The point near the tail. -/
noncomputable def tailPoint {d : Fin C.size} (hd : tail d) : Point (markCount tail head) :=
  ⟨d, ⟨0, by simp [markCount, hd]⟩⟩

/-- The point near the head. -/
noncomputable def headPoint {d : Fin C.size} (hd : head d) : Point (markCount tail head) :=
  ⟨d, ⟨markCount tail head d - 1, by simp [markCount, hd]⟩⟩

/-- A point is either near a tail or near a head. -/
theorem eq_tailPoint_or_headPoint (p : Point (markCount tail head)) :
    (∃ d, ∃ hd : tail d, p = tailPoint hd) ∨
      ∃ d, ∃ hd : head d, p = headPoint hd := by
  obtain ⟨d, i, hi⟩ := p
  by_cases ht : tail d
  · rcases Nat.eq_zero_or_pos i with rfl | hpos
    · exact Or.inl ⟨d, ht, rfl⟩
    · have hh : head d := by
        by_contra hh
        simp [markCount, ht, hh] at hi
        omega
      refine Or.inr ⟨d, hh, Point.ext_val rfl ?_⟩
      simp [markCount, ht, hh] at hi
      simp [headPoint, markCount, ht, hh]
      omega
  · have hh : head d := by
      by_contra hh
      simp [markCount, ht, hh] at hi
    refine Or.inr ⟨d, hh, Point.ext_val rfl ?_⟩
    simp [markCount, ht, hh] at hi
    simp [headPoint, markCount, ht, hh]
    omega

/-- No point is near a tail and near a head at once. -/
theorem tailPoint_ne_headPoint {d e : Fin C.size} (hd : tail d) (he : head e) :
    tailPoint hd ≠ headPoint he := by
  intro hh
  obtain rfl : d = e := congrArg Sigma.fst hh
  have := congrArg (fun p : Point (markCount tail head) => (p.2 : ℕ)) hh
  simp [tailPoint, headPoint, markCount, hd, he] at this

/-- The tail of a dart is the head of its flip. -/
theorem IsRunMarking.head_flip (h : C.IsRunMarking band tail head) (d : Fin C.size) :
    head (C.flip d) ↔ tail d := by
  rw [← h.tail_flip, C.flip_flip]

/-- The tail of a glued dart is the head of its partner. -/
theorem IsRunMarking.head_glue (h : C.IsRunMarking band tail head) {d : Fin C.size}
    (hd : C.kind d = .glued) : head (C.glue d) ↔ tail d := by
  rw [← h.tail_glue (d := C.glue d) (by rw [C.kind_glue, hd]), C.glue_glue]

/-- Flipping keeps the numbers. -/
theorem IsRunMarking.markCount_flip (h : C.IsRunMarking band tail head) (d : Fin C.size) :
    markCount tail head (C.flip d) = markCount tail head d := by
  by_cases a : tail d <;> by_cases b : head d <;> simp [markCount, h.tail_flip, h.head_flip, a, b]

/-- Gluing keeps the numbers. -/
theorem IsRunMarking.markCount_glue (h : C.IsRunMarking band tail head) (d : Fin C.size) :
    markCount tail head (C.glue d) = markCount tail head d := by
  by_cases hd : C.kind d = .glued
  · by_cases a : tail d <;> by_cases b : head d <;>
      simp [markCount, h.tail_glue hd, h.head_glue hd, a, b]
  · rw [C.glue_eq_self hd]

/-- Caps are avoided. -/
theorem IsRunMarking.markCount_eq_zero_of_cap (h : C.IsRunMarking band tail head) (d : Fin C.size)
    (hd : C.kind d = .cap) : markCount tail head d = 0 :=
  markCount_eq_zero (h.not_tail_of_cap hd) (h.not_head_of_cap hd)

variable (h : C.IsRunMarking band tail head)

/-- The other end of the arc at a point: the other end of the run of band edges. -/
noncomputable def IsRunMarking.markArc (p : Point (markCount tail head)) :
    Point (markCount tail head) :=
  open Classical in
  if hp : ∃ hd : head p.1, p = headPoint hd then tailPoint (h.tail_firstReturn hp.1)
  else if hq : tail p.1 then headPoint (h.head_firstReturn hq) else p

include h in
/-- The arc at a point near a head. -/
theorem IsRunMarking.markArc_headPoint {d : Fin C.size} (hd : head d) :
    h.markArc (headPoint hd) = tailPoint (h.tail_firstReturn hd) :=
  dif_pos ⟨hd, rfl⟩

include h in
/-- The arc at a point near a tail. -/
theorem IsRunMarking.markArc_tailPoint {d : Fin C.size} (hd : tail d) :
    h.markArc (tailPoint hd) = headPoint (h.head_firstReturn hd) :=
  (dif_neg (fun ⟨_, he⟩ => tailPoint_ne_headPoint hd _ he)).trans (dif_pos hd)

/-- Points near heads are equal when their darts are. -/
theorem headPoint_congr {d e : Fin C.size} (he : d = e) (hd : head d)
    (he' : head e) :
    (headPoint hd : Point (markCount tail head)) = headPoint he' := by
  subst he
  rfl

/-- Points near tails are equal when their darts are. -/
theorem tailPoint_congr {d e : Fin C.size} (he : d = e) (hd : tail d)
    (he' : tail e) :
    (tailPoint hd : Point (markCount tail head)) = tailPoint he' := by
  subst he
  rfl

include h in
/-- The arcs pair the points. -/
theorem IsRunMarking.markArc_involutive : Function.Involutive h.markArc := by
  intro p
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · rw [h.markArc_tailPoint, h.markArc_headPoint]
    refine tailPoint_congr ?_ _ hd
    have := firstReturn_inv_firstReturn C.next⁻¹ (fun e => ¬ band e) ⟨d, h.not_band_of_tail hd⟩
    rw [inv_inv] at this
    exact congrArg Subtype.val this
  · rw [h.markArc_headPoint, h.markArc_tailPoint]
    exact headPoint_congr
      (congrArg Subtype.val
        (firstReturn_inv_firstReturn C.next _ ⟨d, h.not_band_of_head hd⟩)) _ hd

/-- The place after a place is told apart by it. -/
theorem succPlace_injective (count : Fin C.size → ℕ) : Function.Injective (succPlace count) := by
  rintro ⟨d, i, hi⟩ ⟨e, j, hj⟩ hij
  simp only [succPlace] at hij
  split_ifs at hij with h1 h2 h2
  · obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 hij
    have := congrArg (fun x : Fin _ => x.1) (eq_of_heq h')
    simp only [Nat.add_right_cancel_iff] at this
    subst this
    rfl
  · have h' := congrArg (fun x : Place count => x.2.1) hij
    simp at h'
  · have h' := congrArg (fun x : Place count => x.2.1) hij
    simp at h'
  · obtain rfl : d = e := C.next.injective (congrArg Sigma.fst hij)
    have hij' : i = j := by
      simp only [not_lt] at h1 h2
      omega
    subst hij'
    rfl

/-- Places reached from one another along a rim are reached in both directions. -/
theorem exists_iterate_succPlace_symm {count : Fin C.size → ℕ} {x y : Place count}
    (hxy : ∃ j, (succPlace count)^[j] x = y) : ∃ j, (succPlace count)^[j] y = x := by
  let π : Perm (Place count) :=
    Equiv.ofBijective _ (Finite.injective_iff_bijective.1 (succPlace_injective count))
  have hπ : ∀ j z, (π ^ j) z = (succPlace count)^[j] z := fun j z => by
    rw [Perm.coe_pow]
    rfl
  obtain ⟨j, hj⟩ := hxy
  have hc : π.SameCycle y x := Perm.SameCycle.symm ⟨j, by rw [zpow_natCast, hπ, hj]⟩
  obtain ⟨i, hi⟩ := hc.exists_nat_pow_eq
  exact ⟨i, by rw [← hπ, hi]⟩

/-- A run leads from one place to another past corners alone. -/
def RunTo (count : Fin C.size → ℕ) (x y : Place count) : Prop :=
  ∃ n, 0 < n ∧ (succPlace count)^[n] x = y ∧
    ∀ j, 0 < j → j < n → ((succPlace count)^[j] x).2.1 = 0

include h in
/-- After a point near a head only corners come up to its partner. -/
theorem IsRunMarking.runTo_headPoint {d : Fin C.size} (hd : head d) :
    RunTo (markCount tail head) (headPoint hd).place (h.markArc (headPoint hd)).place := by
  set K := returnTime C.next (fun e => ¬ band e) ⟨d, h.not_band_of_head hd⟩ with hK
  have key : ∀ j ≤ K,
      (succPlace (markCount tail head))^[j + 1] (headPoint hd).place =
        ⟨(C.next ^ (j + 1)) d, 0⟩ := by
    intro j
    induction j with
    | zero =>
      intro _
      have hpos : 0 < markCount tail head d := by simp [markCount, hd]
      have hnlt : ¬ (headPoint (tail := tail) hd).place.2.1 <
          markCount tail head (headPoint (tail := tail) hd).place.1 := by
        simp only [Point.place, headPoint, Fin.val_succ]
        omega
      rw [Function.iterate_one, succPlace, dif_neg hnlt, zero_add, pow_one]
      rfl
    | succ j ih =>
      intro hj
      have hz : markCount tail head ((C.next ^ (j + 1)) d) = 0 := by
        exact markCount_eq_zero
          (fun ht => not_mem_of_le_returnTime (Nat.succ_pos j) hj (h.not_band_of_tail ht))
          (fun hh => not_mem_of_le_returnTime (Nat.succ_pos j) hj (h.not_band_of_head hh))
      rw [Function.iterate_succ_apply', ih (Nat.le_of_succ_le hj), succPlace,
        dif_neg (by simp [hz]), pow_succ' C.next (j + 1), Perm.mul_apply]
  have hpos : 0 < markCount tail head ((C.next ^ (K + 1)) d) := by
    have := h.tail_firstReturn hd
    simp only [firstReturn, ← hK] at this
    simp only [markCount, this, if_true]
    omega
  refine ⟨K + 2, by omega, ?_, fun j hj hjn => ?_⟩
  · rw [h.markArc_headPoint, Function.iterate_succ_apply', key K le_rfl]
    exact dif_pos hpos
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
    rw [key i (by omega)]
    rfl

include h in
/-- A point and its partner are ends of a run. -/
theorem IsRunMarking.runTo_or (p : Point (markCount tail head)) :
    RunTo (markCount tail head) p.place (h.markArc p).place ∨
      RunTo (markCount tail head) (h.markArc p).place p.place := by
  rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
  · right
    have := h.runTo_headPoint (h.head_firstReturn hd)
    rwa [← h.markArc_tailPoint hd, h.markArc_involutive] at this
  · exact Or.inl (h.runTo_headPoint hd)

include h in
/-- The arcs of a region are disjoint. -/
theorem IsRunMarking.between_markArc (p q : Point (markCount tail head))
    (hb : Between p.place (h.markArc p).place q.place) :
    Between p.place (h.markArc p).place (h.markArc q).place := by
  classical
  set succ := succPlace (markCount tail head)
  have hplace : Function.Injective (Point.place (count := markCount tail head)) := fun a b hab => by
    refine Point.ext_val (congrArg Sigma.fst hab :) ?_
    have := congrArg (fun x : Place (markCount tail head) => x.2.1) hab
    simpa [Point.place] using this
  have hidx : ∀ r : Point (markCount tail head), r.place.2.1 ≠ 0 := fun r => by simp [Point.place]
  obtain ⟨k, hk, hkq, hkt⟩ := hb
  rcases h.runTo_or p with ⟨n, -, hnt, hnz⟩ | ⟨n, hn, hnp, hnz⟩
  · -- the run leaves no room for a point
    have hkn : k < n := not_le.1 fun hle => hkt n hle hnt
    exact absurd (by rw [← hkq]; exact hnz k hk hkn) (hidx q)
  set t := h.markArc p with ht
  have hreach : ∃ m, succ^[m] p.place = t.place := exists_iterate_succPlace_symm ⟨n, hnp⟩
  have hm' := Nat.find_spec hreach
  set m := Nat.find hreach with hm
  have hkm : k < m := not_le.1 fun hle => hkt m hle hm'
  have hq : ∃ i, succ^[i] p.place = (h.markArc q).place := by
    obtain ⟨j, hj⟩ : ∃ j, succ^[j] q.place = (h.markArc q).place := by
      rcases h.runTo_or q with ⟨j, -, hj, -⟩ | ⟨j, -, hj, -⟩
      · exact ⟨j, hj⟩
      · exact exists_iterate_succPlace_symm ⟨j, hj⟩
    exact ⟨j + k, by rw [Function.iterate_add_apply, hkq, hj]⟩
  have hi' := Nat.find_spec hq
  set i := Nat.find hq with hi
  have hne1 : h.markArc q ≠ p := fun he => hkt k le_rfl <| by
    rw [hkq, ht, ← he, h.markArc_involutive q]
  have hne2 : h.markArc q ≠ t := fun he => by
    have hper : Function.IsPeriodicPt succ k p.place := by
      show succ^[k] p.place = p.place
      rw [hkq, h.markArc_involutive.injective he]
    exact hkt (m % k) (Nat.mod_lt _ hk).le (by rw [hper.iterate_mod_apply, hm'])
  have him : i < m := by
    by_contra hge
    have hit : succ^[i - m] t.place = (h.markArc q).place := by
      rw [← hm', ← Function.iterate_add_apply, Nat.sub_add_cancel (not_lt.1 hge), hi']
    rcases Nat.eq_zero_or_pos (i - m) with h0 | hpos
    · exact hne2 (hplace (by rw [← hit, h0]; rfl))
    rcases lt_trichotomy (i - m) n with hlt | heq | hgt
    · exact hidx (h.markArc q) (by rw [← hit]; exact hnz _ hpos hlt)
    · exact hne1 (hplace (by rw [← hit, heq, hnp]))
    · refine Nat.find_min hq (show i - m - n < i by omega) ?_
      rw [← hit]
      conv_rhs => rw [← Nat.sub_add_cancel hgt.le, Function.iterate_add_apply, hnp]
  refine ⟨i, Nat.pos_of_ne_zero fun h0 => hne1 (hplace ?_), hi', fun j hj hjt => ?_⟩
  · rw [← hi', h0]
    rfl
  · exact Nat.find_min hreach (show j < m by omega) hjt

/-- Reversing along an involution that exchanges heads and tails carries a head to a tail. -/
theorem reversePoint_headPoint (f : Perm (Fin C.size)) (hf : ∀ d, f (f d) = d)
    (hc : ∀ d, markCount tail head (f d) = markCount tail head d) {d : Fin C.size} (hne : f d ≠ d)
    (hd : head d) (hfd : tail (f d)) :
    reversePoint f hf hc (headPoint hd) = tailPoint hfd := by
  show (if f d = d then _ else _) = _
  rw [if_neg hne]
  refine Point.ext_val rfl ?_
  show markCount tail head d - 1 - (markCount tail head d - 1) = 0
  omega

include h in
/-- Glued regions carry the same arcs. -/
theorem IsRunMarking.markArc_glue (p : Point (markCount tail head)) :
    h.markArc (reversePoint C.glue C.glue_glue h.markCount_glue p) =
      reversePoint C.glue C.glue_glue h.markCount_glue (h.markArc p) := by
  set g := reversePoint C.glue C.glue_glue h.markCount_glue with hg
  have hgg : Function.Involutive g := fun x => by
    have : g = g⁻¹ := rfl
    conv_lhs => rw [this]
    exact g.symm_apply_apply x
  suffices key : ∀ {d : Fin C.size} (hd : head d),
      h.markArc (g (headPoint hd)) = g (h.markArc (headPoint hd)) by
    rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · have hk := key (h.head_firstReturn hd)
      rw [← h.markArc_tailPoint hd, h.markArc_involutive] at hk
      rw [← hk, h.markArc_involutive]
    · exact key hd
  intro d hd
  rw [h.markArc_headPoint]
  set e := firstReturn C.next (fun e => ¬ band e) ⟨d, h.not_band_of_head hd⟩ with he
  have hpow : ∀ j, C.kind ((C.next ^ j) d) = C.kind d := by
    intro j
    induction j with
    | zero => rfl
    | succ j ih => rw [pow_succ', Perm.mul_apply, next_apply, C.kind_next, ih]
  by_cases hk : C.kind d = .glued
  · have hne := (C.glue_ne_iff d).2 hk
    have hke : C.kind e.1 = .glued := (hpow _).trans hk
    have hne' := (C.glue_ne_iff e.1).2 hke
    have htd : tail (C.glue d) := (h.tail_glue hk).2 hd
    have hhe : head (C.glue e.1) :=
      (h.head_glue hke).2 (h.tail_firstReturn hd)
    have hcomm : ∀ j, (C.next⁻¹ ^ j) (C.glue d) = C.glue ((C.next ^ j) d) := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Perm.mul_apply, ih, next_inv_glue ((hpow j).trans hk), pow_succ',
          Perm.mul_apply]
    have htime : returnTime C.next⁻¹ (fun e => ¬ band e) ⟨C.glue d, h.not_band_of_tail htd⟩ =
        returnTime C.next (fun e => ¬ band e) ⟨d, h.not_band_of_head hd⟩ := by
      refine returnTime_eq ?_ fun j hj => ?_
      · rw [hcomm, h.band_glue]
        exact e.2
      · rw [hcomm, h.band_glue]
        exact not_mem_of_le_returnTime (Nat.succ_pos j) hj
    rw [hg, reversePoint_headPoint _ _ _ hne hd htd, h.markArc_tailPoint]
    refine Eq.trans (headPoint_congr ?_ _ hhe) ?_
    · show (C.next⁻¹ ^ (_ + 1)) (C.glue d) = C.glue e.1
      rw [htime, hcomm]
      rfl
    · rw [← hg]
      refine hgg.injective ?_
      rw [hgg, hg, reversePoint_headPoint _ _ _ (by rw [C.glue_glue]; exact hne'.symm) hhe
        (by rw [C.glue_glue]; exact h.tail_firstReturn hd)]
      exact tailPoint_congr (C.glue_glue _) _ _
  · have h1 : g (headPoint hd) = headPoint hd := by
      show (if C.glue d = d then _ else _) = _
      rw [if_pos (C.glue_eq_self hk)]
    have h2 : g (tailPoint (h.tail_firstReturn hd)) =
        tailPoint (h.tail_firstReturn hd) := by
      show (if C.glue e.1 = e.1 then _ else _) = _
      have hge : C.glue e.1 = e.1 := C.glue_eq_self (fun hke => hk ((hpow _).symm.trans hke))
      exact if_pos hge
    rw [h1, h2, h.markArc_headPoint]

/-- **The pattern with arcs along the runs.** -/
noncomputable def runPattern : C.Pattern where
  count := markCount tail head
  count_flip := h.markCount_flip
  count_glue := h.markCount_glue
  count_eq_zero_of_cap := h.markCount_eq_zero_of_cap
  arc := h.markArc_involutive.toPerm _
  arc_arc := h.markArc_involutive
  arc_ne p := by
    show h.markArc p ≠ p
    rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [h.markArc_tailPoint]
      exact (tailPoint_ne_headPoint _ _).symm
    · rw [h.markArc_headPoint]
      exact tailPoint_ne_headPoint _ _
  sameRegion_arc p := by
    show C.SameRegion p.1 (h.markArc p).1
    rcases eq_tailPoint_or_headPoint p with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · rw [h.markArc_tailPoint]
      exact Perm.sameCycle_inv.1 (Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _))
    · rw [h.markArc_headPoint]
      exact Perm.sameCycle_pow_right.2 (Perm.SameCycle.refl _ _)
  between_arc := h.between_markArc
  arc_glue := h.markArc_glue

end Knottedness.PatternedComplex

end NormalSurfaces
