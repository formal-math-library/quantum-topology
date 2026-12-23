/-
The closure of glued strands, the pieces of each glued strand listed as a block.
-/
import Canon.Lemmas.StrandChord.ClosuresCap
import Mathlib.Data.List.Iterate

/-!
# Closing glued strands block by block

* `StrandChord.ChordAlgebra.closures_glue_flatMap`: when the list of a circle names the glued
  strands, the closure of a glued element is the closure along the concatenation of the blocks
  that list the pieces of each glued strand from the top.
* `List.isRotated_flatMap_shift`: blocks of a cyclic list of items, cut at another place.
* `List.exists_isRotated_iterate`: a list that the map `f` shifts cyclically is an orbit of `f`.
-/

namespace List

variable {α β : Type*}

/-- The blocks of a list in which each item is `π` of the item before it, cut at another place:
the second halves of the blocks move to the block of the item after. -/
theorem append_flatMap_shift (π : Equiv.Perm α) (u v : α → List β) :
    ∀ (x : α) (t : List α), List.IsChain (fun a b => π a = b) (x :: t) →
      v x ++ t.flatMap (fun c => u c ++ v c) =
        t.flatMap (fun c => v (π.symm c) ++ u c) ++ v ((x :: t).getLast (List.cons_ne_nil _ _))
  | x, [], _ => by simp
  | x, y :: t, hc => by
    rw [List.isChain_cons_cons] at hc
    have ih := append_flatMap_shift π u v y t hc.2
    rw [List.getLast_cons (List.cons_ne_nil _ _)]
    simp only [List.flatMap_cons, ← hc.1, Equiv.symm_apply_apply, List.append_assoc] at ih ⊢
    rw [ih]

/-- The blocks along a list that `π` shifts cyclically, cut at another place. -/
theorem isRotated_flatMap_shift (π : Equiv.Perm α) (u v : α → List β) {l : List α}
    (hl : l.map π = l.rotate 1) :
    l.flatMap (fun c => v (π.symm c) ++ u c) ~r l.flatMap (fun c => u c ++ v c) := by
  cases l with
  | nil => exact List.IsRotated.refl _
  | cons c t =>
    have hlast : π ((c :: t).getLast (List.cons_ne_nil _ _)) = c := by
      have h := congrArg List.getLast? hl
      rw [List.getLast?_map, List.rotate_cons_succ, List.rotate_zero, List.getLast?_concat,
        List.getLast?_eq_some_getLast (List.cons_ne_nil _ _), Option.map_some,
        Option.some.injEq] at h
      exact h
    have hchain : List.IsChain (fun a b => π a = b) (c :: t) := by
      rw [List.isChain_iff_getElem]
      intro i hi
      have h1 : ((c :: t).map π)[i]'(by rw [List.length_map]; omega) =
          ((c :: t).rotate 1)[i]'(by rw [List.length_rotate]; omega) := by
        simp only [hl]
      rw [List.getElem_map, List.getElem_rotate] at h1
      rw [h1]
      congr 1
      exact Nat.mod_eq_of_lt hi
    have key := append_flatMap_shift π u v c t hchain
    have e : π.symm c = (c :: t).getLast (List.cons_ne_nil _ _) :=
      (Equiv.symm_apply_eq π).mpr hlast.symm
    simp only [List.flatMap_cons, e, List.append_assoc]
    rw [key, ← List.append_assoc (u c)]
    exact List.isRotated_append

/-- A list that `f` shifts cyclically is, up to rotation, the orbit of any of its entries. -/
theorem exists_isRotated_iterate (f : α → α) {l : List α} (hl : l.map f = l.rotate 1) {x : α}
    (hx : x ∈ l) : l ~r List.iterate f x l.length := by
  obtain ⟨q, hq, rfl⟩ := List.getElem_of_mem hx
  refine ⟨q, List.ext_getElem (by rw [List.length_rotate, List.length_iterate]) fun i hi _ => ?_⟩
  rw [List.getElem_rotate, List.getElem_iterate]
  induction i with
  | zero => simp only [Nat.zero_add, Nat.mod_eq_of_lt hq, Function.iterate_zero, id]
  | succ i ih =>
    rw [Function.iterate_succ_apply',
      ← ih (by omega) (by rw [List.length_iterate]; rw [List.length_rotate] at hi; omega)]
    have h1 : (l.map f)[(i + q) % l.length]'(by
          rw [List.length_map]; exact Nat.mod_lt _ (by omega)) =
        (l.rotate 1)[(i + q) % l.length]'(by
          rw [List.length_rotate]; exact Nat.mod_lt _ (by omega)) := by
      simp only [hl]
    rw [List.getElem_map, List.getElem_rotate] at h1
    rw [h1]
    congr 1
    rw [Nat.mod_add_mod]
    congr 1
    omega

end List

namespace StrandChord

namespace ChordAlgebra

variable (R : Type*) [CommRing R] {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] {k : ℕ}

/-- The closure of glued strands is the closure along the concatenated blocks of their pieces,
each block read from the top piece down. -/
theorem closures_glue_flatMap {comp' : κ → Fin k} {l : Fin k → List κ}
    (hl : ∀ s i, s ∈ l i ↔ comp' s = i) (hnd : ∀ i, (l i).Nodup) {p : ι → κ × ℕ}
    (hp : Function.Injective p) (r : ι → Bool) (g : κ → List ι)
    (hg : ∀ a c, a ∈ g c ↔ (p a).1 = c)
    (hdec : ∀ c, (g c).Pairwise fun a b => (p b).2 < (p a).2) (x : ChordAlgebra R ι) :
    closures R comp' l (glue R p r x) =
      closures R (fun a => comp' (p a).1) (fun i => (l i).flatMap g)
        (glue R (fun s => (s, 0)) r x) := by
  refine closures_glue R (fun a => ?_) (fun s => (hl s _).mpr rfl) hp r (fun _ => rfl)
    (fun a b hab hlt => ?_) x
  · exact List.mem_flatMap.mpr ⟨(p a).1, (hl _ _).mpr rfl, (hg a _).mpr rfl⟩
  · set i := comp' (p a).1 with hi
    have hP : ((l i).flatMap g).Pairwise fun a b =>
        (l i).idxOf (p a).1 < (l i).idxOf (p b).1 ∨ ((p a).1 = (p b).1 ∧ (p b).2 < (p a).2) := by
      rw [List.pairwise_flatMap]
      refine ⟨fun c _ => (hdec c).imp_of_mem fun ha hb h => Or.inr
        ⟨((hg _ c).mp ha).trans ((hg _ c).mp hb).symm, h⟩, ?_⟩
      rw [List.pairwise_iff_getElem]
      intro q q' hq hq' hqq' x hx y hy
      left
      rw [(hg x _).mp hx, (hg y _).mp hy, (hnd i).idxOf_getElem q hq,
        (hnd i).idxOf_getElem q' hq']
      exact hqq'
    have hmb : b ∈ (l i).flatMap g :=
      List.mem_flatMap.mpr ⟨(p b).1, (hl _ _).mpr hab.symm, (hg b _).mpr rfl⟩
    have hma : a ∈ (l i).flatMap g :=
      List.mem_flatMap.mpr ⟨(p a).1, (hl _ _).mpr rfl, (hg a _).mpr rfl⟩
    have := List.pairwise_iff_getElem.mp hP _ _ (List.idxOf_lt_length_of_mem hma)
      (List.idxOf_lt_length_of_mem hmb) hlt
    rwa [List.getElem_idxOf, List.getElem_idxOf] at this

omit [DecidableEq ι] [DecidableEq κ] in
/-- The pieces of the glued strands form lists of their circles without repetitions. -/
theorem flatMap_lists {comp' : κ → Fin k} {l : Fin k → List κ}
    (hl : ∀ s i, s ∈ l i ↔ comp' s = i) (hnd : ∀ i, (l i).Nodup) {p : ι → κ × ℕ} (g : κ → List ι)
    (hg : ∀ a c, a ∈ g c ↔ (p a).1 = c)
    (hdec : ∀ c, (g c).Pairwise fun a b => (p b).2 < (p a).2) :
    (∀ a i, a ∈ (l i).flatMap g ↔ comp' (p a).1 = i) ∧ ∀ i, ((l i).flatMap g).Nodup := by
  refine ⟨fun a i => ?_, fun i => ?_⟩
  · rw [List.mem_flatMap]
    constructor
    · rintro ⟨c, hc, ha⟩
      rw [(hg a c).mp ha]
      exact (hl c i).mp hc
    · intro h
      exact ⟨_, (hl _ i).mpr h, (hg a _).mpr rfl⟩
  · rw [List.nodup_flatMap]
    refine ⟨fun c _ => (hdec c).imp fun h e => by rw [e] at h; exact lt_irrefl _ h, ?_⟩
    refine (hnd i).imp fun {x y} hne => ?_
    intro a hx hy
    exact hne (((hg a x).mp hx).symm.trans ((hg a y).mp hy))

end ChordAlgebra

end StrandChord
