import Canon.Other.Proofs.Lemmas.KnotPolynomial.Skein.State
import Mathlib.Data.List.Iterate
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.Data.Set.Card

/-!
# Traversals of states and ascending patterns

A traversal lists the cycles of a permutation one after another, each as a list that starts at a
base point. A pattern of upper visits is ascending along a list when, at every live crossing,
the visit met later is the upper one.
-/

namespace Canon

namespace SkeinState

variable {V : Type*}

/-- The list `l` follows `σ` from `v` and stops just before `w`. -/
def IsPath (σ : Equiv.Perm V) : V → List V → V → Prop
  | v, [], w => v = w
  | v, a :: l, w => a = v ∧ IsPath σ (σ v) l w

/-- A list that runs once round a cycle. -/
def IsBlock (σ : Equiv.Perm V) (b : List V) : Prop := b ≠ [] ∧ ∃ v, IsPath σ v b v

/-- A list of all the cycles, with base points. -/
structure IsTraversal (σ : Equiv.Perm V) (ts : List (List V)) : Prop where
  isBlock : ∀ b ∈ ts, IsBlock σ b
  nodup : ts.flatten.Nodup
  complete : ∀ v, v ∈ ts.flatten

/-- The number of cycles, fixed points included. -/
noncomputable def numCycles (σ : Equiv.Perm V) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

variable {σ τ : Equiv.Perm V} {u v w : V} {l m b : List V}

/-- A path along a concatenation is a path along each part, meeting at some visit. -/
lemma isPath_append : IsPath σ v (l ++ m) w ↔ ∃ u, IsPath σ v l u ∧ IsPath σ u m w := by
  induction l generalizing v with
  | nil => simp [IsPath]
  | cons a l ih => simp [IsPath, ih, and_assoc]

/-- Two paths, the second starting where the first stops, concatenate to a path. -/
lemma IsPath.append (h₁ : IsPath σ v l u) (h₂ : IsPath σ u m w) : IsPath σ v (l ++ m) w :=
  isPath_append.2 ⟨u, h₁, h₂⟩

/-- A path for `σ` is a path for a permutation that agrees with `σ` along it. -/
lemma IsPath.congr (h : IsPath σ v l w) (hστ : ∀ a ∈ l, τ a = σ a) : IsPath τ v l w := by
  induction l generalizing v with
  | nil => exact h
  | cons a l ih =>
    obtain ⟨rfl, h⟩ := h
    refine ⟨rfl, ?_⟩
    rw [hστ a (by simp)]
    exact ih h fun c hc => hστ c (by simp [hc])

/-- The first `n` iterates of a point form a path, which stops at the `n`-th. -/
lemma isPath_iterate (σ : Equiv.Perm V) (v : V) (n : ℕ) :
    IsPath σ v (List.iterate σ v n) (σ^[n] v) := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => exact ⟨rfl, by simpa [Function.iterate_succ_apply] using ih (σ v)⟩

/-- A path consists of the iterates of its starting point. -/
lemma IsPath.eq_iterate (h : IsPath σ v l w) :
    l = List.iterate σ v l.length ∧ w = σ^[l.length] v := by
  induction l generalizing v with
  | nil => exact ⟨rfl, h.symm⟩
  | cons a l ih =>
    obtain ⟨rfl, h⟩ := h
    obtain ⟨h₁, h₂⟩ := ih h
    exact ⟨by rw [List.length_cons, List.iterate, ← h₁],
      by rw [List.length_cons, Function.iterate_succ_apply, ← h₂]⟩

/-- Applying `σ` along a path shifts it by one step. -/
lemma IsPath.map_eq (h : IsPath σ v l w) : v :: l.map σ = l ++ [w] := by
  induction l generalizing v with
  | nil => simp only [IsPath] at h; simp [h]
  | cons a l ih =>
    obtain ⟨rfl, h⟩ := h
    simp [ih h]

/-- Applying `σ` to a block permutes its entries. -/
lemma IsBlock.map_perm (h : IsBlock σ b) : (b.map σ).Perm b := by
  obtain ⟨-, v, hv⟩ := h
  exact List.perm_cons v |>.1 (hv.map_eq ▸ List.perm_append_singleton v b)

/-- A block is invariant under `σ`. -/
lemma IsBlock.apply_mem_iff (h : IsBlock σ b) : σ v ∈ b ↔ v ∈ b :=
  (h.map_perm.mem_iff (a := σ v)).symm.trans (List.mem_map_of_injective σ.injective)

/-- A block may start one step later. -/
lemma IsBlock.rotate (h : IsBlock σ (v :: l)) : IsBlock σ (l ++ [v]) := by
  obtain ⟨-, u, rfl, hl⟩ := h
  exact ⟨by simp, σ v, hl.append ⟨rfl, rfl⟩⟩

/-- A block may start at any of its entries. -/
lemma IsBlock.rotate_append (h : IsBlock σ (l ++ m)) : IsBlock σ (m ++ l) := by
  induction l generalizing m with
  | nil => simpa using h
  | cons a l ih => simpa [List.append_assoc] using ih (m := m ++ [a]) (by simpa using h.rotate)

section Finite

variable [Finite V]

omit [Finite V] in
/-- A list invariant under `σ` is invariant under its powers. -/
lemma apply_pow_mem_iff {A : List V} (hA : ∀ a, σ a ∈ A ↔ a ∈ A) (k : ℕ) :
    (σ ^ k) v ∈ A ↔ v ∈ A := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ', Equiv.Perm.mul_apply, hA, ih]

/-- An invariant list contains all or none of the points of a cycle. -/
lemma mem_iff_of_sameCycle {A : List V} (hA : ∀ a, σ a ∈ A ↔ a ∈ A) (h : σ.SameCycle v w) :
    v ∈ A ↔ w ∈ A := by
  obtain ⟨k, rfl⟩ := h.exists_nat_pow_eq
  exact (apply_pow_mem_iff hA k).symm

omit [Finite V] in
/-- The entries of a block lie on one cycle. -/
lemma IsBlock.sameCycle (h : IsBlock σ b) (hv : v ∈ b) (hw : w ∈ b) : σ.SameCycle v w := by
  obtain ⟨-, u, hu⟩ := h
  rw [hu.eq_iterate.1, List.mem_iterate] at hv hw
  obtain ⟨i, -, rfl⟩ := hv
  obtain ⟨j, -, rfl⟩ := hw
  rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.coe_pow]
  exact Equiv.Perm.sameCycle_pow_left.2 (Equiv.Perm.sameCycle_pow_right.2 (.refl σ u))

/-- A path without repetitions extends to a block without repetitions. -/
lemma exists_block_extending (h : IsPath σ v l w) (hl : l ≠ []) (hnd : l.Nodup) :
    ∃ r, IsBlock σ (l ++ r) ∧ (l ++ r).Nodup := by
  set p := Function.minimalPeriod σ v
  have hp : 0 < p := Function.minimalPeriod_pos_of_mem_periodicPts
    (σ.injective.mem_periodicPts v)
  have hper : σ^[p] v = v := Function.isPeriodicPt_minimalPeriod σ v
  have hle : l.length ≤ p := by
    by_contra hc
    have e₁ : l[0]'(List.length_pos_iff.2 hl) = l[p]'(by omega) := by
      have e := h.eq_iterate.1
      simp only [List.getElem_of_eq e, List.getElem_iterate, Function.iterate_zero, id, hper]
    exact hp.ne ((List.Nodup.getElem_inj_iff hnd).1 e₁)
  refine ⟨List.iterate σ (σ^[l.length] v) (p - l.length), ?_⟩
  have e : l ++ List.iterate σ (σ^[l.length] v) (p - l.length) = List.iterate σ v p := by
    conv_rhs => rw [show p = l.length + (p - l.length) by omega, List.iterate_add]
    rw [← h.eq_iterate.1]
  rw [e]
  refine ⟨⟨fun hc => hp.ne' ?_, v, ?_⟩, List.nodup_iff_injective_getElem.2 ?_⟩
  · simpa using congrArg List.length hc
  · simpa [hper] using isPath_iterate σ v p
  · intro i j hij
    have hi : (i : ℕ) < p := by simpa using i.2
    have hj : (j : ℕ) < p := by simpa using j.2
    simp only [List.getElem_iterate] at hij
    exact Fin.ext ((Function.iterate_eq_iterate_iff_of_lt_minimalPeriod hi hj).1 hij)

/-- An invariant list without repetitions is completed by blocks to a list of all the points without
repetitions. -/
lemma exists_blocks (A : List V) (hnd : A.Nodup) (hA : ∀ a, σ a ∈ A ↔ a ∈ A) :
    ∃ ts : List (List V), (∀ b ∈ ts, IsBlock σ b) ∧ (A ++ ts.flatten).Nodup ∧
      ∀ v, v ∈ A ++ ts.flatten := by
  induction hn : {v | v ∉ A}.ncard using Nat.strong_induction_on generalizing A with
  | _ n ih =>
    by_cases hall : ∀ v, v ∈ A
    · exact ⟨[], by simp, by simpa using hnd, by simpa using hall⟩
    push Not at hall
    obtain ⟨v, hv⟩ := hall
    obtain ⟨r, hb, hbnd⟩ := exists_block_extending (σ := σ) (v := v) (l := [v]) (w := σ v)
      ⟨rfl, rfl⟩ (by simp) (by simp)
    set b := [v] ++ r with hbdef
    have hvb : v ∈ b := by simp [hbdef]
    have hdisj : ∀ w ∈ b, w ∉ A := fun w hw hwA =>
      hv ((mem_iff_of_sameCycle hA (hb.sameCycle hvb hw)).2 hwA)
    have hnd' : (A ++ b).Nodup :=
      List.nodup_append.2 ⟨hnd, hbnd, fun a ha c hc e => hdisj c hc (e ▸ ha)⟩
    have hlt : {w | w ∉ A ++ b}.ncard < n := by
      rw [← hn]
      refine Set.ncard_lt_ncard ⟨fun w hw => ?_, fun hsub => ?_⟩ (Set.toFinite _)
      · exact fun hwA => hw (List.mem_append_left _ hwA)
      · exact hsub (show v ∈ {w | w ∉ A} from hv) (List.mem_append_right _ hvb)
    obtain ⟨ts, hts, hnd'', hcompl⟩ := ih _ hlt (A ++ b) hnd'
      (fun a => by simp [hA, hb.apply_mem_iff]) rfl
    exact ⟨b :: ts, by simpa using ⟨hb, hts⟩, by simpa [List.append_assoc] using hnd'',
      by simpa [List.append_assoc] using hcompl⟩

/-- Every permutation of a finite type has a traversal. -/
lemma exists_isTraversal (σ : Equiv.Perm V) : ∃ ts, IsTraversal σ ts := by
  obtain ⟨ts, h₁, h₂, h₃⟩ := exists_blocks (σ := σ) [] List.nodup_nil (by simp)
  exact ⟨ts, h₁, by simpa using h₂, by simpa using h₃⟩

/-- A traversal has one block for each cycle. -/
lemma IsTraversal.length_eq {ts : List (List V)} (h : IsTraversal σ ts) :
    ts.length = numCycles σ := by
  have hne : ∀ i : Fin ts.length, ts[i] ≠ [] := fun i =>
    (h.isBlock _ (List.getElem_mem i.2)).1
  let f : Fin ts.length → Quotient (Equiv.Perm.SameCycle.setoid σ) := fun i =>
    Quotient.mk _ ((ts[i]).head (hne i))
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne'
    have hs : σ.SameCycle ((ts[i]).head (hne i)) ((ts[j]).head (hne j)) := Quotient.exact hij
    have hj : (ts[j]).head (hne j) ∈ ts[i] := (mem_iff_of_sameCycle
      (fun a => (h.isBlock _ (List.getElem_mem i.2)).apply_mem_iff) hs).1 (List.head_mem _)
    have hdisj := List.pairwise_iff_getElem.1 (List.nodup_flatten.1 h.nodup).2
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne') with hlt | hlt
    · exact hdisj i j i.2 j.2 hlt hj (List.head_mem _)
    · exact hdisj j i j.2 i.2 hlt (List.head_mem _) hj
  have hsurj : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn with
    | _ v =>
      obtain ⟨b, hb, hvb⟩ := List.mem_flatten.1 (h.complete v)
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hb
      exact ⟨⟨i, hi⟩, Quotient.sound ((h.isBlock _ hb).sameCycle (List.head_mem _) hvb)⟩
  simpa [numCycles] using Nat.card_eq_of_bijective f ⟨hinj, hsurj⟩

end Finite

/-- The blocks of a traversal may be listed in any order. -/
lemma IsTraversal.perm {ts ts' : List (List V)} (h : IsTraversal σ ts) (hp : ts.Perm ts') :
    IsTraversal σ ts' :=
  ⟨fun b hb => h.isBlock b (hp.mem_iff.2 hb), hp.flatten.nodup_iff.1 h.nodup,
    fun v => hp.flatten.mem_iff.1 (h.complete v)⟩

section Ascending

variable {X : Type*} {S S' : Finset X} {o o' : X → Bool} {l m : List (X × Bool)}

/-- At every live crossing the visit met later along the list is the upper one. -/
def IsAscending (S : Finset X) (o : X → Bool) (l : List (X × Bool)) : Prop :=
  l.Pairwise fun a b => a.1 = b.1 → a.1 ∈ S → o a.1 = b.2

/-- A concatenation is ascending when both parts are, and the second part passes above the first at
their common live crossings. -/
lemma isAscending_append : IsAscending S o (l ++ m) ↔
    IsAscending S o l ∧ IsAscending S o m ∧
      ∀ a ∈ l, ∀ b ∈ m, a.1 = b.1 → a.1 ∈ S → o a.1 = b.2 :=
  List.pairwise_append

/-- An ascending list stays ascending when some crossings are no longer live. -/
lemma IsAscending.mono (h : IsAscending S o l) (hS : S' ⊆ S) : IsAscending S' o l :=
  List.Pairwise.imp (fun hab he hm => hab he (hS hm)) h

/-- Being ascending depends only on the pattern at the live crossings. -/
lemma IsAscending.congr (h : IsAscending S o l) (ho : ∀ x ∈ S, o' x = o x) :
    IsAscending S o' l :=
  List.Pairwise.imp (fun hab he hm => (ho _ hm).trans (hab he hm)) h

/-- Two patterns ascending along one list agree at the live crossings whose two visits are listed.
-/
lemma IsAscending.eq_of_mem (h : IsAscending S o l) (h' : IsAscending S o' l) {x : X}
    (hx : x ∈ S) (hf : (x, false) ∈ l) (ht : (x, true) ∈ l) : o x = o' x := by
  let Q : X × Bool → X × Bool → Prop := fun a b => a.1 = b.1 → a.1 ∈ S → o a.1 = o' a.1
  have hQ : l.Pairwise Q := (h.and h').imp fun {a b} hab he hm =>
    (hab.1 he hm).trans (hab.2 he hm).symm
  have : Std.Symm Q := ⟨fun a b hab he hm => by rw [he] at hm ⊢; exact hab he.symm hm⟩
  exact hQ.forall hf ht (by simp) rfl hx

variable [DecidableEq X]

/-- The pattern that is ascending along a list. -/
def ascendingPattern (l : List (X × Bool)) (x : X) : Bool :=
  decide (l.idxOf (x, false) < l.idxOf (x, true))

/-- The ascending pattern of a list without repetitions is ascending along it. -/
lemma isAscending_ascendingPattern (S : Finset X) (hnd : l.Nodup) :
    IsAscending S (ascendingPattern l) l := by
  refine List.pairwise_iff_getElem.2 fun i j hi hj hij he _ => ?_
  have hi' := hnd.idxOf_getElem i hi
  have hj' := hnd.idxOf_getElem j hj
  have hne : l[i] ≠ l[j] := fun e => hij.ne ((hnd.getElem_inj_iff).1 e)
  generalize l[i] = a at he hne hi' ⊢
  generalize l[j] = b at he hne hj' ⊢
  obtain ⟨x, c⟩ := a
  obtain ⟨y, d⟩ := b
  obtain rfl : x = y := he
  cases c <;> cases d <;> simp_all [ascendingPattern, hij.le]

end Ascending

end SkeinState

end Canon
