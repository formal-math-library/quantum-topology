/-
Computable searches through bounded lists of words and through finite graphs.
-/
import Mathlib.Computability.Primrec.List
import Mathlib.Computability.Partrec

/-!
# Bounded searches

Finite searches whose tests are computable but need not be primitive recursive, as is the test of
the word problem: lists of all words up to a length, tests of all or some of their members, and
the part of a listed graph that can be reached from a start.

## Main results

* `NormalSurfaces.Conjugacy.mem_wordsUpTo`, `mem_listsOfLength`: the listed words and tuples.
* `NormalSurfaces.Conjugacy.mem_reached_iff`: the closure in a listed graph is reachability.
* `NormalSurfaces.Conjugacy.computable_reached`: the closure is computable.
-/

namespace NormalSurfaces.Conjugacy

/-! ### Lists -/

/-- All lists of the length `n` with members in `W`. -/
def listsOfLength {β : Type*} (W : List β) : ℕ → List (List β)
  | 0 => [[]]
  | n + 1 => W.flatMap fun w => (listsOfLength W n).map (List.cons w)

/-- All lists of length at most `n` with members in `W`. -/
def wordsUpTo {β : Type*} (W : List β) (n : ℕ) : List (List β) :=
  (List.range (n + 1)).flatMap (listsOfLength W)

/-- Membership in the lists of a given length. -/
theorem mem_listsOfLength {β : Type*} {W : List β} {n : ℕ} {l : List β} :
    l ∈ listsOfLength W n ↔ l.length = n ∧ ∀ x ∈ l, x ∈ W := by
  induction n generalizing l with
  | zero => cases l <;> simp [listsOfLength]
  | succ n ih =>
    cases l with
    | nil => simp [listsOfLength]
    | cons a t => simp [listsOfLength, ih, and_assoc, and_left_comm]

/-- Membership in the lists up to a given length. -/
theorem mem_wordsUpTo {β : Type*} {W : List β} {n : ℕ} {l : List β} :
    l ∈ wordsUpTo W n ↔ l.length ≤ n ∧ ∀ x ∈ l, x ∈ W := by
  simp [wordsUpTo, mem_listsOfLength, Nat.lt_succ_iff]

/-! ### Reachability in a listed graph -/

/-- One round: the listed members reached already or by one edge from these. -/
def reachStep {σ : Type*} [DecidableEq σ] (V : List σ) (e : σ → σ → Bool) (M : List σ) : List σ :=
  V.filter fun t => decide (t ∈ M) || M.any fun u => e u t

/-- The listed members that can be reached from `s`: as many rounds as there are members. -/
def reached {σ : Type*} [DecidableEq σ] (V : List σ) (e : σ → σ → Bool) (s : σ) : List σ :=
  (reachStep V e)^[V.length] [s]

variable {σ : Type*} [DecidableEq σ] {V : List σ} {e : σ → σ → Bool} {s t : σ}

/-- Membership after one round. -/
theorem mem_reachStep {M : List σ} :
    t ∈ reachStep V e M ↔ t ∈ V ∧ (t ∈ M ∨ ∃ u ∈ M, e u t = true) := by
  simp [reachStep]

/-- What is reached is joined to the start. -/
theorem reflTransGen_of_mem_iterate (hs : s ∈ V) (n : ℕ) :
    ∀ t ∈ (reachStep V e)^[n] [s],
      t ∈ V ∧ Relation.ReflTransGen (fun u v => v ∈ V ∧ e u v = true) s t := by
  induction n with
  | zero =>
    intro t ht
    obtain rfl : t = s := by simpa using ht
    exact ⟨hs, .refl⟩
  | succ n ih =>
    intro t ht
    rw [Function.iterate_succ_apply'] at ht
    obtain ⟨htV, ht | ⟨u, hu, he⟩⟩ := mem_reachStep.1 ht
    · exact ⟨htV, (ih t ht).2⟩
    · exact ⟨htV, (ih u hu).2.tail ⟨htV, he⟩⟩

/-- **Reachability.**  The rounds reach exactly the members joined to the start. -/
theorem mem_reached_iff (hs : s ∈ V) :
    t ∈ reached V e s ↔ Relation.ReflTransGen (fun u v => v ∈ V ∧ e u v = true) s t := by
  refine ⟨fun h => (reflTransGen_of_mem_iterate hs _ t h).2, fun h => ?_⟩
  let f : List σ → List σ := reachStep V e
  have hmono : ∀ n, ∀ u ∈ f^[n] [s], u ∈ f^[n + 1] [s] := fun n u hu => by
    rw [Function.iterate_succ_apply']
    exact mem_reachStep.2 ⟨(reflTransGen_of_mem_iterate hs n u hu).1, .inl hu⟩
  have hstable : ∃ n ≤ V.length, ∀ u ∈ f^[n + 1] [s], u ∈ f^[n] [s] := by
    by_contra! hgrow
    have key : ∀ n ≤ V.length + 1, n + 1 ≤ (f^[n] [s]).toFinset.card := fun n hn => by
      induction n with
      | zero => simp
      | succ n ih =>
        obtain ⟨u, hu, hu'⟩ := hgrow n (by omega)
        have hss : (f^[n] [s]).toFinset ⊂ (f^[n + 1] [s]).toFinset := by
          refine (Finset.ssubset_iff_of_subset fun v hv => ?_).2
            ⟨u, List.mem_toFinset.2 hu, fun h => hu' (List.mem_toFinset.1 h)⟩
          exact List.mem_toFinset.2 (hmono n v (List.mem_toFinset.1 hv))
        have := Finset.card_lt_card hss
        have := ih (by omega)
        omega
    have h1 := key (V.length + 1) le_rfl
    have h2 : (f^[V.length + 1] [s]).toFinset ⊆ V.toFinset := fun v hv =>
      List.mem_toFinset.2 (reflTransGen_of_mem_iterate hs _ v (List.mem_toFinset.1 hv)).1
    have := (Finset.card_le_card h2).trans (List.toFinset_card_le V)
    omega
  obtain ⟨n, hn, hcl⟩ := hstable
  have hsn : s ∈ f^[n] [s] := by
    clear hn hcl
    induction n with
    | zero => simp
    | succ n ih => exact hmono n s ih
  have htn : t ∈ f^[n] [s] := by
    induction h with
    | refl => exact hsn
    | @tail u v _ he ih =>
      refine hcl v ?_
      rw [Function.iterate_succ_apply']
      exact mem_reachStep.2 ⟨he.1, .inr ⟨u, ih, he.2⟩⟩
  obtain ⟨d, hd⟩ := Nat.le.dest hn
  show t ∈ f^[V.length] [s]
  rw [← hd]
  clear hd
  induction d with
  | zero => exact htn
  | succ d ih => exact hmono (n + d) t ih

/-! ### Computability -/

section computable

variable {α β γ : Type*} [Primcodable α] [Primcodable β] [Primcodable γ]

/-- A list computed member by member from a computed list. -/
theorem computable_flatMap {l : α → List β} {f : α → β → List γ} (hl : Computable l)
    (hf : Computable₂ f) : Computable fun a => (l a).flatMap (f a) := by
  have hstep : Computable fun q : α × ℕ × List γ =>
      q.2.2 ++ (((l q.1)[q.2.1]?).map (f q.1)).getD [] :=
    Computable.list_append.comp (Computable.snd.comp Computable.snd)
      (Computable.option_getD (Computable.option_map
        (Computable.list_getElem?.comp (hl.comp Computable.fst)
          (Computable.fst.comp Computable.snd))
        (hf.comp (Computable.fst.comp Computable.fst) Computable.snd).to₂) (Computable.const []))
  refine (Computable.nat_rec (Computable.list_length.comp hl) (Computable.const [])
    hstep.to₂).of_eq fun a => ?_
  have key : ∀ k, (Nat.rec [] (fun i s => s ++ (((l a)[i]?).map (f a)).getD []) k : List γ) =
      ((l a).take k).flatMap (f a) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      show _ ++ _ = _
      rw [ih, List.take_add_one, List.flatMap_append]
      rcases (l a)[k]? with _ | b <;> simp
  rw [key, List.take_length]

/-- A list computed member by member. -/
theorem computable_map {l : α → List β} {f : α → β → γ} (hl : Computable l) (hf : Computable₂ f) :
    Computable fun a => (l a).map (f a) :=
  (computable_flatMap (f := fun a b => [f a b]) hl
    (Computable.list_cons.comp hf (Computable.const [])).to₂).of_eq
    fun a => by induction l a <;> simp_all

/-- The members that pass a computable test. -/
theorem computable_filter {l : α → List β} {p : α → β → Bool} (hl : Computable l)
    (hp : Computable₂ p) : Computable fun a => (l a).filter (p a) := by
  refine (computable_flatMap (f := fun a b => bif p a b then [b] else []) hl
    (Computable.cond hp (Computable.list_cons.comp Computable.snd (Computable.const []))
      (Computable.const [])).to₂).of_eq fun a => ?_
  induction l a with
  | nil => rfl
  | cons b t ih => cases h : p a b <;> simp [h, ih]

/-- Whether some member passes a computable test. -/
theorem computable_any {l : α → List β} {p : α → β → Bool} (hl : Computable l)
    (hp : Computable₂ p) : Computable fun a => (l a).any (p a) := by
  refine (Computable.cond ((Primrec.eq.decide.to_comp.comp (Computable.list_length.comp
    (computable_filter hl hp)) (Computable.const 0))) (Computable.const false)
    (Computable.const true)).of_eq fun a => ?_
  rcases h : (l a).any (p a) with _ | _
  · rw [List.any_eq_false] at h
    simp [List.filter_eq_nil_iff.2 h]
  · obtain ⟨b, hb, hb'⟩ := List.any_eq_true.1 h
    simp [List.length_pos_iff.1 (List.length_pos_of_mem (List.mem_filter.2 ⟨hb, hb'⟩))]

/-- Whether all members pass a computable test. -/
theorem computable_all {l : α → List β} {p : α → β → Bool} (hl : Computable l)
    (hp : Computable₂ p) : Computable fun a => (l a).all (p a) :=
  (Primrec.not.to_comp.comp (computable_any hl
    (Primrec.not.to_comp.comp hp).to₂)).of_eq fun a => by simp [List.all_eq_not_any_not]

/-- The lists of a given length are computable. -/
theorem computable_listsOfLength {W : α → List β} {n : α → ℕ} (hW : Computable W)
    (hn : Computable n) : Computable fun a => listsOfLength (W a) (n a) := by
  have hcons : Computable₂ fun (q : α × ℕ × List (List β)) (w : β) => q.2.2.map (List.cons w) :=
    (computable_map (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Computable.list_cons.comp (Computable.snd.comp Computable.fst) Computable.snd).to₂).to₂
  refine (Computable.nat_rec hn (Computable.const ([[]] : List (List β)))
    (computable_flatMap (hW.comp Computable.fst) hcons).to₂).of_eq fun a => ?_
  induction n a with
  | zero => rfl
  | succ k ih => exact congrArg (fun M => (W a).flatMap fun w => M.map (List.cons w)) ih

/-- The lists up to a given length are computable. -/
theorem computable_wordsUpTo {W : α → List β} {n : α → ℕ} (hW : Computable W)
    (hn : Computable n) : Computable fun a => wordsUpTo (W a) (n a) :=
  computable_flatMap (Primrec.list_range.to_comp.comp (Computable.succ.comp hn))
    (computable_listsOfLength (hW.comp Computable.fst) Computable.snd).to₂

/-- **The closure in a listed graph is computable.** -/
theorem computable_reached [DecidableEq β] {V : α → List β} {e : α → β → β → Bool}
    {s : α → β} (hV : Computable V) (hs : Computable s)
    (he : Computable fun q : α × β × β => e q.1 q.2.1 q.2.2) :
    Computable fun a => reached (V a) (e a) (s a) := by
  have hmem : Computable fun q : (α × ℕ × List β) × β =>
      q.1.2.2.any fun u => decide (u = q.2) :=
    computable_any (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (Primrec.eq.decide.to_comp.comp Computable.snd (Computable.snd.comp Computable.fst)).to₂
  have hedge : Computable fun q : (α × ℕ × List β) × β =>
      q.1.2.2.any fun u => e q.1.1 u q.2 :=
    computable_any (Computable.snd.comp (Computable.snd.comp Computable.fst))
      (he.comp ((Computable.fst.comp (Computable.fst.comp Computable.fst)).pair
        (Computable.snd.pair (Computable.snd.comp Computable.fst)))).to₂
  have hstep : Computable fun q : α × ℕ × List β => reachStep (V q.1) (e q.1) q.2.2 :=
    (computable_filter (hV.comp Computable.fst)
      (Primrec.or.to_comp.comp hmem hedge).to₂).of_eq fun q => List.filter_congr fun t _ => by
        congr 1
        rw [Bool.eq_iff_iff]
        simp [List.any_eq_true]
  refine (Computable.nat_rec (Computable.list_length.comp hV)
    (Computable.list_cons.comp hs (Computable.const [])) hstep.to₂).of_eq fun a => ?_
  show _ = (reachStep (V a) (e a))^[(V a).length] [s a]
  generalize (V a).length = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ← ih]

end computable

end NormalSurfaces.Conjugacy
