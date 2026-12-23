import Canon.Other.Proofs.Lemmas.Category.Pattern.Slots.ListedMoveExchange
import Mathlib.Logic.Function.Basic

/-!
# Chains of jumps

Indices with a place for each handle round which they may jump, and one for staying, jump one after
the other and are then braided to given keys.

## Main definitions

* `Canon.ListedMove.jumpList`: the list of given jumps.
* `Canon.ListedMove.chain`: the value of a list of jumps and of the braid after them.

## Main results

* `Canon.ListedMove.chain_perm`: the jumps may be made in any order.
* `Canon.ListedMove.chain_trans`, `Canon.ListedMove.braid_chain`: two chains after one another.
-/

open CategoryTheory MonoidalCategory Function

noncomputable section

namespace Canon.ListedMove

universe v u t w

variable {A : Type u} [Category.{v} A] [MonoidalCategory A] [BraidedCategory A] {a : Mon A}
  {r : ℕ} {ι : Type w} {K : Type t}

/-- The keys when each index has made the jump given for it. -/
def keysOf (place : Fin r → Option ι → K) (o : Fin r → Option ι) : Fin r → K :=
  fun i => place i (o i)

/-- The jumps made when those of a list are made after given ones. -/
def afterJumps : List (Fin r × ι) → (Fin r → Option ι) → Fin r → Option ι
  | [], o => o
  | (j, p) :: l, o => afterJumps l (update o j (some p))

/-- The jumps of a list are those given for its indices. -/
theorem afterJumps_eq {f : Fin r → Option ι} : ∀ {l : List (Fin r × ι)} {o : Fin r → Option ι},
    (∀ x ∈ l, f x.1 = some x.2) → (∀ i, i ∉ l.map Prod.fst → o i = f i) → afterJumps l o = f
  | [], _, _, h => funext fun i => h i (by simp)
  | (j, p) :: l, o, hl, h => afterJumps_eq (l := l) (o := update o j (some p))
      (fun x hx => hl x (List.mem_cons_of_mem _ hx))
      fun i hi => by
        by_cases e : i = j
        · subst e; rw [update_self]; exact (hl (i, p) List.mem_cons_self).symm
        · rw [update_of_ne e]; exact h i (by simp [e, hi])

/-- The jumps of the indices, in the order of the indices. -/
def jumpList (f : Fin r → Option ι) : List (Fin r × ι) :=
  (List.finRange r).filterMap fun i => (f i).map fun p => (i, p)

theorem mem_jumpList {f : Fin r → Option ι} {x : Fin r × ι} :
    x ∈ jumpList f ↔ f x.1 = some x.2 := by
  simp only [jumpList, List.mem_filterMap, List.mem_finRange, true_and, Option.map_eq_some_iff]
  exact ⟨fun ⟨_, _, h, e⟩ => e ▸ h, fun h => ⟨x.1, x.2, h, rfl⟩⟩

theorem nodup_map_fst_jumpList (f : Fin r → Option ι) : ((jumpList f).map Prod.fst).Nodup := by
  refine List.Nodup.sublist ?_ (List.nodup_finRange r)
  rw [jumpList]
  induction List.finRange r with
  | nil => simp
  | cons i L ih =>
    cases h : f i with
    | none => simpa [h] using ih.cons i
    | some p => simpa [h] using ih

/-- All jumps of the list made are the given ones. -/
theorem afterJumps_jumpList (f : Fin r → Option ι) :
    afterJumps (jumpList f) (fun _ => none) = f :=
  afterJumps_eq (fun _ hx => mem_jumpList.1 hx) fun i hi => by
    rcases h : f i with - | p
    · rfl
    · exact absurd (List.mem_map.2 ⟨(i, p), mem_jumpList.2 h, rfl⟩) hi

variable [LinearOrder K] (J : ι → (freeModule a ≅ freeModule a)) (place : Fin r → Option ι → K)

/-- Jumps one after the other, then the braid to the keys `t`. -/
def chain : ∀ (_ : List (Fin r × ι)) (o : Fin r → Option ι) (t : Fin r → K),
    keyValue a (keysOf place o) ≅ keyValue a t
  | [], o, t => braid a (keysOf place o) t
  | (j, p) :: l, o, t =>
    step (J p) (keysOf place o) (keysOf place (update o j (some p))) j ≪≫
      chain l (update o j (some p)) t

/-- A braid between keys with one list is the identity of the value of that list. -/
theorem braid_eq_eqToIso {k k' : Fin r → K} (h : keyList k = keyList k') :
    braid a k k' = eqToIso (congrArg (value a) h) := by
  have : ∀ {L M : List (Fin r)} (p : L.Perm M) (e : L = M), L.Nodup →
      listMap a p = eqToIso (congrArg (value a) e) := by
    rintro L M p rfl hL
    exact listMap_refl hL
  exact this _ h (nodup_keyList k)

/-- A chain followed by an isomorphism which absorbs its braid is one chain. -/
theorem chain_trans {t' t : Fin r → K} (e : keyValue a t' ≅ keyValue a t)
    {l₂ : List (Fin r × ι)} : ∀ {l₁ : List (Fin r × ι)} {o : Fin r → Option ι},
      braid a (keysOf place (afterJumps l₁ o)) t' ≪≫ e =
          chain J place l₂ (afterJumps l₁ o) t →
        chain J place l₁ o t' ≪≫ e = chain J place (l₁ ++ l₂) o t
  | [], _, h => h
  | (j, p) :: l, o, h => by
    simp only [chain, List.cons_append, Iso.trans_assoc]
    rw [chain_trans e (l₁ := l) (o := update o j (some p)) h]

/-- A braid passes a chain if it is never against the jumping index and ends without a second
change of order. The predicate `Q` is to hold of the remaining jumps and the two states. -/
theorem braid_chain (place' : Fin r → Option ι → K)
    (Q : List (Fin r × ι) → (Fin r → Option ι) → (Fin r → Option ι) → Prop) {t : Fin r → K}
    (ht : Injective t)
    (hinj : ∀ l o o', Q l o o' → Injective (keysOf place o) ∧ Injective (keysOf place' o'))
    (hnext : ∀ j p l o o', Q ((j, p) :: l) o o' → Q l (update o j (some p)) (update o' j (some p)))
    (hlow : ∀ j p l o o', Q ((j, p) :: l) o o' →
      (∀ x, keysOf place o x < keysOf place o j → keysOf place' o' x < keysOf place' o' j) ∧
        ∀ x, keysOf place (update o j (some p)) x < keysOf place (update o j (some p)) j →
          keysOf place' (update o' j (some p)) x < keysOf place' (update o' j (some p)) j)
    (hend : ∀ o o', Q [] o o' → ∀ i j, keysOf place o i < keysOf place o j →
      keysOf place' o' j < keysOf place' o' i → t j < t i) :
    ∀ (l : List (Fin r × ι)) (o o' : Fin r → Option ι), Q l o o' →
      braid a (keysOf place o) (keysOf place' o') ≪≫ chain J place' l o' t = chain J place l o t
  | [], o, o', h => braid_trans (hinj _ _ _ h).1 (hinj _ _ _ h).2 ht (hend o o' h)
  | (j, p) :: l, o, o', h => by
    have h' := hnext j p l o o' h
    have others : ∀ (q : Fin r → Option ι → K) (o : Fin r → Option ι) x y, x ≠ j → y ≠ j →
        keysOf q o x < keysOf q o y →
          keysOf q (update o j (some p)) x < keysOf q (update o j (some p)) y :=
      fun q o x y hx hy hlt => by
        simpa [keysOf, update_of_ne hx, update_of_ne hy] using hlt
    simp only [chain]
    rw [← Iso.trans_assoc, braid_step (J p) (hinj _ _ _ h).1 (hinj _ _ _ h).2 (hinj _ _ _ h').1
        (hinj _ _ _ h').2 (others place o) (others place' o') (hlow j p l o o' h).1
        (hlow j p l o o' h).2, Iso.trans_assoc,
      braid_chain place' Q ht hinj hnext hlow hend l _ _ h']

/-- The jumps may be made in any order, when two jumps commute wherever both can be made. -/
theorem chain_perm (ok : Fin r → Option ι → Prop)
    (hinj : ∀ o, (∀ i, ok i (o i)) → Injective (keysOf place o))
    (hc : ∀ i j p q, i ≠ j → ok i none → ok j none → ok i (some p) → ok j (some q) →
      JumpsCommute (J p) (J q) (place i none < place j none) (place i (some p) < place j none)
          (place i none < place j (some q)) (place i (some p) < place j (some q)) ∨
        JumpsCommute (J q) (J p) (place j none < place i none) (place j (some q) < place i none)
          (place j none < place i (some p)) (place j (some q) < place i (some p)))
    {t : Fin r → K} {l l' : List (Fin r × ι)} (h : l.Perm l') :
    ∀ o : Fin r → Option ι, (l.map Prod.fst).Nodup → (∀ i, ok i (o i)) →
      (∀ x ∈ l, ok x.1 (some x.2) ∧ o x.1 = none) → chain J place l o t = chain J place l' o t := by
  induction h with
  | nil => exact fun _ _ _ _ => rfl
  | @cons x l l' h ih =>
    intro o hn ho hl
    obtain ⟨j, p⟩ := x
    obtain ⟨hj, hn⟩ := List.nodup_cons.1 hn
    simp only [chain]
    rw [ih _ hn (fun i => ?_) fun y hy => ⟨(hl y (List.mem_cons_of_mem _ hy)).1, ?_⟩]
    · by_cases e : i = j
      · subst e; rw [update_self]; exact (hl _ List.mem_cons_self).1
      · rw [update_of_ne e]; exact ho i
    · rw [update_of_ne (fun e : y.1 = j => hj (List.mem_map.2 ⟨y, hy, e⟩))]
      exact (hl y (List.mem_cons_of_mem _ hy)).2
  | swap x y l =>
    intro o hn ho hl
    obtain ⟨i, p⟩ := y
    obtain ⟨j, q⟩ := x
    have hij : i ≠ j := fun e => (List.nodup_cons.1 hn).1 (by simp [e])
    obtain ⟨hi, ei⟩ : ok i (some p) ∧ o i = none := hl (i, p) List.mem_cons_self
    obtain ⟨hj, ej⟩ : ok j (some q) ∧ o j = none :=
      hl (j, q) (List.mem_cons_of_mem _ List.mem_cons_self)
    have ho' : ∀ {o : Fin r → Option ι}, (∀ i, ok i (o i)) → ∀ {j : Fin r} {q : ι}, ok j (some q) →
        ∀ i, ok i (update o j (some q) i) := fun {o} ho {j q} hq i => by
      by_cases e : i = j
      · subst e; rwa [update_self]
      · rw [update_of_ne e]; exact ho i
    have others : ∀ (o : Fin r → Option ι) (j : Fin r) (q : ι) x y, x ≠ j → y ≠ j →
        keysOf place o x < keysOf place o y →
          keysOf place (update o j (some q)) x < keysOf place (update o j (some q)) y :=
      fun o j q x y hx hy hlt => by simpa [keysOf, update_of_ne hx, update_of_ne hy] using hlt
    simp only [chain]
    rw [← Iso.trans_assoc, ← Iso.trans_assoc, update_comm hij.symm]
    congr 1
    have h₂₃ : ∀ x y, x ≠ i → y ≠ i → keysOf place (update o j (some q)) x <
        keysOf place (update o j (some q)) y →
          keysOf place (update (update o i (some p)) j (some q)) x <
            keysOf place (update (update o i (some p)) j (some q)) y := fun x y hx hy hlt => by
      rw [update_comm hij]
      exact others _ i p x y hx hy hlt
    rcases hc i j p q hij (ei ▸ ho i) (ej ▸ ho j) hi hj with c | c
    · refine step_comm (J p) (J q) (hinj _ ho) (hinj _ (ho' ho hi)) (hinj _ (ho' ho hj))
        (hinj _ (ho' (ho' ho hi) hj)) hij (others o i p) (others _ j q) (others o j q) h₂₃ ?_
      simpa [keysOf, update_of_ne hij, update_of_ne hij.symm, ei, ej] using c
    · refine (step_comm (J q) (J p) (hinj _ ho) (hinj _ (ho' ho hj)) (hinj _ (ho' ho hi))
        (hinj _ (ho' (ho' ho hi) hj)) hij.symm (others o j q) h₂₃ (others o i p) (others _ j q)
        ?_).symm
      simpa [keysOf, update_of_ne hij, update_of_ne hij.symm, ei, ej] using c
  | @trans l₁ l₂ l₃ h h' ih ih' =>
    intro o hn ho hl
    rw [ih o hn ho hl, ih' o ((h.map _).nodup_iff.1 hn) ho fun x hx => hl x (h.mem_iff.2 hx)]

end Canon.ListedMove

end
