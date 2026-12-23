import Canon.Lemmas.SmallIndexSubfactors.Enumeration.Step

/-!
# Reading an involution and products of columns off the rows of a level

A level with an involution is written orbit by orbit, so the involution acts on every list indexed
by the level as the exchange of the two entries of each orbit of two vertices. This file gives
that exchange and the products of columns of rows that the tests on states use.

## Main results

* `SmallIndexSubfactors.Enumeration.twinList_map`: the exchange is composition with the
  involution.
* `SmallIndexSubfactors.Enumeration.columns_map_levelRow`: the columns of the rows of a level.
-/

namespace SmallIndexSubfactors.Enumeration

open Subfactor.Gap

variable {α β γ : Type*}

/-- The list whose entry at a vertex is the entry of the list at its partner, for a level written
by units: the two entries of each unit of two vertices are exchanged. -/
def twinList : List (β ⊕ β × β) → List α → List α
  | Sum.inl _ :: us, a :: l => a :: twinList us l
  | Sum.inr _ :: us, a :: b :: l => b :: a :: twinList us l
  | _, l => l

/-- The exchange on the values of a function is composition with the involution. -/
theorem twinList_map [DecidableEq γ] {τ : γ → γ} (hτ : ∀ v, τ (τ v) = v) (key : γ → β) (f : γ → α) :
    ∀ os : List γ, twinList (os.map (orbitUnit τ key)) ((os.flatMap (orbitList τ)).map f) =
      (os.flatMap (orbitList τ)).map (f ∘ τ)
  | [] => rfl
  | v :: os => by
    have ih := twinList_map hτ key f os
    rw [List.flatMap_cons, List.map_cons, List.map_append, List.map_append]
    unfold orbitUnit orbitList at *
    split_ifs with h
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, twinList,
        Function.comp_apply, h, ih]
    · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, twinList,
        Function.comp_apply, hτ v, ih]

/-- The exchange acts on each block of units by itself. -/
theorem twinList_append :
    ∀ (us us' : List (β ⊕ β × β)) (l l' : List α), l.length = (us.flatMap unitRows).length →
      twinList (us ++ us') (l ++ l') = twinList us l ++ twinList us' l'
  | [], us', l, l', h => by
    obtain rfl : l = [] := List.length_eq_zero_iff.1 h
    simp [twinList]
  | Sum.inl r :: us, us', [], l', h => by simp [unitRows] at h
  | Sum.inl r :: us, us', a :: l, l', h => by
    simp only [List.flatMap_cons, unitRows, List.length_append, List.length_cons,
      List.length_nil] at h
    simp only [List.cons_append, twinList]
    rw [twinList_append us us' l l' (by omega)]
  | Sum.inr r :: us, us', [], l', h => by simp [unitRows] at h
  | Sum.inr r :: us, us', [a], l', h => by
    simp only [List.flatMap_cons, unitRows, List.length_append, List.length_cons,
      List.length_nil] at h
    omega
  | Sum.inr r :: us, us', a :: b :: l, l', h => by
    simp only [List.flatMap_cons, unitRows, List.length_append, List.length_cons,
      List.length_nil] at h
    simp only [List.cons_append, twinList]
    rw [twinList_append us us' l l' (by omega)]

/-- The product of two lists of numbers, entry by entry, summed. Like the programs below it is
defined by recursors on the operations of `Nat`, which are cheaper for the kernel to evaluate. -/
noncomputable def dot (a : List ℕ) : List ℕ → ℕ :=
  List.rec (motive := fun _ => List ℕ → ℕ) (fun _ => 0)
    (fun x _ f b => List.rec (motive := fun _ => ℕ) 0
      (fun y b _ => Nat.add (Nat.mul x y) (f b)) b) a

/-- The product of the values of two functions on a list. -/
theorem dot_map (f g : γ → ℕ) :
    ∀ l : List γ, dot (l.map f) (l.map g) = (l.map fun x => f x * g x).sum
  | [] => rfl
  | x :: l => by
    rw [List.map_cons, List.map_cons, List.map_cons, List.sum_cons, ← dot_map f g l]
    rfl

/-- The first `m` columns of a list of rows. -/
noncomputable def columns (rows : List (List ℕ)) (m : ℕ) : List (List ℕ) :=
  Nat.rec (motive := fun _ => List (List ℕ) → List (List ℕ)) (fun _ => [])
    (fun _ f rows => List.rec (motive := fun _ => List ℕ) [] (fun r _ t => r.headD 0 :: t) rows ::
      f (List.rec (motive := fun _ => List (List ℕ)) [] (fun r _ t => r.tail :: t) rows)) m rows

/-- The columns position by position. -/
theorem columns_eq : ∀ (rows : List (List ℕ)) (m : ℕ),
    columns rows m = (List.range m).map fun i => rows.map fun r => r.getD i 0
  | _, 0 => rfl
  | rows, m + 1 => by
    have hhead : ∀ rows : List (List ℕ), (List.rec (motive := fun _ => List ℕ) []
        (fun r _ t => r.headD 0 :: t) rows) = rows.map fun r => r.getD 0 0 := fun rows => by
      induction rows with
      | nil => rfl
      | cons r rows ih =>
        change r.headD 0 :: _ = _
        rw [ih, List.map_cons, show r.headD 0 = r.getD 0 0 by cases r <;> rfl]
    have htail : ∀ rows : List (List ℕ), (List.rec (motive := fun _ => List (List ℕ)) []
        (fun r _ t => r.tail :: t) rows) = rows.map List.tail := fun rows => by
      induction rows with
      | nil => rfl
      | cons r rows ih => simp [ih]
    have htail_getD : ∀ (r : List ℕ) i, r.tail.getD i 0 = r.getD (i + 1) 0 := fun r i => by
      cases r <;> simp
    change _ :: columns _ m = _
    rw [hhead, htail, columns_eq _ m, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [Function.comp_def, List.map_map, htail_getD, Nat.succ_eq_add_one]

/-- Two lists of vectors have the same products with `a` and with `b`. -/
noncomputable def sameDots (a b : List ℕ) (A : List (List ℕ)) : List (List ℕ) → Bool :=
  List.rec (motive := fun _ => List (List ℕ) → Bool) (fun B => B.isEmpty)
    (fun x _ f B => List.rec (motive := fun _ => Bool) false
      (fun y B _ => Nat.beq (dot a x) (dot b y) && f B) B) A

/-- What `sameDots` decides. -/
theorem sameDots_eq_true {a b : List ℕ} : ∀ {A B : List (List ℕ)},
    A.map (dot a) = B.map (dot b) → sameDots a b A B = true
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: A, y :: B, h => by
    rw [List.map_cons, List.map_cons, List.cons.injEq] at h
    change (Nat.beq (dot a x) (dot b y) && sameDots a b A B) = true
    rw [sameDots_eq_true h.2, h.1, Bool.and_true]
    exact Nat.beq_refl _

/-- The products of two lists of vectors. -/
noncomputable def gram (A B : List (List ℕ)) : List (List ℕ) :=
  List.rec (motive := fun _ => List (List ℕ)) []
    (fun a _ t => List.rec (motive := fun _ => List ℕ) [] (fun b _ u => dot a b :: u) B :: t) A

/-- The products vector by vector. -/
theorem gram_eq (A B : List (List ℕ)) : gram A B = A.map fun a => B.map (dot a) := by
  have hrow : ∀ (a : List ℕ) (B : List (List ℕ)), (List.rec (motive := fun _ => List ℕ) []
      (fun b _ u => dot a b :: u) B) = B.map (dot a) := fun a B => by
    induction B with
    | nil => rfl
    | cons b B ih => simp [ih]
  induction A with
  | nil => rfl
  | cons a A ih =>
    change _ :: gram A B = _
    rw [hrow, ih, List.map_cons]

/-- The columns of the rows of vertices to a list `prev` are the edge numbers at each vertex of
`prev`. -/
theorem columns_map_levelRow {V : Type*} (G : WGraph V) (xs prev : List V) :
    columns (xs.map (levelRow G prev)) prev.length =
      prev.map fun p => xs.map fun x => G.adj p x := by
  refine List.ext_getElem (by simp [columns_eq]) fun i hi hi' => ?_
  simp only [columns_eq, List.getElem_map, List.getElem_range, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  rw [List.length_map] at hi'
  rw [Function.comp_apply, levelRow, List.getD_eq_getElem _ _ (by simpa using hi'),
    List.getElem_map]

end SmallIndexSubfactors.Enumeration
