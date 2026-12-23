/-
The first cells of a standard Young tableau, and the replacement of the first cells.
-/
import Canon.Lemmas.Young.StandardSwap

/-!
# Prefixes of standard Young tableaux

A standard tableau with `m + n` cells consists of the standard tableau formed by its first `m`
cells (`YoungDiagram.Std.take`) and of the cells of its last `n` entries
(`YoungDiagram.Std.tailBox`, with contents `YoungDiagram.Std.tailContent`).

* `YoungDiagram.Std.ext_take_tailBox`: a tableau is determined by its first cells and its last
  cells.
* `YoungDiagram.Std.replaceTake`: the first cells may be replaced by any standard tableau of the
  same shape; the last cells, and the shape of the whole tableau, do not change.
* `YoungDiagram.Std.rowLen_shape_of_tailBox_injective`: if the last `n` cells lie in pairwise
  different rows and the shape has at most `n` rows, every one of the first `n` rows of the
  shape is one cell longer than the same row of the shape of the first cells.
-/

namespace YoungDiagram

namespace Std

variable {m n : ℕ}

/-- The standard tableau formed by the first `m` cells of a standard tableau with `m + n`
cells. -/
def take (n : ℕ) (T : Std (m + n)) : Std m where
  box := fun j => T.box (Fin.castAdd n j)
  isStdSeq := by
    refine ⟨fun i j h => Fin.castAdd_injective m n (T.isStdSeq.1 h), fun j h => ?_, fun j h => ?_⟩
    · obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.1 (Fin.castAdd n j) h
      exact ⟨⟨i.val, lt_trans hij j.isLt⟩, hij, hi⟩
    · obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.2 (Fin.castAdd n j) h
      exact ⟨⟨i.val, lt_trans hij j.isLt⟩, hij, hi⟩

@[simp]
theorem take_box (T : Std (m + n)) (j : Fin m) : (T.take n).box j = T.box (Fin.castAdd n j) :=
  rfl

@[simp]
theorem take_content (T : Std (m + n)) (j : Fin m) :
    (T.take n).content j = T.content (Fin.castAdd n j) :=
  rfl

/-- The cells of the last `n` entries of a standard tableau with `m + n` cells. -/
def tailBox (m : ℕ) (T : Std (m + n)) (j : Fin n) : ℕ × ℕ := T.box (Fin.natAdd m j)

/-- The contents of the cells of the last `n` entries of a standard tableau with `m + n`
cells. -/
def tailContent (m : ℕ) (T : Std (m + n)) (j : Fin n) : ℤ := T.content (Fin.natAdd m j)

theorem tailContent_apply (T : Std (m + n)) (j : Fin n) :
    T.tailContent m j = ((T.tailBox m j).2 : ℤ) - ((T.tailBox m j).1 : ℤ) :=
  rfl

/-- The sequence of cells is the sequence of the first cells followed by the last cells. -/
theorem box_eq_append (T : Std (m + n)) : T.box = Fin.append (T.take n).box (T.tailBox m) := by
  funext j
  induction j using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

/-- The content sequence is the content sequence of the first cells followed by the contents
of the last cells. -/
theorem content_eq_append (T : Std (m + n)) :
    T.content = Fin.append (T.take n).content (T.tailContent m) := by
  funext j
  induction j using Fin.addCases with
  | left j => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

/-- A standard tableau is determined by its first cells and its last cells. -/
theorem ext_take_tailBox {U V : Std (m + n)} (h₁ : U.take n = V.take n)
    (h₂ : U.tailBox m = V.tailBox m) : U = V := by
  refine Std.ext fun j => ?_
  rw [box_eq_append U, box_eq_append V, h₁, h₂]

/-- The cells of the last entries are equal when the tableaux are. -/
theorem tailContent_eq_of_tailBox_eq {U V : Std (m + n)} (h : U.tailBox m = V.tailBox m) :
    U.tailContent m = V.tailContent m := by
  funext j
  rw [tailContent_apply, tailContent_apply, h]

/-- A cell lies in the shape exactly when it is one of the first cells or one of the last
cells. -/
theorem mem_shape_iff_take_or_tailBox (T : Std (m + n)) {x : ℕ × ℕ} :
    x ∈ T.shape ↔ x ∈ (T.take n).shape ∨ ∃ j, T.tailBox m j = x := by
  rw [mem_shape, mem_shape]
  constructor
  · rintro ⟨j, rfl⟩
    induction j using Fin.addCases with
    | left j => exact Or.inl ⟨j, rfl⟩
    | right j => exact Or.inr ⟨j, rfl⟩
  · rintro (⟨j, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩

/-- The shape of the first cells is contained in the shape. -/
theorem shape_take_le (T : Std (m + n)) : (T.take n).shape ≤ T.shape := fun _ hx =>
  T.mem_shape_iff_take_or_tailBox.2 (Or.inl hx)

/-- The last cells do not lie in the shape of the first cells. -/
theorem tailBox_notMem_shape_take (T : Std (m + n)) (j : Fin n) :
    T.tailBox m j ∉ (T.take n).shape := by
  rw [mem_shape]
  rintro ⟨i, hi⟩
  have := T.isStdSeq.1 hi
  rw [Fin.ext_iff] at this
  simp only [Fin.val_castAdd, Fin.val_natAdd] at this
  have := i.isLt
  omega

/-- The standard tableau with the first `m` cells replaced by the cells of a standard tableau
`P` of the same shape as the tableau of the first `m` cells. -/
def replaceTake (T : Std (m + n)) (P : Std m) (h : P.shape = (T.take n).shape) : Std (m + n) where
  box := Fin.append P.box (T.tailBox m)
  isStdSeq := by
    have hP : ∀ i : Fin m, ∃ i' : Fin m, T.box (Fin.castAdd n i') = P.box i := fun i =>
      mem_shape.1 (h ▸ mem_shape.2 ⟨i, rfl⟩)
    have hT : ∀ i : Fin m, ∃ i' : Fin m, P.box i' = T.box (Fin.castAdd n i) := fun i =>
      mem_shape.1 (h ▸ mem_shape.2 ⟨i, rfl⟩)
    have key : ∀ (j : Fin n) (i : Fin (m + n)) (x : ℕ × ℕ), i < Fin.natAdd m j → T.box i = x →
        ∃ i' : Fin (m + n), i' < Fin.natAdd m j ∧ Fin.append P.box (T.tailBox m) i' = x := by
      intro j i x hij hi
      induction i using Fin.addCases with
      | left i =>
        obtain ⟨i', hi'⟩ := hT i
        refine ⟨Fin.castAdd n i', ?_, by rw [Fin.append_left, hi', hi]⟩
        rw [Fin.lt_def]
        simp only [Fin.val_castAdd, Fin.val_natAdd]
        have := i'.isLt
        omega
      | right i => exact ⟨Fin.natAdd m i, hij, by rw [Fin.append_right]; exact hi⟩
    refine ⟨fun i j hij => ?_, fun j hj => ?_, fun j hj => ?_⟩
    · induction i using Fin.addCases with
      | left i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_left] at hij
          rw [P.isStdSeq.1 hij]
        | right j =>
          rw [Fin.append_left, Fin.append_right] at hij
          obtain ⟨i', hi'⟩ := hP i
          exact absurd (mem_shape.2 ⟨i', hi'.trans hij⟩) (T.tailBox_notMem_shape_take j)
      | right i =>
        induction j using Fin.addCases with
        | left j =>
          rw [Fin.append_left, Fin.append_right] at hij
          obtain ⟨j', hj'⟩ := hP j
          exact absurd (mem_shape.2 ⟨j', hj'.trans hij.symm⟩) (T.tailBox_notMem_shape_take i)
        | right j =>
          rw [Fin.append_right, Fin.append_right] at hij
          rw [T.isStdSeq.1 hij]
    · induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left] at hj ⊢
        obtain ⟨i, hij, hi⟩ := P.isStdSeq.2.1 j hj
        exact ⟨Fin.castAdd n i, hij, by rw [Fin.append_left, hi]⟩
      | right j =>
        rw [Fin.append_right] at hj ⊢
        obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.1 (Fin.natAdd m j) hj
        exact key j i _ hij hi
    · induction j using Fin.addCases with
      | left j =>
        rw [Fin.append_left] at hj ⊢
        obtain ⟨i, hij, hi⟩ := P.isStdSeq.2.2 j hj
        exact ⟨Fin.castAdd n i, hij, by rw [Fin.append_left, hi]⟩
      | right j =>
        rw [Fin.append_right] at hj ⊢
        obtain ⟨i, hij, hi⟩ := T.isStdSeq.2.2 (Fin.natAdd m j) hj
        exact key j i _ hij hi

@[simp]
theorem take_replaceTake (T : Std (m + n)) (P : Std m) (h : P.shape = (T.take n).shape) :
    (T.replaceTake P h).take n = P :=
  Std.ext fun j => Fin.append_left _ _ j

@[simp]
theorem tailBox_replaceTake (T : Std (m + n)) (P : Std m) (h : P.shape = (T.take n).shape) :
    (T.replaceTake P h).tailBox m = T.tailBox m :=
  funext fun j => Fin.append_right _ _ j

@[simp]
theorem tailContent_replaceTake (T : Std (m + n)) (P : Std m) (h : P.shape = (T.take n).shape) :
    (T.replaceTake P h).tailContent m = T.tailContent m :=
  tailContent_eq_of_tailBox_eq (T.tailBox_replaceTake P h)

/-- Replacing the first cells by a tableau of the same shape does not change the shape. -/
@[simp]
theorem shape_replaceTake (T : Std (m + n)) (P : Std m) (h : P.shape = (T.take n).shape) :
    (T.replaceTake P h).shape = T.shape := by
  ext x
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, mem_shape_iff_take_or_tailBox,
    mem_shape_iff_take_or_tailBox, take_replaceTake, tailBox_replaceTake, h]

/-- Replacing the first cells by themselves does not change the tableau. -/
@[simp]
theorem replaceTake_take (T : Std (m + n)) : T.replaceTake (T.take n) rfl = T :=
  ext_take_tailBox (take_replaceTake _ _ _) (tailBox_replaceTake _ _ _)

/-- The content sequence of the tableau with the first cells replaced. -/
theorem content_replaceTake (T : Std (m + n)) (P : Std m) (h : P.shape = (T.take n).shape) :
    (T.replaceTake P h).content = Fin.append P.content (T.tailContent m) := by
  rw [content_eq_append, take_replaceTake, tailContent_replaceTake]

/-- If the last `n` cells lie in pairwise different rows and the shape has at most `n` rows,
then each of the first `n` rows of the shape is one cell longer than the same row of the shape
of the first cells. -/
theorem rowLen_shape_of_tailBox_injective (T : Std (m + n))
    (hrow : Function.Injective fun j => (T.tailBox m j).1) (hn : T.shape.colLen 0 ≤ n)
    {r : ℕ} (hr : r < n) : T.shape.rowLen r = (T.take n).shape.rowLen r + 1 := by
  -- every row below `n` contains exactly one of the last cells
  have hlt : ∀ j : Fin n, (T.tailBox m j).1 < n := by
    intro j
    have hmem : T.tailBox m j ∈ T.shape := T.mem_shape_iff_take_or_tailBox.2 (Or.inr ⟨j, rfl⟩)
    have h0 : ((T.tailBox m j).1, 0) ∈ T.shape :=
      T.shape.up_left_mem le_rfl (Nat.zero_le _) hmem
    exact lt_of_lt_of_le (YoungDiagram.mem_iff_lt_colLen.1 h0) hn
  have hsurj : Function.Surjective fun j : Fin n => (⟨(T.tailBox m j).1, hlt j⟩ : Fin n) := by
    refine Finite.surjective_of_injective fun i j hij => hrow ?_
    simpa using hij
  obtain ⟨j, hj⟩ := hsurj ⟨r, hr⟩
  have hj1 : (T.tailBox m j).1 = r := congrArg Fin.val hj
  set c := (T.tailBox m j).2 with hc
  have hbox : T.tailBox m j = (r, c) := Prod.ext hj1 rfl
  have hmem : (r, c) ∈ T.shape := T.mem_shape_iff_take_or_tailBox.2 (Or.inr ⟨j, hbox⟩)
  have hnot : (r, c) ∉ (T.take n).shape := hbox ▸ T.tailBox_notMem_shape_take j
  -- the cells of the row `r` other than `(r, c)` are first cells
  have hrest : ∀ c', (r, c') ∈ T.shape → c' ≠ c → (r, c') ∈ (T.take n).shape := by
    intro c' hc' hne
    rcases T.mem_shape_iff_take_or_tailBox.1 hc' with h | ⟨j', hj'⟩
    · exact h
    · have : j' = j := hrow (by simp only [hj', hj1])
      rw [this, hbox] at hj'
      exact absurd (congrArg Prod.snd hj').symm hne
  have h1 : (T.take n).shape.rowLen r = c := by
    apply le_antisymm
    · by_contra hcon
      exact hnot (YoungDiagram.mem_iff_lt_rowLen.2 (by omega))
    · by_contra hcon
      have hlt' : (T.take n).shape.rowLen r < c := by omega
      have h2 : (r, (T.take n).shape.rowLen r) ∈ T.shape :=
        T.shape.up_left_mem le_rfl hlt'.le hmem
      have h3 := hrest _ h2 hlt'.ne
      exact (lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.1 h3)
  have h2 : T.shape.rowLen r = c + 1 := by
    apply le_antisymm
    · by_contra hcon
      have h3 : (r, c + 1) ∈ T.shape := YoungDiagram.mem_iff_lt_rowLen.2 (by omega)
      have h4 := hrest _ h3 (by omega)
      exact hnot ((T.take n).shape.up_left_mem le_rfl (Nat.le_succ c) h4)
    · exact YoungDiagram.mem_iff_lt_rowLen.1 hmem
  rw [h1, h2]

/-- Two standard tableaux whose last `n` cells lie in pairwise different rows and whose shapes
have at most `n` rows have the same shape exactly when their first cells form tableaux of the
same shape. -/
theorem shape_eq_iff_of_tailBox_injective {U V : Std (m + n)}
    (hU : Function.Injective fun j => (U.tailBox m j).1) (hUn : U.shape.colLen 0 ≤ n)
    (hV : Function.Injective fun j => (V.tailBox m j).1) (hVn : V.shape.colLen 0 ≤ n) :
    U.shape = V.shape ↔ (U.take n).shape = (V.take n).shape := by
  have hzero : ∀ (W : Std (m + n)), W.shape.colLen 0 ≤ n → ∀ r, n ≤ r → W.shape.rowLen r = 0 := by
    intro W hW r hr
    by_contra hcon
    have h1 : (r, 0) ∈ W.shape := YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hcon)
    have := YoungDiagram.mem_iff_lt_colLen.1 h1
    omega
  have hzero' : ∀ (W : Std (m + n)), W.shape.colLen 0 ≤ n → ∀ r, n ≤ r →
      (W.take n).shape.rowLen r = 0 := by
    intro W hW r hr
    by_contra hcon
    have h1 : (r, 0) ∈ (W.take n).shape :=
      YoungDiagram.mem_iff_lt_rowLen.2 (Nat.pos_of_ne_zero hcon)
    have := YoungDiagram.mem_iff_lt_rowLen.1 (W.shape_take_le h1)
    rw [hzero W hW r hr] at this
    omega
  have hext : ∀ {μ ν : YoungDiagram}, (∀ r, μ.rowLen r = ν.rowLen r) → μ = ν := by
    intro μ ν h
    ext ⟨r, c⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen,
      YoungDiagram.mem_iff_lt_rowLen, h r]
  constructor
  · intro h
    refine hext fun r => ?_
    by_cases hr : r < n
    · have h1 := U.rowLen_shape_of_tailBox_injective hU hUn hr
      have h2 := V.rowLen_shape_of_tailBox_injective hV hVn hr
      rw [h] at h1
      omega
    · rw [hzero' U hUn r (by omega), hzero' V hVn r (by omega)]
  · intro h
    refine hext fun r => ?_
    by_cases hr : r < n
    · rw [U.rowLen_shape_of_tailBox_injective hU hUn hr,
        V.rowLen_shape_of_tailBox_injective hV hVn hr, h]
    · rw [hzero U hUn r (by omega), hzero V hVn r (by omega)]

end Std

end YoungDiagram
