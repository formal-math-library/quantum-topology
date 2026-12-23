import Canon.Other.Proofs.Knot.Tangle.NumberedDiagram
import Canon.Other.Proofs.Lemmas.Braid.Traced.Invariance
import Canon.Other.Proofs.Lemmas.Braid.Traced.Labels

/-!
# The labelled traced braid of a coloured sliced diagram

The colours of a sliced diagram label the strands of its traced braid: below a line the downward
ends give the labels at the top of the open strands and the upward ends those at their bottom, and
every closed strand has one colour.

## Main definitions

* `Canon.TracedBraid.Fits`: the labels of a traced braid agree with the colours of a line.
* `Canon.TracedBraid.evalLabelled`: the labelled traced braid of a word of slices.
-/

namespace Canon.TracedBraid

open BraidGroup SlicedTangle

variable {κ : Type} {n i j : ℕ} {x : Labelled κ} {A B A' B' D U : List κ} {a b c : κ}

/-- A braid on the open strands that does not depend on the labels, on the left. -/
def aboveLabelled (i : ℕ) (o : Bool) (x : Labelled κ) : Labelled κ :=
  mulBoth (fun n => letter n i o) (fun _ => 1) x

/-- A braid on the open strands that does not depend on the labels, on the right. -/
def belowLabelled (j : ℕ) (o : Bool) (x : Labelled κ) : Labelled κ :=
  mulBoth (fun _ => 1) (fun n => letter n j o) x

/-- A maximum, with the labels carried to the new top. -/
def capLabelled (p i j : ℕ) (x : Labelled κ) : Labelled κ :=
  mulBoth (fun n => path n i (p - 1)) (fun n => (path n j (p - 1))⁻¹) x

theorem aboveLabelled_fst (i : ℕ) (o : Bool) (x : Labelled κ) :
    (aboveLabelled i o x).1 = above i o x.1 := congrArg (Sigma.mk _) (mul_one _)

theorem belowLabelled_fst (j : ℕ) (o : Bool) (x : Labelled κ) :
    (belowLabelled j o x).1 = below j o x.1 :=
  congrArg (Sigma.mk _) (congrArg (· * _) (one_mul _))

theorem capLabelled_fst (p i j : ℕ) (x : Labelled κ) :
    (capLabelled p i j x).1 = cap p i j x.1 := rfl

/-- The traced braid has the labels `D` at the top and `U` at the bottom of its open strands, and
one label at the two ends of each closed strand. -/
structure Fits (D U : List κ) (x : Labelled κ) : Prop where
  le : D.length ≤ x.1.1
  top : (List.range D.length).map x.2 = D
  bottom : (List.range D.length).map (fun q => x.2 (strandPerm x.1.1 x.1.2 q)) = U
  consistent : IsConsistent D.length x

theorem Fits.length_eq (h : Fits D U x) : U.length = D.length := by
  conv_lhs => rw [← h.bottom, List.length_map, List.length_range]

theorem map_range_swap {g : ℕ → κ} {p : ℕ} (hA : A.length = i)
    (h : (List.range p).map g = A ++ a :: b :: B) :
    (List.range p).map (g ∘ Equiv.swap i (i + 1)) = A ++ b :: a :: B := by
  subst hA
  have hp := congrArg List.length h
  simp only [List.length_map, List.length_range, List.length_append, List.length_cons] at hp
  refine List.ext_getElem (by simp [hp]) fun q h₁ h₂ => ?_
  have e : ∀ (r : ℕ) (hr : r < (A ++ a :: b :: B).length), g r = (A ++ a :: b :: B)[r] :=
    fun r hr => by rw [List.getElem_of_eq h.symm hr]; simp
  simp only [List.length_map, List.length_range] at h₁
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, Equiv.swap_apply_def]
  split_ifs with h' h''
  · subst h'
    rw [e _ (by simp)]
    simp
  · subst h''
    rw [e _ (by simp)]
    simp
  · rw [e q (by simp at hp ⊢; omega)]
    simp only [List.getElem_append, List.getElem_cons]
    split_ifs <;> first | rfl | omega

theorem map_range_insert {g : ℕ → κ} (hA : A.length = i) (hn : i < n + 1)
    (h : (List.range (A ++ B).length).map g = A ++ B) :
    (List.range (A ++ c :: B).length).map ((fun q => Nat.casesOn q c g) ∘
      ((strandPerm (n + 1) (path (n + 1) 0 i))⁻¹ : Equiv.Perm ℕ)) = A ++ c :: B := by
  subst hA
  refine List.ext_getElem (by simp) fun q h₁ h₂ => ?_
  have e : ∀ (r : ℕ) (hr : r < (A ++ B).length), g r = (A ++ B)[r] := fun r hr => by
    rw [List.getElem_of_eq h.symm hr]; simp
  have hsymm : (strandPerm (n + 1) (path (n + 1) 0 A.length))⁻¹ q =
      if q = A.length then 0 else if q < A.length then q + 1 else q := by
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, strandPerm_path (Nat.zero_le _) hn]
    split_ifs <;> first | contradiction | omega
  simp only [List.getElem_map, List.getElem_range, Function.comp_apply, hsymm]
  simp only [List.length_append, List.length_cons] at h₂
  split_ifs with h' h''
  · subst h'
    simp
  · show g q = _
    rw [e q (by simp; omega)]
    simp [h'']
  · obtain ⟨r, rfl⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
    show g r = _
    rw [e r (by simp; omega)]
    simp only [List.getElem_append, List.getElem_cons]
    split_ifs <;> first | rfl | omega | (congr 1; omega)

theorem map_range_erase {g : ℕ → κ} (hA : A.length = i) (hn : (A ++ B).length < n)
    (h : (List.range (A ++ c :: B).length).map g = A ++ c :: B) :
    (List.range (A ++ B).length).map
        (g ∘ ((strandPerm n (path n i (A ++ B).length))⁻¹ : Equiv.Perm ℕ)) = A ++ B ∧
      g (((strandPerm n (path n i (A ++ B).length))⁻¹ : Equiv.Perm ℕ) (A ++ B).length) = c := by
  subst hA
  have e : ∀ (r : ℕ) (hr : r < (A ++ c :: B).length), g r = (A ++ c :: B)[r] :=
    fun r hr => by rw [List.getElem_of_eq h.symm hr]; simp
  have hl : A.length ≤ (A ++ B).length := by simp
  have hsymm : ∀ q, (strandPerm n (path n A.length (A ++ B).length))⁻¹ q =
      if q = (A ++ B).length then A.length
      else if A.length ≤ q ∧ q < (A ++ B).length then q + 1 else q := by
    intro q
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, strandPerm_path hl hn]
    split_ifs <;> first | contradiction | omega
  refine ⟨List.ext_getElem (by simp) fun q h₁ h₂ => ?_, ?_⟩
  · simp only [List.getElem_map, List.getElem_range, Function.comp_apply, hsymm]
    split_ifs with h' h''
    · omega
    · rw [e _ (by simp at h₂ ⊢; omega)]
      simp only [List.getElem_append, List.getElem_cons]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · rw [e q (by simp at h₂ ⊢; omega)]
      simp only [List.getElem_append, List.getElem_cons]
      split_ifs <;> first | rfl | omega
  · rw [hsymm, if_pos rfl, e _ (by simp)]
    simp

theorem Fits.above (h : Fits (A ++ a :: b :: B) U x) (hA : A.length = i) (o : Bool) :
    Fits (A ++ b :: a :: B) U (aboveLabelled i o x) := by
  obtain ⟨⟨n, β⟩, f⟩ := x
  obtain ⟨hle, hD, hU, hc⟩ := h
  subst hA
  simp only [List.length_append, List.length_cons] at hle
  have hperm : strandPerm n (letter n A.length o) = Equiv.swap A.length (A.length + 1) :=
    strandPerm_letter (by omega) o
  have hβ : ∀ q, (aboveLabelled A.length o (⟨n, β⟩, f)).2
      (strandPerm n (letter n A.length o * β * 1) q) = f (strandPerm n β q) := fun q => by
    simp [aboveLabelled, mulBoth]
  have hl : (A ++ b :: a :: B).length = (A ++ a :: b :: B).length := by simp
  refine ⟨by simpa [aboveLabelled, mulBoth] using hle, ?_, ?_, fun q hq hqn => ?_⟩
  · rw [hl]
    refine Eq.trans ?_ (map_range_swap rfl hD)
    simp [aboveLabelled, mulBoth, hperm]
  · rw [hl]
    exact (List.map_congr_left fun q _ => hβ q).trans hU
  · refine (hβ q).trans ((hc q (hl ▸ hq) hqn).trans ?_)
    rw [hl] at hq
    simp only [List.length_append, List.length_cons] at hq
    simp [aboveLabelled, mulBoth, hperm, Equiv.swap_apply_of_ne_of_ne,
      show q ≠ A.length by omega, show q ≠ A.length + 1 by omega]

theorem Fits.below (h : Fits D (A ++ a :: b :: B) x) (hA : A.length = j) (o : Bool) :
    Fits D (A ++ b :: a :: B) (belowLabelled j o x) := by
  have hl := h.length_eq
  obtain ⟨⟨n, β⟩, f⟩ := x
  obtain ⟨hle, hD, hU, hc⟩ := h
  subst hA
  simp only [List.length_append, List.length_cons] at hl
  have hperm : strandPerm n (letter n A.length o) = Equiv.swap A.length (A.length + 1) :=
    strandPerm_letter (show A.length + 1 < n from lt_of_lt_of_le (by omega) hle) o
  have hf : ∀ q, (belowLabelled A.length o (⟨n, β⟩, f)).2 q = f q := fun q => by
    simp [belowLabelled, mulBoth]
  have hβ : ∀ q, (belowLabelled A.length o (⟨n, β⟩, f)).2
      (strandPerm n (1 * β * letter n A.length o) q) =
        f (strandPerm n β (Equiv.swap A.length (A.length + 1) q)) := fun q => by
    simp [belowLabelled, mulBoth, hperm]
  refine ⟨hle, (List.map_congr_left fun q _ => hf q).trans hD,
    (List.map_congr_left fun q _ => hβ q).trans (map_range_swap rfl hU), fun q hq hqn => ?_⟩
  refine ((hβ q).trans ?_).trans (hf q).symm
  rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
  exact hc q hq hqn

theorem Fits.cup (h : Fits (A ++ B) (A' ++ B') x) (hA : A.length = i) (hA' : A'.length = j)
    (c : κ) : Fits (A ++ c :: B) (A' ++ c :: B') (cupLabelled i j c x) := by
  have hl := h.length_eq
  obtain ⟨⟨n, β⟩, f⟩ := x
  obtain ⟨hle, hD, hU, hc⟩ := h
  subst hA hA'
  simp only [List.length_append] at hle hl
  have hi : A.length < n + 1 := by omega
  have hj : A'.length < n + 1 := by omega
  have hl' : (A' ++ c :: B').length = (A ++ c :: B).length := by simp; omega
  set P := strandPerm (n + 1) (path (n + 1) 0 A.length)
  set P' := strandPerm (n + 1) (path (n + 1) 0 A'.length)
  have hβ : ∀ q, (cupLabelled A.length A'.length c (⟨n, β⟩, f)).2
      (strandPerm (n + 1) (TracedBraid.cup A.length A'.length ⟨n, β⟩).2 q) =
        Nat.casesOn (P'⁻¹ q) c fun r => f (strandPerm n β r) := fun q => by
    simp only [cupLabelled, TracedBraid.cup, map_mul, map_inv, Equiv.Perm.mul_apply,
      Function.comp_apply]
    rw [Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    rcases P'⁻¹ q with _ | r
    · rw [strandPerm_shift_zero]
      rfl
    · rw [strandPerm_shift_succ]
  refine ⟨?_, map_range_insert rfl hi hD, ?_, fun q hq hqn => ?_⟩
  · simp only [cupLabelled, TracedBraid.cup, List.length_append, List.length_cons]
    omega
  · refine (List.map_congr_left fun q _ => hβ q).trans ?_
    rw [← hl']
    exact map_range_insert (g := fun r => f (strandPerm n β r)) rfl hj
      (by rw [show (A' ++ B').length = (A ++ B).length by simp; omega]; exact hU)
  · refine (hβ q).trans ?_
    replace hqn : q < n + 1 := hqn
    simp only [List.length_append, List.length_cons] at hq
    simp only [cupLabelled, Function.comp_apply]
    have e : ∀ k, k < q → q < n + 1 →
        (strandPerm (n + 1) (path (n + 1) 0 k))⁻¹ q = q - 1 + 1 := fun k hk hq' => by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, strandPerm_path (Nat.zero_le _) (by omega)]
      split_ifs <;> first | contradiction | omega
    rw [e A.length (by omega) hqn, e A'.length (by omega) hqn]
    exact hc (q - 1) (by simp at hq ⊢; omega) (show q - 1 < n by omega)

theorem Fits.cap (h : Fits (A ++ c :: B) (A' ++ c :: B') x) (hA : A.length = i)
    (hA' : A'.length = j) :
    Fits (A ++ B) (A' ++ B') (capLabelled (A ++ c :: B).length i j x) := by
  have hl := h.length_eq
  obtain ⟨⟨n, β⟩, f⟩ := x
  obtain ⟨hle, hD, hU, hc⟩ := h
  subst hA hA'
  have hm : (A ++ c :: B).length - 1 = (A ++ B).length := by simp
  have hm' : (A' ++ B').length = (A ++ B).length := by simp at hl ⊢; omega
  have hlt : (A ++ B).length < n := by
    simp only [List.length_append, List.length_cons] at hle ⊢
    omega
  obtain ⟨htop, htop'⟩ := map_range_erase rfl hlt hD
  obtain ⟨hbot, hbot'⟩ := map_range_erase (g := fun r => f (strandPerm n β r)) rfl
    (show (A' ++ B').length < n by omega) (by rw [hl]; exact hU)
  rw [hm'] at hbot hbot'
  set P' := strandPerm n (path n A'.length (A ++ B).length)
  have hf : ∀ q, (capLabelled (A ++ c :: B).length A.length A'.length (⟨n, β⟩, f)).2 q =
      f (((strandPerm n (path n A.length (A ++ B).length))⁻¹ : Equiv.Perm ℕ) q) := fun q => by
    simp [capLabelled, mulBoth]
  have hβ : ∀ q, (capLabelled (A ++ c :: B).length A.length A'.length (⟨n, β⟩, f)).2
      (strandPerm n (capLabelled (A ++ c :: B).length A.length A'.length (⟨n, β⟩, f)).1.2 q) =
        f (strandPerm n β (P'⁻¹ q)) := fun q => by
    simp [capLabelled, mulBoth, P']
  refine ⟨hlt.le, (List.map_congr_left fun q _ => hf q).trans htop,
    (List.map_congr_left fun q _ => hβ q).trans hbot, fun q hq hqn => ?_⟩
  refine (hβ q).trans ?_
  rw [hf]
  rcases Nat.eq_or_lt_of_le hq with rfl | hq'
  · exact hbot'.trans htop'.symm
  · have e : ∀ k, k ≤ (A ++ B).length →
        (strandPerm n (path n k (A ++ B).length))⁻¹ q = q := fun k hk => by
      rw [Equiv.Perm.inv_def, Equiv.symm_apply_eq, strandPerm_path hk hlt]
      split_ifs <;> first | contradiction | omega
    rw [e _ (by simp at hl ⊢; omega), e _ (by simp)]
    exact hc q (by simp at hq' ⊢; omega) hqn

/-- A crossing, with the labels carried to the new top; `a` and `b` are the lower ends. -/
def crossingLabelled (p i j : ℕ) (a b : TangleEnd κ) (o : Bool) (x : Labelled κ) : Labelled κ :=
  match a.2, b.2, o with
  | false, false, o => aboveLabelled i o x
  | true, true, o => belowLabelled j o x
  | true, false, true => x
  | false, true, false => x
  | true, false, false =>
      capLabelled (p + 1) i j (aboveLabelled i true (cupLabelled (i + 1) (j + 1) a.1 x))
  | false, true, true =>
      capLabelled (p + 1) (i + 1) (j + 1) (aboveLabelled i false (cupLabelled i j b.1 x))

/-- The colours of the downward ends. -/
def downLabels (s : List (TangleEnd κ)) : List κ := (s.filter fun a => !a.2).map Prod.fst

/-- The colours of the upward ends. -/
def upLabels (s : List (TangleEnd κ)) : List κ := (s.filter fun a => a.2).map Prod.fst

@[simp] theorem downLabels_nil : downLabels ([] : List (TangleEnd κ)) = [] := rfl

@[simp] theorem upLabels_nil : upLabels ([] : List (TangleEnd κ)) = [] := rfl

@[simp]
theorem downLabels_append (s t : List (TangleEnd κ)) :
    downLabels (s ++ t) = downLabels s ++ downLabels t := by
  simp [downLabels]

@[simp]
theorem upLabels_append (s t : List (TangleEnd κ)) :
    upLabels (s ++ t) = upLabels s ++ upLabels t := by
  simp [upLabels]

@[simp]
theorem downLabels_cons (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    downLabels (a :: s) = (if a.2 then [] else [a.1]) ++ downLabels s := by
  obtain ⟨c, _ | _⟩ := a <;> rfl

@[simp]
theorem upLabels_cons (a : TangleEnd κ) (s : List (TangleEnd κ)) :
    upLabels (a :: s) = (if a.2 then [a.1] else []) ++ upLabels s := by
  obtain ⟨c, _ | _⟩ := a <;> rfl

/-- The ends with their colours forgotten. -/
abbrev eraseEnds (s : List (TangleEnd κ)) : List (TangleEnd Unit) :=
  s.map (Prod.map (fun _ => ()) _root_.id)

/-- A word with its colours forgotten. -/
abbrev eraseWord (w : List (Slice κ (NoCoupon κ))) : List (Slice Unit (NoCoupon Unit)) :=
  w.map (Slice.colourStrands fun _ => ())

theorem downs_eraseEnds (s : List (TangleEnd κ)) :
    downs (eraseEnds s) = (downLabels s).length := by
  induction s with
  | nil => rfl
  | cons a s ih => obtain ⟨c, _ | _⟩ := a <;> simp [eraseEnds, downCount] at ih ⊢ <;> omega

theorem ups_eraseEnds (s : List (TangleEnd κ)) : ups (eraseEnds s) = (upLabels s).length := by
  induction s with
  | nil => rfl
  | cons a s ih => obtain ⟨c, _ | _⟩ := a <;> simp [eraseEnds, upCount] at ih ⊢ <;> omega

/-- The labelled effect of one slice. -/
def evalSliceLabelled (y : Slice κ (NoCoupon κ)) (x : Labelled κ) : Labelled κ :=
  match y.gen with
  | .crossing a b o => crossingLabelled (downLabels y.src).length (downLabels y.left).length
      (upLabels y.left).length a b o x
  | .cup a => cupLabelled (downLabels y.left).length (upLabels y.left).length a.1 x
  | .cap _ => capLabelled (downLabels y.src).length (downLabels y.left).length
      (upLabels y.left).length x
  | .coupon box => nomatch box

/-- The labelled effect of a word of slices. -/
def evalLabelled : List (Slice κ (NoCoupon κ)) → Labelled κ → Labelled κ
  | [], x => x
  | y :: w, x => evalLabelled w (evalSliceLabelled y x)

theorem evalLabelled_append (w v : List (Slice κ (NoCoupon κ))) (x : Labelled κ) :
    evalLabelled (w ++ v) x = evalLabelled v (evalLabelled w x) := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih => exact ih _

theorem evalSliceLabelled_fst (y : Slice κ (NoCoupon κ)) (x : Labelled κ) :
    (evalSliceLabelled y x).1 = evalSlice (y.colourStrands fun _ => ()) x.1 := by
  obtain ⟨l, g, r⟩ := y
  cases g with
  | coupon box => exact box.elim
  | crossing a b o =>
    obtain ⟨c, a⟩ := a
    obtain ⟨d, b⟩ := b
    cases a <;> cases b <;> cases o <;>
      simp [evalSliceLabelled, crossingLabelled, evalSlice, crossing, Slice.colourStrands,
        Generator.colourStrands, Slice.src, Generator.src, aboveLabelled_fst, belowLabelled_fst,
        capLabelled_fst, cupLabelled, downs_eraseEnds, ups_eraseEnds, downCount, add_comm 1]
  | cup a =>
    simp [evalSliceLabelled, evalSlice, cupLabelled, Slice.colourStrands, Generator.colourStrands,
      downs_eraseEnds, ups_eraseEnds]
  | cap a =>
    obtain ⟨c, a⟩ := a
    cases a <;>
      simp [evalSliceLabelled, evalSlice, capLabelled_fst, Slice.colourStrands,
          Generator.colourStrands,
        Slice.src, Generator.src, TangleEnd.flip, downs_eraseEnds, ups_eraseEnds, downCount,
        add_comm 1]

theorem evalLabelled_fst (w : List (Slice κ (NoCoupon κ))) (x : Labelled κ) :
    (evalLabelled w x).1 = eval (eraseWord w) x.1 := by
  induction w generalizing x with
  | nil => rfl
  | cons y w ih => rw [evalLabelled, ih, evalSliceLabelled_fst]; rfl

theorem Fits.evalSlice (y : Slice κ (NoCoupon κ))
    (h : Fits (downLabels y.src) (upLabels y.src) x) :
    Fits (downLabels y.tgt) (upLabels y.tgt) (evalSliceLabelled y x) := by
  obtain ⟨l, g, r⟩ := y
  cases g with
  | coupon box => exact box.elim
  | cup a =>
    obtain ⟨c, a⟩ := a
    cases a <;>
      simpa [evalSliceLabelled, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        TangleEnd.flip] using Fits.cup (A := downLabels l) (B := downLabels r) (A' := upLabels l)
          (B' := upLabels r) (by simpa [Slice.src, Generator.src] using h) rfl rfl c
  | cap a =>
    obtain ⟨c, a⟩ := a
    cases a <;>
      simpa [evalSliceLabelled, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        TangleEnd.flip] using Fits.cap (A := downLabels l) (B := downLabels r) (A' := upLabels l)
          (B' := upLabels r) (c := c)
          (by simpa [Slice.src, Generator.src, TangleEnd.flip] using h) rfl rfl
  | crossing a b o =>
    obtain ⟨c, a⟩ := a
    obtain ⟨d, b⟩ := b
    cases a <;> cases b <;> simp [Slice.src, Generator.src] at h <;> cases o <;>
      simp [evalSliceLabelled, crossingLabelled, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
    · exact h.above rfl _
    · exact h.above rfl _
    · exact h
    · have h₁ := h.cup (A := downLabels l) (B := c :: downLabels r) (A' := upLabels l)
        (B' := d :: upLabels r) rfl rfl d
      have h₂ := h₁.above (i := (downLabels l).length) rfl false
      have h₃ := Fits.cap (A := downLabels l ++ [c]) (B := downLabels r) (A' := upLabels l ++ [d])
        (B' := upLabels r) (c := d) (i := (downLabels l).length + 1)
        (j := (upLabels l).length + 1) (by simpa using h₂) (by simp) (by simp)
      simpa [add_assoc] using h₃
    · have h₁ := Fits.cup (A := downLabels l ++ [d]) (B := downLabels r) (A' := upLabels l ++ [c])
        (B' := upLabels r) (i := (downLabels l).length + 1) (j := (upLabels l).length + 1)
        (by simpa using h) (by simp) (by simp) c
      have h₂ := (show Fits (downLabels l ++ d :: c :: downLabels r)
        (upLabels l ++ c :: c :: upLabels r) _ by simpa using h₁).above rfl true
      simpa [add_assoc] using Fits.cap (A := downLabels l) (B := d :: downLabels r)
        (A' := upLabels l) (B' := c :: upLabels r) h₂ rfl rfl
    · exact h
    · exact h.below rfl _
    · exact h.below rfl _

theorem Fits.eval {s t : List (TangleEnd κ)} {w : List (Slice κ (NoCoupon κ))}
    (hw : IsPath s w t) (h : Fits (downLabels s) (upLabels s) x) :
    Fits (downLabels t) (upLabels t) (evalLabelled w x) := by
  induction w generalizing s x with
  | nil => cases (show s = t from hw); exact h
  | cons y w ih =>
    obtain ⟨rfl, hw⟩ := hw
    exact ih hw (Fits.evalSlice y h)

end Canon.TracedBraid
