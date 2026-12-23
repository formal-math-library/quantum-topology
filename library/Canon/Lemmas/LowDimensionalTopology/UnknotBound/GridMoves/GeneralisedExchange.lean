/-
The generalised exchange move of grid diagrams as a sequence of commutations.
-/
import Canon.Lemmas.LowDimensionalTopology.UnknotBound.GridMoves.Reorder
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Generalised exchange moves

Two neighbouring blocks of columns of a grid diagram may be exchanged, with the order inside each
block kept, if below some level every row has both or none of its decorations in the second block
and above it every row has both or none in the first.  This is Lackenby's Lemma 2.4, in the case
where the level is the bottom of the diagram: at most three quarters of the square of the grid
number of commutations are needed.  The rows are first sorted into four groups, then the columns
of the two blocks commute, and the rows are sorted back.

## Main results

* `LowDimensionalTopology.GridMoves.commutesWithin_exchangeBlocks`
* `LowDimensionalTopology.GridMoves.exchangeBlocks_of_shift`
-/

namespace LowDimensionalTopology.GridMoves

open Grid Grid.Diagram Equiv

variable {n : ℕ}

/-- The column `c` is in the block from `a` up to, not including, `b`. -/
abbrev InBlock (a b : ℕ) (c : Fin n) : Prop := a ≤ c.val ∧ c.val < b

/-- Every row of `G` below the level `t` has both or none of its decorations in the block from `b`
to `c`, and every other row has both or none in the block from `a` to `b`. -/
def IsExchangeable (G : Diagram n) (a b c t : ℕ) : Prop :=
  ∀ r : Fin n, (r.val < t → (InBlock b c (G.O.symm r) ↔ InBlock b c (G.X.symm r))) ∧
    (t ≤ r.val → (InBlock a b (G.O.symm r) ↔ InBlock a b (G.X.symm r)))

/-- Two decorations in a block and two outside it are not interleaved. -/
theorem onOneArc_of_block {a b : ℕ} {u u' v v' : Fin n} (hu : InBlock a b u) (hu' : InBlock a b u')
    (hv : ¬ InBlock a b v) (hv' : ¬ InBlock a b v') (huu : u ≠ u') (hvv : v ≠ v') :
    OnOneArc u u' v v' ∧ OnOneArc v v' u u' := by
  simp only [InBlock, OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at *
  omega

/-- Two decorations below two others are not interleaved with them. -/
theorem onOneArc_of_lt {u u' v v' : Fin n} (h₁ : u < v) (h₂ : u < v') (h₃ : u' < v) (h₄ : u' < v')
    (huu : u ≠ u') (hvv : v ≠ v') : OnOneArc u u' v v' := by
  simp only [OnOneArc, InOpenArc, Fin.lt_def, ne_eq, Fin.ext_iff] at *
  omega

/-- The group of a row in the sorted order: below the level, `0` if it avoids the second block and
`2` if it lies in it; from the level on, `1` if it lies in the first block and `3` otherwise. -/
def rowGroup (G : Diagram n) (a b c t : ℕ) (r : Fin n) : ℕ :=
  if r.val < t then (if InBlock b c (G.O.symm r) then 2 else 0)
  else if InBlock a b (G.O.symm r) then 1 else 3

/-- The permutation of the rows that sorts their groups, keeping the order inside each group. -/
def rowSort (G : Diagram n) (a b c t : ℕ) : Perm (Fin n) :=
  (Tuple.sort (rowGroup G a b c t))⁻¹

/-- The permutation of the rows does not put a group behind a later one. -/
theorem rowGroup_le_of_rowSort_le (G : Diagram n) (a b c t : ℕ) {r s : Fin n}
    (h : rowSort G a b c t r ≤ rowSort G a b c t s) :
    rowGroup G a b c t r ≤ rowGroup G a b c t s := by
  have := Tuple.monotone_sort (rowGroup G a b c t) h
  simpa [rowSort] using this

/-- A reversed pair of rows has its groups in the reversed order. -/
theorem rowGroup_lt_of_reversed (G : Diagram n) (a b c t : ℕ) {r s : Fin n} (hrs : r < s)
    (h : rowSort G a b c t s < rowSort G a b c t r) :
    rowGroup G a b c t s < rowGroup G a b c t r := by
  refine lt_of_le_of_ne (rowGroup_le_of_rowSort_le G a b c t h.le) fun he => ?_
  have hst := (Tuple.eq_sort_iff.1
    (rfl : Tuple.sort (rowGroup G a b c t) = Tuple.sort (rowGroup G a b c t))).2
  have := hst _ _ h (by simpa [rowSort] using he)
  simp only [rowSort, ← Perm.inv_def, Perm.coe_inv, apply_symm_apply] at this
  exact lt_asymm hrs this

/-- The permutation of the columns that exchanges the blocks from `a` to `b` and from `b` to `c`,
keeping the order inside each. -/
def blockSwap (a b c : ℕ) (h : a ≤ b ∧ b ≤ c ∧ c ≤ n) : Perm (Fin n) where
  toFun x := ⟨if InBlock a b x then x.val + (c - b)
    else if InBlock b c x then x.val - (b - a) else x.val, by
      simp only [InBlock]; split_ifs <;> omega⟩
  invFun x := ⟨if InBlock a (a + (c - b)) x then x.val + (b - a)
    else if InBlock (a + (c - b)) c x then x.val - (c - b) else x.val, by
      simp only [InBlock]; split_ifs <;> omega⟩
  left_inv x := by
    simp only [InBlock, Fin.ext_iff]
    split_ifs <;> omega
  right_inv x := by
    simp only [InBlock, Fin.ext_iff]
    split_ifs <;> omega

/-- Two rows reversed by the sorting are not interleaved, also after the columns are permuted in
such a way that both blocks stay blocks. -/
theorem onOneArc_of_reversed {G : Diagram n} {a b c t : ℕ} (hG : IsExchangeable G a b c t)
    {π : Perm (Fin n)} {p q p' q' : ℕ} (hA : ∀ x, InBlock a b x ↔ InBlock p q (π x))
    (hB : ∀ x, InBlock b c x ↔ InBlock p' q' (π x)) {r s : Fin n} (hrs : r < s)
    (h : rowSort G a b c t s < rowSort G a b c t r) :
    OnOneArc (π (G.O.symm r)) (π (G.X.symm r)) (π (G.O.symm s)) (π (G.X.symm s)) := by
  have hlt := rowGroup_lt_of_reversed G a b c t hrs h
  have hne : ∀ r, G.O.symm r ≠ G.X.symm r := fun r h =>
    G.O_ne_X (G.O.symm r) (by rw [apply_symm_apply, h, apply_symm_apply])
  have hr := hG r
  have hs := hG s
  have hdis : ∀ x : Fin n, InBlock a b x → InBlock b c x → False := fun x h h' => by
    simp only [InBlock] at h h'; omega
  have hrs' : r.val < s.val := hrs
  have block : ∀ {p q : ℕ} {u v : Fin n}, InBlock p q (π (G.O.symm u)) →
      InBlock p q (π (G.X.symm u)) →
      ¬ InBlock p q (π (G.O.symm v)) → ¬ InBlock p q (π (G.X.symm v)) →
      OnOneArc (π (G.O.symm u)) (π (G.X.symm u)) (π (G.O.symm v)) (π (G.X.symm v)) :=
    fun {p q u v} h₁ h₂ h₃ h₄ => (onOneArc_of_block h₁ h₂ h₃ h₄
      (π.injective.ne (hne u)) (π.injective.ne (hne v))).1
  have block' : ∀ {p q : ℕ} {u v : Fin n}, InBlock p q (π (G.O.symm v)) →
      InBlock p q (π (G.X.symm v)) →
      ¬ InBlock p q (π (G.O.symm u)) → ¬ InBlock p q (π (G.X.symm u)) →
      OnOneArc (π (G.O.symm u)) (π (G.X.symm u)) (π (G.O.symm v)) (π (G.X.symm v)) :=
    fun {p q u v} h₁ h₂ h₃ h₄ => (onOneArc_of_block h₁ h₂ h₃ h₄
      (π.injective.ne (hne v)) (π.injective.ne (hne u))).2
  by_cases hrt : r.val < t
  · by_cases hrB : InBlock b c (G.O.symm r)
    · have hsB : ¬ InBlock b c (G.O.symm s) ∧ ¬ InBlock b c (G.X.symm s) := by
        by_cases hst : s.val < t
        · have hsO : ¬ InBlock b c (G.O.symm s) := fun h => by
            simp only [rowGroup, if_pos hrt, if_pos hst, if_pos hrB, if_pos h] at hlt; omega
          exact ⟨hsO, fun h => hsO ((hs.1 hst).2 h)⟩
        · have hsA : InBlock a b (G.O.symm s) := by
            by_contra h
            simp only [rowGroup, if_pos hrt, if_neg hst, if_pos hrB, if_neg h] at hlt; omega
          exact ⟨hdis _ hsA, hdis _ ((hs.2 (by omega)).1 hsA)⟩
      exact block ((hB _).1 hrB) ((hB _).1 ((hr.1 hrt).1 hrB)) (mt (hB _).2 hsB.1)
        (mt (hB _).2 hsB.2)
    · simp only [rowGroup, if_pos hrt, if_neg hrB] at hlt; omega
  · have hst : ¬ s.val < t := by omega
    by_cases hrA : InBlock a b (G.O.symm r)
    · simp only [rowGroup, if_neg hrt, if_neg hst, if_pos hrA] at hlt
      split_ifs at hlt <;> omega
    · have hsA : InBlock a b (G.O.symm s) := by
        by_contra h
        simp only [rowGroup, if_neg hrt, if_neg hst, if_neg hrA, if_neg h] at hlt; omega
      exact block' ((hA _).1 hsA) ((hA _).1 ((hs.2 (by omega)).1 hsA)) (mt (hA _).2 hrA)
        fun h => hrA ((hr.2 (by omega)).2 ((hA _).2 h))

/-- The decorations of the first block lie in the first two groups of rows. -/
theorem rowGroup_le_one {G : Diagram n} {a b c t : ℕ} (hG : IsExchangeable G a b c t)
    {x : Fin n} (hx : InBlock a b x) {r : Fin n} (hr : G.O x = r ∨ G.X x = r) :
    rowGroup G a b c t r ≤ 1 := by
  have hr' : x = G.O.symm r ∨ x = G.X.symm r :=
    hr.imp (eq_symm_apply G.O).2 (eq_symm_apply G.X).2
  have hxB : ¬ InBlock b c x := by simp only [InBlock] at hx ⊢; omega
  unfold rowGroup
  split_ifs with h₁ h₂ h₃ <;> try omega
  · rcases hr' with rfl | rfl
    exacts [absurd h₂ hxB, absurd (((hG r).1 h₁).1 h₂) hxB]
  · rcases hr' with rfl | rfl
    exacts [absurd hx h₃, absurd (((hG r).2 (by omega)).2 hx) h₃]

/-- The decorations of the second block lie in the last two groups of rows. -/
theorem two_le_rowGroup {G : Diagram n} {a b c t : ℕ} (hG : IsExchangeable G a b c t)
    {x : Fin n} (hx : InBlock b c x) {r : Fin n} (hr : G.O x = r ∨ G.X x = r) :
    2 ≤ rowGroup G a b c t r := by
  have hr' : x = G.O.symm r ∨ x = G.X.symm r :=
    hr.imp (eq_symm_apply G.O).2 (eq_symm_apply G.X).2
  have hxA : ¬ InBlock a b x := by simp only [InBlock] at hx ⊢; omega
  unfold rowGroup
  split_ifs with h₁ h₂ h₃ <;> try omega
  · rcases hr' with rfl | rfl
    exacts [absurd hx h₂, absurd (((hG r).1 h₁).2 hx) h₂]
  · rcases hr' with rfl | rfl
    exacts [absurd h₃ hxA, absurd (((hG r).2 (by omega)).1 h₃) hxA]

/-- A set and its complement in `Fin n` make at most a quarter of the square of `n` pairs. -/
theorem card_le_quarter_sq {R : Finset (Fin n × Fin n)} (S : Finset (Fin n))
    (h : R ⊆ S ×ˢ Sᶜ) : R.card ≤ n * n / 4 := by
  refine (Finset.card_le_card h).trans ?_
  rw [Finset.card_product, Finset.card_compl, Fintype.card_fin, Nat.le_div_iff_mul_le (by omega)]
  obtain ⟨k, hk⟩ : ∃ k, n = S.card + k :=
    ⟨n - S.card, by have := S.card_le_univ; rw [Fintype.card_fin] at this; omega⟩
  rw [show n - S.card = k by omega]
  nlinarith [mul_self_nonneg ((S.card : ℤ) - k)]

/-- The sorting reverses at most a quarter of the square of the grid number of pairs. -/
theorem card_reversals_rowSort (G : Diagram n) (a b c t : ℕ) :
    (reversals (rowSort G a b c t)).card ≤ n * n / 4 := by
  refine card_le_quarter_sq (Finset.univ.filter fun r => 2 ≤ rowGroup G a b c t r) ?_
  rintro ⟨r, s⟩ hp
  simp only [reversals, Finset.mem_filter, Finset.mem_univ, true_and] at hp
  have hlt := rowGroup_lt_of_reversed G a b c t hp.1 hp.2
  have hrs : r.val < s.val := hp.1
  simp only [Finset.mem_product, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and]
  unfold rowGroup at hlt ⊢
  split_ifs at hlt ⊢ <;> omega

/-- **Generalised exchange.** Two neighbouring blocks of columns are exchanged by at most three
quarters of the square of the grid number of commutations, if below some level no row joins the
second block to the other columns and above it no row joins the first block to the others. -/
theorem commutesWithin_exchangeBlocks {G : Diagram n} {a b c t : ℕ} (h : a ≤ b ∧ b ≤ c ∧ c ≤ n)
    (hG : IsExchangeable G a b c t) :
    CommutesWithin (3 * (n * n / 4)) G (relabelCols G (blockSwap a b c h)) := by
  set ρ := rowSort G a b c t with hρ
  set π := blockSwap a b c h with hπ
  have hA : ∀ x, InBlock a b x ↔ InBlock (a + (c - b)) c (π x) := fun x => by
    simp only [hπ, blockSwap, InBlock, coe_fn_mk]
    split_ifs <;> omega
  have hB : ∀ x, InBlock b c x ↔ InBlock a (a + (c - b)) (π x) := fun x => by
    simp only [hπ, blockSwap, InBlock, coe_fn_mk]
    split_ifs <;> omega
  have hrows := commutesWithin_relabelRows G ρ fun r s hrs hsr =>
    onOneArc_of_reversed (π := 1) hG (fun _ => Iff.rfl) (fun _ => Iff.rfl) hrs hsr
  have hback := (commutesWithin_relabelRows (relabelCols G π) ρ fun r s hrs hsr => by
    simpa [relabelCols, ← Perm.inv_def, mul_inv_rev] using
      onOneArc_of_reversed (π := π) hG hA hB hrs hsr).symm
  have hcard : (reversals ρ).card ≤ n * n / 4 := card_reversals_rowSort G a b c t
  have hrev : ∀ r s : Fin n, r < s → π s < π r → InBlock a b r ∧ InBlock b c s :=
      fun r s hrs hsr => by
    simp only [hπ, blockSwap, InBlock, coe_fn_mk, Fin.lt_def] at hrs hsr ⊢
    split_ifs at hsr <;> omega
  have hcols := commutesWithin_relabelCols (relabelRows G ρ) π fun r s hrs hsr => by
    obtain ⟨hr, hs⟩ := hrev r s hrs hsr
    have hlt : ∀ u v, (G.O r = u ∨ G.X r = u) → (G.O s = v ∨ G.X s = v) → ρ u < ρ v :=
      fun u v hu hv => lt_of_not_ge fun hle => by
        have := rowGroup_le_of_rowSort_le G a b c t hle
        have := rowGroup_le_one hG hr hu
        have := two_le_rowGroup hG hs hv
        omega
    exact onOneArc_of_lt (hlt _ _ (.inl rfl) (.inl rfl)) (hlt _ _ (.inl rfl) (.inr rfl))
      (hlt _ _ (.inr rfl) (.inl rfl)) (hlt _ _ (.inr rfl) (.inr rfl))
      (ρ.injective.ne (G.O_ne_X r)) (ρ.injective.ne (G.O_ne_X s))
  have hcol : (reversals π).card ≤ n * n / 4 := by
    refine card_le_quarter_sq (Finset.univ.filter fun x => InBlock a b x) ?_
    rintro ⟨r, s⟩ hp
    simp only [reversals, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    obtain ⟨hr, hs⟩ := hrev r s hp.1 hp.2
    simp only [InBlock] at hr hs
    simp only [Finset.mem_product, Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and,
      InBlock]
    omega
  have he : relabelCols (relabelRows G ρ) π = relabelRows (relabelCols G π) ρ := by
    ext1 <;> simp [relabelRows, relabelCols, mul_assoc]
  rw [he] at hcols
  exact ((hrows.trans hcols).trans hback).mono (by omega)

/-- **Generalised exchange at any pair of levels.** If the blocks may be exchanged after the rows
are shifted cyclically, then a cyclic permutation, the commutations and the opposite cyclic
permutation exchange them. -/
theorem exchangeBlocks_of_shift {G : Diagram n} {a b c t : ℕ} (h : a ≤ b ∧ b ≤ c ∧ c ≤ n)
    (k : Fin n) (hG : IsExchangeable (relabelRows G (finCycle k)) a b c t) :
    G.IsCyclicPermutation (relabelRows G (finCycle k)) ∧
      CommutesWithin (3 * (n * n / 4)) (relabelRows G (finCycle k))
        (relabelRows (relabelCols G (blockSwap a b c h)) (finCycle k)) ∧
      (relabelRows (relabelCols G (blockSwap a b c h)) (finCycle k)).IsCyclicPermutation
        (relabelCols G (blockSwap a b c h)) := by
  have : NeZero n := ⟨fun h => by subst h; exact k.elim0⟩
  have h0 : finCycle (0 : Fin n) = 1 := Equiv.ext fun i => by simp
  have hk : finCycle (-k) * finCycle k = 1 := Equiv.ext fun i => by simp [add_assoc]
  refine ⟨⟨k, 0, by simp [relabelRows, h0], by simp [relabelRows, h0]⟩, ?_,
    ⟨-k, 0, by simp [relabelRows, h0, ← mul_assoc, hk],
      by simp [relabelRows, h0, ← mul_assoc, hk]⟩⟩
  have he : relabelRows (relabelCols G (blockSwap a b c h)) (finCycle k) =
      relabelCols (relabelRows G (finCycle k)) (blockSwap a b c h) := by
    ext1 <;> simp [relabelRows, relabelCols, mul_assoc]
  rw [he]
  exact commutesWithin_exchangeBlocks h hG

end LowDimensionalTopology.GridMoves
