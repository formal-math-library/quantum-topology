import Canon.Lemmas.Soergel.BlockBimodule.Commutation
import Canon.Lemmas.Soergel.BlockBimodule.DisjointProduct
import Canon.Lemmas.Soergel.BlockBimodule.Stabilisation
import Canon.Lemmas.Soergel.Coloured.Free

/-!
# Stabilisation next to block bimodules

A new cable of the size of the last block, crossing it once, with the block bimodule of the old
and the new blocks at the end, is closed in triply graded homology: the bimodule of the new block
slides through the crossing to the last old block, the crossing is closed next to it, and the
product with the old bimodule is a sum of shifts of that.

## Main results

* `Soergel.HHH.nonempty_linearEquiv_colouredStabilisation`: the homology of the stabilised word.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Braid Braid.BraidGroup Symmetrizer Garside FoamCat

section General

variable {k : Type} [CommRing k]

/-- Tensor products of complexes with models free on the right have such models. -/
theorem BimoduleComplex.RightFreeUpToHtpy.tensor {n : ℕ} {M N : BimoduleComplex k n}
    (hM : M.RightFreeUpToHtpy) (hN : N.RightFreeUpToHtpy) : (M.tensor N).RightFreeUpToHtpy := by
  obtain ⟨X, hX, eX⟩ := hM
  obtain ⟨Y, hY, eY⟩ := hN
  exact ⟨X.tensor Y, hX.tensor hY, eX.tensor eY⟩

/-- Adding variables commutes with tensor products. -/
theorem HtpyEquiv.extendTo_tensor {n : ℕ} (M M' : BimoduleComplex k n) {N : ℕ} (hN : n ≤ N) :
    HtpyEquiv ((M.tensor M').extendTo N) ((M.extendTo N).tensor (M'.extendTo N)) := by
  induction N, hN using Nat.le_induction with
  | base =>
    rw [extendTo_self, extendTo_self, extendTo_self]
    exact HtpyEquiv.refl _
  | succ N hN ih =>
    rw [extendTo_succ _ hN, extendTo_succ _ hN, extendTo_succ _ hN]
    exact ih.extend.trans (HtpyEquiv.extend_tensor _ _)

/-- A word on the first strands, read on more strands. -/
theorem htpyEquiv_rouquierEH_word_extendTo {n N : ℕ} (hN : n ≤ N) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < n) :
    HtpyEquiv (rouquierEH k N (word N u)) ((rouquierEH k n (word n u)).extendTo N) := by
  induction N, hN using Nat.le_induction with
  | base => rw [extendTo_self]; exact HtpyEquiv.refl _
  | succ N hN ih =>
    rw [extendTo_succ _ hN]
    exact (htpyEquiv_rouquierEH_word_extend N u fun x hx => lt_of_lt_of_le (hu x hx) hN).trans
      ih.extend

end General

section Colours

/-- The colouring with the block `[a, b)` and every other variable alone. -/
def intervalColour {N : ℕ} (a b : ℕ) (x : Fin N) : ℕ :=
  if a ≤ x.val ∧ x.val < b then a else x.val

/-- Two variables of one colour are equal or both in the block. -/
theorem intervalColour_eq_iff {N a b : ℕ} {x y : Fin N} :
    intervalColour a b x = intervalColour a b y ↔
      x = y ∨ (a ≤ x.val ∧ x.val < b ∧ a ≤ y.val ∧ y.val < b) := by
  rw [Fin.ext_iff]
  unfold intervalColour
  split_ifs <;> omega

/-- The colouring of a block has intervals as colours. -/
theorem hasIntervalFibres_intervalColour (N a b : ℕ) :
    HasIntervalFibres (intervalColour a b : Fin N → ℕ) := by
  intro x y z hxy hyz h
  rw [intervalColour_eq_iff] at h ⊢
  rw [Fin.le_def] at hxy hyz
  rcases h with h | h
  · exact Or.inl (Fin.ext (by have := congrArg Fin.val h; omega))
  · right
    omega

end Colours

/-- The crossing of the last two cables of `l + 1` strands, with a sign. -/
def stabCrossingWord (p l : ℕ) (e : Bool) : List (ℕ × Bool) :=
  if e then blockCrossingWord p (l + 1) (l + 1) else invWord (blockCrossingWord p (l + 1) (l + 1))

/-- The crossing carries a generator of one cable to the corresponding one of the other. -/
theorem σNat_mul_stabCrossingWord {p l i : ℕ} (hi : i < l) (e : Bool) :
    σNat (p + l + (l + 1) + 1) (p + (l + 1) + i) *
        evalWord (σNat (p + l + (l + 1) + 1)) (stabCrossingWord p l e) =
      evalWord (σNat (p + l + (l + 1) + 1)) (stabCrossingWord p l e) *
        σNat (p + l + (l + 1) + 1) (p + i) := by
  have h := artinFamily_σNat (p + l + (l + 1) + 1)
  cases e
  · have key := (h.rel.shifted p).mul_blockProd' (m := l + 1) (n := l + 1)
      (show i + 1 < l + 1 by omega) (by omega)
    rw [_root_.ArtinFamily.shift_apply, _root_.ArtinFamily.shift_apply,
      ← evalWord_blockCrossingWord] at key
    rw [stabCrossingWord, if_neg Bool.false_ne_true, evalWord_invWord, eq_inv_mul_iff_mul_eq,
      ← mul_assoc, mul_inv_eq_iff_eq_mul]
    rw [Nat.add_assoc p (l + 1) i]
    exact key.symm
  · rw [stabCrossingWord, if_pos rfl]
    exact h.mul_evalWord_blockCrossingWord (by omega) (by omega)

variable {k : Type} [Field k] {p l : ℕ}

/-- The new block slides through the crossing to the last old block. -/
theorem htpyEquiv_stabCrossing_tensor_intervalColour (e : Bool) :
    HtpyEquiv ((rouquierEH k (p + l + (l + 1) + 1)
        (word (p + l + (l + 1) + 1) (stabCrossingWord p l e))).tensor
          (blockBimodule k (intervalColour p (p + l + 1))))
      ((blockBimodule k (intervalColour (p + l + 1) (p + l + (l + 1) + 1))).tensor
        (rouquierEH k (p + l + (l + 1) + 1)
          (word (p + l + (l + 1) + 1) (stabCrossingWord p l e)))) := by
  obtain ⟨M, hM⟩ : ∃ M, M = p + l + (l + 1) + 1 := ⟨_, rfl⟩
  rw [← hM]
  have hb := htpyEquiv_rouquierBraid_of_mk_eq (k := k)
    (mk_word M (stabCrossingWord p l e))
  have hσ : ∀ i : Fin (M - 1), σNat M i.val = BraidGroup.σ i := fun i => σNat_of_lt i.isLt
  refine ((hb.symm.tensor (HtpyEquiv.refl _)).trans ?_).trans
    ((HtpyEquiv.refl _).tensor hb)
  refine htpyEquiv_rouquierBraid_tensor_blockBimodule (hasIntervalFibres_intervalColour M _ _)
    (hasIntervalFibres_intervalColour M _ _) (fun i hi => ?_) fun j hj => ?_
  · rw [intervalColour_eq_iff] at hi
    simp only [lo, Soergel.hi, Fin.ext_iff] at hi
    refine ⟨⟨i.val + (l + 1), by omega⟩, ?_, ?_⟩
    · rw [intervalColour_eq_iff]
      simp only [lo, Soergel.hi]
      omega
    · rw [← hσ, ← hσ]
      subst hM
      simp only []
      rw [show i.val + (l + 1) = p + (l + 1) + (i.val - p) by omega,
        show (i : ℕ) = p + (i.val - p) by omega]
      simpa using σNat_mul_stabCrossingWord (show i.val - p < l by omega) e
  · rw [intervalColour_eq_iff] at hj
    simp only [lo, Soergel.hi, Fin.ext_iff] at hj
    refine ⟨⟨j.val - (l + 1), by omega⟩, ?_, ?_⟩
    · rw [intervalColour_eq_iff]
      simp only [lo, Soergel.hi]
      omega
    · rw [← hσ, ← hσ]
      subst hM
      simp only []
      rw [show j.val = p + (l + 1) + (j.val - (l + 1) - p) by omega]
      show _ = _ * σNat _ (p + (l + 1) + (j.val - (l + 1) - p) - (l + 1))
      rw [show p + (l + 1) + (j.val - (l + 1) - p) - (l + 1) = p + (j.val - (l + 1) - p) by omega]
      exact σNat_mul_stabCrossingWord (by omega) e

/-- **The homology of a stabilised coloured word.** Let `c` colour the old strands by intervals,
the last `l + 1` of them in one colour, let `c'` extend it by a block of `l + 1` new strands and
let the bimodule of `c` slide through the old word. Then the homology of the crossing of the last
two cables followed by the old word, tensored with the bimodule of `c'`, is a sum of shifts of
that of the old word tensored with the bimodule of `c`. -/
theorem HHH.nonempty_linearEquiv_colouredStabilisation {ι κ : Type*}
    {c : Fin (p + l + 1) → ι} {c' : Fin (p + l + (l + 1) + 1) → κ} (hc : HasIntervalFibres c)
    (hc' : HasIntervalFibres c') (hlast : ∀ a b, p ≤ a.val → p ≤ b.val → c a = c b)
    (hold : ∀ a b : Fin (p + l + 1),
      c' (a.castLE (by omega)) = c' (b.castLE (by omega)) ↔ c a = c b)
    (hnew : ∀ a b, p + l + 1 ≤ a.val → p + l + 1 ≤ b.val → c' a = c' b)
    (hsep : ∀ a b, a.val < p + l + 1 → p + l + 1 ≤ b.val → c' a ≠ c' b)
    (U : List (ℕ × Bool)) (hU : ∀ x ∈ U, x.1 < p + l)
    (hslide : HtpyEquiv ((blockBimodule k c).tensor (rouquierEH k _ (word (p + l + 1) U)))
      ((rouquierEH k _ (word (p + l + 1) U)).tensor (blockBimodule k c)))
    (e : Bool) :
    ∃ d u v : ℤ, ∀ a j b : ℤ, Nonempty (HHH ((rouquierEH k _
        (word (p + l + (l + 1) + 1) (stabCrossingWord p l e ++ U))).tensor
          (blockBimodule k c')) a j b ≃ₗ[k]
      ((x : blockExponents (intervalColour p (p + l + 1) : Fin (p + l + 1) → ℕ)) →
        HHH ((rouquierEH k _ (word (p + l + 1) U)).tensor (blockBimodule k c))
          (a + d - 2 * ∑ i, (x.1 i : ℤ)) (j + u) (b + v))) := by
  have hle : p + l + 1 ≤ p + l + (l + 1) + 1 := by omega
  set Y := rouquierEH k _ (word (p + l + (l + 1) + 1) (stabCrossingWord p l e)) with hY
  set W := rouquierEH k _ (word (p + l + (l + 1) + 1) U) with hW
  set W₀ := rouquierEH k _ (word (p + l + 1) U) with hW₀
  set Bm₀ := blockBimodule k (intervalColour p (p + l + 1) : Fin (p + l + 1) → ℕ) with hBm₀
  set Bm := blockBimodule k
    (intervalColour p (p + l + 1) : Fin (p + l + (l + 1) + 1) → ℕ) with hBm
  set Bn := blockBimodule k
    (intervalColour (p + l + 1) (p + l + (l + 1) + 1) : Fin (p + l + (l + 1) + 1) → ℕ) with hBn
  set Bx := blockBimodule k (splitFrom c' (p + l + 1)) with hBx
  have hext : HtpyEquiv Bx ((blockBimodule k c).extendTo _) :=
    htpyEquiv_blockBimodule_extendTo hle
      (fun a b => by
        rw [splitFrom_eq_iff]
        simp only [Fin.val_castLE, a.isLt, b.isLt, true_and, hold]
        exact ⟨fun h => h.elim (fun h => by rw [Fin.castLE_inj.1 h]) id, Or.inr⟩)
      (fun a b ha h => by
        rcases splitFrom_eq_iff.1 h with h | h
        · exact h
        · omega) hc
  have hmid : HtpyEquiv Bm (Bm₀.extendTo _) :=
    htpyEquiv_blockBimodule_extendTo hle
      (fun a b => by simp [intervalColour])
      (fun a b ha h => by
        rcases intervalColour_eq_iff.1 h with h | h
        · exact h
        · omega) (hasIntervalFibres_intervalColour _ _ _)
  have hprod : HtpyEquiv (blockBimodule k c') (Bx.tensor Bn) := by
    refine htpyEquiv_blockBimodule_tensor hc' (hc'.splitFrom _)
      (hasIntervalFibres_intervalColour _ _ _) (fun a b h => ?_) (fun a b h => ?_)
      (fun a b h => ?_) fun b => ?_
    · rcases splitFrom_eq_iff.1 h with h | h
      · rw [h]
      · exact h.2.2
    · rcases intervalColour_eq_iff.1 h with h | h
      · rw [h]
      · exact hnew a b h.1 h.2.2.1
    · by_cases ha : a.val < p + l + 1
      · by_cases hb : b.val < p + l + 1
        · exact Or.inl (splitFrom_eq_iff.2 (Or.inr ⟨ha, hb, h⟩))
        · exact absurd h (hsep a b ha (by omega))
      · by_cases hb : b.val < p + l + 1
        · exact absurd h.symm (hsep b a hb (by omega))
        · exact Or.inr (intervalColour_eq_iff.2
            (Or.inr ⟨by omega, a.isLt, by omega, b.isLt⟩))
    · by_cases hb : b.val < p + l + 1
      · exact Or.inr fun a h => (intervalColour_eq_iff.1 h).elim id fun h => by omega
      · exact Or.inl fun a h => (splitFrom_eq_iff.1 h).elim id fun h => absurd h.2.1 hb
  have hBcfree : (blockBimodule k c).RightFreeUpToHtpy := (rightFree_blockBimodule hc).upToHtpy
  have hB'free : (blockBimodule k c').RightFreeUpToHtpy := (rightFree_blockBimodule hc').upToHtpy
  have hBmfree : Bm.RightFreeUpToHtpy :=
    (rightFree_blockBimodule (hasIntervalFibres_intervalColour _ _ _)).upToHtpy
  have hBm₀free : Bm₀.RightFreeUpToHtpy :=
    (rightFree_blockBimodule (hasIntervalFibres_intervalColour _ _ _)).upToHtpy
  have hBxfree : Bx.RightFreeUpToHtpy := (rightFree_blockBimodule (hc'.splitFrom _)).upToHtpy
  have hYfree : Y.RightFreeUpToHtpy := rightFreeUpToHtpy_rouquierEH _ _
  have hWfree : W.RightFreeUpToHtpy := rightFreeUpToHtpy_rouquierEH _ _
  have hW₀free : W₀.RightFreeUpToHtpy := rightFreeUpToHtpy_rouquierEH _ _
  have hX : ∀ i : Fin (p + l + 1 - 1), p ≤ i.val →
      ∃ D, IsDescent (lo (p + l + 1) i) (hi (p + l + 1) i)
        (Bm₀.tensor (W₀.tensor (blockBimodule k c))) D := fun i hi => by
    obtain ⟨D, hD⟩ := exists_isDescent_blockBimodule (k := k)
      (c := (intervalColour p (p + l + 1) : Fin (p + l + 1) → ℕ)) (lo_ne_hi (p + l + 1) i)
      (intervalColour_eq_iff.2 (Or.inr ⟨hi, by simp [lo],
        by simp [Soergel.hi]; omega, by simp [Soergel.hi]⟩))
    exact ⟨_, hD.tensor _⟩
  have hXfree := hBm₀free.tensor (hW₀free.tensor hBcfree)
  -- the part before the crossing is closed
  have hhead : ∀ a j b : ℤ, Nonempty (HHH ((rouquierEH k _
      (word (p + l + (l + 1) + 1) (stabCrossingWord p l e ++ U))).tensor
        (blockBimodule k c')) a j b ≃ₗ[k]
      HHH ((rouquierEH k _ (word (p + l + (l + 1) + 1) ([] ++ stabCrossingWord p l e))).tensor
        ((Bm₀.tensor (W₀.tensor (blockBimodule k c))).extendTo _)) a j b) := by
    intro a j b
    obtain ⟨e₁⟩ := (((htpyEquiv_rouquierEH_word_append _ (stabCrossingWord p l e) U).tensor
      (HtpyEquiv.refl (blockBimodule k c'))).trans
        (HtpyEquiv.assoc _ _ _)).homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_tensor_comm hYfree (hWfree.tensor hB'free) a j b
    have h₃ : HtpyEquiv ((W.tensor (blockBimodule k c')).tensor Y)
        ((W.tensor Bx).tensor (Y.tensor Bm)) :=
      (HtpyEquiv.assoc _ _ _).trans (((HtpyEquiv.refl W).tensor
        (((hprod.tensor (HtpyEquiv.refl Y)).trans (HtpyEquiv.assoc _ _ _)).trans
          ((HtpyEquiv.refl Bx).tensor (htpyEquiv_stabCrossing_tensor_intervalColour e).symm))).trans
        (HtpyEquiv.assoc _ _ _).symm)
    obtain ⟨e₃⟩ := h₃.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    obtain ⟨e₄⟩ := HHH.nonempty_linearEquiv_tensor_comm (hWfree.tensor hBxfree)
      (hYfree.tensor hBmfree) a j b
    have h₅ : HtpyEquiv ((Y.tensor Bm).tensor (W.tensor Bx))
        (Y.tensor ((Bm₀.tensor (W₀.tensor (blockBimodule k c))).extendTo _)) :=
      (HtpyEquiv.assoc _ _ _).trans ((HtpyEquiv.refl Y).tensor
        ((hmid.tensor ((htpyEquiv_rouquierEH_word_extendTo hle U
            fun x hx => by have := hU x hx; omega).tensor hext)).trans
          (((HtpyEquiv.refl _).tensor (HtpyEquiv.extendTo_tensor _ _ hle).symm).trans
            (HtpyEquiv.extendTo_tensor _ _ hle).symm)))
    obtain ⟨e₅⟩ := h₅.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    exact ⟨e₁.trans (e₂.trans (e₃.trans (e₄.trans e₅)))⟩
  -- what is left
  have htail : ∀ a j b : ℤ, Nonempty (HHH ((rouquierEH k _ (word (p + l + 1) [])).tensor
      (Bm₀.tensor (W₀.tensor (blockBimodule k c)))) a j b ≃ₗ[k]
      ((x : blockExponents (intervalColour p (p + l + 1) : Fin (p + l + 1) → ℕ)) →
        HHH (W₀.tensor (blockBimodule k c)) (a - 2 * ∑ i, (x.1 i : ℤ)) j b)) := by
    intro a j b
    have h₁ : HtpyEquiv ((rouquierEH k _ (word (p + l + 1) [])).tensor
        (Bm₀.tensor (W₀.tensor (blockBimodule k c))))
        ((Bm₀.tensor (blockBimodule k c)).tensor W₀) :=
      (HtpyEquiv.leftUnit _).trans (((HtpyEquiv.refl Bm₀).tensor hslide.symm).trans
        (HtpyEquiv.assoc _ _ _).symm)
    obtain ⟨e₁⟩ := h₁.homotopyEquivalent.nonempty_linearEquiv_HHH a j b
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_tensor_comm (hBm₀free.tensor hBcfree) hW₀free a j b
    obtain ⟨e₃⟩ := HHH.nonempty_linearEquiv_tensor_blockBimodule_tensor
      (hasIntervalFibres_intervalColour (p + l + 1) p (p + l + 1)) (c := c)
      (fun x y h => (intervalColour_eq_iff.1 h).elim (fun h => by rw [h])
        fun h => hlast x y h.1 h.2.2.1) W₀ a j b
    exact ⟨e₁.trans (e₂.trans e₃)⟩
  cases e
  · refine ⟨3 * ((l + 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) * l, -((l + 1 : ℕ) : ℤ), 0,
      fun a j b => ?_⟩
    obtain ⟨e₁⟩ := hhead a j b
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_stabilisation_neg hX hXfree []
      (fun x hx => absurd hx List.not_mem_nil) (l + 1) a j b
    obtain ⟨e₃⟩ := htail (a + 3 * ((l + 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) * l)
      (j - ((l + 1 : ℕ) : ℤ)) b
    rw [show a + (3 * ((l + 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) * l) =
      a + 3 * ((l + 1 : ℕ) : ℤ) + ((l + 1 : ℕ) : ℤ) * l by ring, ← sub_eq_add_neg, add_zero]
    exact ⟨e₁.trans (e₂.trans e₃)⟩
  · refine ⟨((l + 1 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * l, 0, -((l + 1 : ℕ) : ℤ),
      fun a j b => ?_⟩
    obtain ⟨e₁⟩ := hhead a j b
    obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_stabilisation_pos hX hXfree []
      (fun x hx => absurd hx List.not_mem_nil) (l + 1) a j b
    obtain ⟨e₃⟩ := htail (a + ((l + 1 : ℕ) : ℤ) - ((l + 1 : ℕ) : ℤ) * l) j
      (b - ((l + 1 : ℕ) : ℤ))
    rw [← add_sub_assoc, ← sub_eq_add_neg, add_zero]
    exact ⟨e₁.trans (e₂.trans e₃)⟩

end Soergel
