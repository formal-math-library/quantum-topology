/-
The complexes of the induction of Elias and Hogancamp, for a family of symmetrizers.
-/
import Canon.Lemmas.Soergel.Symmetrizer.BraidWords
import Canon.Lemmas.Soergel.Normalisation

/-!
# The complexes `C_v` of Elias and Hogancamp

Elias and Hogancamp compute the triply graded homology of the full twist by an induction over
binary sequences. To a sequence `v` with `l` ones and `k` zeroes, of length `N = l + k`, this
file attaches the complex

`C_v = F(W_v) ⊗ E(l, N)`,

where `F(W_v)` is the complex of Rouquier of the block twist `W_v` (`Garside.blockTwistWord v`)
and `E(l, N)` is the symmetrizer `K_l` on the first `l` strands, with the normalising shift of
Elias and Hogancamp, extended by the remaining `N - l` strands as polynomial variables. The block
of ones sits on the left, and the zeroes are the added variables.

## Main definitions

* `Soergel.BimoduleComplex.extendTo M N`: a complex over `l` variables, extended to `N ≥ l`
  variables.
* `Soergel.KFamily.KE fam l`: the symmetrizer on `l` strands, moved by `l (l - 1) / 2` steps up
  in homological degree and down in internal degree.
* `Soergel.KFamily.block fam l N`: the normalised symmetrizer on the first `l` of `N` strands.
* `Soergel.KFamily.torusComplex fam N v`: the complex `C_v`, read on `N` strands.

## Main results

* `Soergel.KFamily.htpyEquiv_block_zero`, `Soergel.KFamily.htpyEquiv_block_one`: the blocks of
  the symmetrizers on no strand and on one strand are the regular bimodule.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

namespace BimoduleComplex

variable {l : ℕ}

/-- The complex `M` over `l` variables, extended to `N ≥ l` variables: the new variables are
added one at a time by `BimoduleComplex.extend`, each acting in the same way on both sides.
For `N < l` the value is the regular bimodule, and is not used. -/
def extendTo (M : BimoduleComplex k l) : (N : ℕ) → BimoduleComplex k N
  | 0 => if h : l = 0 then h ▸ M else regular k 0
  | N + 1 => if h : l = N + 1 then h ▸ M else
      if l ≤ N then (extendTo M N).extend else regular k (N + 1)

@[simp]
theorem extendTo_self (M : BimoduleComplex k l) : M.extendTo l = M := by
  cases l <;> simp [extendTo]

theorem extendTo_succ (M : BimoduleComplex k l) {N : ℕ} (h : l ≤ N) :
    M.extendTo (N + 1) = (M.extendTo N).extend := by
  rw [extendTo, dif_neg (by omega), if_pos h]

/-- Extension to more variables respects homotopy equivalences. -/
theorem HtpyEquiv.extendTo {M M' : BimoduleComplex k l} (h : HtpyEquiv M M') {N : ℕ}
    (hN : l ≤ N) : HtpyEquiv (M.extendTo N) (M'.extendTo N) := by
  induction N, hN using Nat.le_induction with
  | base => rwa [extendTo_self, extendTo_self]
  | succ N hN ih =>
    rw [extendTo_succ M hN, extendTo_succ M' hN]
    exact ih.extend

/-- The regular bimodule, extended to more variables, is the regular bimodule. -/
theorem htpyEquiv_extendTo_regular {N : ℕ} (hN : l ≤ N) :
    HtpyEquiv ((regular k l).extendTo N) (regular k N) := by
  induction N, hN using Nat.le_induction with
  | base => rw [extendTo_self]; exact HtpyEquiv.refl _
  | succ N hN ih =>
    rw [extendTo_succ _ hN]
    exact ih.extend.trans (htpyEquiv_extend_regular k N)

end BimoduleComplex

namespace KFamily

variable (fam : KFamily k)

/-- The symmetrizer `K_l` of a family with the normalising shift of Elias and Hogancamp: each of
the `l - 1` steps from `K_1` moves the cone by `l` steps up in homological degree and down in
internal degree, so that `K_l` is moved by `l (l - 1) / 2` steps. With this shift the triply
graded homology of the complexes of the computation lies in even homological degrees. -/
def KE (l : ℕ) : BimoduleComplex k l :=
  (fam.K l).shift (-(l.choose 2 : ℤ)) (l.choose 2 : ℤ)

/-- The normalised symmetrizer on the first `l` of `N` strands: the complex `fam.KE l`, extended
by the remaining `N - l` strands as variables. It is used for `l ≤ N`. -/
def block (l N : ℕ) : BimoduleComplex k N :=
  (fam.KE l).extendTo N

@[simp]
theorem block_self (l : ℕ) : fam.block l l = fam.KE l :=
  extendTo_self _

theorem block_succ {l N : ℕ} (h : l ≤ N) : fam.block l (N + 1) = (fam.block l N).extend :=
  extendTo_succ _ h

/-- The complex `C_v` of a binary sequence `v` (`true` for a one), read on `N` strands: the
complex of Rouquier of the word `Garside.blockTwistWord v` of the block twist `W_v`, tensored
with the normalised symmetrizer on the first `l` strands, `l` the number of ones of `v`. It is
used with `N` the length of `v`. -/
def torusComplex (N : ℕ) (v : List Bool) : BimoduleComplex k N :=
  (rouquierEH k N (word N (Garside.blockTwistWord v))).tensor (fam.block (v.count true) N)

/-- The normalised symmetrizer on no strand is the ground ring. -/
theorem htpyEquiv_KE_zero : HtpyEquiv (fam.KE 0) (regular k 0) := by
  have h : fam.KE 0 = (fam.K 0).shift 0 0 := by simp [KE]
  rw [h]
  exact (HtpyEquiv.shift_zero _).trans fam.zero

/-- The normalised symmetrizer on one strand is the regular bimodule. -/
theorem htpyEquiv_KE_one : HtpyEquiv (fam.KE 1) (regular k 1) := by
  have h : fam.KE 1 = (fam.K 1).shift 0 0 := by simp [KE]
  rw [h]
  exact (HtpyEquiv.shift_zero _).trans fam.one

/-- The block of the symmetrizer on no strand is the regular bimodule. -/
theorem htpyEquiv_block_zero (N : ℕ) : HtpyEquiv (fam.block 0 N) (regular k N) :=
  (fam.htpyEquiv_KE_zero.extendTo (Nat.zero_le N)).trans
    (htpyEquiv_extendTo_regular (Nat.zero_le N))

/-- The block of the symmetrizer on one strand is the regular bimodule. -/
theorem htpyEquiv_block_one {N : ℕ} (hN : 1 ≤ N) : HtpyEquiv (fam.block 1 N) (regular k N) :=
  (fam.htpyEquiv_KE_one.extendTo hN).trans (htpyEquiv_extendTo_regular hN)

end KFamily

end Soergel
