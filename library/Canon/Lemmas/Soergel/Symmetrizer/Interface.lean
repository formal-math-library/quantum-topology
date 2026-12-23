import Canon.Lemmas.Soergel.ExtensionWords
import Canon.Lemmas.Soergel.RightFree

/-!
# Categorified symmetrizers: the interface

The computations of the triply graded homology of torus links by Elias and Hogancamp and by
Hogancamp and Mellit rest on a family of finite complexes `K_l` of Soergel bimodules (Hogancamp's
categorified symmetrizers). This file fixes, once, the properties of that family that the
computations consume, as the structure `Soergel.KFamily`, so that the construction of the family
and the computations can be written independently.

Conventions (all indices count from zero, as in `Soergel.rouquierEH`):

* `K l` is a complex of graded bimodules over `l` variables; on more strands it is used on the
  first `l` strands, the other strands being added as variables by `BimoduleComplex.extend`.
* It absorbs the crossings of its `l` strands on both sides, with the shift of the term `R` of
  the complex of the crossing.
* It grows at its last strand: `K (l + 1)` is the mapping cone of a chain map
  `q (Y ⊗ (K l)[y]) → X ⊗ (K l)[y]`, with `X` the complex of the word `σ_0 σ_1 ⋯ σ_{l-1}` on
  `l + 1` strands and `Y` that of the inverse letters.
* No normalising shift is built in: `K (l + 1)` is the plain mapping cone.

## Main definitions

* `Soergel.BimoduleComplex.IsCone C M N`: `C` is homotopy equivalent to the mapping cone of some
  chain map `M → N`.
* `Soergel.BimoduleComplex.RightFreeUpToHtpy M`: `M` is homotopy equivalent to a complex that is
  free as a right module.
* `Soergel.Symmetrizer.rising`, `Soergel.Symmetrizer.falling`: runs of consecutive generators.
* `Soergel.Symmetrizer.word n u`: the braid word on `n` strands with the letters of `u`, a list
  of letters indexed by natural numbers.
* `Soergel.KFamily k`: the family with its properties.
-/

noncomputable section

namespace Soergel

namespace BimoduleComplex

variable {k : Type} [CommRing k] {n : ℕ}

/-- The complex `C` is, up to homotopy equivalence, the mapping cone of some chain map from `M`
to `N`: a twisted direct sum of `M`, moved down by one homological degree, and `N`. A twisting
map from `M.shift 0 (-1)` to `N` is a homomorphism of bimodules `M → N` preserving both degrees
and commuting with the differentials. -/
def IsCone (C M N : BimoduleComplex k n) : Prop :=
  ∃ φ : TwistMap (M.shift 0 (-1)) N, HtpyEquiv C (twist (M.shift 0 (-1)) N φ)

/-- Being a mapping cone of a map from `M` to `N` only depends on the homotopy type. -/
theorem IsCone.of_htpyEquiv {C C' M N : BimoduleComplex k n} (h : IsCone C M N)
    (e : HtpyEquiv C' C) : IsCone C' M N := by
  obtain ⟨φ, hφ⟩ := h
  exact ⟨φ, e.trans hφ⟩

/-- The complex `M` is homotopy equivalent to a complex that is free as a right module. -/
def RightFreeUpToHtpy (M : BimoduleComplex k n) : Prop :=
  ∃ X : BimoduleComplex k n, X.RightFree ∧ HtpyEquiv M X

theorem RightFree.upToHtpy {M : BimoduleComplex k n} (h : M.RightFree) : M.RightFreeUpToHtpy :=
  ⟨M, h, HtpyEquiv.refl M⟩

end BimoduleComplex

namespace Symmetrizer

/-- The word `σ_a^e σ_{a+1}^e ⋯ σ_{a+l-1}^e` on `n` strands (`e = true` for the generators,
`e = false` for their inverses); letters whose index is not that of a generator are left out. -/
def rising (n a l : ℕ) (e : Bool) : List (Fin (n - 1) × Bool) :=
  (List.range l).filterMap fun j =>
    if h : a + j < n - 1 then some (⟨a + j, h⟩, e) else none

/-- The word `σ_{a+l-1}^e ⋯ σ_{a+1}^e σ_a^e` on `n` strands. -/
def falling (n a l : ℕ) (e : Bool) : List (Fin (n - 1) × Bool) :=
  (rising n a l e).reverse

theorem rising_zero (n a : ℕ) (e : Bool) : rising n a 0 e = [] := rfl

theorem rising_succ (n a l : ℕ) (e : Bool) (h : a + l < n - 1) :
    rising n a (l + 1) e = rising n a l e ++ [(⟨a + l, h⟩, e)] := by
  simp [rising, List.range_succ, List.filterMap_append, h]

/-- The braid word on `n` strands with the letters of `u`: the letter `(i, e)` stands for the
generator `σ_i` (`e = true`) or its inverse (`e = false`), and letters whose index is not that
of a generator on `n` strands are left out. Words with letters indexed by natural numbers can be
read on any number of strands. -/
def word (n : ℕ) (u : List (ℕ × Bool)) : List (Fin (n - 1) × Bool) :=
  u.filterMap fun x => if h : x.1 < n - 1 then some (⟨x.1, h⟩, x.2) else none

@[simp]
theorem word_nil (n : ℕ) : word n [] = [] := rfl

theorem word_append (n : ℕ) (u v : List (ℕ × Bool)) :
    word n (u ++ v) = word n u ++ word n v :=
  List.filterMap_append

theorem word_cons_of_lt (n : ℕ) (i : ℕ) (e : Bool) (u : List (ℕ × Bool)) (h : i < n - 1) :
    word n ((i, e) :: u) = (⟨i, h⟩, e) :: word n u := by
  simp [word, h]

theorem word_cons_of_le (n : ℕ) (i : ℕ) (e : Bool) (u : List (ℕ × Bool)) (h : n - 1 ≤ i) :
    word n ((i, e) :: u) = word n u := by
  simp [word, Nat.not_lt.2 h]

theorem word_reverse (n : ℕ) (u : List (ℕ × Bool)) : word n u.reverse = (word n u).reverse :=
  List.filterMap_reverse

/-- The letters `(a, e), (a + 1, e), …, (a + l - 1, e)`. -/
def risingNat (a l : ℕ) (e : Bool) : List (ℕ × Bool) :=
  (List.range l).map fun j => (a + j, e)

/-- The letters `(a + l - 1, e), …, (a + 1, e), (a, e)`. -/
def fallingNat (a l : ℕ) (e : Bool) : List (ℕ × Bool) :=
  (risingNat a l e).reverse

theorem word_risingNat (n a l : ℕ) (e : Bool) : word n (risingNat a l e) = rising n a l e := by
  simp [word, risingNat, rising, List.filterMap_map]

theorem word_fallingNat (n a l : ℕ) (e : Bool) :
    word n (fallingNat a l e) = falling n a l e := by
  rw [fallingNat, word_reverse, word_risingNat, falling]

end Symmetrizer

open BimoduleComplex Symmetrizer

/-- A family of symmetrizers: for every `l` a complex `K l` of graded bimodules over `l`
variables, to be thought of as Hogancamp's complex `K_l`, with

* `K 0` and `K 1` the regular bimodules;
* absorption of the crossings, on the left and on the right, with the shift of the term `R` of
  the complex of the crossing;
* growth at the last strand: for `l ≥ 1`, `K (l + 1)` is the mapping cone of a chain map
  `q (Y ⊗ (K l)[y]) → X ⊗ (K l)[y]`, `X` the complex of `σ_0 ⋯ σ_{l-1}` on `l + 1` strands and
  `Y` that of the inverse letters, `q` the shift of the internal degree by two;
* every member homotopy equivalent to a complex that is free on the right. -/
structure KFamily (k : Type) [CommRing k] where
  /-- The symmetrizer on `l` strands. -/
  K : (l : ℕ) → BimoduleComplex k l
  rightFree : ∀ l, (K l).RightFreeUpToHtpy
  zero : HtpyEquiv (K 0) (regular k 0)
  one : HtpyEquiv (K 1) (regular k 1)
  absorbL_pos : ∀ l (i : Fin (l - 1)),
    HtpyEquiv ((positiveEH k l i).tensor (K l)) ((K l).shift (-1) 1)
  absorbL_neg : ∀ l (i : Fin (l - 1)),
    HtpyEquiv ((negativeEH k l i).tensor (K l)) ((K l).shift 1 (-1))
  absorbR_pos : ∀ l (i : Fin (l - 1)),
    HtpyEquiv ((K l).tensor (positiveEH k l i)) ((K l).shift (-1) 1)
  absorbR_neg : ∀ l (i : Fin (l - 1)),
    HtpyEquiv ((K l).tensor (negativeEH k l i)) ((K l).shift 1 (-1))
  grow : ∀ l, 1 ≤ l →
    IsCone (K (l + 1))
      (((rouquierEH k (l + 1) (rising (l + 1) 0 l false)).tensor (K l).extend).shift 2 0)
      ((rouquierEH k (l + 1) (rising (l + 1) 0 l true)).tensor (K l).extend)

end Soergel
