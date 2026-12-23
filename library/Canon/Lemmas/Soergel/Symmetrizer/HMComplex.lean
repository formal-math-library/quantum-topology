/-
The complexes of the induction of Hogancamp and Mellit for a family of symmetrizers, and the
moves between them.
-/
import Canon.Lemmas.Soergel.Symmetrizer.TorusComplex
import Canon.Lemmas.Soergel.Symmetrizer.WordAction
import Canon.Lemmas.Soergel.Symmetrizer.Words
import Canon.Lemmas.Soergel.ConeHomology
import Canon.Lemmas.Braid.ExponentSum

/-!
# The complexes `F(u) ⊗ E(l, N)` in the normalisation of Hogancamp and Mellit

Hogancamp and Mellit compute the triply graded homology of the torus links by an induction over
pairs of binary sequences. Every complex of that induction is the complex of Rouquier of a braid
word `u` on `N` strands, tensored with a symmetrizer on `l` of the strands, and every step
compares the triply graded homologies of two such complexes, possibly on different numbers of
strands. This file fixes the vocabulary of these comparisons for a family of symmetrizers
`fam : Soergel.KFamily k`, with the symmetrizer on the first `l` strands (`fam.block l N`).

The complex of Rouquier of a word is taken in the normalisation of Hogancamp and Mellit: the
complex `Soergel.rouquierEH` of Elias and Hogancamp, moved by the exponent sum `e` of the word,
`e` steps up in internal degree and `e` steps down in homological degree. In this normalisation
the symmetrizers absorb crossings without a shift, a positive Markov move does not change the
homology, and the homology of the complexes of the induction lies in even homological degrees
whatever the parity of the exponent sum.

## Main definitions

* `Soergel.HHH.Sim M M'`: the complexes `M` and `M'`, possibly over different numbers of
  variables, have isomorphic triply graded homology in every tridegree (the relation `X ∼ Y` of
  Hogancamp and Mellit).
* `Soergel.KFamily.hmComplex fam l N u`: the complex `F(u) ⊗ E(l, N)` in the normalisation of
  Hogancamp and Mellit.
* `Soergel.KFamily.HMMoves fam`: the moves between these complexes that the induction uses.

## Main results

* `Soergel.KFamily.sim_hmComplex_of_mk_eq`: words of the same braid give the same homology.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer

variable {k : Type} [CommRing k]

/-- The complexes `M` and `M'` of graded bimodules, possibly over different numbers of variables,
have isomorphic triply graded homology in every tridegree. -/
def HHH.Sim {n n' : ℕ} (M : BimoduleComplex k n) (M' : BimoduleComplex k n') : Prop :=
  ∀ a j b : ℤ, Nonempty (HHH M a j b ≃ₗ[k] HHH M' a j b)

namespace HHH.Sim

variable {n n' n'' : ℕ} {M : BimoduleComplex k n} {M' : BimoduleComplex k n'}
  {M'' : BimoduleComplex k n''}

theorem refl (M : BimoduleComplex k n) : HHH.Sim M M := fun _ _ _ => ⟨LinearEquiv.refl k _⟩

theorem symm (h : HHH.Sim M M') : HHH.Sim M' M := fun a j b => (h a j b).map LinearEquiv.symm

theorem trans (h : HHH.Sim M M') (h' : HHH.Sim M' M'') : HHH.Sim M M'' := fun a j b => by
  obtain ⟨e⟩ := h a j b
  obtain ⟨e'⟩ := h' a j b
  exact ⟨e.trans e'⟩

/-- Complexes with the same triply graded homology have triply graded homology of the same
ranks. -/
theorem finrank_eq (h : HHH.Sim M M') (a j b : ℤ) :
    Module.finrank k (HHH M a j b) = Module.finrank k (HHH M' a j b) := by
  obtain ⟨e⟩ := h a j b
  exact e.finrank_eq

/-- If `M` has the homology of `M'` and the homology of `M'` is even and free, so is that of
`M`. -/
theorem isEvenFree (h : HHH.Sim M M') (hM' : HHH.IsEvenFree M') : HHH.IsEvenFree M :=
  fun a j b => by
    obtain ⟨e⟩ := h a j b
    obtain ⟨h1, h2, h3⟩ := hM' a j b
    exact ⟨Module.Free.of_equiv e.symm, Module.Finite.equiv e.symm, fun hb =>
      have := h3 hb
      e.toEquiv.subsingleton⟩

end HHH.Sim

/-- Homotopy equivalent complexes have the same triply graded homology. -/
theorem BimoduleComplex.HtpyEquiv.sim {n : ℕ} {M N : BimoduleComplex k n} (h : HtpyEquiv M N) :
    HHH.Sim M N :=
  fun a j b => h.homotopyEquivalent.nonempty_linearEquiv_HHH a j b

/-- The exponent sum of a braid word is the exponent sum of its braid. -/
theorem Symmetrizer.wordExp_eq_toAdd_exponentSum {n : ℕ} (w : List (Fin (n - 1) × Bool)) :
    wordExp w = Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w))) := by
  rw [Braid.BraidGroup.toAdd_exponentSum_mk]
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨i, e⟩ := x
    rw [wordExp_cons, ih]
    cases e <;> simp <;> ring

/-- Two words of the same braid have the same exponent sum. -/
theorem Symmetrizer.wordExp_eq_of_mk_eq {n : ℕ} {w w' : List (Fin (n - 1) × Bool)}
    (h : Braid.BraidGroup.mk n (FreeGroup.mk w) = Braid.BraidGroup.mk n (FreeGroup.mk w')) :
    wordExp w = wordExp w' := by
  rw [wordExp_eq_toAdd_exponentSum, wordExp_eq_toAdd_exponentSum, h]

namespace KFamily

variable (fam : KFamily k)

/-- The complex `F(u) ⊗ E(l, N)` in the normalisation of Hogancamp and Mellit: the complex of
Rouquier of the word `u` read on `N` strands, tensored with the normalised symmetrizer on the
first `l` strands, and moved by the exponent sum `e` of the word: `e` steps up in internal
degree and `e` steps down in homological degree. -/
def hmComplex (l N : ℕ) (u : List (ℕ × Bool)) : BimoduleComplex k N :=
  ((rouquierEH k N (word N u)).tensor (fam.block l N)).shift (wordExp (word N u))
    (-wordExp (word N u))

/-- Words of the same braid give homotopy equivalent complexes. -/
theorem htpyEquiv_hmComplex_of_mk_eq (l N : ℕ) {u u' : List (ℕ × Bool)}
    (h : Braid.BraidGroup.mk N (FreeGroup.mk (word N u)) =
      Braid.BraidGroup.mk N (FreeGroup.mk (word N u'))) :
    HtpyEquiv (fam.hmComplex l N u) (fam.hmComplex l N u') := by
  unfold hmComplex
  rw [wordExp_eq_of_mk_eq h]
  exact ((rouquierEH_htpyEquiv_of_mk_eq k N _ _ h).tensor (HtpyEquiv.refl _)).shift _ _

/-- Words of the same braid give the same homology. -/
theorem sim_hmComplex_of_mk_eq (l N : ℕ) {u u' : List (ℕ × Bool)}
    (h : Braid.BraidGroup.mk N (FreeGroup.mk (word N u)) =
      Braid.BraidGroup.mk N (FreeGroup.mk (word N u'))) :
    HHH.Sim (fam.hmComplex l N u) (fam.hmComplex l N u') :=
  (fam.htpyEquiv_hmComplex_of_mk_eq l N h).sim

/-- Words with the same value in the Artin generators of the braid group on `N` strands give
the same homology. -/
theorem sim_hmComplex_of_evalWord_eq (l N : ℕ) {u u' : List (ℕ × Bool)}
    (h : Garside.evalWord (Braid.BraidGroup.σNat N) u =
      Garside.evalWord (Braid.BraidGroup.σNat N) u') :
    HHH.Sim (fam.hmComplex l N u) (fam.hmComplex l N u') :=
  fam.sim_hmComplex_of_mk_eq l N (by rw [mk_word, mk_word, h])

/-- The homology of `F(u) ⊗ E(l, N)` in the normalisation of Hogancamp and Mellit, in terms of
the complex in the normalisation of Elias and Hogancamp. -/
theorem nonempty_linearEquiv_HHH_hmComplex (l N : ℕ) (u : List (ℕ × Bool)) (a j b : ℤ) :
    Nonempty (HHH (fam.hmComplex l N u) a j b ≃ₗ[k]
      HHH ((rouquierEH k N (word N u)).tensor (fam.block l N)) (a - wordExp (word N u)) j
        (b + wordExp (word N u))) := by
  have h := Crossing.HHH_shift_nonempty_linearEquiv
    ((rouquierEH k N (word N u)).tensor (fam.block l N)) (wordExp (word N u))
    (-wordExp (word N u)) a j b
  rwa [sub_neg_eq_add] at h

/-- The moves between the complexes `F(u) ⊗ E(l, N)` (`fam.hmComplex l N u`) that the induction
of Hogancamp and Mellit uses, for arbitrary braid words `u`. Write `X ∼ Y` for `HHH.Sim X Y`.

* `conj`: conjugation of the braid by a word without the crossing between the block and the
  remaining strands;
* `free`: the second Markov move at the last strand, for a positive crossing;
* `one`: the symmetrizer on one strand is trivial;
* `top`, `bot`: a strand that passes through the block as its first strand and crosses the
  whole block once, above or below it, is removed;
* `shift`: a strand that only passes through the block joins it, and the Poincaré series is
  multiplied by `t ^ l + a`;
* `strand`: without a block, a new free strand multiplies the Poincaré series by
  `(1 + a) / (1 - q)`;
* `grow`: if the strand `l` is wrapped once around the block, the Poincaré series is
  `t ^ (-l)` times that of the complex with the block on `l + 1` strands plus `q t ^ (-l)` times
  that of the complex with the block on `l` strands. -/
structure HMMoves : Prop where
  conj : ∀ (l N : ℕ), l ≤ N → ∀ g u : List (ℕ × Bool), (∀ x ∈ g, x.1 + 1 ≠ l) →
    HHH.Sim (fam.hmComplex l N (g ++ u ++ Symmetrizer.inv g)) (fam.hmComplex l N u)
  free : ∀ (l N : ℕ), l ≤ N → 1 ≤ N → ∀ a b : List (ℕ × Bool), (∀ x ∈ a, x.1 + 1 < N) →
    (∀ x ∈ b, x.1 + 1 < N) →
    HHH.Sim (fam.hmComplex l (N + 1) (a ++ [(N - 1, true)] ++ b)) (fam.hmComplex l N (a ++ b))
  one : ∀ (N : ℕ), 1 ≤ N → ∀ u : List (ℕ × Bool),
    HHH.Sim (fam.hmComplex 1 N u) (fam.hmComplex 0 N u)
  top : ∀ (l N : ℕ), 1 ≤ l → l ≤ N → ∀ u : List (ℕ × Bool), (∀ x ∈ u, x.1 + 1 < N) →
    HHH.Sim (fam.hmComplex l (N + 1) (Garside.shiftWord 1 u ++ risingNat 0 l true))
      (fam.hmComplex l N u)
  bot : ∀ (l N : ℕ), 1 ≤ l → l ≤ N → ∀ u : List (ℕ × Bool), (∀ x ∈ u, x.1 + 1 < N) →
    HHH.Sim (fam.hmComplex l (N + 1) (fallingNat 0 l true ++ Garside.shiftWord 1 u))
      (fam.hmComplex l N u)
  shift : ∀ (l N : ℕ), 1 ≤ l → l ≤ N → ∀ u : List (ℕ × Bool), (∀ x ∈ u, x.1 + 1 < N) →
    HHH.IsEvenFree (fam.hmComplex l N u) →
    HHH.IsEvenFree (fam.hmComplex (l + 1) (N + 1) (Garside.shiftWord 1 u)) ∧
      ∀ i j b : ℤ,
        Module.finrank k (HHH (fam.hmComplex (l + 1) (N + 1) (Garside.shiftWord 1 u)) i j b) =
          Module.finrank k (HHH (fam.hmComplex l N u) (i + 2 * l) j (b - 2 * l)) +
            Module.finrank k (HHH (fam.hmComplex l N u) (i + 2) (j - 1) b)
  strand : ∀ (N : ℕ) (u : List (ℕ × Bool)), (∀ x ∈ u, x.1 + 1 < N) →
    HHH.IsEvenFree (fam.hmComplex 0 N u) →
    (∀ j b : ℤ, ∃ i₀ : ℤ, ∀ i : ℤ, i < i₀ → Subsingleton (HHH (fam.hmComplex 0 N u) i j b)) →
    HHH.IsEvenFree (fam.hmComplex 0 (N + 1) (Garside.shiftWord 1 u)) ∧
      (∀ j b : ℤ, ∃ i₀ : ℤ, ∀ i : ℤ, i < i₀ →
        Subsingleton (HHH (fam.hmComplex 0 (N + 1) (Garside.shiftWord 1 u)) i j b)) ∧
      ∀ i j b : ℤ,
        Module.finrank k (HHH (fam.hmComplex 0 (N + 1) (Garside.shiftWord 1 u)) i j b) =
          Module.finrank k (HHH (fam.hmComplex 0 (N + 1) (Garside.shiftWord 1 u)) (i - 2) j b) +
            Module.finrank k (HHH (fam.hmComplex 0 N u) i j b) +
              Module.finrank k (HHH (fam.hmComplex 0 N u) (i + 2) (j - 1) b)
  grow : ∀ (l N : ℕ), 1 ≤ l → l + 1 ≤ N → ∀ u : List (ℕ × Bool),
    HHH.IsEvenFree (fam.hmComplex l N u) → HHH.IsEvenFree (fam.hmComplex (l + 1) N u) →
    HHH.IsEvenFree (fam.hmComplex l N (u ++ fallingNat 0 l true ++ risingNat 0 l true)) ∧
      ∀ i j b : ℤ,
        Module.finrank k
            (HHH (fam.hmComplex l N (u ++ fallingNat 0 l true ++ risingNat 0 l true)) i j b) =
          Module.finrank k (HHH (fam.hmComplex (l + 1) N u) (i - 2 * l) j (b + 2 * l)) +
            Module.finrank k (HHH (fam.hmComplex l N u) (i - 2 * l - 2) j (b + 2 * l))

end KFamily

end Soergel
