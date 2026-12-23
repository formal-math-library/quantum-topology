/-
The moves `one` and `strand` of the induction of Hogancamp and Mellit: the symmetrizer on one
strand, and a new free strand.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMTransport
import Canon.Lemmas.Soergel.Symmetrizer.HopWords
import Canon.Lemmas.Soergel.Symmetrizer.ExtendTwist
import Canon.Lemmas.Soergel.ExtendHomology
import Canon.Lemmas.Soergel.RouquierBraid

/-!
# A free strand in the induction of Hogancamp and Mellit

Without a block of symmetrized strands, the complex `F(u) ⊗ E(0, N)` of the induction of
Hogancamp and Mellit is the complex of Rouquier of the word `u`, and so is the complex with a
block on one strand. Moving the word one strand to the right on `N + 1` strands adds a strand
that no crossing touches, and the triply graded homology becomes that of the complex with a
variable added: its Poincaré series is multiplied by `(1 + a) / (1 - q)`.

## Main results

* `Soergel.HHH.sim_rouquierEH_word_shiftWord_one`: a free strand on the left of a braid gives the
  homology of the free strand on the right.
* `Soergel.KFamily.sim_hmComplex_zero_shiftWord`: the complex of the word moved one strand to
  the right has the homology of the complex of the word with a variable added.
* `Soergel.KFamily.hmMoves_one`, `Soergel.KFamily.hmMoves_strand`: the moves `one` and `strand`
  of `Soergel.KFamily.HMMoves`.
-/

namespace Soergel

open BimoduleComplex Symmetrizer Garside

variable {k : Type} [CommRing k]

/-- **A strand that no crossing touches, on the left or on the right.** The complex of Rouquier
of a word on `N` strands moved one strand to the right, on `N + 1` strands, has the triply graded
homology of the complex of the word itself on `N + 1` strands: the two braids are conjugate. -/
theorem HHH.sim_rouquierEH_word_shiftWord_one (N : ℕ) {u : List (ℕ × Bool)}
    (hu : ∀ x ∈ u, x.1 + 1 < N) :
    HHH.Sim (rouquierEH k (N + 1) (word (N + 1) (shiftWord 1 u)))
      (rouquierEH k (N + 1) (word (N + 1) u)) := by
  intro a j b
  set A : Braid.BraidGroup (N + 1) := ascRun (Braid.BraidGroup.σNat (N + 1)) 0 N with hA
  set c : Braid.BraidGroup (N + 1) :=
    Braid.BraidGroup.mk (N + 1) (FreeGroup.mk (word (N + 1) u)) with hc
  have hmk : Braid.BraidGroup.mk (N + 1) (FreeGroup.mk (word (N + 1) (shiftWord 1 u))) =
      A * c * A⁻¹ := by
    rw [mk_word, hc, mk_word]
    exact evalWord_shiftWord_one_eq_asc N hu
  have h1 : HtpyEquiv (rouquierEH k (N + 1) (word (N + 1) (shiftWord 1 u)))
      (((rouquierBraid k (N + 1) A).tensor (rouquierBraid k (N + 1) c)).tensor
        (rouquierBraid k (N + 1) A⁻¹)) :=
    ((htpyEquiv_rouquierBraid_of_mk_eq hmk).symm.trans
      (htpyEquiv_rouquierBraid_mul k (N + 1) (A * c) A⁻¹)).trans
      ((htpyEquiv_rouquierBraid_mul k (N + 1) A c).tensor (HtpyEquiv.refl _))
  obtain ⟨e₁⟩ := h1.sim a j b
  obtain ⟨e₂⟩ := HHH.nonempty_linearEquiv_conj A
    (exists_rightFree_htpyEquiv_rouquierBraid (k := k) c) a j b
  obtain ⟨e₃⟩ := (htpyEquiv_rouquierBraid_mk k (N + 1) (word (N + 1) u)).sim a j b
  exact ⟨e₁.trans (e₂.trans e₃)⟩

namespace KFamily

variable (fam : KFamily k)

/-- Without a block, the complex of the induction of Hogancamp and Mellit is the complex of
Rouquier of the word, moved by its exponent sum. -/
theorem htpyEquiv_hmComplex_zero (N : ℕ) (u : List (ℕ × Bool)) :
    HtpyEquiv (fam.hmComplex 0 N u)
      ((rouquierEH k N (word N u)).shift (wordExp (word N u)) (-wordExp (word N u))) :=
  (((HtpyEquiv.refl _).tensor (fam.htpyEquiv_block_zero N)).trans
    (HtpyEquiv.rightUnit _)).shift _ _

/-- **The move `one`** of the induction of Hogancamp and Mellit: the symmetrizer on one strand is
trivial, so that a block on one strand can be left out. -/
theorem hmMoves_one (N : ℕ) (hN : 1 ≤ N) (u : List (ℕ × Bool)) :
    HHH.Sim (fam.hmComplex 1 N u) (fam.hmComplex 0 N u) :=
  (((HtpyEquiv.refl (rouquierEH k N (word N u))).tensor
    ((fam.htpyEquiv_block_one hN).trans (fam.htpyEquiv_block_zero N).symm)).shift _ _).sim

/-- **A new free strand.** Without a block, the complex of a word on `N` strands moved one strand
to the right, on `N + 1` strands, has the triply graded homology of the complex of the word with a
variable added. -/
theorem sim_hmComplex_zero_shiftWord (N : ℕ) {u : List (ℕ × Bool)}
    (hu : ∀ x ∈ u, x.1 + 1 < N) :
    HHH.Sim (fam.hmComplex 0 (N + 1) (shiftWord 1 u)) (fam.hmComplex 0 N u).extend := by
  -- the complex of the word with a variable added is the complex of the word on `N + 1` strands
  have h1 : HtpyEquiv (fam.hmComplex 0 N u).extend
      ((rouquierEH k (N + 1) (word (N + 1) u)).shift (wordExp (word N u))
        (-wordExp (word N u))) :=
    ((fam.htpyEquiv_hmComplex_zero N u).extend.trans (HtpyEquiv.extend_shift _ _ _)).trans
      ((htpyEquiv_rouquierEH_word_extend N u hu).symm.shift _ _)
  have h2 := fam.htpyEquiv_hmComplex_zero (N + 1) (shiftWord 1 u)
  rw [wordExp_word_shiftWord_one hu] at h2
  intro a j b
  obtain ⟨e₁⟩ := h2.sim a j b
  obtain ⟨e₂⟩ := Crossing.HHH_shift_nonempty_linearEquiv
    (rouquierEH k (N + 1) (word (N + 1) (shiftWord 1 u))) (wordExp (word N u))
    (-wordExp (word N u)) a j b
  obtain ⟨e₃⟩ := HHH.sim_rouquierEH_word_shiftWord_one (k := k) N hu (a - wordExp (word N u)) j
    (b - -wordExp (word N u))
  obtain ⟨e₄⟩ := Crossing.HHH_shift_nonempty_linearEquiv
    (rouquierEH k (N + 1) (word (N + 1) u)) (wordExp (word N u))
    (-wordExp (word N u)) a j b
  obtain ⟨e₅⟩ := h1.sim a j b
  exact ⟨e₁.trans (e₂.trans (e₃.trans (e₄.symm.trans e₅.symm)))⟩

/-- **The move `strand`** of the induction of Hogancamp and Mellit. Without a block, if the
homology of the complex of a word `u` on `N` strands is even and free and vanishes in all
sufficiently small internal degrees, then the same holds for the complex of the word moved one
strand to the right on `N + 1` strands, and its Poincaré series is that of the complex of `u`
times `(1 + a) / (1 - q)`. -/
theorem hmMoves_strand [Nontrivial k] (N : ℕ) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < N) (hE : HHH.IsEvenFree (fam.hmComplex 0 N u))
    (hv : ∀ j b : ℤ, ∃ i₀ : ℤ, ∀ i : ℤ, i < i₀ → Subsingleton (HHH (fam.hmComplex 0 N u) i j b)) :
    HHH.IsEvenFree (fam.hmComplex 0 (N + 1) (shiftWord 1 u)) ∧
      (∀ j b : ℤ, ∃ i₀ : ℤ, ∀ i : ℤ, i < i₀ →
        Subsingleton (HHH (fam.hmComplex 0 (N + 1) (shiftWord 1 u)) i j b)) ∧
      ∀ i j b : ℤ,
        Module.finrank k (HHH (fam.hmComplex 0 (N + 1) (shiftWord 1 u)) i j b) =
          Module.finrank k (HHH (fam.hmComplex 0 (N + 1) (shiftWord 1 u)) (i - 2) j b) +
            Module.finrank k (HHH (fam.hmComplex 0 N u) i j b) +
              Module.finrank k (HHH (fam.hmComplex 0 N u) (i + 2) (j - 1) b) := by
  have hsim := fam.sim_hmComplex_zero_shiftWord N hu
  obtain ⟨h1, h2, h3⟩ := HHH.isEvenFree_extend (fam.hmComplex 0 N u) hv hE
  refine ⟨hsim.isEvenFree h1, fun j b => ?_, fun i j b => ?_⟩
  · obtain ⟨i₀, hi₀⟩ := h2 j b
    refine ⟨i₀, fun i hi => ?_⟩
    obtain ⟨e⟩ := hsim i j b
    have := hi₀ i hi
    exact e.toEquiv.subsingleton
  · rw [hsim.finrank_eq i j b, hsim.finrank_eq (i - 2) j b]
    exact h3 i j b

end KFamily

end Soergel
