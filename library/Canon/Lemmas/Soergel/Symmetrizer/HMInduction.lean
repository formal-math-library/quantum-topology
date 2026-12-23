/-
The induction of Hogancamp and Mellit for the complexes of pairs of binary sequences, and the
triply graded homology of the complex of Rouquier of the word of a pair of sequences of zeros.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMRulesBase
import Canon.Lemmas.Soergel.TorusInduction.PairSeries

/-!
# The induction of Hogancamp and Mellit

Hogancamp and Mellit compute the triply graded homology of the complexes `C(v, w)` of the pairs
of binary sequences with the same number of ones by an induction over the pairs (Theorem 3.5 of
their paper): the homology is free over the ground ring, it vanishes in odd homological degrees,
and its Poincaré series is the unreduced function of the pair. Here the induction is run for an
arbitrary family of braid words `W` with the identities `Soergel.Symmetrizer.HMWordIdentities W`
and a family of symmetrizers with the moves `Soergel.KFamily.HMMoves`: the rules for the
complexes are those of `Canon.Lemmas.Soergel.Symmetrizer.HMRules` and
`Canon.Lemmas.Soergel.Symmetrizer.HMRulesBase`, and the arithmetic of the recursion is
`HogancampMellit.induction_of_rules`.

## Main results

* `Soergel.KFamily.isEvenFree_hmPair`: the homology of `C(v, w)` is even and free, and its ranks
  are the coefficients of the expansion of the unreduced function of `(v, w)`.
* `Soergel.KFamily.free_finite_finrank_rouquierHM_word_replicate_false`: the homology of the
  complex of Rouquier of the word of the pair `(0ⁿ, 0ᵐ)`, in the normalisation of Hogancamp and
  Mellit, is free of finite rank, with ranks the coefficients of the expansion of `p(0ᵐ, 0ⁿ)`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex Symmetrizer HogancampMellit

variable {k : Type} [CommRing k]

namespace KFamily

variable {fam : KFamily k} {W : List Bool → List Bool → List (ℕ × Bool)}

/-- **The induction of Hogancamp and Mellit** (Theorem 3.5), for a family of braid words with the
identities of the rules and a family of symmetrizers with the moves: for every pair `(v, w)` of
binary sequences with the same number of ones, the triply graded homology of the complex
`C(v, w)` is free of finite rank in every tridegree and vanishes in odd homological degrees, and
its rank in the tridegree `Q^i A^j T^b` is the coefficient of that monomial in the expansion of
the unreduced function of the pair. -/
theorem isEvenFree_hmPair [Nontrivial k] (mv : fam.HMMoves) (ids : HMWordIdentities W)
    (v w : List Bool) (h : v.count true = w.count true) :
    HHH.IsEvenFree (fam.hmPair W v w) ∧ ∀ i j b : ℤ,
      (Module.finrank k (HHH (fam.hmPair W v w) i j b) : ℚ) =
        expansionCoeff (unreduced v w) i j b :=
  induction_of_rules
    (fun v w => HHH.IsEvenFree (fam.hmPair W v w))
    (fun v w i j b => (Module.finrank k (HHH (fam.hmPair W v w) i j b) : ℚ))
    (isEvenFree_hmPair_nil_left ids) (isEvenFree_hmPair_nil_right ids)
    (fun v w hv hw hE hb => by
      obtain ⟨hE', hr, hb'⟩ :=
        isEvenFree_hmPair_append_true_append_true_of_count_eq_zero mv ids v w hv hw hE
          fun j b => by
            obtain ⟨i₀, hi₀⟩ := hb j b
            exact ⟨i₀, fun i hi => Nat.cast_eq_zero.mp (hi₀ i hi)⟩
      refine ⟨hE', fun i j b => ?_, fun j b => ?_⟩
      · rw [hr]
        push_cast
        rfl
      · obtain ⟨i₀, hi₀⟩ := hb' j b
        exact ⟨i₀, fun i hi => Nat.cast_eq_zero.mpr (hi₀ i hi)⟩)
    (fun v w h h0 hE => by
      obtain ⟨hE', hr⟩ := isEvenFree_hmPair_append_true_append_true mv ids v w h h0 hE
      exact ⟨hE', fun i j b => by rw [hr]; push_cast; rfl⟩)
    (fun v w h hE =>
      have s := sim_hmPair_append_false_append_true mv ids v w h
      ⟨s.isEvenFree hE, fun i j b => by rw [s.finrank_eq]⟩)
    (fun v w h hE =>
      have s := sim_hmPair_append_true_append_false mv ids v w h
      ⟨s.isEvenFree hE, fun i j b => by rw [s.finrank_eq]⟩)
    (fun v w h h0 h1 h2 => by
      obtain ⟨hE, hr⟩ := isEvenFree_hmPair_append_false_append_false mv ids v w h h0 h1 h2
      exact ⟨hE, fun i j b => by rw [hr]; push_cast; rfl⟩)
    (fun m n hE =>
      have s := sim_hmPair_replicate_false mv ids m n
      ⟨s.isEvenFree hE, fun i j b => by rw [s.finrank_eq]⟩)
    v w h

variable (fam) in
/-- Without a block, the complex of the induction of Hogancamp and Mellit has the homology of
the complex of Rouquier of the word, in the normalisation of Hogancamp and Mellit. -/
theorem sim_rouquierHM_hmComplex_zero (N : ℕ) (u : List (ℕ × Bool)) :
    HHH.Sim (rouquierHM k N (word N u)) (fam.hmComplex 0 N u) :=
  ((rouquierHM_htpyEquiv_shift_rouquierEH k N (word N u)).trans
    (fam.htpyEquiv_hmComplex_zero N u).symm).sim

/-- **The homology of the braid of two sequences of zeros.** For a family of braid words with the
identities of the rules of Hogancamp and Mellit and a family of symmetrizers with the moves, the
triply graded homology of the complex of Rouquier of the word of the pair `(0ⁿ, 0ᵐ)`, read on
`m + n` strands, in the normalisation of Hogancamp and Mellit, is free of finite rank in every
tridegree, and its rank in the tridegree `Q^i A^j T^b` is the coefficient of that monomial in the
expansion of `p(0ᵐ, 0ⁿ)`. -/
theorem free_finite_finrank_rouquierHM_word_replicate_false [Nontrivial k] (mv : fam.HMMoves)
    (ids : HMWordIdentities W) (m n : ℕ) (i j b : ℤ) :
    Module.Free k (HHH (rouquierHM k (m + n)
        (word (m + n) (W (List.replicate n false) (List.replicate m false)))) i j b) ∧
      Module.Finite k (HHH (rouquierHM k (m + n)
        (word (m + n) (W (List.replicate n false) (List.replicate m false)))) i j b) ∧
      (Module.finrank k (HHH (rouquierHM k (m + n)
        (word (m + n) (W (List.replicate n false) (List.replicate m false)))) i j b) : ℚ) =
        expansionCoeff (poly (List.replicate m false) (List.replicate n false)) i j b := by
  have h0 : (List.replicate n false).count true = (List.replicate m false).count true := by
    rw [count_true_replicate_false, count_true_replicate_false]
  obtain ⟨hE, hr⟩ := isEvenFree_hmPair mv ids _ _ h0
  have s : HHH.Sim (rouquierHM k (m + n)
      (word (m + n) (W (List.replicate n false) (List.replicate m false))))
      (fam.hmPair W (List.replicate n false) (List.replicate m false)) :=
    (fam.sim_rouquierHM_hmComplex_zero (m + n) _).trans
      (sim_hmPair_of_eq (count_true_replicate_false n) (by simp [Nat.add_comm])).symm
  obtain ⟨h1, h2, -⟩ := s.isEvenFree hE i j b
  refine ⟨h1, h2, ?_⟩
  rw [s.finrank_eq, hr, unreduced_replicate_false, poly_comm _ _ h0.symm]

end KFamily

end Soergel
