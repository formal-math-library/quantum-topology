/-
The moves `top` and `bot` of the induction of Hogancamp and Mellit: a strand that passes through
the block as its first strand and crosses the whole block once is removed.
-/
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Conj
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Free
import Canon.Lemmas.Soergel.Symmetrizer.HMMoves.Grow
import Canon.Lemmas.Braid.HMWords
import Canon.Lemmas.Soergel.Symmetrizer.HopWords

/-!
# Removing a strand that crosses the block once

Let `u` be a braid word on `N` strands and let the symmetrizer sit on the first `l ≥ 1` strands.
Put a new strand in front of the others (the word `u` moves one strand to the right), let it pass
through the block as its first strand, and let it cross the `l` strands to its right once, either
after `u` (the word `sh u · σ_0 ⋯ σ_{l-1}`) or before `u` (the word `σ_{l-1} ⋯ σ_0 · sh u`). The
triply graded homology of the resulting complex on `N + 1` strands is that of the complex of `u`
on `N` strands. These are the moves `top` and `bot` of `Soergel.KFamily.HMMoves`; they are
derived here from three other moves: conjugation (`Soergel.KFamily.hmMoves_conj`), absorption
(`Soergel.KFamily.hmMoves_absorb`) and the second Markov move (`Soergel.KFamily.hmMoves_free`).

The argument for `top`, with `A = σ_0 ⋯ σ_{l-2}`, `H = σ_l ⋯ σ_{N-1}` and `ι` the inclusion of the
braids on `N` strands: `sh u = (A σ_{l-1} H) ι(u) (A σ_{l-1} H)⁻¹`, so the braid is
`A σ_{l-1} H ι(u) H⁻¹`; the block absorbs `A`; conjugation by `H`, which does not meet the block,
gives `H⁻¹ σ_{l-1} H ι(u)`; and `H⁻¹ σ_{l-1} H = B σ_{N-1} B⁻¹` with `B = σ_{l-1} ⋯ σ_{N-2}`, so
that the second Markov move removes the last strand and leaves `B B⁻¹ u = u`. The argument for
`bot` is its mirror image.

## Main results

* `Soergel.KFamily.hmMoves_top`, `Soergel.KFamily.hmMoves_bot`: the two moves.
-/

namespace Soergel

open BimoduleComplex Symmetrizer Garside Braid

namespace Symmetrizer

/-- The letters of a rising word that starts at the index `a` have index at least `a`. -/
theorem le_fst_of_mem_risingNat {a l : ℕ} {e : Bool} {x : ℕ × Bool}
    (hx : x ∈ risingNat a l e) : a ≤ x.1 := by
  simp only [risingNat, List.mem_map, List.mem_range] at hx
  obtain ⟨j, -, rfl⟩ := hx
  exact Nat.le_add_right a j

/-- The letters of a falling word that ends at the index `a` have index at least `a`. -/
theorem le_fst_of_mem_fallingNat {a l : ℕ} {e : Bool} {x : ℕ × Bool}
    (hx : x ∈ fallingNat a l e) : a ≤ x.1 :=
  le_fst_of_mem_risingNat (List.mem_reverse.1 hx)

end Symmetrizer

variable {k : Type} [CommRing k]

namespace KFamily

variable (fam : KFamily k)

/-- **The move `top`.** Let the symmetrizer sit on the first `l ≥ 1` of `N` strands and let `u` be
a braid word on `N` strands. The complex of the word `sh u · σ_0 ⋯ σ_{l-1}` on `N + 1` strands,
in which a new first strand passes through the block and then crosses the `l` strands to its
right, has the triply graded homology of the complex of `u`. -/
theorem hmMoves_top (l N : ℕ) (hl : 1 ≤ l) (hlN : l ≤ N) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < N) :
    HHH.Sim (fam.hmComplex l (N + 1) (Garside.shiftWord 1 u ++ risingNat 0 l true))
      (fam.hmComplex l N u) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hlN
  have hF := artinFamily_σNat (p + 1 + q + 1)
  -- the braid is `A σ_p H u H⁻¹`, written as a conjugate by `A`
  have step1 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q + 1) (shiftWord 1 u ++ risingNat 0 (p + 1) true))
      (fam.hmComplex (p + 1) (p + 1 + q + 1) (risingNat 0 p true ++
        ([(p, true)] ++ risingNat (p + 1) q true ++ u ++
          Symmetrizer.inv (risingNat (p + 1) q true) ++ risingNat 0 p true) ++
        Symmetrizer.inv (risingNat 0 p true))) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    simp only [evalWord_append, evalWord_singleton, evalLetter_true, evalWord_risingNat_true,
      evalWord_invWord]
    rw [evalWord_shiftWord_one_eq_asc (p + 1 + q) hu,
      ascRun_add _ 0 (p + 1) q, ascRun_succ _ 0 p, zero_add, zero_add]
    group
  -- conjugation by `A`, then the block absorbs `A`
  have step2 := fam.hmMoves_conj (p + 1) (p + 1 + q + 1) (by omega) (risingNat 0 p true)
    ([(p, true)] ++ risingNat (p + 1) q true ++ u ++
      Symmetrizer.inv (risingNat (p + 1) q true) ++ risingNat 0 p true)
    fun x hx => by
      have := fst_lt_of_mem_risingNat hx
      omega
  have step3 := fam.hmMoves_absorb (p + 1) (p + 1 + q + 1) (by omega)
    ([(p, true)] ++ risingNat (p + 1) q true ++ u ++ Symmetrizer.inv (risingNat (p + 1) q true))
    (risingNat 0 p true) fun x hx => by
      have := fst_lt_of_mem_risingNat hx
      omega
  -- conjugation by `H`
  have step4 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q + 1)
        ([(p, true)] ++ risingNat (p + 1) q true ++ u ++
          Symmetrizer.inv (risingNat (p + 1) q true)))
      (fam.hmComplex (p + 1) (p + 1 + q + 1) (risingNat (p + 1) q true ++
        (Symmetrizer.inv (risingNat (p + 1) q true) ++ [(p, true)] ++
          risingNat (p + 1) q true ++ u) ++
        Symmetrizer.inv (risingNat (p + 1) q true))) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    simp only [evalWord_append, evalWord_singleton, evalLetter_true, evalWord_risingNat_true,
      evalWord_invWord]
    group
  have step5 := fam.hmMoves_conj (p + 1) (p + 1 + q + 1) (by omega) (risingNat (p + 1) q true)
    (Symmetrizer.inv (risingNat (p + 1) q true) ++ [(p, true)] ++ risingNat (p + 1) q true ++ u)
    fun x hx => by
      have := le_fst_of_mem_risingNat hx
      omega
  -- the crossing `σ_p` moves through the run to the last strand
  have step6 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q + 1)
        (Symmetrizer.inv (risingNat (p + 1) q true) ++ [(p, true)] ++
          risingNat (p + 1) q true ++ u))
      (fam.hmComplex (p + 1) (p + 1 + q + 1) (risingNat p q true ++ [(p + 1 + q - 1, true)] ++
        (fallingNat p q false ++ u))) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    have hpq : p + 1 + q - 1 = p + q := by omega
    simp only [evalWord_append, evalWord_singleton, evalLetter_true, evalWord_risingNat_true,
      evalWord_fallingNat_false, evalWord_invWord, hpq]
    rw [hF.inv_ascRun_mul_mul_ascRun (p := p) (k := q) (by omega)]
    group
  -- the second Markov move
  have step7 := fam.hmMoves_free (p + 1) (p + 1 + q) (by omega) (by omega) (risingNat p q true)
    (fallingNat p q false ++ u)
    (fun x hx => by
      have := fst_lt_of_mem_risingNat hx
      omega)
    fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · have := fst_lt_of_mem_fallingNat hx
        omega
      · exact hu x hx
  have step8 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q) (risingNat p q true ++ (fallingNat p q false ++ u)))
      (fam.hmComplex (p + 1) (p + 1 + q) u) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    simp only [evalWord_append, evalWord_risingNat_true, evalWord_fallingNat_false]
    group
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans (step6.trans
    (step7.trans step8))))))

/-- **The move `bot`.** Let the symmetrizer sit on the first `l ≥ 1` of `N` strands and let `u` be
a braid word on `N` strands. The complex of the word `σ_{l-1} ⋯ σ_0 · sh u` on `N + 1` strands,
in which a new strand crosses the first `l` strands, passes through the block as its first strand
and goes on in front of the strands of `u`, has the triply graded homology of the complex of
`u`. -/
theorem hmMoves_bot (l N : ℕ) (hl : 1 ≤ l) (hlN : l ≤ N) (u : List (ℕ × Bool))
    (hu : ∀ x ∈ u, x.1 + 1 < N) :
    HHH.Sim (fam.hmComplex l (N + 1) (fallingNat 0 l true ++ Garside.shiftWord 1 u))
      (fam.hmComplex l N u) := by
  obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le' hl
  obtain ⟨q, rfl⟩ := Nat.exists_eq_add_of_le hlN
  have hF := artinFamily_σNat (p + 1 + q + 1)
  -- the braid is `H⁻¹ u H σ_p A`, and the block absorbs `A`
  have step1 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q + 1) (fallingNat 0 (p + 1) true ++ shiftWord 1 u))
      (fam.hmComplex (p + 1) (p + 1 + q + 1)
        (Symmetrizer.inv (fallingNat (p + 1) q true) ++ u ++ fallingNat (p + 1) q true ++
          [(p, true)] ++ fallingNat 0 p true)) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    simp only [evalWord_append, evalWord_singleton, evalLetter_true, evalWord_fallingNat_true,
      evalWord_invWord]
    rw [evalWord_shiftWord_one_eq_desc (p + 1 + q) hu,
      descRun_add _ 0 (p + 1) q, descRun_succ _ 0 p, zero_add, zero_add]
    group
  have step2 := fam.hmMoves_absorb (p + 1) (p + 1 + q + 1) (by omega)
    (Symmetrizer.inv (fallingNat (p + 1) q true) ++ u ++ fallingNat (p + 1) q true ++
      [(p, true)])
    (fallingNat 0 p true) fun x hx => by
      have := fst_lt_of_mem_fallingNat hx
      omega
  -- conjugation by `H⁻¹`
  have step3 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q + 1)
        (Symmetrizer.inv (fallingNat (p + 1) q true) ++ u ++ fallingNat (p + 1) q true ++
          [(p, true)]))
      (fam.hmComplex (p + 1) (p + 1 + q + 1) (Symmetrizer.inv (fallingNat (p + 1) q true) ++
        (u ++ fallingNat (p + 1) q true ++ [(p, true)] ++
          Symmetrizer.inv (fallingNat (p + 1) q true)) ++
        Symmetrizer.inv (Symmetrizer.inv (fallingNat (p + 1) q true)))) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    simp only [evalWord_append, evalWord_singleton, evalLetter_true, evalWord_fallingNat_true,
      evalWord_invWord]
    group
  have step4 := fam.hmMoves_conj (p + 1) (p + 1 + q + 1) (by omega)
    (Symmetrizer.inv (fallingNat (p + 1) q true))
    (u ++ fallingNat (p + 1) q true ++ [(p, true)] ++
      Symmetrizer.inv (fallingNat (p + 1) q true))
    fun x hx => by
      obtain ⟨y, hy, rfl⟩ := mem_invWord.1 hx
      have := le_fst_of_mem_fallingNat hy
      show y.1 + 1 ≠ p + 1
      omega
  -- the crossing `σ_p` moves through the run to the last strand
  have step5 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q + 1)
        (u ++ fallingNat (p + 1) q true ++ [(p, true)] ++
          Symmetrizer.inv (fallingNat (p + 1) q true)))
      (fam.hmComplex (p + 1) (p + 1 + q + 1) (u ++ risingNat p q false ++
        [(p + 1 + q - 1, true)] ++ fallingNat p q true)) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    have hpq : p + 1 + q - 1 = p + q := by omega
    simp only [evalWord_append, evalWord_singleton, evalLetter_true, evalWord_fallingNat_true,
      evalWord_risingNat_false, evalWord_invWord, hpq]
    rw [mul_assoc (evalWord _ u), mul_assoc (evalWord _ u),
      hF.descRun_mul_mul_inv_descRun (p := p) (k := q) (by omega)]
    group
  -- the second Markov move
  have step6 := fam.hmMoves_free (p + 1) (p + 1 + q) (by omega) (by omega)
    (u ++ risingNat p q false) (fallingNat p q true)
    (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hu x hx
      · have := fst_lt_of_mem_risingNat hx
        omega)
    fun x hx => by
      have := fst_lt_of_mem_fallingNat hx
      omega
  have step7 : HHH.Sim
      (fam.hmComplex (p + 1) (p + 1 + q) (u ++ risingNat p q false ++ fallingNat p q true))
      (fam.hmComplex (p + 1) (p + 1 + q) u) := by
    refine fam.sim_hmComplex_of_mk_eq _ _ (mk_word_eq_of_evalWord_eq ?_)
    simp only [evalWord_append, evalWord_fallingNat_true, evalWord_risingNat_false]
    group
  exact step1.trans (step2.trans (step3.trans (step4.trans (step5.trans (step6.trans step7)))))

end KFamily

end Soergel
