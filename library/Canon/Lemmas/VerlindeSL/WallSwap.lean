/-
Exchanging the last two steps of a summand of the words: negligible summands stay negligible.
-/
import Canon.Lemmas.VerlindeSL.Negligible
import Canon.Lemmas.Hecke.JucysMurphyCommutator

/-!
# Exchanging the last two Jucys–Murphy eigenvalues on words

Let `w` be an endomorphism of the comodule of words of length `k + 2` of `O_q(SL_n)` on which
the last two multiplicative Jucys–Murphy elements act by scalars `α` and `β`, and which lies
under `(e ⊗ 1) ⊗ 1` for an endomorphism `e` of the words of length `k`. The commutator `Ψ` of the
last generator of the Hecke algebra with the Jucys–Murphy element of the strand `k + 1` carries
`w` under the part of `e ⊗ 1` on which that Jucys–Murphy element has the eigenvalue `β / q ^ 2`,
and `Ψ ^ 2` acts on `w` by `(q ^ 4 α - β) (β - α) / q ^ 2`
(`Canon/Lemmas/Hecke/JucysMurphyCommutator.lean`). So when that scalar is not zero, `w` is
negligible as soon as the eigen-part `(e ⊗ 1) P(J)` is
(`VerlindeSL.isNegligible_of_jmMul_swap`); here `P` is any polynomial with `P (β / q ^ 2) = 1`.
This is how a summand of the words that leaves the alcove in its last step is reduced to one
that leaves it one step earlier.

Also: `VerlindeSL.isNegligible_wordWhisker_comp_of_iso`, the transfer of negligibility of
`(p ⊗ 1) y`, for `y` in the algebra of the last Jucys–Murphy element, along
`p u p' u' p = p`.
-/

open CategoryTheory MonoidalCategory QuantumGroup

namespace VerlindeSL

variable {q : ℂˣ} {n : ℕ}

/-- The operation `f ↦ f ⊗ 1` on the endomorphisms of words respects composition. -/
theorem wordWhisker_comp (m : ℕ) (f g : End (OqSL.wordComodule q n m)) :
    wordWhisker q n m (f ≫ g) = wordWhisker q n m f ≫ wordWhisker q n m g :=
  map_mul (wordWhisker q n m) g f

/-- The endomorphism `(f ⊗ 1) ⊗ 1` of the words of length `k + 2`, through the isomorphism that
splits off the last two letters. -/
theorem wordWhisker_wordWhisker (k : ℕ) (f : End (OqSL.wordComodule q n k)) :
    wordWhisker q n (k + 1) (wordWhisker q n k f) =
      (OqSL.wordSuccSuccIso q n k).hom ≫
        (f ▷ OqSL.vectorComodule q n) ▷ OqSL.vectorComodule q n ≫
          (OqSL.wordSuccSuccIso q n k).inv := by
  rw [wordWhisker_apply, wordWhisker_apply, OqSL.wordSuccSuccIso]
  simp only [Iso.trans_hom, Iso.trans_inv, whiskerRightIso_hom, whiskerRightIso_inv,
    comp_whiskerRight, Category.assoc]

/-- The endomorphism `(f ⊗ 1) ⊗ 1` of the words of length `k + 2` commutes with the action of
the last generator of the Hecke algebra. -/
theorem wordWhisker_wordWhisker_comp_heckeEnd_T (k : ℕ) (f : End (OqSL.wordComodule q n k)) :
    wordWhisker q n (k + 1) (wordWhisker q n k f) ≫
        OqSL.heckeEnd q n (k + 2)
          (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n := k + 2)
            ⟨k, Nat.lt_succ_self k⟩) =
      OqSL.heckeEnd q n (k + 2)
          (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n := k + 2)
            ⟨k, Nat.lt_succ_self k⟩) ≫
        wordWhisker q n (k + 1) (wordWhisker q n k f) := by
  rw [wordWhisker_wordWhisker, OqSL.heckeEnd_T_last]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc _ _ (OqSL.wordSuccSuccIso q n k).inv, KazhdanWenzl.lastTwo_comm,
    Category.assoc]

/-- **Exchanging the last two steps.** Let `w` be an endomorphism of the words of length
`k + 2` that lies under `(e ⊗ 1) ⊗ 1` and on which the multiplicative Jucys–Murphy elements of
the strands `k + 1` and `k + 2` act by the scalars `α` and `β`, with `q ^ 4 α ≠ β` and `β ≠ α`.
Let `P` be a polynomial with `P (β') = 1`, where `q ^ 2 β' = β`. If `(e ⊗ 1) P(J)` is negligible,
`J` the Jucys–Murphy element of the strand `k + 1`, then `w` is negligible. -/
theorem isNegligible_of_jmMul_swap (hn : n ≠ 0) (k : ℕ)
    {e : End (OqSL.wordComodule q n k)} {w : End (OqSL.wordComodule q n (k + 2))}
    {P : Polynomial ℂ} {α β β' : ℂ}
    (he : wordWhisker q n (k + 1) (wordWhisker q n k e) ≫ w = w)
    (hx : OqSL.heckeEnd q n (k + 2) (HeckeAlgebraB.incl _ _ (Nat.le_succ (k + 1))
      (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k)) ≫ w = α • w)
    (hy : OqSL.heckeEnd q n (k + 2)
      (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (k + 1)) ≫ w = β • w)
    (hβ : (q : ℂ) ^ 2 * β' = β) (hP : P.eval β' = 1)
    (h1 : ((q : ℂ) ^ 2) ^ 2 * α ≠ β) (h2 : β ≠ α)
    (hneg : IsNegligible (wordWhisker q n k e ≫ OqSL.heckeEnd q n (k + 1)
      (Polynomial.aeval (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k) P))) :
    IsNegligible w := by
  have ht0 : (q : ℂ) ^ 2 ≠ 0 := pow_ne_zero 2 q.ne_zero
  obtain ⟨T, hTdef⟩ : ∃ T, T = OqSL.heckeEnd q n (k + 2)
      (HeckeAlgebraB.T ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (n := k + 2) ⟨k, Nat.lt_succ_self k⟩) :=
    ⟨_, rfl⟩
  obtain ⟨x, hxdef⟩ : ∃ x, x = OqSL.heckeEnd q n (k + 2) (HeckeAlgebraB.incl _ _
      (Nat.le_succ (k + 1)) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k)) := ⟨_, rfl⟩
  obtain ⟨y, hydef⟩ : ∃ y, y = OqSL.heckeEnd q n (k + 2)
      (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (k + 1)) := ⟨_, rfl⟩
  obtain ⟨WW, hWW⟩ : ∃ WW, WW = wordWhisker q n (k + 1) (wordWhisker q n k e) := ⟨_, rfl⟩
  have hT : T * T = ((q : ℂ) ^ 2 - 1) • T + (q : ℂ) ^ 2 • 1 := by
    rw [hTdef, ← map_mul, HeckeAlgebraB.T_mul_self, map_add, map_smul,
      Algebra.algebraMap_eq_smul_one, map_smul, map_one]
  have hTxT : T * x * T = y := by
    rw [hydef, HeckeAlgebraB.jmMul_succ, map_mul, map_mul, hTdef, hxdef]
  have hxW : x = wordWhisker q n (k + 1) (OqSL.heckeEnd q n (k + 1)
      (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k)) := by
    rw [hxdef, heckeEnd_incl_eq_wordWhisker]
  have hxy : x * y = y * x := by
    have h := wordWhisker_comp_heckeEnd_of_mem_adjoin hn (k + 1)
      (OqSL.heckeEnd q n (k + 1) (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k))
      (Algebra.subset_adjoin (Set.mem_singleton
        (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (k + 1))))
    rw [← hxW, ← hydef] at h
    exact h.symm
  have hwx : w * x = α • w := by rw [hxdef]; exact hx
  have hwy : w * y = β • w := by rw [hydef]; exact hy
  obtain ⟨e1, -, e3⟩ := HeckeAlgebraB.mul_commutator_eigen hT hTxT hxy hwx hwy
  have hux : w * (T * x - x * T) * x = β' • (w * (T * x - x * T)) := by
    refine smul_right_injective _ ht0 ?_
    change (q : ℂ) ^ 2 • (w * (T * x - x * T) * x) = (q : ℂ) ^ 2 • β' • (w * (T * x - x * T))
    rw [e1, smul_smul, hβ]
  have hTW : T * WW = WW * T := by
    rw [hTdef, hWW]
    exact wordWhisker_wordWhisker_comp_heckeEnd_T k e
  have hxWW : x * WW = WW * x := by
    have h := wordWhisker_comp_heckeEnd_of_mem_adjoin hn k e
      (Algebra.subset_adjoin (Set.mem_singleton
        (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k)))
    have h0 : OqSL.heckeEnd q n (k + 1)
          (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k) * wordWhisker q n k e =
        wordWhisker q n k e * OqSL.heckeEnd q n (k + 1)
          (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k) := h
    have h' := congrArg (wordWhisker q n (k + 1)) h0
    rw [map_mul, map_mul] at h'
    rw [hxW, hWW]
    exact h'
  have hΨW : (T * x - x * T) * WW = WW * (T * x - x * T) := by
    rw [sub_mul, mul_sub, mul_assoc T x WW, hxWW, ← mul_assoc T WW x, hTW, mul_assoc x T WW,
      hTW, ← mul_assoc x WW T, hxWW, mul_assoc, mul_assoc]
  have hwW : w * WW = w := by rw [hWW]; exact he
  obtain ⟨E, hEdef⟩ : ∃ E, E = wordWhisker q n (k + 1) (wordWhisker q n k e ≫
      OqSL.heckeEnd q n (k + 1)
        (Polynomial.aeval (HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) k) P)) :=
    ⟨_, rfl⟩
  have hE : E = Polynomial.aeval x P * WW := by
    rw [hEdef, ← End.mul_def, map_mul, ← hWW, ← heckeEnd_incl_eq_wordWhisker,
      ← Polynomial.aeval_algHom_apply, ← Polynomial.aeval_algHom_apply, ← hxdef]
  have hEneg : IsNegligible E := by
    rw [hEdef]
    exact hneg.wordWhisker
  have huE : w * (T * x - x * T) * E = w * (T * x - x * T) := by
    rw [hE, ← mul_assoc, HeckeAlgebraB.mul_aeval_of_mul_eq_smul hux, hP, one_smul, mul_assoc,
      hΨW, ← mul_assoc, hwW]
  have hγ : ((q : ℂ) ^ 2) ^ 2 * α - β ≠ 0 := sub_ne_zero.2 h1
  have hγ' : β - α ≠ 0 := sub_ne_zero.2 h2
  have hw : w = ((((q : ℂ) ^ 2) ^ 2 * α - β) * (β - α))⁻¹ • (q : ℂ) ^ 2 •
      (w * (T * x - x * T) * E * (T * x - x * T)) := by
    rw [huE, e3, smul_smul, inv_mul_cancel₀ (mul_ne_zero hγ hγ'), one_smul]
  rw [hw]
  refine IsNegligible.smul (IsNegligible.smul ?_ _) _
  exact (hEneg.comp_right (w * (T * x - x * T))).comp_left (T * x - x * T)

/-- **Transfer along an isomorphism of summands.** Let `p`, `p'` be endomorphisms of the words
of length `m` with `p ≫ u ≫ p' ≫ u' ≫ p = p`, and `y` an element of the algebra generated by the
Jucys–Murphy element of the last strand of the Hecke algebra on `m + 1` strands. If
`(p' ⊗ 1) y` is negligible, so is `(p ⊗ 1) y`. -/
theorem isNegligible_wordWhisker_comp_of_iso (hn : n ≠ 0) (m : ℕ)
    {p p' u u' : End (OqSL.wordComodule q n m)} (h : p ≫ u ≫ p' ≫ u' ≫ p = p)
    {y : HeckeAlgebraB ℂ ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) (m + 1)}
    (hy : y ∈ Algebra.adjoin ℂ {HeckeAlgebraB.jmMul ((q : ℂ) ^ 2 - 1) ((q : ℂ) ^ 2) m})
    (hneg : IsNegligible (wordWhisker q n m p' ≫ OqSL.heckeEnd q n (m + 1) y)) :
    IsNegligible (wordWhisker q n m p ≫ OqSL.heckeEnd q n (m + 1) y) := by
  have e : wordWhisker q n m p ≫ OqSL.heckeEnd q n (m + 1) y =
      wordWhisker q n m (p ≫ u) ≫ (wordWhisker q n m p' ≫ OqSL.heckeEnd q n (m + 1) y) ≫
        wordWhisker q n m (u' ≫ p) := by
    have h1 : wordWhisker q n m p = wordWhisker q n m (p ≫ u) ≫ wordWhisker q n m p' ≫
        wordWhisker q n m (u' ≫ p) := by
      conv_lhs => rw [← h]
      simp only [wordWhisker_comp, Category.assoc]
    conv_lhs => rw [h1]
    simp only [Category.assoc]
    rw [wordWhisker_comp_heckeEnd_of_mem_adjoin hn m (u' ≫ p) hy]
  rw [e]
  exact (hneg.comp_right _).comp_left _

end VerlindeSL
