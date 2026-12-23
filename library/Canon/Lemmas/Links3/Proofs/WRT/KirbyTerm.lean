import Canon.Bridge.Proofs.QuantumGroup.QNumber
import Canon.Lemmas.Links3.Proofs.WRT.KirbyBracket
import Canon.Other.Proofs.Lemmas.QuantumInvariant.Cyclotomic.Perturbative.ColourSum
import Canon.Published3.WRT.KirbyTerm

/-!
# The terms of the Kirby sum in the two codes of link diagrams

The proofs about the invariants of 3-manifolds have a term `Canon.LinkDiagram.kirbyTerm D a n` for
every family `n` of dimensions on the components of an oriented code `D`.  On a planar code it is
the official term `Published3.WRT.kirbyTerm` of the code with labelled darts that has the same
edges, at `-a` in place of `a`: the variable of the Kauffman bracket is `q^{1/4}` for the proofs and
`-q^{1/4}` officially.

## Main result

* `Published3.Links.KirbyTerm.exists_kirbyTerm_eq`: the terms agree.
-/

open LaurentPolynomial Polynomial

namespace Published3.Links.KirbyTerm

open Canon Canon.LinkDiagram Diagram.PD

variable {P : Diagram.PD} {D : LinkDiagram} {κ : P.Component ≃ D.Component}

/-- **The terms of the Kirby sum.**  For a planar code `D` and a code `P` with labelled darts that
has the same Kauffman brackets on all cables, the term of `D` at `a` is the official term of `P` at
`-a`, with the same dimensions on the same components. -/
theorem kirbyTerm_eq (hD : D.IsPlanar) (h : LinkPoly.CableBracketsAgree P D κ) (a : ℂˣ)
    (n : D.Component → ℕ) : D.kirbyTerm a n = WRT.kirbyTerm (-a) P (n ∘ κ) := by
  have hprod : ∏ i, qNat (a ^ 2) (n i) = ∏ c, QuantumGroup.qInt ((-a) ^ 2) ((n ∘ κ) c : ℕ) := by
    rw [← κ.prod_comp, neg_sq]
    exact Finset.prod_congr rfl fun c _ => (QuantumGroup.qInt_natCast _ _).symm
  rw [LinkDiagram.kirbyTerm, WRT.kirbyTerm, hprod]
  by_cases h0 : ∃ i, n i = 0
  · obtain ⟨i, hi⟩ := h0
    rw [Finset.prod_eq_zero (Finset.mem_univ (κ.symm i)) (by simp [hi]), zero_mul, zero_mul]
  obtain ⟨m, rfl⟩ : ∃ m : D.Component → ℕ, n = fun i => m i + 1 :=
    ⟨fun i => n i - 1, funext fun i => (Nat.succ_pred (fun hi => h0 ⟨i, hi⟩)).symm⟩
  obtain ⟨-, M, -, hM⟩ := LinkDiagram.IsPlanar.exists_represents hD
  have hC := LinkPoly.multiBracketAt_C_mul (-a) P (fun c => (-1) ^ m (κ c))
    fun c => Chebyshev.S ℂ (m (κ c))
  rw [h.multiBracketAt_chebyshev (-a) fun i => m i] at hC
  have hneg := hM.bracketEval_neg_coloredBracket a m
  simp only [C_pow, C_neg, C_1] at hC
  simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one, add_sub_cancel_right,
    add_tsub_cancel_right, framedColoredJones, map_mul]
  refine congrArg _ (Eq.trans ?_ hC.symm)
  rw [show LaurentPolynomial.eval₂ (Int.castRingHom ℂ) (-a) = bracketEval (-a) from rfl, hneg,
    ← mul_assoc, κ.prod_comp fun i => (-1 : ℂ) ^ m i, ← Finset.prod_mul_distrib]
  refine congrArg (· * _) ?_
  rw [bracketEval, LaurentPolynomial.eval₂_C, eq_intCast, Int.cast_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Int.cast_negOnePow, mul_add, mul_one, zpow_add₀ (by norm_num), zpow_natCast, mul_comm]

/-- **The terms of the Kirby sum of a planar code.**  The components of a planar code `D` are those
of the official code with the same edges, the component through a slot being the component through
the same dart, and the term of `D` at `a` is the official term at `-a`, for the same dimensions. -/
theorem exists_kirbyTerm_eq (hD : D.IsPlanar) :
    ∃ ι : D.Component ≃ (ofUnoriented D.toUnorientedDiagram hD).Component,
      (∀ x, ι (D.componentOf x) = (ofUnoriented D.toUnorientedDiagram hD).componentOf x) ∧
        ∀ (a : ℂˣ) (n : D.Component → ℕ), D.kirbyTerm a n =
          WRT.kirbyTerm (-a) (ofUnoriented D.toUnorientedDiagram hD) (n ∘ ι.symm) := by
  obtain ⟨ι, hι⟩ := exists_componentEquiv_slotMatch
    (slotMatchOfUnoriented D.toUnorientedDiagram hD)
  refine ⟨ι, hι, kirbyTerm_eq hD fun m => ?_⟩
  rw [LinkPoly.kauffmanBracket, (slotMatchOfUnoriented D.toUnorientedDiagram hD).bracketAt_cable
    (D := D) ι hι m]
  exact LinkPoly.eval₂_T_one_eq_self _

end Published3.Links.KirbyTerm
