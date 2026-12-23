import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalHom
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.ClassicalSymmetry
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.PBW

/-!
# The PBW monomials at `ℏ = 0`

The constant term homomorphism from `U_ℏ` to its classical limit carries the PBW monomials
of a word to non-zero multiples of the monomials in the classical root vectors, so for a word of the
longest element their images span the classical limit.

## Main statements

* `Canon.FormalQuantumGroup.span_classicalHom_pbwMonomial`
-/

noncomputable section

namespace Canon.FormalQuantumGroup

section Span

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  (D : CartanDatum I) (d : I → kˣ)

open CartanDatum.ChevalleyRelations

omit [CharZero k] [Algebra ℚ k] in
private lemma prod_map_smul {ι : Type*} {A : Type*} [Ring A] [Algebra k A] (c : ι → k)
    (y : ι → A) : ∀ l : List ι,
    (l.map fun r => algebraMap k A (c r) * y r).prod = (l.map c).prod • (l.map y).prod
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.prod_cons, prod_map_smul c y l, List.map_cons, List.prod_cons,
      List.map_cons, List.prod_cons, ← Algebra.smul_def, smul_mul_smul_comm]

/-- At `ℏ = 0` a PBW monomial is a non-zero multiple of the monomial in the classical root
vectors. -/
theorem exists_classicalHom_pbwMonomial_eq_smul (w : List I)
    (p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ)) :
    ∃ c : k, c ≠ 0 ∧ classicalHom D.a d (pbwMonomial D d w p.1 p.2.1 p.2.2) =
      c • ((List.ofFn fun r : Fin w.length =>
          wordApply (Classical.symmetry D k) (w.take r) (Classical.F D.a k (w.get r)) ^ p.1
              r).reverse.prod *
        (Finset.univ.toList.map fun j => Classical.H D.a k j ^ p.2.1 j).prod *
        (List.ofFn fun r : Fin w.length =>
          wordApply (Classical.symmetry D k) (w.take r) (Classical.E D.a k (w.get r)) ^ p.2.2
              r).reverse.prod) := by
  have hE : ∀ r : Fin w.length, classicalHom D.a d (rootVectorE D.a d w r) =
      wordApply (Classical.symmetry D k) (w.take r) (Classical.E D.a k (w.get r)) := fun r => by
    rw [rootVectorE, classicalHom_mk, Classical.mk_constantCoeff_braidWord, Classical.mk_freeE]
  have hF : ∀ r : Fin w.length, classicalHom D.a d (rootVectorF D.a d w r) =
      wordApply (Classical.symmetry D k) (w.take r) (Classical.F D.a k (w.get r)) := fun r => by
    rw [rootVectorF, classicalHom_mk, Classical.mk_constantCoeff_braidWord, Classical.mk_freeF]
  have hK : ∀ γ : I →₀ ℤ, classicalHom D.a d (K D.a d γ) = 1 := fun γ => by
    rw [K, classicalHom_mk, expSeries, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
      PowerSeries.coeff_mk]
    simp
  have hC : classicalHom D.a d (cartanMonomial D.a d p.2.1) =
      (Finset.univ.toList.map fun j => (d j : k) ^ p.2.1 j).prod •
        (Finset.univ.toList.map fun j => Classical.H D.a k j ^ p.2.1 j).prod := by
    refine (Finset.map_noncommProd _ _ _ (classicalHom D.a d)).trans ?_
    rw [← prod_map_smul,
      ← Finset.noncommProd_toFinset (hl := Finset.nodup_toList Finset.univ)]
    · refine Finset.noncommProd_congr (Finset.toList_toFinset _).symm (fun j _ => ?_) _
      simp [H, Algebra.smul_def, (Algebra.commute_algebraMap_left _ _).mul_pow]
  refine ⟨((List.finRange w.length).reverse.map fun r : Fin w.length =>
        PowerSeries.constantCoeff (invFactorial d (w.get r) (p.1 r))).prod *
      (Finset.univ.toList.map fun j => (d j : k) ^ p.2.1 j).prod *
      ((List.finRange w.length).reverse.map fun r : Fin w.length =>
        PowerSeries.constantCoeff (invFactorial d (w.get r) (p.2.2 r))).prod, ?_, ?_⟩
  · simp [List.prod_eq_zero_iff, Classical.constantCoeff_invFactorial, ExpAdjoint.invFact,
      Nat.factorial_ne_zero, Finset.prod_eq_zero_iff]
  · simp only [pbwMonomial, map_mul, hK, hC, mul_one, map_list_prod, List.map_map,
      List.ofFn_eq_map, Function.comp_def, map_pow, classicalHom_algebraMap, hE, hF,
      ← List.map_reverse, prod_map_smul, smul_mul_smul_comm]

/-- At `ℏ = 0` the PBW monomials of a word whose product sends every simple root to a negative one
span the classical limit. -/
theorem span_classicalHom_pbwMonomial (hD : D.IsFiniteType)
    (w : List I) (hw : ∀ i, D.wordProd w (Finsupp.single i 1) ≤ 0) :
    Submodule.span k (Set.range fun p : (Fin w.length → ℕ) × (I → ℕ) × (Fin w.length → ℕ) =>
      classicalHom D.a d (pbwMonomial D d w p.1 p.2.1 p.2.2)) = ⊤ := by
  have hall : ∀ r : Fin w.length, r ∈ (List.finRange w.length).reverse := by simp
  have hnd : (List.finRange w.length).reverse.Nodup :=
    List.nodup_reverse.2 (List.nodup_finRange _)
  rw [← top_le_iff, ← span_pbw_eq_top hD (D.chevalleyRelations_classical k) (D.adjoin_classical k)
    (σ := Classical.symmetry D k) (fun i j => Classical.symmetry_H i j)
    (fun i x hx => Classical.symmetry_mem_lieSpan D k i x hx) w hw _ _ Finset.univ.toList hnd hall
    hnd hall (Finset.nodup_toList _) (by simp)]
  refine Submodule.span_le.2 (Set.range_subset_iff.2 fun p => ?_)
  obtain ⟨c, hc0, hc⟩ := exists_classicalHom_pbwMonomial_eq_smul D d w p
  refine (Submodule.smul_mem_iff _ hc0).1 (Submodule.subset_span ⟨p, hc.trans ?_⟩)
  simp only [List.ofFn_eq_map, ← List.map_reverse]

end Span

end Canon.FormalQuantumGroup

end
