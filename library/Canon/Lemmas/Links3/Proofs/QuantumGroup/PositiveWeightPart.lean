import Canon.Lemmas.Links3.Proofs.QuantumGroup.DeConciniProcesiHalves
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.PositiveHalfPart
import Canon.QuantumGroup.RootGrading.SanityParts

/-!
# The degrees of the positive part of the integral form of De Concini and Procesi

In the quantum group over formal power series, `Canon.FormalQuantumGroup.positiveHalfPart` is
spanned by the elements `(q; q)_n E^(n)` of a fixed weight.  These are the elements of this degree
of the positive part of the integral form of De Concini and Procesi, for the official grading by the
root lattice.

## Main results

* `Published3.Links.PositiveWeightPart.equiv_mem_positivePart_iff`
-/

noncomputable section

open Canon.FormalQuantumGroup
open QuantumGroup (CartanDatum UhB rootGrading)
open QuantumGroup.RootGradingParts (iSupIndep_gradedPart posRootVector_mem)
open QuantumGroup.UhB (halfParameter)

namespace Published3.Links.PositiveWeightPart

/-- In the span of a family of homogeneous elements over a subring of the scalars, the elements of a
degree are spanned by the members of that degree. -/
theorem mem_span_and_mem_iff {R M ι κ : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Subring R) {A : κ → Submodule R M} (hA : iSupIndep A) {f : ι → M} {deg : ι → κ}
    (hf : ∀ i, f i ∈ A (deg i)) {μ : κ} {x : M} :
    x ∈ Submodule.span S (Set.range f) ∧ x ∈ A μ ↔
      x ∈ Submodule.span S (Set.range fun i : {i // deg i = μ} => f i) := by
  have hμ : Submodule.span S (Set.range fun i : {i // deg i = μ} => f i) ≤
      (A μ).restrictScalars S := Submodule.span_le.2 (by rintro _ ⟨⟨i, rfl⟩, rfl⟩; exact hf i)
  refine ⟨fun ⟨hx, hxμ⟩ => ?_, fun hx =>
    ⟨Submodule.span_mono (Set.range_comp_subset_range _ f) hx, hμ hx⟩⟩
  have hle : Submodule.span S (Set.range f) ≤
      Submodule.span S (Set.range fun i : {i // deg i = μ} => f i) ⊔
        (⨆ ν ≠ μ, A ν).restrictScalars S := Submodule.span_le.2 fun _ ⟨i, hi⟩ => by
    by_cases h : deg i = μ
    · exact Submodule.mem_sup_left (Submodule.subset_span ⟨⟨i, h⟩, hi⟩)
    · exact Submodule.mem_sup_right (hi ▸ le_iSup₂ (f := fun ν (_ : ν ≠ μ) => A ν) _ h (hf i))
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 (hle hx)
  rwa [Submodule.disjoint_def.1 (hA μ) b ((Submodule.add_mem_iff_right _ (hμ ha)).1 hxμ) hb,
    add_zero]

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {d : I → ℂˣ} {w : List I}

omit [Fintype I] in
/-- The monomials in the divided powers of the positive root vectors are homogeneous. -/
theorem posDividedMonomial_mem (n : Fin w.length → ℕ) :
    UhB.posDividedMonomial ℂ C (halfParameter ℂ) w n ∈
      UhB.gradedPart ℂ C (halfParameter ℂ) (∑ r, n r • C.toOther.wordRoot w r) := by
  have h := SetLike.list_prod_map_mem_graded (A := UhB.gradedPart ℂ C (halfParameter ℂ))
    (List.finRange w.length).reverse (fun r => n r • C.wordRoot w r) _ fun r _ =>
      Submodule.smul_mem _ (Ring.inverse (QuantumGroup.qFactorial
        (UhB.q ℂ (halfParameter ℂ) ^ C.d (w.get r)) (n r)))
        (SetLike.pow_mem_graded (n r) (posRootVector_mem ℂ C (halfParameter ℂ) w r))
  simp only [List.map_reverse, ← List.ofFn_eq_map, List.sum_reverse, List.sum_ofFn,
    ← Bridge.UhFormal.wordRoot_toOther] at h
  exact h

/-- **The elements of a degree.**  In finite type, the isomorphism with the official quantum group
takes the span of the elements `(q; q)_n E^(n)` of weight `μ`, for a longest reduced word, onto the
elements of degree `μ` of the positive part of the integral form. -/
theorem equiv_mem_positivePart_iff (hd : ∀ i, (d i : ℂ) = C.d i) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (L : Type*) [Field L] (q : Lˣ) (μ : I →₀ ℤ)
    (x : Canon.FormalQuantumGroup C.toOther.a d) :
    FormalQuantumGroup.equiv C d hd x ∈ (rootGrading ℂ C (halfParameter ℂ) L q).2.1
        (DeConciniProcesi.positivePart ℂ C (halfParameter ℂ) hC
          (UhB.constantCoeff_halfParameter_ne_zero ℂ)) μ ↔
      x ∈ positiveHalfPart C.toOther d w μ := by
  refine (and_congr_left' ?_).trans <|
    (mem_span_and_mem_iff _ (iSupIndep_gradedPart _ _ _ hC.det_cartan_pos.ne') fun n =>
      Submodule.smul_mem _ _ (posDividedMonomial_mem n)).trans <|
      DeConciniProcesiHalves.equiv_mem_span_iff EvenCartanPart.integerRing_eq_range _ (fun n => by
        rw [map_smul, DeConciniProcesiHalves.equiv_pbwMonomial_pos hd hC,
          DeConciniProcesiHalves.formalParameterHom_halfScale]) x
  rw [← DeConciniProcesi.positivePart_eq_span hC _ hw]
  exact Iff.rfl

end Published3.Links.PositiveWeightPart
