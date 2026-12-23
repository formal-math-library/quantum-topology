/-
The functions of a reductive group and its torus in the centre of the quantum group.
-/
import Canon.Lemmas.StatementNotions.GenusOne.ClassicalFractions

/-!
# Generators of the `l`-centre

The quantum group of `G` at a root of unity of order `l` has central elements, the `l`-th powers of
its root vectors and of its torus elements.  The values of the functions of `G` and the elements of
the torus generate all of them.

## Main result

* `StatementNotions.GenusOne.HalfRMatrix.IsClassicalMap.powerPart_eq_adjoin`
-/

open ChainFactorization QuantumGroup

namespace StatementNotions.GenusOne

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {P : HalfRMatrix G q} {hq : G.IsFrobeniusOrder q}
  {j : ClassicalFunctions G →ₐ[ℂ] Uq.latticeSpecialization ℂ G.weightDatum q}

open Uq.latticeSpecialization

/-- **The functions of `G` and the central torus generate the `l`-centre** of the quantum group. -/
theorem HalfRMatrix.IsClassicalMap.powerPart_eq_adjoin (hj : P.IsClassicalMap hq j)
    (hj' : Function.Injective j) (hP : P.IsRMatrix) :
    powerPart G q = Algebra.adjoin ℂ (Set.range j ∪
      Set.range fun x => Uq.latticeSpecialization.K ℂ G.weightDatum q (orderOf q • x)) := by
  classical
  obtain ⟨φ, hφ, -⟩ := CommutingPairs.exists_triangularFrame G
  obtain ⟨w, hw⟩ := G.isFiniteType.exists_isLongestWord
  have hζ : IsPrimitiveRoot (q : ℂ) (orderOf q) :=
    IsPrimitiveRoot.coe_units_iff.2 (IsPrimitiveRoot.orderOf q)
  set A := Algebra.adjoin ℂ (Set.range j ∪
    Set.range fun x => K ℂ G.weightDatum q (orderOf q • x))
  have hK (x : Λ) : K ℂ G.weightDatum q (orderOf q • x) ∈ A := Algebra.subset_adjoin (.inr ⟨x, rfl⟩)
  -- an element with a denominator in the torus
  have hA {x : Λ} {f u} (h : j f = K ℂ G.weightDatum q (2 • orderOf q • x) * u) : u ∈ A := by
    have h1 := mul_mem (hK (-(2 • x))) (Algebra.subset_adjoin (.inl ⟨f, rfl⟩) : j f ∈ A)
    rwa [h, ← mul_assoc, K_mul_K, smul_comm 2, ← smul_add, neg_add_cancel, smul_zero, K_zero,
      one_mul] at h1
  refine le_antisymm (sup_le (sup_le ?_ ?_) ?_) (Algebra.adjoin_le ?_)
  · rw [← Subalgebra.toSubmodule.le_iff_le, ← Uq.span_specE_powers G.isFiniteType hw hq.one_lt
      hq.odd hq.coprime hζ G.weightDatum (injective_rootSum_weightDatum G), Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    choose m hm using hn
    obtain rfl : n = orderOf q • m := funext hm
    have h1 : raisePower G q w m ∈ A := by
      by_cases h0 : m = 0
      · simp [h0, raisePower, Uq.specE, K_zero]
      · obtain ⟨x, -, f, hf, -⟩ := hj.exists_eq_K_mul_raisePower hφ hj' hP hw h0
        exact hA hf
    have h2 := mul_mem h1 (hK (Uq.rootSum G.weightDatum (G.cartan.wordWeight w m)))
    rwa [raisePower, map_nsmul, map_nsmul, mul_assoc, K_mul_K, neg_add_cancel, K_zero,
      mul_one] at h2
  · rw [← Subalgebra.toSubmodule.le_iff_le, ← Uq.span_specF_powers G.isFiniteType hw hq.one_lt
      hq.odd hq.coprime hζ G.weightDatum (injective_rootSum_weightDatum G), Submodule.span_le]
    rintro _ ⟨n, hn, rfl⟩
    choose m hm using hn
    obtain rfl : n = orderOf q • m := funext hm
    show lowerPower G q w m ∈ A
    by_cases h0 : m = 0
    · simp [h0, lowerPower, Uq.specF, Uq.specE]
    · obtain ⟨x, -, f, hf, -⟩ := hj.exists_eq_K_mul_lowerPower hφ hj' hP hw h0
      exact hA hf
  · exact Algebra.adjoin_le (Set.range_subset_iff.2 hK)
  · exact Set.union_subset (Set.range_subset_iff.2 fun f => (hj.mem f).1)
      (Set.range_subset_iff.2 fun x =>
        (le_sup_right : _ ≤ powerPart G q) (Algebra.subset_adjoin ⟨x, rfl⟩))

end StatementNotions.GenusOne
