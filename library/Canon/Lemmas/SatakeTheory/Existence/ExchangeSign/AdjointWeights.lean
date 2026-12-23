import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Structure.Frame
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.Dominance
import Canon.Lemmas.ClassicalLanglands.Schubert.Bridge.RootDatum
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BorelTorusStructure

/-!
# The values of a cocharacter on the weights of the Lie algebra

The Lie algebra of a connected reductive group has a basis of weight vectors.  Since the opposite of
a root is a root, the values of a cocharacter at these weights have sum zero, and half the sum of
their squares has the parity of its value at the sum of the positive roots.

## Main results

* `SatakeTheory.exists_basis_weightSpace_adjointComodule`
-/

noncomputable section

universe u

open ClassicalLanglands HopfAlgebra

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {Λ : Type u} [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ]

/-- **A basis of the Lie algebra of weight vectors**, at whose weights the values of a cocharacter
have sum zero and half the sum of their squares has the parity of its value at `2ρ`. -/
theorem exists_basis_weightSpace_adjointComodule (hH : IsReductive k H) (T : BorelTorus k H Λ)
    (l : Λ →+ ℤ) :
    ∃ (d : ℕ) (b : Module.Basis (Fin d) k (adjointComodule k H)) (χ : Fin d → Λ) (m : ℤ),
      (∀ i, b i ∈ FDComod.weightSpace T.torus (adjointComodule k H) (χ i)) ∧ ∑ i, l (χ i) = 0 ∧
        ∑ i, l (χ i) ^ 2 = 2 * m ∧ (2 : ℤ) ∣ m - l T.twoRho := by
  classical
  obtain ⟨ι, _, D, b, F, -, -, -, _, -, -, -, -, -, hpos⟩ := T.exists_cellDatum hH
  have := Fintype.ofFinite ι
  have : Module.Finite k (PointDerivation k H) := (adjointComodule k H).isFinite
  have : Module.Finite k (Λ →+ k) :=
    Module.Finite.of_injective (torusLieHom T.torus)
      (torusLieHom_injective T.torus T.torus_surjective)
  let bt := Module.finBasis k (Λ →+ k)
  let bg : Module.Basis _ k (PointDerivation k H) := (bt.prod (Pi.basisFun k ι)).map
    (LinearEquiv.ofBijective _ F.bijective_coprod)
  let w : Fin (Module.finrank k (Λ →+ k)) ⊕ ι → Λ := Sum.elim 0 D.P.root
  have hw : ∀ s, bg s ∈ FDComod.weightSpace T.torus (adjointComodule k H) (w s) := by
    rintro (s | i)
    · rw [show bg (Sum.inl s) = torusLieHom T.torus (bt s) by simp [bg, Module.Basis.prod_apply]]
      exact RootDecomposition.torusLieHom_mem_weightSpace _
    · rw [show bg (Sum.inr i) = F.rootVec i by simp [bg, Module.Basis.prod_apply]]
      exact F.rootVec_mem_weightSpace i
  let e := Fintype.equivFin (Fin (Module.finrank k (Λ →+ k)) ⊕ ι)
  have hsum : ∀ g : Λ → ℤ, g 0 = 0 → (∑ i, g (w (e.symm i)) = ∑ i, g (D.P.root i)) := fun g hg => by
    rw [Equiv.sum_comp e.symm fun s => g (w s), Fintype.sum_sum_type]
    simp [w, hg]
  let _ := D.P.indexNeg
  have hsplit : ∀ g : Λ → ℤ, ∑ i, g (D.P.root i) =
      ∑ i with b.IsPos i, (g (D.P.root i) + g (-D.P.root i)) := fun g => by
    rw [← Finset.sum_filter_add_sum_filter_not _ fun i => b.IsPos i, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_bij' (fun i _ => -i) (fun i _ => -i) (fun i hi => ?_) (fun i hi => ?_)
      (fun i _ => neg_neg i) (fun i _ => neg_neg i) fun i _ => ?_
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (RootPairing.Base.IsPos.neg_iff_not b i).2 (Finset.mem_filter.1 hi).2⟩
    · refine Finset.mem_filter.2 ⟨Finset.mem_univ _, fun h => ?_⟩
      exact (RootPairing.Base.IsPos.neg_iff_not b i).1 h (Finset.mem_filter.1 hi).2
    · rw [RootPairing.indexNeg_neg, RootPairing.root_reflectionPerm,
        RootPairing.reflection_apply_self, neg_neg]
  refine ⟨_, bg.reindex e, fun i => w (e.symm i), ∑ i with b.IsPos i, l (D.P.root i) ^ 2,
    fun i => (congrArg (· ∈ _) (bg.reindex_apply e i)).mpr (hw _), ?_, ?_, ?_⟩
  · rw [hsum l (map_zero l), hsplit l]
    exact Finset.sum_eq_zero fun i _ => by rw [map_neg, add_neg_cancel]
  · rw [hsum (fun x => l x ^ 2) (by simp), hsplit fun x => l x ^ 2, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_neg]; ring
  · rw [BorelTorus.twoRho_eq hpos, finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite _), map_sum,
      show (Set.toFinite {i | b.IsPos i}).toFinset = Finset.univ.filter fun i => b.IsPos i by
        ext; simp, ← Finset.sum_sub_distrib]
    refine Finset.dvd_sum fun i _ => ?_
    rw [pow_two, ← mul_sub_one]
    exact (Int.even_mul_pred_self _).two_dvd

end SatakeTheory
