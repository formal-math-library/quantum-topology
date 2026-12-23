import Canon.Other.Proofs.Lemmas.Category.GradedModule.Projective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Commutes
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Action.Induction
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.StandardVectorMap
import Canon.Other.Proofs.Lemmas.QuantumGroup.StandardVectorAdjoint

/-!
# Restriction along a black strand on projectives

Let `E` be restriction along the addition of a black strand of colour `i` at the far right of
content `ν`, shifted by `d i * (1 - c)` for the weight `c` of `i` at `ν`. If `E` has a right
adjoint that preserves epimorphisms, it carries projectives to projectives, and on their classes
it is the action of `E i`.

## Main statements

* `Canon.TensorProductAlgebra.eulerSeries_appendBlack`: the Euler form turns a last strand into
  `E i`.
* `Canon.TensorProductAlgebra.exists_projective_of_restriction`: the theorem.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

open CategoryTheory Stendhal GradedProjective GradedLeftModule QuantumGroup
open QuantumGroup.HighestWeightTensor (standardVector strandWeight quasiRTwistedForm)
open Stendhal.Components (loopIndex)
open scoped Classical RatFunc

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ)

/-- The weight right of a triple is that of its content. -/
lemma strandWeight_val {ν : I →₀ ℕ} (w : Triple ν ℓ) (i : I) :
    strandWeight D lam w.1 i = loopIndex D lam ν i := by
  have hr : HighestWeightTensor.redStrands w.1 = ℓ := by
    rw [← redCount_eq_redStrands]; exact w.redCount_eq
  rw [strandWeight, hr, loopIndex]
  congr 1
  · rw [Finset.sum_range]
    exact Finset.sum_congr rfl fun m _ => by simp [HighestWeightTensor.factorValue]
  · rw [← Multiset.sum_coe, ← Multiset.map_coe, w.2, Multiset.map_add, Multiset.sum_add,
      Multiset.map_map, Multiset.map_replicate, Multiset.sum_replicate, Option.elim_none,
      smul_zero, add_zero, Finsupp.sum, Finset.sum_multiset_map_count,
      Finsupp.toFinset_toMultiset]
    exact Finset.sum_congr rfl fun b _ => by simp [Finsupp.count_toMultiset]

variable {P lam} {η : K0 P lam →ₗ[LaurentPolynomial ℤ] HighestWeightTensor D lam}
  (hη : ∀ (ν : I →₀ ℕ) (w : Triple ν ℓ),
    η (K0.of P lam (projective P lam w)) = standardVector D lam w.val)

include hη in
/-- Such a map sends every list of strands to its standard vector. -/
lemma map_classOfList_of_triples (l : List (Option I)) :
    η (classOfList P lam l) = standardVector D lam l := by
  by_cases h : redCount l = ℓ
  · obtain ⟨ν, w, rfl⟩ := exists_triple_val.2 h
    rw [classOfList_val, hη]
  · rw [classOfList_of_redCount_ne P lam h, map_zero, HighestWeightTensor.standardVector_eq_zero]
    rwa [← redCount_eq_redStrands]

include hη in
/-- Against a triple with one more strand of colour `i` the Euler form is `E i`. -/
theorem eulerSeries_appendBlack (i : I) {μ : I →₀ ℕ} (w : Triple μ ℓ) (y : K0 P lam) :
    eulerSeries P lam (K0.of P lam (projective P lam (w.appendBlack i))) y =
      (((((qVar ^ D.d i) ^ (loopIndex D lam μ i - 1) : (RatFunc ℚ)ˣ) : RatFunc ℚ) *
        quasiRTwistedForm D lam (standardVector D lam w.1)
          ((E i : QuantumGroup D.rootLattice qVar) • η y) : RatFunc ℚ) : LaurentSeries ℚ) := by
  rw [eulerSeries_eq_of_map P lam (map_classOfList_of_triples hη), hη,
    show (w.appendBlack i).1 = w.1 ++ [some i] from rfl,
    HighestWeightTensor.standardVector_append_some,
    HighestWeightTensor.quasiRTwistedForm_F_smul_standardVector, strandWeight_val]

include hη in
/-- `E i` of a class pairs to zero with the triples of another content than one strand less. -/
lemma quasiRTwistedForm_E_smul_map_eq_zero (i : I) {μ ν : I →₀ ℕ} (w : Triple μ ℓ)
    (Y : GradedProjective (degreePiece P lam ν)) (h : μ + Finsupp.single i 1 ≠ ν) :
    quasiRTwistedForm D lam (standardVector D lam w.1)
      ((E i : QuantumGroup D.rootLattice qVar) • η (K0.of P lam Y)) = 0 := by
  have h0 := eulerSeries_appendBlack hη i w (K0.of P lam Y)
  rw [eulerSeries_of_ne P lam h, eq_comm, map_eq_zero] at h0
  exact (mul_eq_zero.1 h0).resolve_left (Units.ne_zero _)

/-- If `Z` is the shifted restriction of `Y`, maps into `Z` are maps into the shift of `Y`. -/
lemma eulerSeries_eq_of_iso_restrict {ν : I →₀ ℕ} {i : I} {s : ℤ} (w : Triple ν ℓ)
    {Y : GradedProjective (degreePiece P lam (ν + Finsupp.single i 1))}
    {Z : GradedProjective (degreePiece P lam ν)}
    (e : Z.toGradedModule (isInternal_quotient_degreePiece P lam ν) ≅
      (restrict (fun _ _ h => addStrand_mem_degreePiece ν P lam i h)
        (Y.toGradedModule (isInternal_quotient_degreePiece P lam _))).shiftBy s) :
    eulerSeries P lam (K0.of P lam (projective P lam w)) (K0.of P lam Z) =
      eulerSeries P lam (K0.of P lam (projective P lam (w.appendBlack i)))
        ((LaurentPolynomial.T s : LaurentPolynomial ℤ) • K0.of P lam Y) := by
  rw [K0.of_T_smul, eulerSeries_of, eulerSeries_of, ← inducedObj_projective]
  ext d
  simp only [HahnSeries.map_coeff, GradedProjective.coeff_homRank]
  exact congrArg _ (congrArg Nat.cast
    (((GradedProjective.shift d).obj (projective P lam w)).homEquivIntoRestrict
      (isInternal_quotient_degreePiece P lam ν) (addStrand ν P lam i)
      (fun _ _ hb => addStrand_mem_degreePiece ν P lam i hb)
      (isInternal_quotient_degreePiece P lam _) e).finrank_eq)

include hη in
/-- Restriction along the addition of a black strand, shifted, carries the module of a projective
to that of a projective whose class is `E i` of the first. -/
theorem exists_projective_of_restriction (ν : I →₀ ℕ) (i : I) (s : ℤ)
    (hs : s = D.d i * (1 - loopIndex D lam ν i))
    {E' : (finiteDimensional.{max u v}
        (degreePiece P lam (ν + Finsupp.single i 1))).FullSubcategory ⥤
      (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory}
    (e : E' ≅ finiteRestrictFunctor (addStrand ν P lam i)
      (fun _ _ h => addStrand_mem_degreePiece ν P lam i h) ⋙ finiteShiftFunctor s)
    {R : (finiteDimensional.{max u v} (degreePiece P lam ν)).FullSubcategory ⥤
      (finiteDimensional.{max u v} (degreePiece P lam (ν + Finsupp.single i 1))).FullSubcategory}
    (adj : E' ⊣ R) [R.PreservesEpimorphisms]
    (Y : GradedProjective (degreePiece P lam (ν + Finsupp.single i 1)))
    (hY : finiteDimensional (degreePiece P lam (ν + Finsupp.single i 1))
      (Y.toGradedModule (isInternal_quotient_degreePiece P lam _))) :
    ∃ Z : GradedProjective (degreePiece P lam ν),
      Nonempty ((E'.obj ⟨Y.toGradedModule (isInternal_quotient_degreePiece P lam _), hY⟩).obj ≅
        Z.toGradedModule (isInternal_quotient_degreePiece P lam ν)) ∧
      η (K0.of P lam Z) = (E i : QuantumGroup D.rootLattice qVar) • η (K0.of P lam Y) := by
  have : Projective
      (E'.obj ⟨Y.toGradedModule (isInternal_quotient_degreePiece P lam _), hY⟩) :=
    adj.map_projective _ (projective_toGradedModule Y _ hY)
  obtain ⟨Z, ⟨g⟩⟩ := exists_iso_toGradedModule_of_projective
    (isInternal_quotient_degreePiece P lam ν)
    (E'.obj ⟨Y.toGradedModule (isInternal_quotient_degreePiece P lam _), hY⟩)
  refine ⟨Z, ⟨g⟩, sub_eq_zero.1 (HighestWeightTensor.eq_zero_of_forall_standardVector_left
    fun l => ?_)⟩
  rw [map_sub, sub_eq_zero]
  by_cases hl : redCount l = ℓ
  swap
  · simp [HighestWeightTensor.standardVector_eq_zero lam
      (z := l) (by rwa [← redCount_eq_redStrands])]
  obtain ⟨μ, w, rfl⟩ := exists_triple_val.2 hl
  have hform := eulerSeries_eq_of_map P lam (map_classOfList_of_triples hη)
    (K0.of P lam (projective P lam w)) (K0.of P lam Z)
  rw [hη] at hform
  rcases eq_or_ne μ ν with rfl | hμ
  swap
  · rw [eulerSeries_of_ne P lam hμ, eq_comm, map_eq_zero] at hform
    rw [hform, quasiRTwistedForm_E_smul_map_eq_zero hη i w Y fun he =>
      hμ (add_right_cancel he)]
  have he := eulerSeries_eq_of_iso_restrict w (Y := Y) (Z := Z) (s := s)
    (g.symm ≪≫ (finiteDimensional _).ι.mapIso (e.app _))
  rw [hform, eulerSeries_appendBlack hη, η.map_smul, HighestWeightTensor.laurent_smul_def,
    smul_comm (E i : QuantumGroup D.rootLattice qVar), map_smul, smul_eq_mul] at he
  rw [RingHom.injective _ he, ← mul_assoc, integralLaurentHom_T, hs, zpow_mul, ← Units.val_mul,
    zpow_natCast, ← zpow_add, sub_add_sub_cancel', sub_self, zpow_zero, Units.val_one, one_mul]

end Canon.TensorProductAlgebra

end
