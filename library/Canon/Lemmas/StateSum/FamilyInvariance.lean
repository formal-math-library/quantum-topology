/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.StateSum.Assembly
import Canon.Lemmas.StateSum.TwoThree
import Canon.Lemmas.StateSum.OneFour
import Canon.Lemmas.StateSum.IsoEquivalence
import Canon.Lemmas.StateSum.SphericalHypotheses
import Canon.Lemmas.StateSum.PivotalSwap
import Canon.Lemmas.StateSum.SphericalTraceDual
import Canon.Lemmas.StateSum.InvariantBridge
import Canon.Lemmas.TensorCat.SemisimpleSpherical

/-!
# Invariance of the state sum of a complete family of simple objects

For a finite semisimple spherical category of non-zero dimension, the state sums
`StateSum.familyInvariant` of two oriented singular 3-manifolds related by an
orientation-preserving piecewise-linear homeomorphism are equal, for any two families of pairwise
non-isomorphic simple objects that contain a copy of every simple object.

The state sum is rewritten as a sum of products of traces of composites of four morphisms, in
any dual bases of the trace pairing (`familyInvariant_eq_combSum`).  In this form it does not
depend on the family of simple objects (`categoryLabelModel_equivalence`), nor on the orders of
the simplices (`categoryLabelModel_swapData`, `LabelModel.combSum_map`), and the two identities
between the tetrahedron weights (`categoryLabelModel_isTwoThree`,
`categoryLabelModel_isOneFour`) give its invariance under the two elementary flips, into which
every stellar move decomposes (`LabelModel.normalized_combSum_eq_of_orientedPLHomeomorphic`).

On an oriented singular manifold the state sum `StateSum.invariant` of a set of simple objects
that contains exactly one object of every isomorphism class is the state sum of that family, so
the same holds for it (`invariant_eq_of_orientedPLHomeomorphic`).
-/

open CategoryTheory MonoidalCategory PreAbstractSimplicialComplex

universe u v w w' u₁ v₁

namespace StateSum

/-- For a finite semisimple spherical category of non-zero dimension, the state sums of two
oriented singular 3-manifolds related by an orientation-preserving piecewise-linear
homeomorphism are equal, whatever the orders of their simplices and the two complete families
of pairwise non-isomorphic simple objects used as labels. -/
theorem familyInvariant_eq_of_orientedPLHomeomorphic {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [∀ X Y : C, Module.Finite k (X ⟶ Y)] (hC : IsFiniteSemisimpleSpherical k C)
    {J J' : Type v} (S : J → C) (S' : J' → C)
    (hS : ∀ j, IsSimpleObject k (S j)) (hSinj : ∀ i j, Nonempty (S i ≅ S j) → i = j)
    (hSall : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S j))
    (hS' : ∀ j, IsSimpleObject k (S' j)) (hS'inj : ∀ i j, Nonempty (S' i ≅ S' j) → i = j)
    (hS'all : ∀ X : C, IsSimpleObject k X → ∃ j, Nonempty (X ≅ S' j))
    (hK : PivotalCategoryB.categoryDim k S ≠ 0)
    {V : Type w} {W : Type w'} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
    (M : PreAbstractSimplicialComplex V) [M.IsOrdered] (P : Set (Fin 4 → V))
    (N : PreAbstractSimplicialComplex W) [N.IsOrdered] (Q : Set (Fin 4 → W))
    (hM : M.IsSingularManifold) (hP : M.IsOrientation P)
    (hN : N.IsSingularManifold) (hQ : N.IsOrientation Q)
    (h : IsPLInvariant.OrientedPLHomeomorphic M P N Q) :
    familyInvariant k S M P = familyInvariant k S' N Q := by
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.1.1.algebraMap_bijective
  have : IsSpherical C := hC.1.1.toIsSpherical
  have hnd : IsNonDegenerate C := hC.1.2.1
  have : Finite J := hC.finite hS hSinj
  have : Finite J' := hC.finite hS' hS'inj
  let _ : Fintype J := Fintype.ofFinite J
  have hSplit : IsSplittingFamily k S := hC.1.isSplittingFamily hS hSinj hSall
  obtain ⟨n, B, B', hB⟩ := exists_isDualPair_scalarTraceForm k hunit hnd S
  obtain ⟨n', B₁, B₁', hB₁⟩ := exists_isDualPair_scalarTraceForm k hunit hnd S'
  obtain ⟨e, he⟩ := exists_equiv_of_complete hS hSinj hSall hS' hS'inj hS'all
  obtain ⟨star, hstar⟩ := exists_equiv_rightDual hS hSinj hSall
  have hcyc : ∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ X),
      scalarTraceForm k X (f ≫ g) = scalarTraceForm k Y (g ≫ f) :=
    fun _ _ f g => scalarTraceForm_comp_comm k f g
  have D := categoryLabelModel_swapData hcyc S star
    (fun j => traceDualOfIso k (hstar j).some) B B' hB
  set 𝓜 := categoryLabelModel (scalarTraceForm k) S B B' hB with h𝓜
  have hdim : PivotalCategoryB.categoryDim k S = ∑ j, 𝓜.d j ^ 2 := by
    unfold PivotalCategoryB.categoryDim
    rw [finsum_eq_sum_of_fintype]
    exact Finset.sum_congr rfl fun j _ => by
      rw [h𝓜]
      exact congrArg (· ^ 2) (scalarTraceForm_id k hunit (S j)).symm
  have h23 : IsTwoThree 𝓜.d 𝓜.gp := categoryLabelModel_isTwoThree _ hSplit B B' hB
  have h14 : IsOneFour 𝓜.d 𝓜.gp 𝓜.gn :=
    categoryLabelModel_isOneFour _ S B B' hSplit.exists_smul_id_eq hB
      (fun j => by
        rw [scalarTraceForm_id k hunit]
        exact scalarDim_ne_zero_of_isSimpleObject k hunit hnd (hS j))
      (sum_scalarTraceForm_id_mul_finrank k hunit hSplit)
      (fun p r => sum_tr_id_smul_sum_comp _ hSplit (S p ⊗ S r) (fun q => B p q r)
        (fun q => B' p q r) (fun q => hB p q r))
  rw [familyInvariant_eq_combSum k S B B' hB hunit hM hP,
    familyInvariant_eq_combSum k S' B₁ B₁' hB₁ hunit hN hQ,
    LabelModel.combSum_eq_of_equivalence _ _
      (categoryLabelModel_equivalence hcyc S S' e (fun j => (he j).some) B B' hB B₁ B₁' hB₁)
      hN hQ,
    categoryDim_eq_of_equiv k e he, hdim]
  exact LabelModel.normalized_combSum_eq_of_orientedPLHomeomorphic 𝓜 D (hdim ▸ hK) h23 h14
    hM hP hN hQ h

/-- For a finite semisimple spherical category of non-zero dimension, the state sums of two
oriented singular 3-manifolds related by an orientation-preserving piecewise-linear
homeomorphism are equal, whatever the orders of their simplices and the two systems of simple
objects used as labels. -/
theorem invariant_eq_of_orientedPLHomeomorphic {k : Type u} [Field k] {C : Type u₁}
    [Category.{v₁} C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]
    [Preadditive C] [Linear k C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsAdditiveSpherical k C] (hC : IsFiniteSemisimpleSpherical k C)
    (J J' : Set {X : C // IsSimpleObject k X})
    (hJ : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J ∧ Nonempty (X ≅ (a : C)))
    (hJ' : ∀ X : C, IsSimpleObject k X →
      ∃! a : {X : C // IsSimpleObject k X}, a ∈ J' ∧ Nonempty (X ≅ (a : C)))
    (hK : IsAdditiveSpherical.categoryDim k C ≠ 0)
    {V : Type w} {W : Type w'} [LT V] [DecidableEq V] [LT W] [DecidableEq W]
    (M : PreAbstractSimplicialComplex V) [M.IsOrdered] (P : Set (Fin 4 → V))
    (N : PreAbstractSimplicialComplex W) [N.IsOrdered] (Q : Set (Fin 4 → W))
    (hM : M.IsSingularManifold) (hP : M.IsOrientation P)
    (hN : N.IsSingularManifold) (hQ : N.IsOrientation Q)
    (h : IsPLInvariant.OrientedPLHomeomorphic M P N Q) :
    invariant k J M P = invariant k J' N Q := by
  have : ∀ X Y : C, Module.Finite k (X ⟶ Y) := fun X Y => IsAdditiveSpherical.finite_hom X Y
  have key : ∀ (I : Set {X : C // IsSimpleObject k X}),
      (∀ X : C, IsSimpleObject k X →
        ∃! a : {X : C // IsSimpleObject k X}, a ∈ I ∧ Nonempty (X ≅ (a : C))) →
      (∀ j : I, IsSimpleObject k ((j : {X : C // IsSimpleObject k X}) : C)) ∧
      (∀ i j : I, Nonempty (((i : {X : C // IsSimpleObject k X}) : C) ≅
        ((j : {X : C // IsSimpleObject k X}) : C)) → i = j) ∧
      ∀ X : C, IsSimpleObject k X →
        ∃ j : I, Nonempty (X ≅ ((j : {X : C // IsSimpleObject k X}) : C)) := by
    intro I hI
    refine ⟨fun j => j.1.2, fun i j hij => ?_, fun X hX => ?_⟩
    · obtain ⟨a, -, ha⟩ := hI _ i.1.2
      exact Subtype.ext ((ha i.1 ⟨i.2, ⟨Iso.refl _⟩⟩).trans (ha j.1 ⟨j.2, hij⟩).symm)
    · obtain ⟨a, ⟨haI, ha⟩, -⟩ := hI X hX
      exact ⟨⟨a, haI⟩, ha⟩
  obtain ⟨hS, hSinj, hSall⟩ := key J hJ
  obtain ⟨hS', hS'inj, hS'all⟩ := key J' hJ'
  rw [IsAdditiveSpherical.categoryDim_eq_of_existsUnique J hJ] at hK
  rw [invariant_eq_familyInvariant k J hJ hM hP, invariant_eq_familyInvariant k J' hJ' hN hQ]
  exact familyInvariant_eq_of_orientedPLHomeomorphic hC _ _ hS hSinj hSall hS' hS'inj hS'all hK
    M P N Q hM hP hN hQ h

end StateSum
