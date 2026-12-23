import Canon.Lemmas.SatakeTheory.Existence.Gluing.Proofs.OperationFibres
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.GivenAtLabels
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.SeparateFibres
import Canon.Lemmas.SatakeTheory.Existence.Steps.Proofs.SpectralKernel

/-!
# Representations that vanish at the trivial bundles

The spaces on which representations live agree with the tuples with a point of `W` for each class of
labels where any two labels agree or are disjoint.  There a morphism of sheaves vanishes when it
does at the trivial bundles, and morphisms of sheaves that vanish on all strata of labelled points
are nilpotent.  So over one operation the morphisms of sheaves on the spaces of representations that
vanish at the trivial bundles are nilpotent.

## Main definitions and results

* `SatakeTheory.representationPrestack`: the points over one operation.
* `SatakeTheory.isEquivalenceOnFibres_toRepresentations`: comparison with the points at labels.
* `SatakeTheory.isNilpotentClass_toRepresentations`: morphisms that vanish at the trivial bundles.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory SSet InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral
  ClassicalLanglands InfinityCat.mappingFibration SSet.ArrowRetraction
open LanglandsStatement.FactorisationOperation (labelMap labelMap_id colour Label)
open Limits (pullback pullback.fst pullback.snd)

noncomputable section

namespace SatakeTheory

open DerivedGeometry.Prestack LanglandsTheory.Kashiwara

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (ρ : FactorisationOperation.{u + 1})

variable (X W) in
/-- The points of the spaces of representations over one operation, as a prestack. -/
@[reducible] def representationPrestack : Prestack k :=
  operationPrestack (representationPoints.toOperation X W) (representationPoints.toAlgebras X W)
    (leftFibrations_representationPoints X W) ρ

variable (X W) in
/-- The labelled tuples under the points of the spaces of representations over one operation. -/
@[reducible]
def representationLabels : representationPrestack X W ρ ⟶ (classicalTuples X ρ).deRham :=
  operationPrestackMap (g := (representationPoints X W).hom) rfl rfl
    (leftFibrations_lift_operationTuples X) _ ρ ≫ (classicalTuplesIso X ρ).inv

variable (f : spectralSpace X W ⟶ representationPoints X W)

/-- The map to the spaces of representations, over one operation. -/
@[reducible] def toRepresentationPrestack : spectralPrestack X W ρ ⟶ representationPrestack X W ρ :=
  operationPrestackMap (left_toOperation f) (left_toAlgebras f) _ _ ρ

/-- The map to the spaces of representations keeps the tuples. -/
theorem toRepresentationPrestack_tuple :
    toRepresentationPrestack ρ f ≫ representationLabels X W ρ =
      spectralTuple X W ρ ≫ (classicalTuplesIso X ρ).inv :=
  (Category.assoc _ _ _).symm.trans (congrArg (· ≫ (classicalTuplesIso X ρ).inv)
    (operationPrestackMap_comp rfl rfl (left_toOperation f) (left_toAlgebras f) _ _ _ ρ (Over.w f)
      rfl rfl))

variable {ρ f}

/-- Tuples whose labels agree or are disjoint have one point for labels that meet. -/
theorem hasSeparatePoints_of_mem_locus {R : Setoid (Label ρ)} {b : (classicalTuples X ρ).obj}
    (hb : b ∈ (PointLabels.ofTuples X ρ).locus R R) : HasSeparatePoints X b.1 := by
  obtain ⟨e, he⟩ := b
  subst he
  intro i j h
  have key {P : TupleLabel X e → TupleLabel X e → Prop}
      (h : P (labelMap (eqToHom rfl) i) (labelMap (eqToHom rfl) j)) : P i j := by
    rwa [eqToHom_refl, labelMap_id, labelMap_id] at h
  by_contra hne
  exact h (key (P := fun i j => LiesOffGraphs (fun _ : PUnit.{1} => (e.2.down.1 i).left) (𝟙 _)
    (e.2.down.1 j).left) (hb.2 i j fun hR => hne (key
      (P := fun i j => e.2.down.1 i = e.2.down.1 j) (hb.1 i j hR))))

section

variable [IsSeparated X.hom] [Algebra ℚ k] (hT : InfinityCat.IsEquivalence (toAnimated k))
  (hW : PreservesFiniteProductsOfPoints W.obj)
  (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
include hT hW hf

/-- **The map to the spaces of representations** is an equivalence on the fibres over tuples with
one point for labels that meet. -/
theorem isEquivalenceOnFibres_toRepresentations :
    IsEquivalenceOnFibres
      {z | HasSeparatePoints X (OneLabel.tupleAt X ((fibreTuples X ρ).app _ z))}
      (toRepresentationPrestack ρ f) (representationLabels X W ρ) :=
  have := quasicategory_operationTuples X
  isEquivalenceOnFibres_operationPrestackMap rfl rfl (left_toOperation f) (left_toAlgebras f)
    (leftFibrations_lift_operationTuples X) (leftFibrations_representationPoints X W)
    (leftFibrations_lift_spectralSpace X W) (classicalTuplesIso X ρ) (Over.w f)
    (mappingFibration.leftFibrations_hom (MorphismProperty.pullback_snd
      (P := leftHornInclusions.rlp) W.obj.hom (operationTuples.toAlgebras X) W.property))
    (leftFibrations_spectralSpace X W) _
    fun _ => isWeakEquivalence_fibre_toRepresentations hT hW hf

/-- Where any two labels agree or are disjoint, the map to the spaces of representations is an
equivalence. -/
theorem isPointwiseEquivalence_toRepresentations (R : Setoid (Label ρ)) :
    IsPointwiseEquivalence (subprestack.change
      ((PointLabels.ofTuples X ρ).deRhamSet_locus_closed (R := R) (C := R))
        (representationLabels X W ρ) (toRepresentationPrestack ρ f)) :=
  ((isEquivalenceOnFibres_toRepresentations hT hW hf).part _).isPointwiseEquivalence fun y =>
    (congrArg (HasSeparatePoints X) (tupleAt_fibreTuples X ρ _)).mpr
      (hasSeparatePoints_of_mem_locus ((InfinityCat.vertex_mem_fullSubcomplex_iff y.1).1 y.2 :))

end

section

variable [CharZero k] [IsSmoothProjectiveCurve X.hom] (π : point k ⟶ W)
  (hπ : ∀ K : Prestack k, (sheafHomotopyMap (prod.lift (toPoint K ≫ π) (𝟙 K))).Faithful)
  (hW : PreservesFiniteProductsOfPoints W.obj)
  (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
include hπ hW hf

variable (ρ) in
/-- **Over one operation** the morphisms of sheaves on the spaces of representations that vanish at
the trivial bundles vanish where any two labels agree or are disjoint. -/
theorem kernelClass_toRepresentations_le :
    kernelClass (sheafHomotopyMap (spectralPrestack.ofPoint X π ρ ≫ toRepresentationPrestack ρ f)) ≤
      (PointLabels.ofTuples X ρ).strataClass (representationLabels X W ρ) := by
  intro M N φ hφ R
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  let x := PointLabels.ofTuples X ρ
  let t := representationLabels X W ρ
  let q := toRepresentationPrestack ρ f
  have hS := x.deRhamSet_locus_closed (R := R) (C := R)
  have hq : (sheafHomotopyMap (subprestack.change hS t q)).IsEquivalence :=
    (isPointwiseEquivalence_toRepresentations (isEquivalence_toAnimated k) hW
      hf R).isEquivalence_qcohHo_map
  let R' : Setoid {_j : Label ρ // (colour ρ).isHecke = true} := R.comap Subtype.val
  let x' := heckeTupleLabels X ρ
  let t' := spectralTuple X W ρ ≫ (classicalTuplesIso X ρ).inv
  have hS' := x'.deRhamSet_locus_closed (R := R') (C := R')
  have hj : ∀ z ∈ (Hom.points (q ≫ t)).app (op ⦋0⦌) ⁻¹' deRhamSet _ (x.locus R R),
      (Hom.points (𝟙 _)).app _ z ∈ (Hom.points t').app _ ⁻¹' deRhamSet _ (x'.locus R' R') := by
    rw [show t' = q ≫ t from (toRepresentationPrestack_tuple ρ f).symm]
    exact fun z hz => ⟨fun i j h => hz.1 i.1 j.1 h, fun i j h => hz.2 i.1 j.1 h⟩
  refine eq_zero_of_faithful (f := subprestack.change hS t q) inferInstance (map_map_eq_zero
    (a := subprestack.map (subprestack.preimage_closed hS' _) (𝟙 _) (subprestack.preimage_closed hS
      (q ≫ t)) hj) (b := subprestackMap _ (subprestack.preimage_closed hS' _) ≫ q) ?_ ?_)
  · rw [← Category.assoc, subprestack.map_ι, Category.comp_id, subprestack.change_ι]
  · rw [sheafHomotopyMap_comp]
    exact kernelClass_ofPoint_le π ρ hπ hW _ (map_map_eq_zero (Category.id_comp _) hφ) R'

variable (ρ) in
/-- **Over one operation** the morphisms of sheaves on the spaces of representations that vanish at
the trivial bundles are nilpotent. -/
theorem isNilpotentClass_toRepresentations : IsNilpotentClass (kernelClass
    (sheafHomotopyMap (spectralPrestack.ofPoint X π ρ ≫ toRepresentationPrestack ρ f))) :=
  ((PointLabels.ofTuples X ρ).isNilpotentClass_strataClass _).mono
    (kernelClass_toRepresentations_le ρ π hπ hW hf)

end

end SatakeTheory
