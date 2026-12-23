import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.TrivialTorsor
import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Existence.Representations.TrivialSums
import Canon.Lemmas.SatakeTheory.Existence.SpectralSpace.Proofs.TrivialClasses
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.StructureClasses
import Canon.Lemmas.SatakeTheory.Unique.Generation.Proofs.CobarLimits
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedPowers
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Sums

/-!
# Representations over one label at the trivial bundles

A representation gives a sheaf over one label on the spaces of bundles.  At the trivial bundles only
its vector space matters, so there the sheaf is a sum of copies of the structure sheaf.

## Main results

* `SatakeTheory.exists_iso_restrict_trivialRep`: comparison with the trivial representation.
* `SatakeTheory.exists_iso_restrict_unit`: the trivial line.
* `SatakeTheory.exists_isFiberSum_restrict`: representations as sums of structure sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  DerivedGeometry.Prestack LanglandsSpectral.LineBundleMaps DerivedGeometry.TrivialTorsors
  InfinityCat.mappingFibration
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

variable (X) in
/-- The structure sheaves on tuples are structure sheaves. -/
theorem isStructureSheaf_unitTuples [CharZero k] (Y : FactorisationOperad.{u + 1}) :
    IsStructureSheaf (ω := operationTuples.toOperation X) (a := operationTuples.toAlgebras X)
      ((unitTuples X).app (op ⦋0⦌) (nerveEquiv.symm Y)) :=
  have := innerFibration_moduleFamilyProj k
  CatTransfer.areNaturallyEquivalentOver_rfl _

variable {W : Prestack k} {π : point k ⟶ W} {f : spectralSpace X W ⟶ representationPoints X W}

/-- Restriction to the trivial bundles, in two steps. -/
theorem restrictToTuples_trivialBundles : restrictToTuples (trivialBundles π f) =
    restrictToClasses f ≫ sheafFamily.pullback (spectralSpace.ofPoint X π)
      (spectralSpace.ofPoint_toOperation π) (spectralSpace.ofPoint_toAlgebras π) :=
  (LanglandsTheory.sheafFamily_pullback_comp rfl _ _ _ _ _ _).symm

variable [CharZero k] [IsSeparated X.hom] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {η : classifyingPoints k H ⟶ W.obj} (hη : IsClassifyingStack k H η)
  (hf : pairsEnd (partι (operationIncidence X) (tightIncidences X)) (spectralSpace X W) ≫
    (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)

include hη hf

/-- **At the trivial bundles** the object of a representation is that of the trivial representation
on its vector space. -/
theorem exists_iso_restrict_trivialRep (hπ : ForgetsAction η π) {V : FDComod.{u, u} k H}
    {O O' : (representationFamily X W) _⦋0⦌}
    (hO : IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) O)
    (hO' : IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule (FDComod.trivialRep H V.carrier)) O') :
    ∃ e : hoObj ((restrictToTuples (trivialBundles π f)).app _ O') ≅
        hoObj ((restrictToTuples (trivialBundles π f)).app _ O),
      (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) e.hom := by
  have := (isCoCartesianFibration_tupleFamily X).1
  obtain ⟨c, hc, -⟩ := exists_isRepresentationClass hη
  rw [restrictToTuples_trivialBundles]
  have h := isGivenAtLabels_restrictToClasses (isEquivalence_toAnimated k) hη.2.1.2.1 hf hO
  have h' := isGivenAtLabels_restrictToClasses (isEquivalence_toAnimated k) hη.2.1.2.1 hf hO'
  let t := sheafFamily.pullback (spectralSpace.ofPoint X π) (spectralSpace.ofPoint_toOperation π)
    (spectralSpace.ofPoint_toAlgebras π)
  have ht {O : (sheafFamily (spectralSpace.toOperation X W) (spectralSpace.toAlgebras X W)) _⦋0⦌}
      (h : O.1 = wholeVertex 0) : t.app _ O ∈ (fibre (tupleFamily.proj X)
        (nerveEquiv.symm (steps.{u + 1} 1)) : Subcomplex _).obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 h
  refine exists_iso_of_colourClass (leftFibrations_lift_operationTuples X)
    (x := ⟨_, ht h'.choose⟩) (y := ⟨_, ht h.choose⟩) fun i => ?_
  obtain rfl : i = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  exact (colourClass_ofPoint π hη (hc _) h' rfl).trans
    ((congrArg _ (hπ V _ _ (hc _) (hc _)).symm).trans (colourClass_ofPoint π hη (hc _) h rfl).symm)

/-- **At the trivial bundles** the object of the trivial line is the structure sheaf. -/
theorem exists_iso_restrict_unit {O : (representationFamily X W) _⦋0⦌}
    (hO : IsGivenByRepresentation X η 0
      (PowerRepresentation.ofComodule (𝟙_ (FDComod.{u, u} k H))) O) :
    ∃ e : (nerveHoFunctor (unitTuples X)).obj (steps 1) ≅
        hoObj ((restrictToTuples (trivialBundles π f)).app _ O),
      (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) e.hom := by
  have := (isCoCartesianFibration_tupleFamily X).1
  rw [restrictToTuples_trivialBundles]
  have h := isGivenAtLabels_restrictToClasses (isEquivalence_toAnimated k) hη.2.1.2.1 hf hO
  have hs := (h.isStructureSheaf hη (Module.finrank_self k) fun _ _ => rfl).pullback
    (g := dgPointsOverMap (spectralSpace.ofPoint X π) (spectralSpace.ofPoint_toAlgebras π))
    (dgPointsOverMap_operation (spectralSpace.ofPoint_toOperation π)
      (spectralSpace.ofPoint_toAlgebras π)) (pullback.lift_snd _ _ _)
  let T : Subcomplex _ := fibre (tupleFamily.proj X) (nerveEquiv.symm (steps.{u + 1} 1))
  have h₁ : (unitTuples X).app (op ⦋0⦌) (nerveEquiv.symm (steps.{u + 1} 1)) ∈ T.obj (op ⦋0⦌) :=
    (vertex_mem_fibre_iff _ _ _).2 rfl
  have h₂ : (sheafFamily.pullback (spectralSpace.ofPoint X π) (spectralSpace.ofPoint_toOperation π)
      (spectralSpace.ofPoint_toAlgebras π)).app _ ((restrictToClasses f).app _ O) ∈
        T.obj (op ⦋0⦌) := (vertex_mem_fibre_iff _ _ _).2 h.choose
  refine exists_iso_of_colourClass (leftFibrations_lift_operationTuples X)
    (x := ⟨_, h₁⟩) (y := ⟨_, h₂⟩) fun i => ?_
  have e₁ := IsStructureSheaf.colourClass_eq (leftFibrations_lift_operationTuples X)
    (x := ⟨_, h₁⟩) (isStructureSheaf_unitTuples X _) i
  have e₂ := IsStructureSheaf.colourClass_eq (leftFibrations_lift_operationTuples X)
    (x := ⟨_, h₂⟩) hs i
  exact e₁.trans e₂.symm

variable [Algebra.FiniteType k H]
  {G : (sections k H : SSet.{u + 1}) ⟶ (Prestack.QCohTensor W : SSet.{u + 1})}
  (hG : G ≫ Prestack.qcohProj W = sectionsProj k H)
  (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG))
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (Prestack.qcohProj W)
    (ComoduleTuple.toSections k H ≫ G))
  (hE : ∀ V : FDComod.{u, u} k H, IsRepresentationSheaf (powerClassifyingMap η 1)
    (PowerRepresentation.ofComodule V) ((Prestack.underlyingPullback
      (ObjectProperty.homMk (LanglandsTheory.powerEval W 1 0))).app _ (sheafOfRep hg.1 V)))

include hG hGe hE

/-- **At the trivial bundles** the object of a representation is a finite sum of copies of the
structure sheaf. -/
theorem exists_isFiberSum_restrict (hπ : ForgetsAction η π) (V : FDComod.{u, u} k H) :
    ∃ (J : Type u) (_ : Finite J) (i : J → ((nerveHoFunctor (unitTuples X)).obj (steps 1) ⟶
        (mapHo (restrictToTuples (trivialBundles π f))).obj
          ((representationFunctor X hg).toFunctor.obj V))),
      (∀ j, (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) (i j)) ∧
        IsFiberSum (indexFunctor (tupleFamily.proj X)) (steps 1) i ∧
          (Nonempty (V ≅ 𝟙_ (FDComod.{u, u} k H)) → Nonempty J) := by
  have := (isCoCartesianFibration_representationFamily X W).1
  have := (isCoCartesianFibration_tupleFamily X).1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  let R := representationFunctor X hg
  let Q := indexFunctor (tupleFamily.proj X)
  let L := mapHo (restrictToTuples (trivialBundles π f))
  choose O hO hO' using fun V => exists_isGivenBy_representationFunctor X hg V (hE V)
  let T := FDComod.trivialRep (k := k) H V.carrier
  let b := Module.Basis.ofVectorSpace k V.carrier
  have hfin : Finite (Module.Basis.ofVectorSpaceIndex k V.carrier) := Module.Finite.finite_basis b
  have := preservesFiniteCoproducts_representationFunctor X hG hGe hg
  let m l : R.toFunctor.obj (𝟙_ _) ⟶ R.toFunctor.obj T :=
    R.toFunctor.map (FDComod.toTrivialRep H (b l))
  have hs := isFiberSum_map_of_preservesValuesAndColimits
    (preservesValuesAndColimits_restrictToTuples (trivialBundles π f))
    (isCocomplete_fibre_sheafFamily (leftFibrations_representationPoints X W)) (R.obj_toFunctor T)
    (κ := m) (fun l => R.isHomLift_map _)
    (isFiberSum_of_preservesFiniteCoproducts (F := R.toFiber) _ (FDComod.isColimitTrivialRep H b))
  obtain ⟨u, hu⟩ : ∃ u : (nerveHoFunctor (unitTuples X)).obj (steps 1) ≅
      L.obj (R.toFunctor.obj (𝟙_ _)), Q.IsHomLift (𝟙 (steps 1)) u.hom := by
    rw [hO (𝟙_ _)]
    exact exists_iso_restrict_unit hη hf (hO' _)
  obtain ⟨v, hv⟩ : ∃ v : L.obj (R.toFunctor.obj T) ≅ L.obj (R.toFunctor.obj V),
      Q.IsHomLift (𝟙 (steps 1)) v.hom := by
    rw [hO T, hO V]
    exact exists_iso_restrict_trivialRep hη hf hπ (hO' V) (hO' T)
  refine ⟨_, hfin, fun l => u.hom ≫ L.map (m l) ≫ v.hom, fun l => ?_, hs.of_iso (fun _ => u.symm) v
    (fun _ => ?_) hv fun l => u.inv_hom_id_assoc _, fun ⟨i⟩ => ?_⟩
  · have : (L ⋙ Q).IsHomLift (𝟙 (steps 1)) (m l) := by
      rw [mapHo_restrictToTuples_comp]
      exact R.isHomLift_map _
    have := isHomLift_map_of_comp L Q (𝟙 (steps 1)) (m l)
    simpa using (inferInstance : Q.IsHomLift (𝟙 (steps 1) ≫ 𝟙 (steps 1) ≫ 𝟙 (steps 1))
      (u.hom ≫ L.map (m l) ≫ v.hom))
  · exact (inferInstance : Q.IsHomLift (𝟙 (steps 1)) u.inv)
  · have : Nontrivial V.carrier := (FDComod.linearEquivOfIso i).toEquiv.nontrivial
    exact b.index_nonempty

end SatakeTheory

end
