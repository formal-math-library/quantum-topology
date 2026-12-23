import Canon.Lemmas.SatakeTheory.Existence.Assembly.JoinedGenerators.Proofs.InducedPowers
import Canon.Lemmas.SatakeTheory.Existence.Haar.Proofs.SeparatePoints
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.OneLabelMiddle
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.PrestackMaps
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.TrivialAction

/-!
# The middle space over separate labels

Over an operation whose output has separate labels a point of the middle space is a chain with a
point of `W` for each label.  So tensoring with the exterior power of the regular representation of
an affine group is pullback along the trivial bundles, followed by its right adjoint.

## Main definitions and results

* `SatakeTheory.middleChain`, `SatakeTheory.middlePoint`: the chain and the point of the spectral space
  under a point of the middle space.
* `SatakeTheory.existsUnique_hom_middle`: the points are products.
* `SatakeTheory.trivialPairs`: the trivial bundles, with constant values.
* `SatakeTheory.isInducedClass_trivialPairs`: exterior powers of the regular representation.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsStatement ClassicalLanglands
  CartesianMonoidalCategory LanglandsSpectral
open Limits (pullback pullback.snd pullback.condition)

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom] {W : Prestack k}
  (hA : SSet.leftFibrations (lift (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X)))
  (hM : SSet.leftFibrations (lift (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W)))) (ρ : FactorisationOperation.{u + 1})

/-- The prestack of chains over an operation. -/
@[reducible] def chainsPrestack : Prestack k :=
  operationPrestack (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X) hA ρ

/-- The prestack of points of the middle space over an operation. -/
@[reducible] def middlePrestack : Prestack k :=
  operationPrestack (middleSpace.toOperation k H (spectralSpace X W))
    (middleSpace.toAlgebras k H (spectralSpace X W)) hM ρ

/-- The chain of a point of the middle space. -/
@[reducible] def middleChain : middlePrestack hM ρ ⟶ chainsPrestack hA ρ :=
  operationPrestackMap (g := middleSpace.toChains k H (spectralSpace X W)) rfl rfl hA hM ρ

/-- The point of the spectral space under a point of the middle space. -/
@[reducible] def middlePoint : middlePrestack hM ρ ⟶ spectralPrestack X W ρ :=
  operationPrestackMap (toSpace_toOperation H (spectralSpace X W))
    (toSpace_toAlgebras H (spectralSpace X W)) (leftFibrations_lift_spectralSpace X W) hM ρ

variable (k H X) in
/-- The operation of the tuple of a chain. -/
theorem toTuples_toOperation : automorphicPoints.toTuples k H X ≫ (operationTuples X).hom ≫
    fst _ _ = automorphicPoints.toOperation k H X := by
  simpa only [Category.assoc] using automorphicPoints.toTuples_hom k H X =≫ fst _ _

variable (k H X) in
/-- The algebra of the tuple of a chain. -/
theorem toTuples_toAlgebras : automorphicPoints.toTuples k H X ≫ operationTuples.toAlgebras X =
    automorphicPoints.toAlgebras k H X := by
  simpa only [Category.assoc] using automorphicPoints.toTuples_hom k H X =≫ snd _ _

/-- The tuple of a chain. -/
@[reducible] def tupleOfChains : chainsPrestack hA ρ ⟶ tuplePrestack X ρ :=
  operationPrestackMap (toTuples_toOperation k H X) (toTuples_toAlgebras k H X)
    (leftFibrations_lift_operationTuples X) hA ρ

variable {ρ}

/-- The point of the spectral space under a point of the middle space lies over its tuple. -/
theorem middlePoint_spectralTuple :
    middlePoint hM ρ ≫ spectralTuple X W ρ = middleChain hA hM ρ ≫ tupleOfChains hA ρ := by
  have h := middleSpace.toSpace_hom k H (spectralSpace X W)
  have hω : (middleSpace.toSpace k H (spectralSpace X W) ≫ (spectralSpace X W).hom) ≫
      (operationTuples X).hom ≫ fst _ _ = middleSpace.toOperation k H (spectralSpace X W) := by
    simpa only [Category.assoc] using h =≫ fst _ _
  have ha : (middleSpace.toSpace k H (spectralSpace X W) ≫ (spectralSpace X W).hom) ≫
      operationTuples.toAlgebras X = middleSpace.toAlgebras k H (spectralSpace X W) := by
    simpa only [Category.assoc] using h =≫ snd _ _
  exact (operationPrestackMap_comp _ _ _ _ _ _ hM ρ rfl hω ha).trans
    (operationPrestackMap_comp _ _ _ _ _ _ hM ρ pullback.condition.symm hω ha).symm

/-- The points of the middle space are a fibre product. -/
theorem isPullback_middlePoint : IsPullback (Hom.points (middlePoint hM ρ))
    (Hom.points (middleChain hA hM ρ)) (Hom.points (spectralTuple X W ρ))
      (Hom.points (tupleOfChains hA ρ)) := by
  refine IsPullback.of_right (v₁₃ := (spectralSpace X W).hom) (h₁₂ := pullback.snd _ _)
    (h₂₂ := pullback.snd _ _) ?_ (congrArg Hom.points (middlePoint_spectralTuple hA hM))
      (isPullback_operationPointsMap rfl ρ)
  exact (congrArg₂ (fun f g => IsPullback f _ _ g)
    (operationPointsMap_snd (toSpace_toOperation H (spectralSpace X W)) ρ)
    (operationPointsMap_snd (toTuples_toOperation k H X) ρ)).mpr
      (isPullback_toSpace H (spectralSpace X W) ρ)

/-- **Points of the middle space over separate labels** are chains with a value for each label. -/
theorem existsUnique_hom_middle (hρ : (FactorisationOperation.colour ρ).cluster = ⊥)
    {Z : Prestack k} (h : Z ⟶ chainsPrestack hA ρ)
    (g : labelPresheaf.{u}.obj (op ρ) → (Z ⟶ W)) : ∃! f : Z ⟶ middlePrestack hM ρ,
      f ≫ middleChain hA hM ρ = h ∧ ∀ j, f ≫ middlePoint hM ρ ≫ spectralValue X W j = g j := by
  obtain ⟨a, ⟨ha, hg⟩, hu⟩ := existsUnique_hom_of_values hρ (h ≫ tupleOfChains hA ρ) g
  have sq := isPullback_middlePoint hA hM (ρ := ρ)
  have hw := congrArg Hom.points ha
  let F : Z ⟶ middlePrestack hM ρ := ObjectProperty.homMk (Over.homMk (sq.lift _ _ hw) (by
    refine (congrArg (sq.lift _ _ hw ≫ ·) (Hom.points_proj (middleChain hA hM ρ)).symm).trans ?_
    exact (sq.lift_snd_assoc _ _ hw _).trans (Hom.points_proj h)))
  have hF₁ : F ≫ middlePoint hM ρ = a :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_fst _ _ hw))
  have hF₂ : F ≫ middleChain hA hM ρ = h :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ hw))
  refine ⟨F, ⟨hF₂, fun j => by rw [← Category.assoc, hF₁, hg]⟩, fun f ⟨hf, hfg⟩ => ?_⟩
  have hfa : f ≫ middlePoint hM ρ = a := hu _ ⟨by
    rw [Category.assoc, middlePoint_spectralTuple hA hM, ← Category.assoc, hf], fun j => by
    rw [Category.assoc, hfg]⟩
  exact ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.hom_ext
    (congrArg Hom.points (hfa.trans hF₁.symm)) (congrArg Hom.points (hf.trans hF₂.symm))))

variable (π : point k ⟶ W)

variable (ρ) in
/-- The chains with the trivial bundle. -/
@[reducible] def trivialPairs : chainsPrestack hA ρ ⟶ middlePrestack hM ρ :=
  operationPrestackMap (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _)
    (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _) hM hA ρ

/-- They are a section of the middle space. -/
theorem trivialPairs_middleChain : trivialPairs hA hM ρ π ≫ middleChain hA hM ρ = 𝟙 _ :=
  have h := middleSpace.ofSection_toChains k H (spectralSpace.ofPoint_hom X π)
  (operationPrestackMap_comp _ _ _ _ _ _ hA ρ h (Category.id_comp _) (Category.id_comp _)).trans
    (operationPrestackMap_id hA ρ rfl _ _)

/-- **The values of the trivial bundles.** -/
theorem trivialPairs_spectralValue (j : labelPresheaf.{u}.obj (op ρ)) :
    trivialPairs hA hM ρ π ≫ middlePoint hM ρ ≫ spectralValue X W j = toPoint _ ≫ π := by
  let F := Hom.points (trivialPairs hA hM ρ π ≫ middlePoint hM ρ)
  have hF : F ≫ pullback.snd _ _ =
      (pullback.snd _ _ ≫ automorphicPoints.toTuples k H X) ≫ spectralSpace.ofPoint X π :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (operationPointsMap_snd
      (toSpace_toOperation H (spectralSpace X W)) ρ)).trans ((operationPointsMap_snd_assoc
        (middleSpace.ofSection_toChains_assoc k H (spectralSpace.ofPoint_hom X π) _) ρ _).trans
          ((congrArg (pullback.snd _ _ ≫ ·) (pullback.lift_fst _ _ _)).trans
            (Category.assoc _ _ _).symm)))
  refine ObjectProperty.hom_ext _ (Over.OverMorphism.ext ?_)
  refine (Category.assoc _ _ _).symm.trans ((comp_spectralValue F j).trans
    ((variablePower.comp_ev_of_constant (t := pullback.snd _ _ ≫ automorphicPoints.toTuples k H X)
      ((pullback.lift_fst _ _ _).trans hF)).trans ?_))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.points π)
    ((Category.assoc _ _ _).trans (congrArg (pullback.snd _ _ ≫ ·) (toTuples_toAlgebras k H X))))

/-- **Exterior powers of the regular representation** are induced along the trivial bundles over
separate labels. -/
theorem isInducedClass_trivialPairs [CharZero k] {R : SheafClasses W} (hR : InducesProducts π R)
    (hρ : (FactorisationOperation.colour ρ).cluster = ⊥) {J : Type*} [Fintype J]
    (e : J ≃ labelPresheaf.{u}.obj (op ρ)) : IsInducedClass (trivialPairs hA hM ρ π)
      (∏ j, pullbackClass (middlePoint hM ρ ≫ spectralValue X W (e j)) R) := by
  refine hR.pi J (fun h g => ?_) (trivialPairs_middleChain hA hM π) fun j =>
    trivialPairs_spectralValue hA hM π (e j)
  refine (congrArg ExistsUnique (funext fun f => propext (and_congr_right fun _ => ?_))).mp
    (existsUnique_hom_middle hA hM hρ h fun j => g (e.symm j))
  exact ⟨fun H j => (H (e j)).trans (congrArg g (e.symm_apply_apply j)), fun H j => by
    rw [← H, e.apply_symm_apply]⟩

end SatakeTheory
