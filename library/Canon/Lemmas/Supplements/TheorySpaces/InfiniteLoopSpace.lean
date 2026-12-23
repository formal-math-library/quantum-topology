import Canon.Lemmas.CobordismProgram.SpectrumMaps.StableUnit
import Canon.Lemmas.FurtherTheory.StolzTeichner.SpaceClasses
import Canon.Lemmas.StableHomotopy.Fractions

/-!
# The space of maps out of a sphere spectrum

The suspension spectrum of a point and a base point is the sphere spectrum, and it is the
realisation of the free spectrum on a point. So the space of maps out of every spectrum that is
isomorphic to the sphere spectrum in the homotopy category is the infinite loop space of the
target.

## Main definitions

* `Supplements.TheorySpaces.smashPoint E`: the comparison of `E` with `E ∧ S⁰`.
* `Supplements.TheorySpaces.plusPointIso`: the suspension spectrum of a point and a base point is
  the sphere spectrum.

## Main results

* `Supplements.TheorySpaces.exists_isWeakEquivalence_infiniteLoop`: the space of maps out of a
  sphere spectrum.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram CobordismProgram.CoherentSpectrumMap
open SequentialSpectrum (suspensionSpectrum suspensionSpectrumMap sphereSpectrum)
open FurtherTheory.FreeSuspension (Plus)

noncomputable section

namespace Supplements.TheorySpaces

section Point

/-- The simplicial point has one simplex in each dimension. -/
theorem subsingleton_point (k : SimplexCategoryᵒᵖ) : Subsingleton ((Δ[0] : SSet.{0}).obj k) :=
  ⟨fun _ _ => SSet.stdSimplex.objEquiv.injective (SimplexCategory.isTerminalZero.hom_ext _ _)⟩

variable (E : SSet.Spectrum.{0})

/-- The comparison of a spectrum with its smash product with a point and a base point. -/
def smashPoint : E ⟶ SpectrumSmash.obj E Δ[0] :=
  SSet.Spectrum.Hom.mk (fun n => lift (𝟙 _) (SSet.stdSimplex.isTerminalObj₀.from _) ≫
      SpectrumSmash.incl E Δ[0] n)
    (fun n => by
      ext k x
      exact SpectrumSmash.incl_base E Δ[0] n k _)
    (fun n => by
      ext k x
      exact congrArg (fun z => Quot.mk _ (Sum.inl (((E.σ n).app k x), z)))
        ((subsingleton_point k).elim _ _))

/-- It is an isomorphism of each level. -/
theorem isIso_smashPoint_app (n : ℕ) : IsIso ((smashPoint E).app n) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro k
  rw [isIso_iff_bijective]
  let r : ((SpectrumSmash.obj E Δ[0]).X n).obj k → (E.X n).obj k :=
    Quot.lift (Sum.elim (fun p => p.1) fun _ => baseAt E n k) (by
      rintro _ _ ⟨l, rfl, rfl⟩
      rfl)
  refine Function.bijective_iff_has_inverse.2 ⟨r, fun x => rfl, fun y => ?_⟩
  obtain ⟨⟨x, l⟩ | y⟩ := y
  · exact congrArg (fun z => Quot.mk _ (Sum.inl (x, z))) ((subsingleton_point k).elim _ _)
  · exact SpectrumSmash.incl_base E Δ[0] n k _

end Point

/-- The suspension spectrum of a point and a base point is the sphere spectrum. -/
def plusPointIso :
    suspensionSpectrum (Plus (Δ[0] : SSet.{0})) (.inr .unit) ≅ sphereSpectrum.{0} where
  hom := suspensionSpectrumMap ⟨Sum.elim (fun _ => ⟨true⟩) fun _ => ⟨false⟩,
    continuous_const.sumElim continuous_const⟩ rfl
  inv := suspensionSpectrumMap ⟨fun b => if b.down then
      .inl (SSet.toTopVertex _ (SSet.yonedaEquiv (𝟙 _))) else .inr .unit,
    continuous_of_discreteTopology⟩ rfl
  hom_inv_id := SequentialSpectrum.hom_ext fun n x => by
    obtain ⟨u, z | z, rfl⟩ := SequentialSpectrum.SmashSphere.exists_mk_eq x
    · exact congrArg (fun y => SequentialSpectrum.SmashSphere.mk u (Sum.inl y))
        ((TopCat.homeoOfIso (SSet.toTopSimplex.{0}.app ⦋0⦌)).injective.subsingleton.elim _ _)
    · rfl
  inv_hom_id := SequentialSpectrum.hom_ext fun n x => by
    obtain ⟨u, ⟨_ | _⟩, rfl⟩ := SequentialSpectrum.SmashSphere.exists_mk_eq x <;> rfl

section Sphere

open SequentialSpectrum FurtherTheory.FreeSuspension

/-- Restriction along a weak equivalence of the sources is a weak equivalence of the spaces of
maps. -/
theorem isWeakEquivalence_restriction_singular {P P' : SequentialSpectrum.{0}} {f : P' ⟶ P}
    (hf : weakEquivalences f) (Y : SequentialSpectrum.{0}) :
    IsWeakEquivalence (coherentMapsSpace.restriction (singularSpectrum.map f)
      (simplicialStabilisation.obj Y)) :=
  coherentMapsSpace.isWeakEquivalence_restriction_of_stabilisation
    (coherentMapsSpace.kanComplex_simplicialStabilisation Y)
    (fun n =>
      have : IsIso ((simplicialStabilisation.obj Y).adjointStructureMap n) :=
        SimplicialStabilisation.isIso_adjointStructureMap (singularSpectrum.obj Y) n
      isWeakEquivalence_of_isIso _) _
    (isWeakEquivalence_stableMap_of_kanComplex _ (kanComplex_singularSpectrum _)
      (kanComplex_singularSpectrum _) (isWeakEquivalence_simplicialStabilisation_map f hf))

/-- **The maps out of a sphere spectrum form the infinite loop space** of the target. -/
theorem exists_isWeakEquivalence_infiniteLoop {P : SequentialSpectrum.{0}}
    (hP : Nonempty (toHomotopyCategory.obj P ≅ toHomotopyCategory.obj sphereSpectrum))
    (Y : SequentialSpectrum.{0}) :
    ∃ f : spectrumMaps P Y ⟶ infiniteLoop Y, IsWeakEquivalence f := by
  let S := SpectrumSmash.obj (FreeSpectrum.obj 0) Δ[0]
  obtain ⟨e⟩ := hP
  let e' : toHomotopyCategory.obj P ≅ toHomotopyCategory.obj (spectrumRealisation.obj S) :=
    e ≪≫ (toHomotopyCategory.mapIso (asIso (comparison Δ[0]) ≪≫ plusPointIso)).symm
  obtain ⟨⟨R, b, hb, t⟩, ht⟩ := Roof.exists_toHom_eq e'.hom
  have hL := coherentMapsSpace.kanComplex_simplicialStabilisation Y
  have hK (E : SSet.Spectrum.{0}) :
      SSet.KanComplex (coherentMapsSpace E (simplicialStabilisation.obj Y)) :=
    coherentMapsSpace.kanComplex hL E
  have ht' : weakEquivalences t := by
    have h := Roof.map_back_comp_toHom ⟨R, b, hb, t⟩
    rw [ht] at h
    have := (weakEquivalences_iff_isIso b).1 hb
    exact (weakEquivalences_iff_isIso t).2 (h ▸ inferInstance)
  obtain ⟨g, h₁, h₂⟩ := (isWeakEquivalence_restriction_singular ht' Y).exists_homotopyInverse
  refine ⟨coherentMapsSpace.restriction (singularSpectrum.map b) _ ≫ g ≫
    coherentMapsSpace.restriction (realisationUnit.app S) _ ≫
      coherentMapsSpace.restriction (smashPoint _) _,
    (isWeakEquivalence_restriction_singular hb Y).comp
      ((isWeakEquivalence_of_homotopyInverse g _ h₂ h₁).comp
        ((coherentMapsSpace.isWeakEquivalence_restriction _
          (fun n => isWeakEquivalence_realisationUnit _ n) hL).comp
            (coherentMapsSpace.isWeakEquivalence_restriction _ (fun n => ?_) hL)))⟩
  have := isIso_smashPoint_app (FreeSpectrum.obj 0) n
  exact isWeakEquivalence_of_isIso _

end Sphere

end Supplements.TheorySpaces
