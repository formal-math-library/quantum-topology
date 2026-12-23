import Canon.Lemmas.LanglandsTheory.Hecke.Unit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ExteriorAction
import Canon.Lemmas.SatakeTheory.Tori.Proofs.CharacterValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ModuleEquivalence

/-!
# The family of a Satake map of a torus as sections of colours

The transforms of one class identify sheaves on local systems with tuples of points with the modules
of the family over the sources of a Satake map.  If characters act as translations at every point,
the orbits of colours embed this family in the sections of colours, with the values of the spectral
family at characters.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.6.

## Main results

* `SatakeTheory.Tori.exists_automorphicEmbedding`: the modules and the embedding.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits SSet Simplicial Opposite MonoidalCategory
  CartesianMonoidalCategory InfinityCat DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral LanglandsTheory HopfAlgebra DerivedGeometry.Prestack LanglandsTheory.ModuleLabels
  LanglandsTheory.BunPicard AlgebraicGeometry.TrivialisedTorsor
open LanglandsTheory.RanTuples (Labels)

namespace SatakeTheory.Tori

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {Pd : HopfAlgebra.BorelTorus k Hd (Module.Dual ℤ Λ)}
  {BG : Prestack k} {η : classifyingPoints k Hd ⟶ BG.obj}
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}

/-- **The family of a Satake map embeds in the sections of colours**, with the transforms of
sheaves on local systems as modules. -/
theorem exists_automorphicEmbedding (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η)
    (hS : IsSatakeMap P Pd η S) (hW : IsPerfectArtinStack (localSystems X BG))
    [Quasicategory (DGAlgebra k)] {hq : IsCoCartesianFamily (moduleFamilyProj k)}
    {t : StackLine.Iso (StackLine.trivial (bunStack X (hopfGroup k H))) L}
    {κ : SheafClasses (prod (localSystems X BG) (bunStack X (hopfGroup k H)).deRham)}
    {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      (halfTwistedProd L (pointsStack X (ULift.{u} (Fin n))) : SSet.{u + 1})}
    (hD : ∀ n, IsTupleTransform (ULift.{u} (Fin n)) hq t κ (D n)) (hDe : ∀ n, IsEquivalence (D n))
    {Λ' : Type u} [AddCommGroup Λ'] {ψ : Multiplicative Λ' →* (SheafClasses BG)ˣ}
    (h : ActsAtPoints (hχ := hχ) hS.1 ((leftFibrations_chains (X := X) hG).2 L χ hχ) ψ D) :
    ∃ (E : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
        fibre (satakeFamily.proj hχ S) (nerveEquiv.symm (HeckeActionOperad.moduleObject n)))
      (YA : ColourEmbedding (plainProj (satakeFamily.proj hχ S)) (representationFamily.proj X BG)
        (pullback.fst _ _ ≫ pullback.snd _ S)),
      (∀ n, E n ≫ ModuleFibre.forgetSource hχ S _ =
        D n ≫ ModuleFibre.crystalsToFibre ((leftFibrations_chains (X := X) hG).2 L χ hχ) n) ∧
      (∀ n, IsEquivalence (E n)) ∧
      (∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
        Carries (satakeFamily.proj hχ S) f (E m) (underlyingPullback
          (tupleChange X BG fun i : ULift.{u} (Fin m) => ULift.up (f.label i.down)) ≫ E n)) ∧
      (∀ n, ActsByExteriorProducts (satakeFamily_colours_proj hχ hS.1) (E (n + 1))) ∧
      HasCharacterValues ψ E YA := by
  obtain ⟨hL, hG'⟩ := leftFibrations_chains (X := X) hG
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hG χ hχ
  obtain ⟨E, hE, hEe, hEc⟩ :=
    exists_transformModules (hS := hS.1) (hG := hG' L χ hχ) hL hA hW hD hDe
  obtain ⟨M₀, hM₀⟩ := exists_sheafClass_eq
    (1 : SheafClasses (localSystemsWithTuples X BG (ULift.{u} (Fin 0))))
  obtain ⟨a, ha⟩ := exists_fibre_iso_of_isPullback
    (IsPullback.of_hasPullback (satakeFamily.proj hχ S) (nerveMap PlainOperator.toHecke))
    (s := nerveEquiv.symm (PlainOperator.moduleObject.{u + 1} 0))
    (v := nerveEquiv.symm (HeckeActionOperad.moduleObject 0)) (ComposableArrows.ext₀ rfl)
  have hy := ConcreteCategory.congr_hom (NatTrans.congr_app ((Iso.inv_comp_eq a).2 ha.symm)
    (op ⦋0⦌)) ((E 0).app _ M₀)
  obtain ⟨Y⟩ := nonempty_orbitEmbedding_satakeFamily hG hχ hGd hη hS.1
    (a.inv.app _ ((E 0).app _ M₀))
  have hU := isUnitalAt_satakeFamily_of_actsAsProjection hχ (hG' L χ hχ) hL hA hS.1
    (fun n v hv => exists_equiv_unitColour_of_trivial hη n v hv)
    (actsAsProjection_satakeFamily_unitColour_of_isSatakeMap hG hS hχ (hG' L χ hχ) hL hA)
  exact ⟨E, Y.toColourEmbedding, hE, hEe, hEc, fun n => actsByExteriorProducts_satakeFamily hS.1
    hS.2.1 hU (hG' L χ hχ) hL hA hW (hD (n + 1)) (hE (n + 1)) (carries_moduleSheaves hEc n),
    fun _ _ hV _ hM _ _ _ hT _ _ hO => areNaturallyEquivalent_orbit_character (hS := hS.1) hL hA hW
      hD h hE hS.2.1 hM₀ hy.symm Y hV hM hT hO⟩

end SatakeTheory.Tori
