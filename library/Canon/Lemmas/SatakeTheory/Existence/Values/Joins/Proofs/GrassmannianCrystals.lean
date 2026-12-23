import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Existence.Strata.Proofs.CrystalTransport
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses

/-!
# The restriction of the crystal at a colour to the Grassmannian

A sheaf over one colour of Hecke kind is a crystal on the chains with roots over this colour.  Its
restriction to the Beilinson–Drinfeld Grassmannian is the pullback of this crystal along the map
that forgets the trivialisation of the first bundle.

## Main results

* `SatakeTheory.LocalHecke.nonempty_grassmannianRestriction_iso`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat ClassicalLanglands
  LanglandsStatement SSet LanglandsSpectral LanglandsTheory

noncomputable section

namespace SatakeTheory

/-- The sheaf at a colour of an object given by a section is the value of the section there. -/
theorem sheafClass_colourSheaf_section {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
    {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
    [InnerFibration (sheafFamily.proj ω a)] (hV : leftFibrations (lift ω a))
    {Y : FactorisationOperad.{u + 1}} (i : Fin Y.index.card)
    {s : partPoints (pullback.fst a (toAnimated k) ≫ ω)
      (constantChain (ComposableArrows.mk₀ Y) 0) ⟶ moduleFamily k}
    (hs : IsCorrespondenceSection (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
        (constantChain (ComposableArrows.mk₀ Y) 0) s) :
    sheafClass ((positionSheaf hV (ComposableArrows.mk₀ Y) i).app _
      (valueVertex hs (mkTriple 0 0 0))) =
        sheafClass ((colourSheaf hV Y i).app _ (sectionSimplex hs)) := by
  have := (isStableCategory_vertexSections (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (ComposableArrows.mk₀ Y)).quasicategory
  have h := sheafClass_app_eq ((toFibre_fromFibre (ω := ω) (a := a) Y).comp_right
    (positionSheaf hV (ComposableArrows.mk₀ Y) i)) (valueVertex hs (mkTriple 0 0 0))
  exact h.trans (congrArg (fun x => sheafClass ((colourSheaf hV Y i).app _ x))
    (toFibre_valueVertex hs))

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H)
  [InnerFibration (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))] {n : ℕ}

/-- **The restriction to the Grassmannian is the crystal at the colour**, pulled back to the points
of the Grassmannian. -/
theorem nonempty_grassmannianRestriction_iso
    (x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X))
        (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} n))) : SSet.{u + 1}) _⦋0⦌)
    (hx : x.1.1 = ComposableArrows.mk₀ (FactorisationOperad.single (heckeColour.{u} n))) :
    Nonempty (hoObj (grassmannianRestriction x.1 hx) ≅
      (hoPullback (grassmannianChains hL n)).obj (hoObj ((colourCrystal hL hH
        (FactorisationOperad.single (heckeColour.{u} n))
          (alone (heckeColour.{u} n))).app _ x))) := by
  obtain ⟨s, hs, rfl⟩ := exists_sectionSimplex_eq x
  have := quasicategory_fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
    (automorphicPoints.toAlgebras k H X))
      (nerveEquiv.symm (FactorisationOperad.single (heckeColour.{u} n)))
  have e₁ := LanglandsTheory.sheafClass_grassmannianRestriction
    (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) n
    (leftFibrations_localPoints hL) hs rfl
  have e₂ := sheafClass_fibreSheaf_positionPart (hlift := exists_isHomLift_of_leftFibrations hL)
    (hfac := existsUnique_factor_of_leftFibrations hL) (isPullback_localChains k H X)
    (leftFibrations_localPoints hL) hs (alone (heckeColour.{u} n)) (leaves_singlePart _)
  have e₃ := sheafClass_app_eq (areNaturallyEquivalent_colourSheaf_colourCrystal hL hH
    (FactorisationOperad.single (heckeColour.{u} n)) (alone (heckeColour.{u} n)))
    (sectionSimplex hs)
  have e₄ := sheafClass_colourSheaf_section (leftFibrations_localPoints hL)
    (alone (heckeColour.{u} n)) hs
  have e₅ := (pullbackClass_sheafClass (chainsIso hL (colourIdentity
    (FactorisationOperad.single (heckeColour.{u} n)) (alone (heckeColour.{u} n)))).hom _).trans e₃
  have e₆ := (congrArg (pullbackClass (chainsIso hL (colourIdentity
    (FactorisationOperad.single (heckeColour.{u} n)) (alone (heckeColour.{u} n)))).hom) e₄).trans e₅
  refine sheafClass_eq_iff.1 (Eq.trans ?_ (pullbackClass_sheafClass _ _))
  exact e₁.trans (congrArg (pullbackClass (ClassicalPrestack.deRhamMap (grassmannianChains hL n)))
    (e₂.trans e₆))

end LocalHecke

end SatakeTheory

end
