import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourFibre
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.GlobalPairs
import Canon.Lemmas.SatakeTheory.ModuleFibre.Pairs.KeptAndOne

/-!
# Sheaves with given colours and given crystals at the module

Half-twisted sheaves of the local family over some colours and half-twisted crystals on bundles with
a tuple of points are the colours and the crystals at the module of an object of the automorphic
family over the colours beside the module.

## Main results

* `SatakeTheory.ModuleFibre.exists_colouredCrystals`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement SSet LanglandsTheory
  LanglandsTheory.Hecke InfinityCat.MarkedPair
open LanglandsSpectral hiding localOperations localAlgebras
open LanglandsTheory.Sections (positionPoints positionBase)
open SatakeTheory.LocalHecke (localAlgebras halfTwistedObjects)

namespace SatakeTheory.ModuleFibre

/-- The colours of a tuple and the module are its positions, when it has no scalars. -/
theorem exists_keptPosition_eq {P : FactorisationOperad.{u}} {s : ℕ}
    (i : Fin (HeckeActionOperad.toFinPtd.obj (withModule P s)).card)
    (hi : i ≠ ModuleOperation.modulePosition (withModule P s)) :
    ∃ a, HeckeActionOperad.algebraEmbedding.toFun (withModule P s) a = i := by
  change Fin (P.index.card + (0 + 1)) at i
  induction i using Fin.addCases with
  | left a => exact ⟨a, rfl⟩
  | right b => exact absurd (congrArg (Fin.natAdd _) (Subsingleton.elim (α := Fin 1) b _)) hi

/-- The module is no colour. -/
theorem algebraEmbedding_ne_modulePosition (Y : HeckeActionOperad.{u})
    (a : Fin Y.points.index.card) :
    HeckeActionOperad.algebraEmbedding.toFun Y a ≠ ModuleOperation.modulePosition Y := fun h =>
  absurd (congrArg Fin.val h) (by
    change a.1 ≠ Y.points.index.card + Y.scalars.card
    omega)

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} (χ : RatioFamily.{u, u + 1} L) (hχ : IsDetRatio χ)

/-- The restriction to the colours of the sections over a tuple. -/
abbrev colourRestriction (Y : HeckeActionOperad.{u + 1}) :
    vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (ComposableArrows.mk₀ Y) ⟶
      vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
        (ComposableArrows.mk₀ Y.points) :=
  keepSections HeckeActionOperad.algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (ComposableArrows.mk₀ Y)

variable {χ hχ}

/-- **Sections at the colours and at the module** are those of a section over both. -/
theorem exists_colouredSections {K : SSet.{u + 1}} {P : FactorisationOperad.{u + 1}} {s : ℕ}
    (C : K ⟶ vertexSections (localOperations k H X) (localAlgebras k H X) (moduleFamilyProj k)
      (ComposableArrows.mk₀ P))
    (M : K ⟶ sectionsOver (moduleFamilyProj k) (positionBase (globalOperations χ hχ)
      (globalAlgebras χ hχ) (ComposableArrows.mk₀ (withModule P s))
      (ModuleOperation.modulePosition (withModule P s)))) :
    ∃ G : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (ComposableArrows.mk₀ (withModule P s)),
      G ≫ colourRestriction χ hχ (withModule P s) = C ∧
        G ≫ valueAt _ _ _ _ (ModuleOperation.modulePosition (withModule P s)) = M := by
  have h := exists_keepSections_eq HeckeActionOperad.algebraEmbedding (L := K)
    (ω := globalOperations χ hχ) (β := globalAlgebras χ hχ) (ω' := localOperations k H X)
    (β' := localAlgebras k H X) (p := moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _)
    (σ₀ := ComposableArrows.mk₀ (withModule P s))
    (fun _ => isIso_keptPointsAt_keptColourDgPoints χ hχ _)
    (algebraEmbedding_ne_modulePosition (withModule P s)) exists_keptPosition_eq
  exact h C M

/-- Restriction to the colours on sections over a tuple. -/
theorem toFamily_colourRestriction (Y : HeckeActionOperad.{u + 1}) :
    toFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (ComposableArrows.mk₀ Y) ≫ globalHeckeSheaves.keepColours χ hχ =
      colourRestriction χ hχ Y ≫ toFamily (localOperations k H X) (localAlgebras k H X)
        (moduleFamilyProj k) (ComposableArrows.mk₀ Y.points) :=
  toFamily_keep HeckeActionOperad.algebraEmbedding (moduleFamilyProj k) (keptColourDgPoints χ hχ)
    (keptColourDgPoints_operations χ hχ) (pullback.lift_snd _ _ _) (ComposableArrows.mk₀ Y)
    (whiskerLeft_keepSections _ _ _ _ _ _)

/-- **Half-twisted colours and half-twisted crystals at the module** are those of a family of
sections over both, which are objects of the automorphic family. -/
theorem exists_colouredCrystals (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
    {K : SSet.{u + 1}} {P : FactorisationOperad.{u + 1}} {s : ℕ}
    (C : K ⟶ sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀ P))
    (M : K ⟶ halfTwistedProd L (pointsStack X (ULift.{u} (Fin s)))) :
    ∃ (a : K ⟶ vertexSections (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)
        (ComposableArrows.mk₀ (withModule P s)))
      (g : K ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (withModule P s)) :
        SSet)),
      a ≫ colourRestriction χ hχ (withModule P s) = C ≫ (sectionsInto _ _).ι ∧
        a ≫ valueAt _ _ _ _ (ModuleOperation.modulePosition (withModule P s)) =
          M ≫ (halfTwistedProd L _).ι ≫ moduleSections hG (withModule P s) ∧
        g ≫ (fibre _ _).ι ≫ (globalAutomorphicFamily χ hχ).ι = a ≫ toFamily _ _ _ _ ∧
        g ≫ coloursAt (globalAutomorphicFamily.keepColours_proj χ hχ) (withModule P s) =
          C ≫ toFullFibre _ _ := by
  obtain ⟨a, hC, hM⟩ := exists_colouredSections (χ := χ) (hχ := hχ) (s := s)
    (C ≫ (sectionsInto (halfTwistedObjects k H X) (ComposableArrows.mk₀ P)).ι)
    (M ≫ (halfTwistedProd L _).ι ≫ moduleSections hG (withModule P s))
  have ha : ∀ x : K _⦋0⦌, (toFamily (globalOperations χ hχ) (globalAlgebras χ hχ)
      (moduleFamilyProj k) (ComposableArrows.mk₀ (withModule P s))).app _ (a.app _ x) ∈
        automorphicObjects χ hχ := fun x => by
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app (toFamily_colourRestriction
      (χ := χ) (hχ := hχ) (withModule P s)) (op ⦋0⦌)) (a.app _ x)
    have h' := ConcreteCategory.congr_hom (NatTrans.congr_app hC (op ⦋0⦌)) x
    refine ⟨(isHalfTwistedOnCurve_toFamily_iff_isNegatedBy hG (withModule P s) _ (M.app _ x).1
      (ConcreteCategory.congr_hom (NatTrans.congr_app hM (op ⦋0⦌)) x)).2
        ((vertex_mem_fullSubcomplex_iff _).1 (M.app _ x).2), ?_⟩
    exact (congrArg IsHalfTwisted (h.trans (congrArg ((toFamily (localOperations k H X)
      (localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ P)).app _) h'))).mpr
        ((vertex_mem_fullSubcomplex_iff _).1 (C.app _ x).2)
  let a' : K ⟶ sectionsInto (automorphicObjects χ hχ) (ComposableArrows.mk₀ (withModule P s)) :=
    Subcomplex.lift a (range_le_fullSubcomplex _ ha)
  refine ⟨a, a' ≫ toFullFibre _ _, hC, hM, rfl, ?_⟩
  refine (cancel_mono (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ P)).ι).1
    ((cancel_mono (automorphicFamily k H X).ι).1 ?_)
  have h₁ : ((a' ≫ toFullFibre (automorphicObjects χ hχ)
      (ComposableArrows.mk₀ (withModule P s))) ≫ coloursAt
        (globalAutomorphicFamily.keepColours_proj χ hχ) (withModule P s)) ≫
          (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ P)).ι =
      (a' ≫ toFullFibre (automorphicObjects χ hχ) (ComposableArrows.mk₀ (withModule P s))) ≫
        (fibre (globalAutomorphicFamily.proj χ hχ) _).ι ≫
          globalAutomorphicFamily.keepColours χ hχ :=
    (Category.assoc _ _ _).trans (_ ≫= coloursAt_ι _ _)
  exact (h₁ =≫ (automorphicFamily k H X).ι).trans
    ((a ≫= toFamily_colourRestriction (withModule P s)).trans
      ((Category.assoc _ _ _).symm.trans (hC =≫ toFamily (localOperations k H X)
        (localAlgebras k H X) (moduleFamilyProj k) (ComposableArrows.mk₀ P))))

end SatakeTheory.ModuleFibre

end
