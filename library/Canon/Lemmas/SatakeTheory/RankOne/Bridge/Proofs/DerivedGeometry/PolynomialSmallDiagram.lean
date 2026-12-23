import Canon.Bridge.Proofs.DerivedGeometry.PolynomialDensity
import Canon.Bridge.Proofs.InfinityCat.GoodBridge.SiftedDelta
import Canon.Bridge.Proofs.InfinityCat.Sifted.UliftSifted
import Canon.Lemmas.SatakeTheory.RankOne.Bridge.Proofs.InfinityCat.Presheaves.Presentable

/-!
# Animated algebras as colimits of small diagrams of polynomial algebras

The polynomial algebras over an animated algebra form a small simplicial set, so it is the lift
of a simplicial set in the smaller universe with a diagram of polynomial algebras.  An animated
algebra whose polynomial algebras over it are sifted is thus the colimit of a small sifted
diagram of polynomial algebras.

See more: Lurie, *Higher topos theory*, Lemma 5.5.8.14.

## Main results

* `DerivedGeometry.hasSmallSimplices_animatedAlgebras`
* `DerivedGeometry.exists_sifted_polynomialDiagram`
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite SSet InfinityCat
open InfinityCat.FunctorNerve (smallNerve mapOfFunctor)
open InfinityCat.KanExtensions (comma commaProj commaCone)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable (k : Type u) [CommRing k]

/-- Prescribed vertices leave few simplices of animated algebras. -/
theorem hasSmallSimplices_animatedAlgebras : HasSmallSimplices.{u} (animatedAlgebras k) := by
  have : ∀ n, Small.{u} ((opIndex (PolynomialAlgebraCat k)).obj n) :=
    CoherentNerve.Subdiagram.small_opIndex _
  exact ((hasSmallSimplices_simplicialNerve _).ihom (opIndex (PolynomialAlgebraCat k))
    ).of_fullInclusion (F := animatedAlgebras.ι k) (isFullInclusion_infinityCat_fullSubcomplex _)

/-- The nerve of polynomial algebras, from the larger universe into the lift. -/
def smallNerveDown : smallNerve.{u} (PolynomialAlgebraCat k) ⟶
    SSet.uliftFunctor.{u + 1, u}.obj (nerve (PolynomialAlgebraCat k)) where
  app _ := ↾fun x => ⟨x ⋙ AsSmall.down⟩

/-- The nerve of polynomial algebras has small sets of simplices. -/
theorem small_smallNerve (n : SimplexCategoryᵒᵖ) :
    Small.{u} ((smallNerve.{u} (PolynomialAlgebraCat k)).obj n) :=
  small_of_injective
    (f := fun x : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) n.unop.len =>
      (x ⋙ AsSmall.down : ComposableArrows (PolynomialAlgebraCat k) n.unop.len))
    fun _ _ h => congrArg (fun y : ComposableArrows (PolynomialAlgebraCat k) n.unop.len =>
      (y ⋙ AsSmall.up : ComposableArrows (AsSmall.{u + 1} (PolynomialAlgebraCat k)) n.unop.len)) h

variable {k}

/-- **An animated algebra with sifted polynomial algebras over it is the colimit of a small
sifted diagram of polynomial algebras.** -/
theorem exists_sifted_polynomialDiagram [Algebra ℚ k] [Quasicategory (animatedAlgebras k)]
    (F : (animatedAlgebras k) _⦋0⦌) (hs : InfinityCat.IsSifted
      (KanExtensions.comma (polynomialYoneda k ≫ toAnimated k) F)) :
    ∃ K : SSet.{u}, InfinityCat.IsSifted K ∧ ∃ (p : K ⟶ nerve (PolynomialAlgebraCat k))
      (h : SSet.uliftFunctor.{u + 1, u}.obj K ⊗ Δ[1] ⟶ animatedAlgebras k),
        ι₀ ≫ h = polynomialDiagram p ≫ toAnimated k ∧ InfinityCat.IsColimitCocone h F := by
  let g := polynomialYoneda k ≫ toAnimated k
  have := small_smallNerve k
  have : ∀ n, Small.{u} ((KanExtensions.comma g F).obj n) :=
    small_baseChange_slice g (hasSmallSimplices_animatedAlgebras k) F
  obtain ⟨K, ⟨e⟩⟩ := SSet.Ulift.exists_iso.{u + 1, u} (KanExtensions.comma g F)
  obtain ⟨p, hp⟩ := SSet.Ulift.fullyFaithful.{u + 1, u}.map_surjective
    (e.hom ≫ commaProj g F ≫ smallNerveDown k)
  have hp' : polynomialDiagram p = e.hom ≫ commaProj g F ≫ polynomialYoneda k := by
    refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun σ => ?_)
    exact congrArg (fun y : (SSet.uliftFunctor.{u + 1, u}.obj (nerve (PolynomialAlgebraCat k))).obj
      d =>
      (CoherentNerve.ofNerve (SemifreeObj k)).app d
        ((y.down : ComposableArrows _ _) ⋙ polynomialInclusion k))
      (congrArg (fun f => f.app d σ) hp)
  refine ⟨K, (isSifted_ulift_iff.{u + 1, u} K).1 (IsSifted.of_iso e.symm hs), p,
    (e.hom ▷ Δ[1]) ≫ commaCone g F, ?_, (isColimitCocone_commaCone_polynomial k F).iso_comp e⟩
  rw [hp', ι₀_comp_assoc]
  refine ((Category.assoc _ _ _).trans (congrArg (e.hom ≫ ·) ?_)).symm
  exact (Category.assoc _ _ _).trans (InfinityCat.KanExtensions.ι₀_commaCone g F).symm

end SatakeTheory.RankOne.DerivedGeometry
