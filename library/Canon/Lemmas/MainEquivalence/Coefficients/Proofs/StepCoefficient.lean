import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.CompositeCoefficient
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.OfType
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedAffineSpace
import Canon.MainEquivalence.TypeTower

/-!
# Coefficients in two steps

Let `B → B' → T` be homomorphisms of groups. If the function comes from a bundle for `B'`, the
coefficient along the bundles for `B` over it is a twisted direct image of their integral.

## Main results

* `MainEquivalence.CoefficientDatum.nonempty_coefficient_tower_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands DerivedGeometry LanglandsStatement
open SatakeTheory SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence
open SatakeTheory.CoarseFunctor.Joint (directImage exponentialTwist)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X B B' T G : Over (Spec (CommRingCat.of k))} [GrpObj B] [GrpObj B'] [GrpObj T] [GrpObj G]
  {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ] [IsMonHom τ] [IsMonHom π] [IsAffineHom B'.hom]
  [Flat B'.hom] [LocallyOfFinitePresentation B'.hom] [IsAffineHom T.hom] [Flat T.hom]
  [LocallyOfFinitePresentation T.hom] (h : ρ ≫ τ = π) {j : B ⟶ G} [IsMonHom j] [IsAffineHom G.hom]
  [Flat G.hom] [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)}

/-- **Coefficients in two steps.** -/
theorem CoefficientDatum.nonempty_coefficient_tower_iso (D : CoefficientDatum π j L)
    [Algebra.Smooth k D.type.algebra] {c : BundlesOfType X τ D.type}
    [Algebra.Smooth k c.right.algebra] {E : BundlesOfType X ρ c.right}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj (D.point.obj ((c.tower h).obj E)))]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj ((D.step h c).point.obj E))]
    {ψ : c.right.algebra} (hψ : D.function ((c.tower h).obj E) = E.hom.map ψ) :
    Nonempty (D.coefficient ((c.tower h).obj E) ≅
      (D.step h c).coefficient E ⋙ exponentialTwist ψ ⋙ directImage c.hom.map.hom) := by
  let w := D.point.obj ((c.tower h).obj E)
  let f : D.type.algebra ⟶ c.right.algebra := c.hom.map
  let g : c.right.algebra ⟶ (squareRootGerbe L).p.obj w := E.hom.map ≫ D.toPoint ((c.tower h).obj E)
  obtain ⟨i⟩ := Joint.nonempty_coefficient_comp_iso (w := w) f.hom g.hom ψ
  obtain ⟨i₀⟩ := nonempty_exponentialTwist_const_iso (k := k) ((squareRootGerbe L).p.obj w) 0
  have h₁ : ((c.tower h).obj E).hom.map = f ≫ E.hom.map :=
    congrArg (f ≫ ·) ((congrArg (E.hom.map ≫ ·) (map_inducedSteps h E.right)).trans
      (Category.comp_id _))
  have h₂ : (((c.tower h).obj E).hom.map ≫ D.toPoint ((c.tower h).obj E)).hom =
      g.hom.comp f.hom :=
    congrArg CommAlgCat.Hom.hom ((congrArg (· ≫ D.toPoint ((c.tower h).obj E)) h₁).trans
      (Category.assoc f E.hom.map (D.toPoint ((c.tower h).obj E))))
  have h₃ : D.toPoint ((c.tower h).obj E) (D.function ((c.tower h).obj E)) = g.hom ψ := by
    rw [hψ]
    rfl
  have h₄ : D.toPoint ((c.tower h).obj E) 0 = algebraMap k ((squareRootGerbe L).p.obj w) 0 :=
    (map_zero _).trans (map_zero _).symm
  rw [← h₂, ← h₃] at i
  rw [← h₄] at i₀
  exact ⟨Functor.isoWhiskerLeft (ofHalfTwisted L) (i ≪≫
    Functor.isoWhiskerLeft (Joint.chartComplex w) (Functor.isoWhiskerRight i₀.symm
      (directImage g.hom ⋙ exponentialTwist ψ ⋙ directImage f.hom)))⟩

end MainEquivalence
