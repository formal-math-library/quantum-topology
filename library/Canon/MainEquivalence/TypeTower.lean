import Canon.Lemmas.SatakeTheory.Tori.InducedComposite
import Canon.MainEquivalence.FreeAtlas

/-!
# Bundles of a given type in two steps

Let `B → B' → T` be homomorphisms of groups, for instance from a Borel subgroup through one of a
Levi subgroup to the torus. A bundle for `B` of a given type for `T` is a bundle for `B'` of this
type with a bundle for `B` over it. A coefficient of a crystal along the bundles for `B` is then a
coefficient along the bundles for `B'` of the integrals over the bundles for `B` over them.

## Main definitions

* `MainEquivalence.inducedSteps`: inducing bundles in two steps.
* `MainEquivalence.BundlesOfType.tower`: bundles over a bundle of a given type.
* `MainEquivalence.CoefficientDatum.untwisted`: the data of the integrals without a function.
* `MainEquivalence.CoefficientDatum.step`: those over the bundles for `B` over a bundle for `B'`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsTheory.BunPicard LanglandsStatement

namespace MainEquivalence

variable {k : Type u} [CommRing k] {X B B' T G : Over (Spec (.of k))} [GrpObj B] [GrpObj B']
  [GrpObj T] [GrpObj G] {ρ : B ⟶ B'} {τ : B' ⟶ T} {π : B ⟶ T} [IsMonHom ρ] [IsMonHom τ]
  [IsMonHom π] [IsAffineHom B'.hom] [Flat B'.hom] [LocallyOfFinitePresentation B'.hom]
  [IsAffineHom T.hom] [Flat T.hom] [LocallyOfFinitePresentation T.hom] (h : ρ ≫ τ = π)

include h in
theorem exists_inducedSteps : ∃ θ : inducedFunctor X ρ ⋙ inducedFunctor X τ ⟶ inducedFunctor X π,
    ∀ E : BunPoint X B, (θ.app E).map = 𝟙 _ ∧ toInducedAlong π E.torsor ≫ (θ.app E).torsor.hom =
      toInducedAlong ρ E.torsor ≫ toInducedAlong τ (inducedAlong ρ E.torsor) := by
  have key : ∃ θ : inducedFunctor X ρ ⋙ inducedFunctor X τ ⟶ inducedFunctor X (ρ ≫ τ),
      ∀ E : BunPoint X B, (θ.app E).map = 𝟙 _ ∧
        toInducedAlong (ρ ≫ τ) E.torsor ≫ (θ.app E).torsor.hom =
          toInducedAlong ρ E.torsor ≫ toInducedAlong τ (inducedAlong ρ E.torsor) := by
    have hid (A : BunPoint X B) : X ◁ (algSpec (.of k)).map (𝟙 A.algebra).op = 𝟙 _ := by simp
    choose θ hθ using fun A : BunPoint X B =>
      SatakeTheory.Tori.exists_inducedComposite ρ τ A.torsor (hid A)
    refine ⟨{ app := fun A => ⟨𝟙 A.algebra, θ A⟩, naturality := fun A C m => ?_ },
      fun A => ⟨rfl, hθ A⟩⟩
    have h : (θ C).compOver (inducedMapOver τ (inducedMapOver ρ m.torsor))
          (f' := X ◁ (algSpec (.of k)).map m.map.op) (by rw [hid, Category.id_comp]) =
        (inducedMapOver (ρ ≫ τ) m.torsor).compOver (θ A) (by rw [hid, Category.comp_id]) := by
      refine SatakeTheory.Tori.compOver_eq_of_induced (ρ ≫ τ) _ _ ?_
      exact ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hθ C)).trans
        ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (toInducedAlong_inducedMapOver _)).trans
          (toInducedAlong_inducedMapOver_assoc _ _))))).trans
        ((toInducedAlong_inducedMapOver_assoc _ _).trans (congrArg (_ ≫ ·) (hθ A))).symm
    exact BunPoint.Hom.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (congrArg MapOver.hom h)
  subst h
  exact key

variable (X) in
/-- Inducing bundles along a composite is inducing them in two steps. -/
def inducedSteps : inducedFunctor X ρ ⋙ inducedFunctor X τ ⟶ inducedFunctor X π :=
  (exists_inducedSteps h).choose

theorem map_inducedSteps (E : BunPoint X B) : ((inducedSteps X h).app E).map = 𝟙 _ :=
  ((exists_inducedSteps h).choose_spec E).1

theorem toInducedAlong_inducedSteps (E : BunPoint X B) :
    toInducedAlong π E.torsor ≫ ((inducedSteps X h).app E).torsor.hom =
      toInducedAlong ρ E.torsor ≫ toInducedAlong τ (inducedAlong ρ E.torsor) :=
  ((exists_inducedSteps h).choose_spec E).2

/-- A bundle for `B` over a bundle for `B'` of type `V`, as a bundle for `B` of type `V`. -/
def BundlesOfType.tower {V : BunPoint X T} (c : BundlesOfType X τ V) :
    BundlesOfType X ρ c.right ⥤ BundlesOfType X π V :=
  StructuredArrow.map₂ (F := 𝟭 _) c.hom (inducedSteps X h)

variable {j : B ⟶ G} [IsMonHom j] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {L : StackLine (bunStack X G)}

/-- The data of the integrals over all bundles of type `V`, without a function. -/
abbrev CoefficientDatum.untwisted (V : BunPoint X T)
    (p : BundlesOfType X π V ⥤ (squareRootGerbe L).obj)
    (i : p ⋙ (squareRootGerbeProj L).toFunctor ≅ StructuredArrow.proj _ _ ⋙ inducedFunctor X j) :
    CoefficientDatum π j L where
  type := V
  point := p
  iso := i
  function _ := 0
  map_function _ := map_zero _

/-- The data of the integrals over the bundles for `B` over a bundle for `B'`. -/
abbrev CoefficientDatum.step (D : CoefficientDatum π j L) (c : BundlesOfType X τ D.type) :
    CoefficientDatum ρ j L :=
  .untwisted c.right (c.tower h ⋙ D.point) (Functor.isoWhiskerLeft (c.tower h) D.iso)

end MainEquivalence

end
