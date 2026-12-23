import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.MainEquivalence.PushOff

/-!
# Prestacks of bundles with a push

The bundles of a given type, and those with a push to a given bundle, form prestacks in groupoids.

## Main definitions

* `MainEquivalence.bundlesOfType`: the bundles of a given type.
* `MainEquivalence.TypePush.pushPrestack`: the bundles with a push to a given one.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsTheory.BunPicard DerivedGeometry
open DerivedGeometry.ClassicalPrestack (elementsPrestack)

namespace MainEquivalence

variable {k : Type u} [CommRing k]

variable (X : Over (Spec (CommRingCat.of k))) {P M : Over (Spec (CommRingCat.of k))}
  [GrpObj P] [GrpObj M] (π : P ⟶ M) [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
  [LocallyOfFinitePresentation M.hom]

/-- The bundles of a given type, as a prestack in groupoids. -/
def bundlesOfType (V : BunPoint X M) : ClassicalPrestack k where
  toBasedCategory := BasedCategory.ofFunctor (BundlesOfType.toAlgebra X π V)
  exists_lift (a : BundlesOfType X π V) _ f := by
    obtain ⟨b, φ, hφ⟩ := (bunStack X P).exists_lift a.right f
    exact ⟨StructuredArrow.mk (a.hom ≫ (inducedFunctor X π).map φ), StructuredArrow.homMk φ rfl,
      IsHomLift.of_fac' (BundlesOfType.toAlgebra X π V) f _ rfl
        (@IsHomLift.codomain_eq _ _ _ _ (bunStack X P).p _ _ _ _ _ φ hφ)
        (@IsHomLift.fac' _ _ _ _ (bunStack X P).p _ _ _ _ _ φ hφ)⟩
  isStronglyCocartesian {a b : BundlesOfType X π V} (φ : a ⟶ b) :=
    ClassicalPrestack.isStronglyCocartesian_of_unique (BundlesOfType.toAlgebra X π V) φ
      fun {c : BundlesOfType X π V} g (φ' : a ⟶ c) h => by
        obtain ⟨χ, ⟨hχ, hc⟩, hu⟩ := (bunStack X P).existsUnique_factor φ.right φ'.right g h.symm
        refine ⟨StructuredArrow.homMk χ ?_, ⟨hχ, StructuredArrow.ext _ _ hc⟩, fun χ' hχ' =>
          StructuredArrow.ext _ _ (hu χ'.right ⟨hχ'.1, congrArg (·.right) hχ'.2⟩)⟩
        exact (congrArg (· ≫ _) (StructuredArrow.w φ)).symm.trans ((Category.assoc _ _ _).trans
          ((congrArg (a.hom ≫ ·) (((inducedFunctor X π).map_comp _ _).symm.trans
            (congrArg _ hc))).trans (StructuredArrow.w φ')))

variable {X π} {c : Contraction P} {c' : Contraction M} {V V₀ : BunPoint X M}

/-- **The bundles of type `V` with a push to a given bundle**, as a prestack in groupoids. -/
abbrev TypePush.pushPrestack (t : TypePush c' V V₀) (c : Contraction P)
    (E₀ : BundlesOfType X π V₀) : ClassicalPrestack k :=
  elementsPrestack (bundlesOfType X π V) (t.pushes c E₀)

end MainEquivalence

end
