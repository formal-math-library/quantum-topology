import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistCalculus

/-!
# Coefficients along a composite

The coefficient of a crystal along a composite of two maps, twisted by a function from the middle,
is a direct image of the twisted direct image along the first map.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.nonempty_coefficient_comp_iso`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry

namespace SatakeTheory.CoarseFunctor.Joint

/-- **Coefficients along a composite**, twisted by a function from the middle. -/
theorem nonempty_coefficient_comp_iso {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} {w : X.obj} [Algebra.Smooth k (X.p.obj w)] {S B : Type u}
    [CommRing S] [Algebra k S] [Algebra.Smooth k S] [CommRing B] [Algebra k B] [Algebra.Smooth k B]
    (f : S →ₐ[k] B) (g : B →ₐ[k] X.p.obj w) (ψ : B) :
    Nonempty (coefficient w (g.comp f) (g ψ) ≅
      chartComplex w ⋙ directImage g ⋙ exponentialTwist ψ ⋙ directImage f) := by
  obtain ⟨e⟩ := nonempty_exponentialTwist_directImage g ψ
  exact ⟨Functor.isoWhiskerLeft (chartComplex w)
    (Functor.isoWhiskerLeft (exponentialTwist (g ψ)) (directImageComp f g) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e (directImage f) ≪≫
        Functor.associator _ _ _)⟩

end SatakeTheory.CoarseFunctor.Joint

end
