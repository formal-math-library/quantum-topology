import Canon.Lemmas.MainEquivalence.Crystals.Proofs.ChartModule
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.ChartScheme

/-!
# Crystals on an affine scheme, at its universal point

If a prestack has a point with a smooth algebra that maps to every point in exactly one way,
crystals on it are complexes of modules over the operators of the algebra.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.isEquivalence_chartComplex`
-/

noncomputable section

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat
open DerivedGeometry.Prestack (isStableCategory_qcoh underlyingPullback)
open LanglandsStatement (schemeDeRham)

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Crystals on a prestack with a universal point** are complexes of modules. -/
theorem isEquivalence_chartComplex {X : ClassicalPrestack k} {b : X.obj}
    [Algebra.Smooth k (X.p.obj b)] (hb : ∀ x, Nonempty (Unique (b ⟶ x))) :
    (chartComplex b).IsEquivalence := by
  let Y := elementsPrestack X (coyoneda.obj (op b))
  let q := elementsProj X (coyoneda.obj (op b))
  let P := StableHomotopy.map (isStableCategory_qcoh (schemeDeRham (pointSpec b)))
    (isStableCategory_qcoh Y.deRham) (underlyingPullback (deRhamMap (chartToScheme X b)))
  let Q := StableHomotopy.map (isStableCategory_qcoh X.deRham) (isStableCategory_qcoh Y.deRham)
    (underlyingPullback (deRhamMap q))
  have : P.IsEquivalence := isEquivalence_sheafPullback_chartToScheme X b
  have : Q.IsEquivalence := by
    have hs : Function.Surjective (CategoryOfElements.π (coyoneda.obj (op b))).obj := fun x =>
      ⟨⟨x, (hb x).some.default⟩, rfl⟩
    have : (CategoryOfElements.π (coyoneda.obj (op b))).Full := ⟨fun {x y} f =>
      ⟨⟨f, (hb y.1).some.uniq _ |>.trans ((hb y.1).some.uniq _).symm⟩, rfl⟩⟩
    have := (isCoCartesianFamily_moduleFamilyProj k).1.1
    have := quasicategory_dgAlgebra k
    have := quasicategory_moduleFamily k
    exact Prestack.isEquivalence_qcohHo_map_of_rlp _ (MorphismProperty.of_isPullback
      (isPullback_deRhamPoints q)
        (trivialFibrations_nerveMap (CategoryOfElements.π (coyoneda.obj (op b))) hs))
  have h := StableHomotopy.nonempty_iso (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh Y.deRham) (areNaturallyEquivalent_chartToScheme X b)
  rw [StableHomotopy.map_comp (hD := isStableCategory_qcoh _)] at h
  obtain ⟨i⟩ := h
  have : (chartRestriction b ⋙ P).IsEquivalence := Functor.isEquivalence_of_iso i.symm
  have : (chartRestriction b).IsEquivalence := Functor.isEquivalence_of_comp_right _ P
  exact inferInstanceAs (chartRestriction b ⋙ toComplex b).IsEquivalence

end SatakeTheory.CoarseFunctor.Joint

end
