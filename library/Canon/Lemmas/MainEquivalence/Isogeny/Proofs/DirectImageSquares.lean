import Canon.Bridge.Proofs.DerivedGeometry.IndProper.PullbackUniversal
import Canon.Lemmas.DerivedGeometry.IndProper.StrictSquares

/-!
# Base change of direct images along universally left adjointable maps

Let inverse images along a map `w` have left adjoints that every base change keeps. Then the direct
image of a sheaf along any map to the target of `w` changes base along `w`.

## Main results

* `SatakeTheory.CoarseFunctor.couniversal_of_isUniversallyLeftAdjointable`
-/

universe u

open CategoryTheory Opposite DerivedGeometry DerivedGeometry.Prestack Limits

noncomputable section

/-- A couniversal arrow changes base along a square in which universal arrows are kept. -/
theorem CategoryTheory.Functor.bijective_map_of_isUniversalArrowTo {C D C' D' : Type*} [Category* C]
    [Category* D] [Category* C'] [Category* D'] {A : D ⥤ C} {V : C ⥤ C'} {W : D ⥤ D'} {A' : D' ⥤ C'}
    (h : A ⋙ V = W ⋙ A') {N : D} {M : C} {ε : A.obj N ⟶ M} {K₀ : D} {K : D'} {ζ : K ⟶ W.obj K₀}
    (hζ : W.IsUniversalArrowTo ζ) (hζ' : V.IsUniversalArrowTo
      (A'.map ζ ≫ eqToHom (CategoryTheory.Functor.congr_obj h.symm K₀)))
    (hε : Function.Bijective fun g : K₀ ⟶ N => A.map g ≫ ε) :
    Function.Bijective fun g : K ⟶ W.obj N =>
      A'.map g ≫ eqToHom (CategoryTheory.Functor.congr_obj h N).symm ≫ V.map ε := by
  refine (Function.Bijective.of_comp_iff _ (hζ N)).1 ?_
  convert (hζ' M).comp hε using 1
  funext g
  have e := CategoryTheory.Functor.congr_hom h.symm g
  simp only [Functor.comp_map] at e
  simp [e]

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {S T S' T' : Prestack k} {v : S' ⟶ S} {a : S ⟶ T}
  {a' : S' ⟶ T'} {w : T' ⟶ T}

/-- **Direct images change base along universally left adjointable maps.** -/
theorem couniversal_of_isUniversallyLeftAdjointable (hw : IsUniversallyLeftAdjointable w)
    (hw' : SSet.leftFibrations (Hom.points w))
    (sq : IsPullback (Hom.points v) (Hom.points a') (Hom.points a) (Hom.points w))
    (h : v ≫ a = a' ≫ w) {N : qcohHo.obj (op T)} {M : qcohHo.obj (op S)}
    {ε : (sheafPullback a).obj N ⟶ M}
    (hε : ∀ K, Function.Bijective fun g : K ⟶ N => (sheafPullback a).map g ≫ ε)
    (K : qcohHo.obj (op T')) :
    Function.Bijective fun g : K ⟶ (sheafPullback w).obj N => (sheafPullback a').map g ≫
      eqToHom (CategoryTheory.Functor.congr_obj (sheafPullback_square h) N).symm ≫
        (sheafPullback v).map ε := by
  have := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  obtain ⟨K₀, ζ, hζ, -⟩ := hw.exists_isKeptUniversal (isEquivalence_toAnimated k) K
  have hζ' := (hw.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback hw' sq.flip h.symm
    hζ
  exact CategoryTheory.Functor.bijective_map_of_isUniversalArrowTo (sheafPullback_square h) hζ hζ'
    (hε K₀)

end SatakeTheory.CoarseFunctor

end
