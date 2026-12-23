import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.UniversalSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Products
import Canon.Lemmas.SatakeTheory.Tori.Equivalence.Proofs.ExteriorArrows

/-!
# Coefficients pulled back from the point

Let `T` be a universally left adjointable prestack, for example the de Rham prestack of a power of a
proper curve, and let `K` and `F` be sheaves on a prestack `W`.  The coefficient of `F` at `K` is
the complex of arrows from `K` to `F`.  Its pullback to `T` is the coefficient at the pullback of
`K` of the pullback of `F` to the product of `W` with `T`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_couniversalSquare_point`: coefficients are kept.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsTheory LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory SSet

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}

/-- **Coefficients are kept by pullback from the point**, naturally in the sheaf `K`. -/
theorem exists_exchange_point (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p)) :
    ∃ e : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm p ≅
      pullbackColourMap hm (toPoint W) ⋙ pullbackColourMap hm w,
      ∀ {K E F} {θ : (pullbackColourMap hm (toPoint W)).obj E ⊗ K ⟶ F},
        (∀ U, Function.Bijective fun φ : U ⟶ E =>
          (pullbackColourMap hm (toPoint W)).map φ ▷ K ≫ θ) →
        ∀ U, Function.Bijective fun φ : U ⟶ (pullbackColourMap hm (toPoint T)).obj E =>
          (pullbackColourMap hm p).map φ ▷ _ ≫ e.hom.app E ▷ _ ≫
            Functor.LaxMonoidal.μ (pullbackColourMap hm w) _ K ≫
              (pullbackColourMap hm w).map θ := by
  obtain ⟨e, -, he⟩ := exists_colourPullback_square (toPoint_ext (p ≫ toPoint T) (w ≫ toPoint W))
  let Q := pullbackColourMap hm w
  let e' : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm p ≅
    pullbackColourMap hm (toPoint W) ⋙ Q := e
  have : (pullbackColourMap hm (toPoint T)).IsRightAdjoint := isRightAdjoint_colourPullback hm hT
  refine ⟨e', fun {K E F θ} hθ U => ?_⟩
  let i : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm p ⋙ tensorRight (Q.obj K) ≅
      (pullbackColourMap hm (toPoint W) ⋙ tensorRight K) ⋙ Q := (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight e' (tensorRight (Q.obj K)) ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (pullbackColourMap hm (toPoint W))
      (Functor.Monoidal.commTensorRight Q K) ≪≫ (Functor.associator _ _ _).symm
  have h := bijective_map_of_universal (Ψ := pullbackColourMap hm (toPoint W) ⋙ tensorRight K) i
    (fun {P R η} hη => ?_) hθ U
  · simpa [i, Q] using h
  have h := isUniversalArrowTo_pullback_tensor hT T.property (isPullback_points_of_isIso hZ)
    (fun A => ⟨_, he A⟩) hη K
  rw [comp_whiskerRight, Category.assoc] at h
  simpa [i] using h

/-- **Coefficients are kept by pullback from the point.** -/
theorem exists_couniversalSquare_point (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p)) (K : ColoursQCoh hm W) :
    ∃ i : pullbackColourMap hm (toPoint T) ⋙ pullbackColourMap hm p ⋙
        tensorRight ((pullbackColourMap hm w).obj K) ≅
      (pullbackColourMap hm (toPoint W) ⋙ tensorRight K) ⋙ pullbackColourMap hm w,
      ∀ {E F} {θ : (pullbackColourMap hm (toPoint W)).obj E ⊗ K ⟶ F},
        (∀ U, Function.Bijective fun φ : U ⟶ E =>
          (pullbackColourMap hm (toPoint W)).map φ ▷ K ≫ θ) →
        ∀ U, Function.Bijective fun φ : U ⟶ (pullbackColourMap hm (toPoint T)).obj E =>
          (pullbackColourMap hm p).map φ ▷ _ ≫ i.hom.app E ≫ (pullbackColourMap hm w).map θ := by
  obtain ⟨e, he⟩ := exists_exchange_point (hm := hm) hT hZ
  refine ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e (tensorRight _) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (pullbackColourMap hm (toPoint W))
      (Functor.Monoidal.commTensorRight _ K) ≪≫ (Functor.associator _ _ _).symm, fun hθ U => ?_⟩
  simpa using he hθ U

end SatakeTheory.CoarseFunctor
