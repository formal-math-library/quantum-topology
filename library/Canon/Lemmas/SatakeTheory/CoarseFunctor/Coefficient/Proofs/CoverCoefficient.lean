import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.ConservativeSquares
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.Cocontinuous
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.CoverSquare

/-!
# The projection formula for coefficients

Let `Z` be a product of prestacks `W` and `T`, let `K` be a compact sheaf on `W` and let `T` have a
perfect cover, for example the curve over its de Rham prestack.  The coefficient at `K` is the right
adjoint of the exterior products of `K` with sheaves on `T`.  It satisfies the projection formula:
couniversal arrows out of exterior products stay couniversal after tensoring with sheaves on `T`.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_tensorArrow_of_isPerfectCover`: the statement.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory SSet InfinityCat
  InfinityCat.Operators DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral
  LanglandsSpectral.RankOne CategoryTheory.Triangulated.CompactThick
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftRightColours isTriangulatedRightColours
  commShiftPullback isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  preservesCoproducts_tensorRight Tori.preservesCoproducts_pullbackColourMap

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W Y T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}
  {q : Y ⟶ T}

/-- **The projection formula**: couniversal arrows out of exterior products with a compact sheaf
stay couniversal after tensoring with sheaves on the base. -/
theorem bijective_tensorArrow_of_isPerfectCover (hq : IsPerfectCover q)
    (hZ : IsIso (prod.lift w p)) {K : ColoursQCoh hm W}
    (hK : factorsFiniteSums.{u} (ColoursQCoh hm W) K) {V : ColoursQCoh hm T} {A : ColoursQCoh hm Z}
    {θ : (pullbackColourMap hm p).obj V ⊗ (pullbackColourMap hm w).obj K ⟶ A}
    (hθ : ∀ U, Function.Bijective fun φ : U ⟶ V => (pullbackColourMap hm p).map φ ▷ _ ≫ θ)
    (N U : ColoursQCoh hm T) : Function.Bijective fun φ : U ⟶ N ⊗ V =>
      (pullbackColourMap hm p).map φ ▷ _ ≫ tensorArrow _ N θ := by
  obtain ⟨a, s, hs, ha, hu⟩ :=
    exists_coverSquare hm hZ hq.isUniversallyLeftAdjointable hq.leftFibrations
  have : (pullbackColourMap hm q).IsRightAdjoint :=
    isRightAdjoint_colourPullback hm hq.isUniversallyLeftAdjointable
  let K₁ := (pullbackColourMap hm w).obj K
  have e : (pullbackColourMap hm (prod.fst W Y)).obj K = (pullbackColourMap hm a).obj K₁ :=
    ha ▸ Subtype.ext (congrArg (fun h : _ ⟶ _ =>
      (Truncated.mapHomotopyCategory ((truncation 2).map h)).obj K.1) (pullback_comp a w))
  have hY : ∀ {V A} {θ : (pullbackColourMap hm (prod.snd W Y)).obj V ⊗
      (pullbackColourMap hm a).obj K₁ ⟶ A}, (∀ P, Function.Bijective fun φ : P ⟶ V =>
        (pullbackColourMap hm (prod.snd W Y)).map φ ▷ _ ≫ θ) → ∀ N P,
          Function.Bijective fun φ : P ⟶ N ⊗ V =>
            (pullbackColourMap hm (prod.snd W Y)).map φ ▷ _ ≫ tensorArrow _ N θ := by
    rw [← e]
    exact bijective_tensorArrow_of_isPerfectArtinStack hq.isPerfectArtinStack hK
  exact bijective_of_conservative.{u} (Ψ := pullbackColourMap hm p ⋙ tensorRight K₁)
    (squareTensor s K₁) (fun X hX => hq.isZero hm hX) (hu K₁)
    (bijective_map_tensorArrow s (hu K₁) (fun hθ P => hY hθ _ P) hθ) U

end SatakeTheory.CoarseFunctor
