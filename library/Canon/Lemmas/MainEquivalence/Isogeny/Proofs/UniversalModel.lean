import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.PairsLocality
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model

/-!
# Universal maps over a left fibration

A map out of the target of a universal map can be replaced by a left fibration, strictly over a
given map on the source.

## Main result

* `SatakeTheory.MainEquivalence.exists_universalModel`
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization InfinityCat.CatTransfer DerivedGeometry

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [CommRing k] {T Q S : Over (animatedAlgebras k : SSet.{u + 1})}

/-- **A map out of the target of a universal map is a left fibration**, up to an equivalence, and
lies strictly over a given map on the source of the universal map. -/
theorem exists_universalModel {η : T ⟶ Q} (hη : IsUniversalMapTo IsDerivedStack η)
    (hS : leftFibrations S.hom) {f : Q ⟶ S} {g : T ⟶ S}
    (hf : AreNaturallyEquivalentOver S.hom (η ≫ f).left g.left) :
    ∃ (W : Over (animatedAlgebras k)) (φ : W ⟶ S) (e : Q ⟶ W) (η' : T ⟶ W),
      leftFibrations φ.left ∧ IsEquivalenceOver Q.hom W.hom e.left ∧ e ≫ φ = f ∧
        IsUniversalMapTo IsDerivedStack η' ∧ η' ≫ φ = g ∧
        AreNaturallyEquivalentOver W.hom (η ≫ e).left η'.left := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨W, φ, e, r, hW, hφ, hr, heφ, he, hloc⟩ := hη.1.exists_leftFibration_model hS f
  obtain ⟨K, K₀, K₁, hK, -⟩ := hf.exists_invertibleTransformation
  have := leftAnodyne_ι₀ T.left φ.left hφ
  have sq : CommSq (η ≫ e).left ι₀ φ.left K := ⟨by
    rw [K₀, ← Over.comp_left, Category.assoc, heφ]⟩
  have hl : sq.lift ≫ W.hom = fst _ _ ≫ T.hom := by
    rw [← Over.w φ, sq.fac_right_assoc, hK, Over.w (η ≫ f)]
  let η' : T ⟶ W := Over.homMk (ι₁ ≫ sq.lift) (by rw [Category.assoc, hl, ι₁_fst_assoc])
  have h : AreNaturallyEquivalentOver W.hom (η ≫ e).left η'.left :=
    areNaturallyEquivalentOver_of_overHomotopy (T := T) hW sq.lift sq.fac_left rfl hl
  refine ⟨W, φ, e, η', hφ, he, heφ, ⟨hW, isDerivedStack_of_rlp r hr hη.2.1, fun V hV hPV =>
    .of_areNaturallyEquivalentOver hV h ((hη.2.2 V hV hPV).comp (hloc V hV))⟩,
      Over.OverMorphism.ext ?_, h⟩
  exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) sq.fac_right).trans K₁)

end SatakeTheory.MainEquivalence
