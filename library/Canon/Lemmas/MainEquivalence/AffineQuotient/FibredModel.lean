import Canon.Lemmas.DerivedGeometry.ClassicalEmbed.Stackification
import Canon.Lemmas.DerivedGeometry.ClassifyingPoints.QuotientFibre.Model

/-!
# Stackification over a stack

Let `g : T ⟶ S` be a map to a derived stack. The universal map from `T` to a derived stack `W` can
be chosen so that `g` extends strictly to `W`, by a left fibration. So the points of `W` over one
of `S` are a space that depends on it functorially.
-/

universe u

open CategoryTheory CartesianMonoidalCategory Simplicial SSet InfinityCat
open InfinityCat.LeftLocalization InfinityCat.CatTransfer
open DerivedGeometry

namespace MainEquivalence

/-- A map to a derived stack is a universal map followed by a left fibration. -/
theorem exists_fibredModel {k : Type u} [CommRing k] {T S : Over (animatedAlgebras k)} (g : T ⟶ S)
    (hS : IsDerivedStack S) :
    ∃ (W : Over (animatedAlgebras k)) (η : T ⟶ W) (φ : W ⟶ S), IsUniversalMapTo IsDerivedStack η ∧
      leftFibrations φ.left ∧ η ≫ φ = g := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨Q, η', hη'⟩ := exists_isUniversalMapTo_isDerivedStack T
  obtain ⟨f, hf⟩ := (hη'.2.2 S hS.1 hS).exists_comp_areNaturallyEquivalentOver hS.1 g
  obtain ⟨W, φ, e, r, hW, hφ, hr, heφ, he, hloc⟩ := hη'.1.exists_leftFibration_model hS.1 f
  obtain ⟨K, K₀, K₁, hK, -⟩ := hf.exists_invertibleTransformation
  -- lift the homotopy from its start
  have := leftAnodyne_ι₀ T.left φ.left hφ
  have sq : CommSq (η' ≫ e).left ι₀ φ.left K := ⟨by
    rw [K₀, ← Over.comp_left, Category.assoc, heφ]⟩
  let cyl : Over (animatedAlgebras k) := Over.mk (fst T.left Δ[1] ≫ T.hom)
  have hl : sq.lift ≫ W.hom = fst _ _ ≫ T.hom := by
    rw [← Over.w φ, sq.fac_right_assoc, hK, Over.w (η' ≫ f)]
  let L : cyl ⟶ W := Over.homMk sq.lift hl
  let i₀ : T ⟶ cyl := Over.homMk ι₀ (ι₀_fst_assoc _ T.hom)
  let i₁ : T ⟶ cyl := Over.homMk ι₁ (ι₁_fst_assoc _ T.hom)
  have hL₀ : i₀ ≫ L = η' ≫ e := Over.OverMorphism.ext sq.fac_left
  refine ⟨W, i₁ ≫ L, φ, ⟨hW, isDerivedStack_of_rlp r hr hη'.2.1, fun V hV hPV => ?_⟩, hφ,
    Over.OverMorphism.ext ?_⟩
  · have h₀ : IsLocalAlong i₀ V := isLocalAlong_of_leftAnodyne i₀ (leftAnodyne_ι₀ _) hV
    have hid : IsLocalAlong (𝟙 T) V := isLocalAlong_of_isIso hV _
    let p : cyl ⟶ T := Over.homMk (fst _ _) rfl
    have hp₀ : i₀ ≫ p = 𝟙 T := Over.OverMorphism.ext (ι₀_fst _)
    have hp₁ : i₁ ≫ p = 𝟙 T := Over.OverMorphism.ext (ι₁_fst _)
    have hp : IsLocalAlong p V := h₀.of_comp_left (hp₀ ▸ hid)
    have h₁ : IsLocalAlong i₁ V := IsLocalAlong.of_comp_right hp (hp₁ ▸ hid)
    exact h₁.comp (h₀.of_comp_left (hL₀ ▸ (hη'.2.2 V hV hPV).comp (hloc V hV)))
  · exact (Category.assoc _ _ _).trans ((congrArg (ι₁ ≫ ·) sq.fac_right).trans K₁)

end MainEquivalence
