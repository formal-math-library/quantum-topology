import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.ProductFunctor.Coherence

/-!
# Products of functors of centred bimodules

Functors of centred bimodules `M ⟶ M'` and `N ⟶ N'` have a product between any products of
`M`, `N` and of `M'`, `N'`.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*, Section 4.2.
-/

open CategoryTheory Limits MonoidalCategory
open scoped CategoryTheory.Prod

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A A' B B' PA PB : BraidedTensorCat.{w, v, u} k}
  {πA : BraidedTensorCatProduct A A' PA} {πB : BraidedTensorCatProduct B B' PB}
  {C C₁ : CentralAlgebra A B} {D D₁ : CentralAlgebra A' B'} {E E₁ : CentralAlgebra PA PB}
  {π : CentralAlgebraProduct πA πB C D E} {π₁ : CentralAlgebraProduct πA πB C₁ D₁ E₁}
  {M M' : CenteredBimodule C C₁} {N N' : CenteredBimodule D D₁} {Z Z' : CenteredBimodule E E₁}
  (b : CenteredBimoduleProduct π π₁ M N Z) (b' : CenteredBimoduleProduct π π₁ M' N' Z')
  (F : CenteredBimodule.Hom M M') (G : CenteredBimodule.Hom N N')

/-- Two functors of centred bimodules have a product. -/
theorem exists_isProductFunctor : ∃ H, IsProductFunctor b b' F G H := by
  obtain ⟨H, hH, φ, hφ⟩ := b.exists_functor b' F G
  obtain ⟨μ₁, hl₁, hr₁, hp₁⟩ := b.exists_leftComparison b' F G hH φ hφ
  obtain ⟨μ₂, hr₂, hl₂, hp₂⟩ := b.exists_rightComparison b' F G hH φ hφ
  let S : BimoduleFunctor k E.carrier E₁.carrier Z.carrier Z'.carrier :=
    { toFunctor := H
      rightExactLinear := hH.isRightExactLinear k
      leftLinear := leftLinearOfIso μ₁ hl₁ hr₁
        (b.leftComparison_assoc b' F G hH φ hφ μ₁ hl₁ hr₁ hp₁)
        (b.leftComparison_unit b' F G hH φ hφ μ₁ hl₁ hr₁ hp₁)
      rightLinear := rightLinearOfIso μ₂ hr₂ hl₂
        (b.rightComparison_assoc b' F G hH φ hφ μ₂ hr₂ hl₂ hp₂)
        (b.rightComparison_unit b' F G hH φ hφ μ₂ hr₂ hl₂ hp₂)
      μ_middle := b.comparison_middle b' F G hH φ hφ μ₁ hl₁ hr₁ hp₁ μ₂ hr₂ hl₂ hp₂ }
  refine ⟨⟨S, hH.preservesColimits, b.comparison_centeredLeft b' F G hH φ hφ μ₁ hl₁ hr₁ hp₁ μ₂
    hr₂ hl₂ hp₂, b.comparison_centeredRight b' F G hH φ hφ μ₁ hl₁ hr₁ hp₁ μ₂ hr₂ hl₂ hp₂⟩,
    ⟨⟨φ, hφ, fun p m n ↦ ?_, fun m n q ↦ ?_⟩⟩⟩
  · change (μ₁ _ _).hom ≫ H.map _ ≫ _ = _
    rw [hp₁]
    exact b.leftPairIso_spec b' F G φ p m n
  · change (μ₂ _ _).hom ≫ H.map _ ≫ _ = _
    rw [hp₂]
    exact b.rightPairIso_spec b' F G φ m n q

end Canon
