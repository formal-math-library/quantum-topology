import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TwoCoherence
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.UnitMorita

/-!
# A product of collages as a level diagram on two points

A product of two collages is the value at the two points of a level diagram on two points with the
trivial collage at the empty colour and copowers for the splittings with an empty part. If the
collages are diagrams of the Morita 3-category and the product is a Deligne product on every
category of cells, it is one of the Morita 3-category.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4; Lischka, Generalised
6j symbols over the category of G-graded vector spaces, arXiv:2409.09055, Definition 2.7; Kong,
Zheng, Semisimple and separable algebras in multi-fusion categories, arXiv:1706.06904, Remark 2.9
(after Segal, 1974).
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w

variable {k : Type w} [Field k] {P : Type} [Preorder P] {A B C : Collage k P}

open UnitVect

namespace LevelData

/-- The level diagram on two points of a product of collages, with canonical unit data. -/
def ofProduct (Φ : CollageProduct A B C) : LevelData k 2 P where
  collage S := twoCollage A B C (twoColour S)
  prod s := twoProd Φ (.ofSum s)
  one hS := twoOne A B C (twoColour_eq_none hS)
  α h₁ h₂ h₃ h₄ _ _ h := twoα Φ (.ofSum h₁) (.ofSum h₂) (.ofSum h₃) (.ofSum h₄) h
  σ h₁ h₂ _ _ h := twoσ Φ (.ofSum h₁) (.ofSum h₂) h
  υ hE h₁ _ _ h := twoυ Φ (twoColour_eq_none hE) (.ofSum h₁) h
  α_naturality _ _ _ _ _ _ h _ _ f _ _ g _ _ e := twoα_naturality _ _ _ _ h f g e
  σ_naturality _ _ _ _ h _ _ f _ _ g := twoσ_naturality _ _ h f g
  υ_naturality _ _ _ _ h _ _ f := twoυ_naturality _ _ h f
  α_comp _ _ _ _ _ _ _ h h' := twoα_comp _ _ _ _ h h'
  α_unit _ _ _ _ i := twoα_unit _ _ _ _ i
  σ_comp _ _ _ _ _ h h' := twoσ_comp _ _ h h'
  σ_unit _ _ i := twoσ_unit _ _ i
  υ_comp _ _ _ _ _ h h' := twoυ_comp _ _ h h'
  υ_unit _ _ i := twoυ_unit _ _ i
  α_pentagon _ _ _ _ _ _ _ _ _ _ _ _ h := twoα_pentagon _ _ _ _ _ _ _ _ _ _ h
  σ_hexagon _ _ _ _ _ _ _ _ _ _ _ h := twoσ_hexagon _ _ _ _ _ _ _ _ _ h
  σ_σ _ _ _ _ h := twoσ_σ _ _ h
  α_υ _ _ _ _ _ _ h := twoα_υ _ _ _ _ h

/-- The diagram on two points of a Deligne product of Morita diagrams is one of the Morita
3-category. -/
theorem isMoritaLevel_ofProduct {Φ : CollageProduct A B C} (hA : A.IsMoritaDiagram)
    (hB : B.IsMoritaDiagram) (hC : C.IsMoritaDiagram)
    (hΦ : ∀ i j h, IsDeligneProduct k (Φ.functor i j h)) : (ofProduct Φ).IsMoritaLevel where
  isMoritaDiagram S := by
    have key : ∀ c, (twoCollage A B C c).IsMoritaDiagram := by
      rintro (_ | _ | _ | _)
      exacts [isMoritaDiagram_trivialCollage, hA, hB, hC]
    exact key _
  isDeligneProduct {T U W} s i j h := by
    have key : ∀ {t u w : Option TwoPart} (p : TwoSplit t u w),
        IsDeligneProduct k ((twoProd Φ p).functor i j h) := by
      intro t u w p
      cases p with
      | left c => exact Copower.isDeligneProduct _
      | right p => exact (Copower.isDeligneProduct _).flip
      | pair => exact hΦ i j h
      | swap => exact (hΦ i j h).flip
    exact key _
  isUnitCollage {S} hS i j h := by
    have key : ∀ c (hc : c = none),
        Function.Bijective (fun r : k ↦ r • 𝟙 ((twoOne A B C hc).cell i j h)) ∧
          ∀ X : (twoCollage A B C c).Cell i j h, ∃ (r : ℕ)
            (ι : Fin r → ((twoOne A B C hc).cell i j h ⟶ X))
            (π : Fin r → (X ⟶ (twoOne A B C hc).cell i j h)), ∑ s, π s ≫ ι s = 𝟙 X := by
      rintro c rfl
      refine ⟨bijective_smul_id, fun X ↦ ?_⟩
      obtain ⟨n, f, g, e⟩ := exists_sum_unit X
      exact ⟨n, g, f, e⟩
    exact key _ (twoColour_eq_none hS)

end LevelData

end Canon

end
