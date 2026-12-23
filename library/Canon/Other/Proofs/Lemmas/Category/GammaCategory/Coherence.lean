import Canon.Other.Proofs.Category.GammaCategory
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Braided functors from sums of images

A functor into the category underlying a diagram of categories over finite pointed sets is
braided monoidal as soon as it has a natural comparison which at triples, at pairs and at single
objects is the comparison of a lift with its folds.

## Main definitions

* `Canon.GammaCategory.Adds`: a comparison agrees at a lift with the sum of two images.

## Main results

* `Canon.GammaCategory.exists_braided`.
-/

open CategoryTheory MonoidalCategory

namespace Canon

-- tensor products are those of the monoidal category, rather than of its bare operations
attribute [local instance high] MonoidalCategory.toMonoidalCategoryStruct

section

variable {D : Type*} [Category D] [MonoidalCategory D]
  {a b c ab bc abc x y z xy yz xyz xyz' : D}

/-- Associativity of comparisons which are presented by associative sums. -/
theorem associativity_of_presentation (A : a ≅ x) (B : b ≅ y) (C : c ≅ z) (AB : ab ≅ xy)
    (BC : bc ≅ yz) (ABC : abc ≅ xyz) (ABC' : abc ≅ xyz') {s₁ : a ⊗ b ⟶ ab} {s₂ : b ⊗ c ⟶ bc}
    {s₃ : ab ⊗ c ⟶ abc} {s₄ : a ⊗ bc ⟶ abc}
    (hs : (α_ a b c).hom ≫ (𝟙 a ⊗ₘ s₂) ≫ s₄ = (s₁ ⊗ₘ 𝟙 c) ≫ s₃)
    {μ₁ : x ⊗ y ⟶ xy} {μ₂ : y ⊗ z ⟶ yz} {μ₃ : xy ⊗ z ⟶ xyz} {μ₄ : x ⊗ yz ⟶ xyz'}
    {g : xyz ⟶ xyz'} (h₁ : (A.hom ⊗ₘ B.hom) ≫ μ₁ = s₁ ≫ AB.hom)
    (h₂ : (B.hom ⊗ₘ C.hom) ≫ μ₂ = s₂ ≫ BC.hom) (h₃ : (AB.hom ⊗ₘ C.hom) ≫ μ₃ = s₃ ≫ ABC.hom)
    (h₄ : (A.hom ⊗ₘ BC.hom) ≫ μ₄ = s₄ ≫ ABC'.hom) (hg : ABC.hom ≫ g = ABC'.hom) :
    μ₁ ▷ z ≫ μ₃ ≫ g = (α_ x y z).hom ≫ x ◁ μ₂ ≫ μ₄ := by
  rw [← cancel_epi ((A.hom ⊗ₘ B.hom) ⊗ₘ C.hom)]
  have l : ((A.hom ⊗ₘ B.hom) ⊗ₘ C.hom) ≫ μ₁ ▷ z =
      (s₁ ⊗ₘ 𝟙 c) ≫ (AB.hom ⊗ₘ C.hom) := by
    rw [← tensorHom_id, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₁, Category.comp_id,
      Category.id_comp]
  have r : (A.hom ⊗ₘ B.hom ⊗ₘ C.hom) ≫ x ◁ μ₂ = (𝟙 a ⊗ₘ s₂) ≫ (A.hom ⊗ₘ BC.hom) := by
    rw [← id_tensorHom, tensorHom_comp_tensorHom, tensorHom_comp_tensorHom, h₂, Category.comp_id,
      Category.id_comp]
  rw [← Category.assoc, l, Category.assoc, ← Category.assoc (_ ⊗ₘ C.hom), h₃, Category.assoc, hg,
    associator_naturality_assoc, reassoc_of% r, h₄, reassoc_of% hs]

/-- Unitality of a comparison which is presented by a sum with the unit. -/
theorem left_unitality_of_presentation {e w o : D} (A : a ≅ x) (E : e ≅ o) (AE : w ≅ xy)
    {v : 𝟙_ D ⟶ e} {s : e ⊗ a ⟶ w} {lw : w ⟶ a} (hl : (λ_ a).hom = (v ⊗ₘ 𝟙 a) ≫ s ≫ lw)
    {u : 𝟙_ D ⟶ o} (hu : v ≫ E.hom = u) {μ : o ⊗ x ⟶ xy} {g : xy ⟶ x}
    (h : (E.hom ⊗ₘ A.hom) ≫ μ = s ≫ AE.hom) (hg : AE.hom ≫ g = lw ≫ A.hom) :
    (λ_ x).hom = u ▷ x ≫ μ ≫ g := by
  rw [← cancel_epi (𝟙_ D ◁ A.hom), leftUnitor_naturality, hl, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, Category.id_comp, Category.comp_id, ← hu]
  calc ((v ⊗ₘ 𝟙 a) ≫ s ≫ lw) ≫ A.hom = (v ⊗ₘ 𝟙 a) ≫ (s ≫ AE.hom) ≫ g := by
        rw [Category.assoc, Category.assoc, Category.assoc, hg]
    _ = ((v ≫ E.hom) ⊗ₘ A.hom) ≫ μ ≫ g := by
        rw [← h, ← Category.assoc, ← Category.assoc, tensorHom_comp_tensorHom, Category.id_comp,
          Category.assoc]

/-- Compatibility with the braiding of a comparison presented by exchanged sums. -/
theorem braiding_of_presentation [BraidedCategory D] {w : D} (A : a ≅ x) (B : b ≅ y)
    (S : w ≅ xy) (S' : w ≅ xyz) {s : a ⊗ b ⟶ w} {s' : b ⊗ a ⟶ w}
    (hs : (β_ a b).hom ≫ s' = s) {μ : x ⊗ y ⟶ xy} {μ' : y ⊗ x ⟶ xyz} {g : xy ⟶ xyz}
    (h : (A.hom ⊗ₘ B.hom) ≫ μ = s ≫ S.hom) (h' : (B.hom ⊗ₘ A.hom) ≫ μ' = s' ≫ S'.hom)
    (hg : S.hom ≫ g = S'.hom) : μ ≫ g = (β_ x y).hom ≫ μ' := by
  rw [← cancel_epi (A.hom ⊗ₘ B.hom), ← Category.assoc, h, Category.assoc, hg,
    BraidedCategory.braiding_naturality_assoc, h', ← Category.assoc, hs]

end

namespace GammaCategory

open SegalGamma

variable {P : GammaCategory} {E : Type*} [Category E] [MonoidalCategory E]
  (G : E ⥤ P.Underlying) (μ : ∀ X Y, G.obj X ⊗ G.obj Y ≅ G.obj (X ⊗ Y)) {m : ℕ}
  {a b c : SegalGamma.mk m ⟶ SegalGamma.mk 1}

/-- At an object of a level whose images present `X`, `Y` and `X ⊗ Y`, the comparison is that of
the sum of its images with the image of their sum. -/
def Adds (e : IsSum a b c) (W : P.Level m) {X Y : E} (A : (P.pr a).obj W ≅ G.obj X)
    (B : (P.pr b).obj W ≅ G.obj Y) (C : (P.pr c).obj W ≅ G.obj (X ⊗ Y)) : Prop :=
  (A.hom ⊗ₘ B.hom) ≫ (μ X Y).hom = (sumIso e W).hom ≫ C.hom

variable [SymmetricCategory E] (u : P.unitObj ≅ G.obj (𝟙_ E))

/-- A functor with a natural comparison presented at lifts of triples, pairs and single objects is
braided monoidal with that comparison. -/
theorem exists_braided
    (natural_left : ∀ {X Y : E} (f : X ⟶ Y) (Z : E),
      G.map f ▷ G.obj Z ≫ (μ Y Z).hom = (μ X Z).hom ≫ G.map (f ▷ Z))
    (natural_right : ∀ (Z : E) {X Y : E} (f : X ⟶ Y),
      G.obj Z ◁ G.map f ≫ (μ Z Y).hom = (μ Z X).hom ≫ G.map (Z ◁ f))
    (triples : ∀ X Y Z : E, ∃ (W : P.Level 3) (A : (P.pr (proj 3 0)).obj W ≅ G.obj X)
      (B : (P.pr (proj 3 1)).obj W ≅ G.obj Y) (C : (P.pr (proj 3 2)).obj W ≅ G.obj Z)
      (AB : (P.pr first₂).obj W ≅ G.obj (X ⊗ Y)) (BC : (P.pr last₂).obj W ≅ G.obj (Y ⊗ Z))
      (ABC : (P.pr (sumMap 3)).obj W ≅ G.obj ((X ⊗ Y) ⊗ Z))
      (ABC' : (P.pr (sumMap 3)).obj W ≅ G.obj (X ⊗ Y ⊗ Z)),
      Adds G μ isSum_first₂ W A B AB ∧ Adds G μ isSum_last₂ W B C BC ∧
        Adds G μ isSum_first₂_last W AB C ABC ∧ Adds G μ isSum_first_last₂ W A BC ABC' ∧
          ABC.hom ≫ G.map (α_ X Y Z).hom = ABC'.hom)
    (pairs : ∀ X Y : E, ∃ (W : P.Level 2) (A : (P.pr (proj 2 0)).obj W ≅ G.obj X)
      (B : (P.pr (proj 2 1)).obj W ≅ G.obj Y) (C : (P.pr (sumMap 2)).obj W ≅ G.obj (X ⊗ Y))
      (C' : (P.pr (sumMap 2)).obj W ≅ G.obj (Y ⊗ X)),
      Adds G μ isSum_two W A B C ∧ Adds G μ isSum_two.symm W B A C' ∧
        C.hom ≫ G.map (β_ X Y).hom = C'.hom)
    (singles : ∀ X : E, ∃ (W : P.Level 1) (O : (P.pr (base 1)).obj W ≅ G.obj (𝟙_ E))
      (A : (P.pr (proj 1 0)).obj W ≅ G.obj X)
      (C : (P.pr (proj 1 0)).obj W ≅ G.obj (𝟙_ E ⊗ X)),
      Adds G μ (isSum_base_left (proj 1 0)) W O A C ∧ (baseIso W).hom ≫ O.hom = u.hom ∧
        C.hom ≫ G.map (λ_ X).hom = A.hom) :
    ∃ (_ : G.Braided), ∀ X Y, Functor.LaxMonoidal.μ G X Y = (μ X Y).hom := by
  have braided : ∀ X Y, (μ X Y).hom ≫ G.map (β_ X Y).hom =
      (β_ (G.obj X) (G.obj Y)).hom ≫ (μ Y X).hom := fun X Y ↦ by
    obtain ⟨W, A, B, C, C', h, h', hg⟩ := pairs X Y
    exact braiding_of_presentation A B C C' (braidIso_eq isSum_two W) h h' hg
  have left : ∀ X, (λ_ (G.obj X)).hom = u.hom ▷ G.obj X ≫ (μ (𝟙_ E) X).hom ≫ G.map (λ_ X).hom :=
    fun X ↦ by
      obtain ⟨W, O, A, C, h, hu, hg⟩ := singles X
      exact left_unitality_of_presentation A O C (lw := 𝟙 _)
        ((leftIso_eq (proj 1 0) W).trans (by simp [leftAt]; rfl)) hu h
        (hg.trans (Category.id_comp _).symm)
  let core : G.CoreMonoidal :=
    { εIso := u
      μIso := μ
      μIso_hom_natural_left := fun f Z ↦ natural_left f Z
      μIso_hom_natural_right := fun Z f ↦ natural_right Z f
      associativity := fun X Y Z ↦ by
        obtain ⟨W, A, B, C, AB, BC, ABC, ABC', h₁, h₂, h₃, h₄, hg⟩ := triples X Y Z
        exact associativity_of_presentation A B C AB BC ABC ABC'
          (assocIso_eq isSum_first₂ isSum_last₂ isSum_first₂_last isSum_first_last₂ W)
          h₁ h₂ h₃ h₄ hg
      left_unitality := left
      right_unitality := fun X ↦ by
        rw [← braiding_leftUnitor, left, ← BraidedCategory.braiding_naturality_right_assoc,
          ← reassoc_of% braided, ← G.map_comp, braiding_leftUnitor] }
  exact ⟨{ toMonoidal := core.toMonoidal, braided := braided }, fun X Y ↦ rfl⟩

end GammaCategory

end Canon
