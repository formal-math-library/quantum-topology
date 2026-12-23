/-
Adjunctions of bimodule categories are adjunctions in a 2-category.
-/
import Canon.Lemmas.CategoryTheory.Bicategory.Zigzag
import Canon.Lemmas.TensorCat.HomotopyTwoCategory

/-!
# Adjunctions of bimodule categories

An adjunction between two bimodule categories is an adjunction in the 2-category of finite tensor
categories, finite bimodule categories and isomorphism classes of bimodule functors.

## Main results

* `TensorCat.HomotopyTwoCategory.nonempty_adjunction_iff`: adjunctions.
* `TensorCat.HomotopyTwoCategory.nonempty_adjunctionChain_iff`: infinite chains of adjunctions.
-/

noncomputable section

universe u

open CategoryTheory Bicategory

open StatementNotions (HomotopyOneCategory)

open StatementNotions.HomotopyOneCategory (homMk homMk_eq_iff)

namespace TensorCat.HomotopyTwoCategory

open FinBimodCat

variable {k : Type u} [Field k] {A B : FinTensorCat.{u, u, u + 1} k} {F : FinBimodCat k A B}
  {G : FinBimodCat k B A} {GF : FinBimodCat k A A} {FG : FinBimodCat k B B} {c : Composite F G GF}
  {d : Composite G F FG}

/-- The zigzag at the left adjoint does not depend on the composites. -/
theorem left_zigzag_eq {X Y : FinBimodCat k A B} {cX : Composite GF F X} {cY : Composite F FG Y}
    {a : X ⟶ Y} (ha : Composite.IsAssociator c cX d cY a)
    (u : (⟨regular A⟩ : HomotopyOneCategory (FinBimodCat k A A)) ⟶ ⟨GF⟩)
    (v : (⟨FG⟩ : HomotopyOneCategory (FinBimodCat k B B)) ⟶ ⟨regular B⟩) :
    induced (prod (regular A) F) (prod (prodCat F G) F) (u ≫ (comparison c (prod F G)).hom) (𝟙 _) ≫
        (associator F G F).hom ≫ induced (prod F (prodCat G F)) (prod F (regular B)) (𝟙 _)
          ((comparison (prod G F) d).hom ≫ v) =
      (comparison (prod (regular A) F) (Composite.leftUnit F)).hom ≫
        (induced (Composite.leftUnit F) cX u (𝟙 _) ≫ homMk a ≫
          induced cY (Composite.rightUnit F) (𝟙 _) v) ≫
            (comparison (prod F (regular B)) (Composite.rightUnit F)).inv := by
  obtain ⟨a₀, ha₀, h₀⟩ := exists_associator_hom F G F
  have e := induced_comp_associator ha ha₀ (𝟙 _) (𝟙 _) (𝟙 _)
  have h : induced (prod (regular A) F) (prod (prodCat F G) F)
      (u ≫ (comparison c (prod F G)).hom) (𝟙 _) = induced (prod (regular A) F) cX u (𝟙 _) ≫
        induced cX (prod (prodCat F G) F) (induced c (prod F G) (𝟙 _) (𝟙 _)) (𝟙 _) :=
    (induced_comp_eq rfl (Category.comp_id _)).symm
  rw [h₀, h, Category.assoc, reassoc_of% e]
  simp only [comparison_hom, comparison_inv, induced_comp, induced_comp_assoc, Category.assoc,
    Category.comp_id, Category.id_comp, induced_id]

/-- The zigzag at the right adjoint does not depend on the composites. -/
theorem right_zigzag_eq {X Y : FinBimodCat k B A} {cX : Composite G GF X} {cY : Composite FG G Y}
    {a : Y ⟶ X} {a' : X ⟶ Y} (ha : Composite.IsAssociator d cY c cX a)
    (h₁ : Nonempty (a' ≫ a ≅ 𝟙 X))
    (u : (⟨regular A⟩ : HomotopyOneCategory (FinBimodCat k A A)) ⟶ ⟨GF⟩)
    (v : (⟨FG⟩ : HomotopyOneCategory (FinBimodCat k B B)) ⟶ ⟨regular B⟩) :
    induced (prod G (regular A)) (prod G (prodCat F G)) (𝟙 _) (u ≫ (comparison c (prod F G)).hom) ≫
        (associator G F G).inv ≫ induced (prod (prodCat G F) G) (prod (regular B) G)
          ((comparison (prod G F) d).hom ≫ v) (𝟙 _) =
      (comparison (prod G (regular A)) (Composite.rightUnit G)).hom ≫
        (induced (Composite.rightUnit G) cX (𝟙 _) u ≫ homMk a' ≫
          induced cY (Composite.leftUnit G) v (𝟙 _)) ≫
            (comparison (prod (regular B) G) (Composite.leftUnit G)).inv := by
  obtain ⟨a₀, ha₀, h₀⟩ := exists_associator_hom G F G
  have e : induced cX (prod G (prodCat F G)) (𝟙 _) (induced c (prod F G) (𝟙 _) (𝟙 _)) ≫
      (associator G F G).inv = homMk a' ≫ induced cY (prod (prodCat G F) G)
        (induced d (prod G F) (𝟙 _) (𝟙 _)) (𝟙 _) := by
    have h₁ : homMk a' ≫ homMk a = 𝟙 _ := homMk_eq_iff.2 h₁
    rw [Iso.comp_inv_eq, h₀, Category.assoc, induced_comp_associator ha ha₀, reassoc_of% h₁]
  have h : induced (prod G (regular A)) (prod G (prodCat F G)) (𝟙 _)
      (u ≫ (comparison c (prod F G)).hom) = induced (prod G (regular A)) cX (𝟙 _) u ≫
        induced cX (prod G (prodCat F G)) (𝟙 _) (induced c (prod F G) (𝟙 _) (𝟙 _)) :=
    (induced_comp_eq (Category.comp_id _) rfl).symm
  rw [h, Category.assoc, reassoc_of% e]
  simp only [comparison_hom, comparison_inv, induced_comp, induced_comp_assoc, Category.assoc,
    Category.comp_id, Category.id_comp, induced_id]

/-- The first triangle identity of an adjunction of the 2-category is the zigzag at the left
adjoint. -/
theorem left_triangle_iff {X Y : FinBimodCat k A B} {cX : Composite GF F X} {cY : Composite F FG Y}
    {a : X ⟶ Y} (ha : Composite.IsAssociator c cX d cY a) {η : regular A ⟶ GF} {ε : FG ⟶ regular B}
    {h₁ : F ⟶ X} {h₂ : Y ⟶ F} (hh₁ : (Composite.leftUnit F).IsInduced cX η (𝟙 F) h₁)
    (hh₂ : cY.IsInduced (Composite.rightUnit F) (𝟙 F) ε h₂) :
    leftZigzag (f := hom F) (g := hom G) (homMk η ≫ (comparison c (prod F G)).hom)
        ((comparison (prod G F) d).hom ≫ homMk ε) = (λ_ (hom F)).hom ≫ (ρ_ (hom F)).inv ↔
      Nonempty (h₁ ≫ a ≫ h₂ ≅ 𝟙 F) := by
  have h : leftZigzag (f := hom F) (g := hom G) (homMk η ≫ (comparison c (prod F G)).hom)
        ((comparison (prod G F) d).hom ≫ homMk ε) =
      (λ_ (hom F)).hom ≫ homMk (h₁ ≫ a ≫ h₂) ≫ (ρ_ (hom F)).inv := by
    refine (leftZigzag_eq _ _).trans ((left_zigzag_eq ha (homMk η) (homMk ε)).trans ?_)
    refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
    exact congrArg₂ (· ≫ ·) (induced_homMk hh₁) (congrArg (_ ≫ ·) (induced_homMk hh₂))
  rw [h, cancel_epi, ← homMk_eq_iff]
  exact ⟨fun h => (cancel_mono (ρ_ (hom F)).inv).1 (h.trans (Category.id_comp _).symm),
    fun h => (congrArg (· ≫ _) h).trans (Category.id_comp _)⟩

/-- The second triangle identity of an adjunction of the 2-category is the zigzag at the right
adjoint. -/
theorem right_triangle_iff {X Y : FinBimodCat k B A} {cX : Composite G GF X}
    {cY : Composite FG G Y} {a : Y ⟶ X} {a' : X ⟶ Y} (ha : Composite.IsAssociator d cY c cX a)
    (ha' : Nonempty (a' ≫ a ≅ 𝟙 X)) {η : regular A ⟶ GF} {ε : FG ⟶ regular B} {h₁ : G ⟶ X}
    {h₂ : Y ⟶ G} (hh₁ : (Composite.rightUnit G).IsInduced cX (𝟙 G) η h₁)
    (hh₂ : cY.IsInduced (Composite.leftUnit G) ε (𝟙 G) h₂) :
    rightZigzag (f := hom F) (g := hom G) (homMk η ≫ (comparison c (prod F G)).hom)
        ((comparison (prod G F) d).hom ≫ homMk ε) = (ρ_ (hom G)).hom ≫ (λ_ (hom G)).inv ↔
      Nonempty (h₁ ≫ a' ≫ h₂ ≅ 𝟙 G) := by
  have h : rightZigzag (f := hom F) (g := hom G) (homMk η ≫ (comparison c (prod F G)).hom)
        ((comparison (prod G F) d).hom ≫ homMk ε) =
      (ρ_ (hom G)).hom ≫ homMk (h₁ ≫ a' ≫ h₂) ≫ (λ_ (hom G)).inv := by
    refine (rightZigzag_eq _ _).trans ((right_zigzag_eq ha ha' (homMk η) (homMk ε)).trans ?_)
    refine congrArg (_ ≫ ·) (congrArg (· ≫ _) ?_)
    exact congrArg₂ (· ≫ ·) (induced_homMk hh₁) (congrArg (_ ≫ ·) (induced_homMk hh₂))
  rw [h, cancel_epi, ← homMk_eq_iff]
  exact ⟨fun h => (cancel_mono (λ_ (hom G)).inv).1 (h.trans (Category.id_comp _).symm),
    fun h => (congrArg (· ≫ _) h).trans (Category.id_comp _)⟩

/-- **Adjunctions of bimodule categories** are the adjunctions in the 2-category of finite tensor
categories, finite bimodule categories and isomorphism classes of bimodule functors. -/
theorem nonempty_adjunction_iff : Nonempty (FinBimodCat.Adjunction F G) ↔
    Nonempty (Bicategory.Adjunction (hom F) (hom G)) := by
  constructor
  · rintro ⟨adj⟩
    obtain ⟨X, Y, cX, cY, h₁, a, h₂, hh₁, ha, hh₂, hz⟩ := adj.left_zigzag
    obtain ⟨X', Y', cX', cY', k₁, b, b', k₂, hk₁, hb, hb₁, -, hk₂, hz'⟩ := adj.right_zigzag
    exact ⟨⟨homMk adj.unit ≫ (comparison adj.compGF (prod F G)).hom,
      (comparison (prod G F) adj.compFG).hom ≫ homMk adj.counit,
      (left_triangle_iff ha hh₁ hh₂).2 hz, (right_triangle_iff hb hb₁ hk₁ hk₂).2 hz'⟩⟩
  · rintro ⟨adj⟩
    obtain ⟨η, hη⟩ := exists_homMk adj.unit
    obtain ⟨ε, hε⟩ := exists_homMk adj.counit
    have hη : homMk η ≫ (comparison (prod F G) (prod F G)).hom = adj.unit :=
      (congrArg (_ ≫ ·) (induced_id _)).trans ((Category.comp_id _).trans hη)
    have hε : (comparison (prod G F) (prod G F)).hom ≫ homMk ε = adj.counit :=
      (congrArg (· ≫ _) (induced_id _)).trans ((Category.id_comp _).trans hε)
    obtain ⟨X, ⟨cX⟩⟩ := exists_composite (prodCat F G) F
    obtain ⟨Y, ⟨cY⟩⟩ := exists_composite F (prodCat G F)
    obtain ⟨a, -, ha, -, -⟩ := Composite.exists_isAssociator (prod F G) cX (prod G F) cY
    obtain ⟨h₁, hh₁⟩ := exists_isInduced (Composite.leftUnit F) cX η (𝟙 F)
    obtain ⟨h₂, hh₂⟩ := exists_isInduced cY (Composite.rightUnit F) (𝟙 F) ε
    obtain ⟨X', ⟨cX'⟩⟩ := exists_composite G (prodCat F G)
    obtain ⟨Y', ⟨cY'⟩⟩ := exists_composite (prodCat G F) G
    obtain ⟨b, b', hb, hb₁, hb₂⟩ := Composite.exists_isAssociator (prod G F) cY' (prod F G) cX'
    obtain ⟨k₁, hk₁⟩ := exists_isInduced (Composite.rightUnit G) cX' (𝟙 G) η
    obtain ⟨k₂, hk₂⟩ := exists_isInduced cY' (Composite.leftUnit G) ε (𝟙 G)
    exact ⟨⟨_, prod F G, _, prod G F, η, ε,
      ⟨X, Y, cX, cY, h₁, a, h₂, hh₁, ha, hh₂, (left_triangle_iff ha hh₁ hh₂).1
        ((congrArg₂ (leftZigzag (f := hom F) (g := hom G)) hη hε).trans adj.left_triangle)⟩,
      ⟨X', Y', cX', cY', k₁, b, b', k₂, hk₁, hb, hb₂, hb₁, hk₂,
        (right_triangle_iff hb hb₂ hk₁ hk₂).1
          ((congrArg₂ (rightZigzag (f := hom F) (g := hom G)) hη hε).trans adj.right_triangle)⟩⟩⟩

/-- **Infinite chains of adjunctions** of bimodule categories are those of the 2-category. -/
theorem nonempty_adjunctionChain_iff : Nonempty (AdjunctionChain F) ↔
    ∃ (f : ℤ → ((⟨A⟩ : HomotopyTwoCategory k) ⟶ ⟨B⟩))
      (g : ℤ → ((⟨B⟩ : HomotopyTwoCategory k) ⟶ ⟨A⟩)), f 0 = hom F ∧
        ∀ n, Nonempty (f n ⊣ g n) ∧ Nonempty (g n ⊣ f (n + 1)) := by
  constructor
  · rintro ⟨c⟩
    exact ⟨fun n => hom (c.forward n), fun n => hom (c.backward n), congrArg hom c.forward_zero,
      fun n => ⟨nonempty_adjunction_iff.1 ⟨c.adjunction n⟩,
        nonempty_adjunction_iff.1 ⟨c.adjunction' n⟩⟩⟩
  · rintro ⟨f, g, h, hfg⟩
    exact ⟨⟨fun n => (f n).as, fun n => (g n).as, congrArg HomotopyOneCategory.as h,
      fun n => (nonempty_adjunction_iff.2 (hfg n).1).some,
      fun n => (nonempty_adjunction_iff.2 (hfg n).2).some⟩⟩

end TensorCat.HomotopyTwoCategory

end
