/-
Compatibility of the lineators of a cocontinuous functor with the middle associators.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactRestriction

/-!
# Middle associators and compact objects

* `SharedLemmasB.middle_of_compact`: the lineators of a cocontinuous functor between bimodule
  categories are compatible with the middle associators when they are so on compact objects.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

open Checks.CompactFunctors (isIndCompletion_ι)

namespace SharedLemmasB

variable {A B M N : Type (u + 1)} [Category.{u} A] [Category.{u} B] [Category.{u} M]
  [Category.{u} N] [MonoidalCategory A] [MonoidalCategory B] [IsLocallyFinitelyPresentable.{u} A]
  [IsLocallyFinitelyPresentable.{u} B] [IsLocallyFinitelyPresentable.{u} M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
  [MonoidalLeftAction A N] [MonoidalRightAction B N] [BimoduleCategory A B N]
  [∀ a : A, PreservesColimitsOfSize.{u, u} ((MonoidalLeftAction.curriedAction A M).obj a)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} ((MonoidalLeftAction.curriedAction A M).flip.obj m)]
  [∀ b : B, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction B M).obj b)]
  [∀ m : M, PreservesColimitsOfSize.{u, u} ((MonoidalRightAction.curriedAction B M).flip.obj m)]
  (G : M ⥤ N) [PreservesColimitsOfSize.{u, u} G] [G.LeftLinear A] [G.RightLinear B]

/-- The lineators of a cocontinuous functor are compatible with the middle associators when they
are so on compact objects. -/
theorem middle_of_compact (h : ∀ (a : Compact A) (m : Compact M) (b : Compact B),
    G.map (BimoduleCategory.middleAssocIso a.obj m.obj b.obj).hom ≫
        δₗ G a.obj (m.obj ⊙ᵣ b.obj) ≫ (a.obj ⊴ₗ δᵣ G m.obj b.obj) =
      δᵣ G (a.obj ⊙ₗ m.obj) b.obj ≫ (δₗ G a.obj m.obj ⊵ᵣ b.obj) ≫
        (BimoduleCategory.middleAssocIso a.obj (G.obj m.obj) b.obj).hom) (a : A) (m : M) (b : B) :
    G.map (BimoduleCategory.middleAssocIso a m b).hom ≫ δₗ G a (m ⊙ᵣ b) ≫ (a ⊴ₗ δᵣ G m b) =
      δᵣ G (a ⊙ₗ m) b ≫ (δₗ G a m ⊵ᵣ b) ≫
        (BimoduleCategory.middleAssocIso a (G.obj m) b).hom := by
  have hA (P : A ⥤ N) [PreservesColimitsOfSize.{u, u} P] :=
    preservesFilteredColimits_of_preservesColimits P
  have hB (P : B ⥤ N) [PreservesColimitsOfSize.{u, u} P] :=
    preservesFilteredColimits_of_preservesColimits P
  have hM (P : M ⥤ N) [PreservesColimitsOfSize.{u, u} P] :=
    preservesFilteredColimits_of_preservesColimits P
  have h₁ (a : A) (m : Compact M) (b : Compact B) :
      G.map (BimoduleCategory.middleAssocIso a m.obj b.obj).hom ≫
          δₗ G a (m.obj ⊙ᵣ b.obj) ≫ (a ⊴ₗ δᵣ G m.obj b.obj) =
        δᵣ G (a ⊙ₗ m.obj) b.obj ≫ (δₗ G a m.obj ⊵ᵣ b.obj) ≫
          (BimoduleCategory.middleAssocIso a (G.obj m.obj) b.obj).hom := by
    refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := A))
      (G := (MonoidalLeftAction.curriedAction A M).flip.obj m.obj ⋙
        (MonoidalRightAction.curriedAction B M).obj b.obj ⋙ G) fun a₀ (f : a₀.obj ⟶ a) => ?_
    change G.map ((f ⊵ₗ m.obj) ⊵ᵣ b.obj) ≫ _ = G.map ((f ⊵ₗ m.obj) ⊵ᵣ b.obj) ≫ _
    have hf : (f ⊵ₗ m.obj) ⊵ᵣ b.obj ≫ (BimoduleCategory.middleAssocIso a m.obj b.obj).hom =
        (BimoduleCategory.middleAssocIso a₀.obj m.obj b.obj).hom ≫ f ⊵ₗ (m.obj ⊙ᵣ b.obj) := by
      simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 m.obj) (𝟙 b.obj)
    have hf' : (f ⊵ₗ G.obj m.obj) ⊵ᵣ b.obj ≫
        (BimoduleCategory.middleAssocIso a (G.obj m.obj) b.obj).hom =
        (BimoduleCategory.middleAssocIso a₀.obj (G.obj m.obj) b.obj).hom ≫
          f ⊵ₗ (G.obj m.obj ⊙ᵣ b.obj) := by
      simpa using BimoduleCategory.middleAssocIso_hom_naturality f (𝟙 (G.obj m.obj)) (𝟙 b.obj)
    rw [← G.map_comp_assoc, hf, G.map_comp_assoc, δₗ_naturality_left_assoc,
      ← MonoidalLeftAction.action_exchange, ← Category.assoc (δₗ G a₀.obj _), ← Category.assoc,
      h a₀ m b, δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      δₗ_naturality_left, MonoidalRightAction.comp_actionHomLeft_assoc, hf']
    simp
  have h₂ (a : A) (m : M) (b : Compact B) :
      G.map (BimoduleCategory.middleAssocIso a m b.obj).hom ≫
          δₗ G a (m ⊙ᵣ b.obj) ≫ (a ⊴ₗ δᵣ G m b.obj) =
        δᵣ G (a ⊙ₗ m) b.obj ≫ (δₗ G a m ⊵ᵣ b.obj) ≫
          (BimoduleCategory.middleAssocIso a (G.obj m) b.obj).hom := by
    refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := M))
      (G := (MonoidalLeftAction.curriedAction A M).obj a ⋙
        (MonoidalRightAction.curriedAction B M).obj b.obj ⋙ G) fun m₀ (f : m₀.obj ⟶ m) => ?_
    change G.map ((a ⊴ₗ f) ⊵ᵣ b.obj) ≫ _ = G.map ((a ⊴ₗ f) ⊵ᵣ b.obj) ≫ _
    have hf : (a ⊴ₗ f) ⊵ᵣ b.obj ≫ (BimoduleCategory.middleAssocIso a m b.obj).hom =
        (BimoduleCategory.middleAssocIso a m₀.obj b.obj).hom ≫ a ⊴ₗ (f ⊵ᵣ b.obj) := by
      simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) f (𝟙 b.obj)
    have hf' : (a ⊴ₗ G.map f) ⊵ᵣ b.obj ≫
        (BimoduleCategory.middleAssocIso a (G.obj m) b.obj).hom =
        (BimoduleCategory.middleAssocIso a (G.obj m₀.obj) b.obj).hom ≫
          a ⊴ₗ (G.map f ⊵ᵣ b.obj) := by
      simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (G.map f) (𝟙 b.obj)
    rw [← G.map_comp_assoc, hf, G.map_comp_assoc, δₗ_naturality_right_assoc,
      ← MonoidalLeftAction.actionHomRight_comp, δᵣ_naturality_left,
      MonoidalLeftAction.actionHomRight_comp, ← Category.assoc (δₗ G a _), ← Category.assoc,
      h₁ a m₀ b, δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc,
      δₗ_naturality_right, MonoidalRightAction.comp_actionHomLeft_assoc, hf']
    simp
  refine hom_ext_of_isIndCompletion (isIndCompletion_ι (C := B))
    (G := (MonoidalRightAction.curriedAction B M).flip.obj (a ⊙ₗ m) ⋙ G)
    fun b₀ (f : b₀.obj ⟶ b) => ?_
  change G.map ((a ⊙ₗ m) ⊴ᵣ f) ≫ _ = G.map ((a ⊙ₗ m) ⊴ᵣ f) ≫ _
  have hf : (a ⊙ₗ m) ⊴ᵣ f ≫ (BimoduleCategory.middleAssocIso a m b).hom =
      (BimoduleCategory.middleAssocIso a m b₀.obj).hom ≫ a ⊴ₗ (m ⊴ᵣ f) := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 m) f
  have hf' : (a ⊙ₗ G.obj m) ⊴ᵣ f ≫ (BimoduleCategory.middleAssocIso a (G.obj m) b).hom =
      (BimoduleCategory.middleAssocIso a (G.obj m) b₀.obj).hom ≫ a ⊴ₗ (G.obj m ⊴ᵣ f) := by
    simpa using BimoduleCategory.middleAssocIso_hom_naturality (𝟙 a) (𝟙 (G.obj m)) f
  rw [← G.map_comp_assoc, hf, G.map_comp_assoc, δₗ_naturality_right_assoc,
    ← MonoidalLeftAction.actionHomRight_comp, δᵣ_naturality_right,
    MonoidalLeftAction.actionHomRight_comp, ← Category.assoc (δₗ G a _), ← Category.assoc,
    h₂ a m b₀, δᵣ_naturality_right_assoc, MonoidalRightAction.action_exchange_assoc, hf']
  simp

end SharedLemmasB
