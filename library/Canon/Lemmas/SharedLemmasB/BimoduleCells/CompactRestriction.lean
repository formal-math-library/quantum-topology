/-
Restriction of cocontinuous bimodule functors to compact objects.
-/
import Canon.Lemmas.SharedLemmasB.BimoduleCells.CompactObjects
import Canon.Lemmas.SharedLemmasB.BimoduleCells.IndExtension
import Canon.Lemmas.Checks.PrTensor.CompactFunctors

/-!
# Restriction of bimodule functors to compact objects

Cocontinuous bimodule functors that preserve compact objects restrict to right exact bimodule
functors on the compact objects. This file shows that the restriction functor is fully faithful.

* `SharedLemmasB.compactRestriction`: the restriction functor.
* `SharedLemmasB.faithful_compactRestriction`, `SharedLemmasB.full_compactRestriction`.
-/

universe u

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor HigherFusion
open HigherFusion.IsInvertibleBraidedCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear Functor.OplaxRightLinear

namespace SharedLemmasB

/-- A functor that preserves small colimits preserves small filtered colimits. -/
theorem preservesFilteredColimits_of_preservesColimits {A B : Type (u + 1)} [Category.{u} A]
    [Category.{u} B] (F : A ⥤ B) [PreservesColimitsOfSize.{u, u} F] :
    PreservesFilteredColimitsOfSize.{u, u} F where
  preserves_filtered_colimits _ _ _ := inferInstance

section Transformation

variable {A₀ A M₀ M N : Type (u + 1)} [Category.{u} A₀] [Category.{u} A] [Category.{u} M₀]
  [Category.{u} M] [Category.{u} N] {I : A₀ ⥤ A} (hI : IsIndCompletion I) {J : M₀ ⥤ M}
  (hJ : IsIndCompletion J) [MonoidalCategory A] {F G : M ⥤ N} (θ : F ⟶ G)

include hI hJ

/-- A transformation commutes with the left lineators when it does so on completed objects. -/
theorem comp_actionHomRight_of_isIndCompletion [MonoidalLeftAction A M] [MonoidalLeftAction A N]
    [F.LeftLinear A] [G.LeftLinear A]
    (h₁ : ∀ a : A, PreservesFilteredColimitsOfSize.{u, u}
      ((MonoidalLeftAction.curriedAction A M).obj a ⋙ F))
    (h₂ : ∀ m : M, PreservesFilteredColimitsOfSize.{u, u}
      ((MonoidalLeftAction.curriedAction A M).flip.obj m ⋙ F))
    (h : ∀ (a : A₀) (m : M₀), δₗ F (I.obj a) (J.obj m) ≫ (I.obj a ⊴ₗ θ.app (J.obj m)) =
      θ.app (I.obj a ⊙ₗ J.obj m) ≫ δₗ G (I.obj a) (J.obj m)) (a : A) (m : M) :
    δₗ F a m ≫ (a ⊴ₗ θ.app m) = θ.app (a ⊙ₗ m) ≫ δₗ G a m := by
  have key (m₀ : M₀) : δₗ F a (J.obj m₀) ≫ (a ⊴ₗ θ.app (J.obj m₀)) =
      θ.app (a ⊙ₗ J.obj m₀) ≫ δₗ G a (J.obj m₀) := by
    have := h₂ (J.obj m₀)
    refine hom_ext_of_isIndCompletion hI
      (G := (MonoidalLeftAction.curriedAction A M).flip.obj (J.obj m₀) ⋙ F) fun a₀ f => ?_
    change F.map (f ⊵ₗ _) ≫ _ = F.map (f ⊵ₗ _) ≫ _
    rw [δₗ_naturality_left_assoc, θ.naturality_assoc, δₗ_naturality_left, ← reassoc_of% h a₀ m₀,
      MonoidalLeftAction.action_exchange]
  have := h₁ a
  refine hom_ext_of_isIndCompletion hJ
    (G := (MonoidalLeftAction.curriedAction A M).obj a ⋙ F) fun m₀ f => ?_
  change F.map (a ⊴ₗ f) ≫ _ = F.map (a ⊴ₗ f) ≫ _
  rw [δₗ_naturality_right_assoc, θ.naturality_assoc, δₗ_naturality_right, ← reassoc_of% key m₀,
    ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
    θ.naturality]

/-- A transformation commutes with the right lineators when it does so on completed objects. -/
theorem comp_actionHomLeft_of_isIndCompletion [MonoidalRightAction A M] [MonoidalRightAction A N]
    [F.RightLinear A] [G.RightLinear A]
    (h₁ : ∀ a : A, PreservesFilteredColimitsOfSize.{u, u}
      ((MonoidalRightAction.curriedAction A M).obj a ⋙ F))
    (h₂ : ∀ m : M, PreservesFilteredColimitsOfSize.{u, u}
      ((MonoidalRightAction.curriedAction A M).flip.obj m ⋙ F))
    (h : ∀ (m : M₀) (a : A₀), δᵣ F (J.obj m) (I.obj a) ≫ (θ.app (J.obj m) ⊵ᵣ I.obj a) =
      θ.app (J.obj m ⊙ᵣ I.obj a) ≫ δᵣ G (J.obj m) (I.obj a)) (m : M) (a : A) :
    δᵣ F m a ≫ (θ.app m ⊵ᵣ a) = θ.app (m ⊙ᵣ a) ≫ δᵣ G m a := by
  have key (m₀ : M₀) : δᵣ F (J.obj m₀) a ≫ (θ.app (J.obj m₀) ⊵ᵣ a) =
      θ.app (J.obj m₀ ⊙ᵣ a) ≫ δᵣ G (J.obj m₀) a := by
    have := h₂ (J.obj m₀)
    refine hom_ext_of_isIndCompletion hI
      (G := (MonoidalRightAction.curriedAction A M).flip.obj (J.obj m₀) ⋙ F) fun a₀ f => ?_
    change F.map (_ ⊴ᵣ f) ≫ _ = F.map (_ ⊴ᵣ f) ≫ _
    rw [δᵣ_naturality_right_assoc, θ.naturality_assoc, δᵣ_naturality_right, ← reassoc_of% h m₀ a₀,
      MonoidalRightAction.action_exchange]
  have := h₁ a
  refine hom_ext_of_isIndCompletion hJ
    (G := (MonoidalRightAction.curriedAction A M).obj a ⋙ F) fun m₀ f => ?_
  change F.map (f ⊵ᵣ a) ≫ _ = F.map (f ⊵ᵣ a) ≫ _
  rw [δᵣ_naturality_left_assoc, θ.naturality_assoc, δᵣ_naturality_left, ← reassoc_of% key m₀,
    ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
    θ.naturality]

end Transformation

variable {k : Type u} [Field k] {C D : TensCat k} (hC : IsTensor C) (hD : IsTensor D)
  {M N : BimodCatB C D} (hM : IsCompactBimod M) (hN : IsCompactBimod N)

/-- The cocontinuous bimodule functors that preserve compact objects. -/
def preservesCompact (M N : BimodCatB C D) : ObjectProperty (M ⟶ N) :=
  fun F => PreservesCompactObjects F.toBimoduleFunctor.toFunctor

/-- The restriction of cocontinuous bimodule functors to compact objects. -/
def compactRestriction : (preservesCompact M N).FullSubcategory ⥤
    (compactBimod hC hD M hM ⟶ compactBimod hC hD N hN) where
  obj F := compactHom hC hD hM hN F.obj F.property
  map {F G} η :=
    ⟨{ app := fun m => ObjectProperty.homMk (η.hom.1.app m.obj)
       naturality := fun _ _ f => by ext; exact η.hom.1.naturality f.hom },
     fun c m => by ext; exact η.hom.2.1 c.obj m.obj,
     fun m d => by ext; exact η.hom.2.2 m.obj d.obj⟩

/-- A transformation of cocontinuous bimodule functors is determined on compact objects. -/
theorem faithful_compactRestriction : (compactRestriction hC hD hM hN).Faithful where
  map_injective {F G η θ} h := by
    have := hM.isLocallyFinitelyPresentable
    have := F.obj.preservesColimits
    have := preservesFilteredColimits_of_preservesColimits F.obj.toBimoduleFunctor.toFunctor
    apply (preservesCompact M N).hom_ext
    apply TensorCat.BimoduleFunctor.hom_ext
    refine IndExtension.hom_ext Checks.CompactFunctors.isIndCompletion_ι fun m => ?_
    exact congrArg (fun t => (t.1.app m).hom) h

/-- A transformation on compact objects extends. -/
theorem full_compactRestriction : (compactRestriction hC hD hM hN).Full where
  map_surjective {F G} η := by
    have := hM.isLocallyFinitelyPresentable
    have := hC.1
    have := hD.1
    have := F.obj.preservesColimits
    have := preservesFilteredColimits_of_preservesColimits F.obj.toBimoduleFunctor.toFunctor
    obtain ⟨θ, hθ⟩ := IndExtension.exists_natTrans
      (Checks.CompactFunctors.isIndCompletion_ι (C := M.carrier))
      (G := F.obj.toBimoduleFunctor.toFunctor) (H := G.obj.toBimoduleFunctor.toFunctor)
      { app := fun m => (η.1.app m).hom
        naturality := fun _ _ f => congrArg (·.hom) (η.1.naturality f) }
    refine ⟨ObjectProperty.homMk ⟨θ, ?_, ?_⟩, ?_⟩
    · refine comp_actionHomRight_of_isIndCompletion Checks.CompactFunctors.isIndCompletion_ι
        Checks.CompactFunctors.isIndCompletion_ι θ (fun c => ?_) (fun m => ?_) fun c m => ?_
      · have := (M.leftAction_bilinear.1 c).2.2
        exact preservesFilteredColimits_of_preservesColimits _
      · have := (M.leftAction_bilinear.2 m).2.2
        exact preservesFilteredColimits_of_preservesColimits _
      · have h := congrArg (·.hom) (η.2.1 c m)
        have h₂ := hθ ⟨c.obj ⊙ₗ m.obj, hM.left c.obj m.obj c.property m.property⟩
        exact (congrArg (fun t => δₗ _ c.obj m.obj ≫ (c.obj ⊴ₗ t)) (hθ m)).trans
          (h.trans (congrArg (fun t => t ≫ δₗ _ c.obj m.obj) h₂.symm))
    · refine comp_actionHomLeft_of_isIndCompletion Checks.CompactFunctors.isIndCompletion_ι
        Checks.CompactFunctors.isIndCompletion_ι θ (fun d => ?_) (fun m => ?_) fun m d => ?_
      · have := (M.rightAction_bilinear.1 d).2.2
        exact preservesFilteredColimits_of_preservesColimits _
      · have := (M.rightAction_bilinear.2 m).2.2
        exact preservesFilteredColimits_of_preservesColimits _
      · have h := congrArg (·.hom) (η.2.2 m d)
        have h₂ := hθ ⟨m.obj ⊙ᵣ d.obj, hM.right m.obj d.obj m.property d.property⟩
        exact (congrArg (fun t => δᵣ _ m.obj d.obj ≫ (t ⊵ᵣ d.obj)) (hθ m)).trans
          (h.trans (congrArg (fun t => t ≫ δᵣ _ m.obj d.obj) h₂.symm))
    · apply Subtype.ext
      ext m
      exact hθ m

end SharedLemmasB
