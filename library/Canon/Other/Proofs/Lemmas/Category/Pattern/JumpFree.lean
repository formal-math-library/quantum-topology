import Canon.Other.Proofs.Lemmas.Category.FreeModules.Whisker
import Canon.Other.Proofs.Lemmas.Category.Pattern.Jump

/-!
# Jumps as maps of free modules

Along a map of the coend algebra into an algebra, the jump of an object with a left dual is an
endomorphism of its free module. It is natural and multiplicative, the second object jumping first
from beneath or the first one first, and it is invertible: the inverse is the jump of the left dual,
crossed above, closed by the evaluation.

## Main definitions

* `Canon.CoendAlgebra.freeJump`: the jump on a free module.

## Main results

* `Canon.CoendAlgebra.freeJump_naturality`, `Canon.CoendAlgebra.freeJump_unit`
* `Canon.CoendAlgebra.freeJump_tensor`, `Canon.CoendAlgebra.freeJump_tensor'`
* `Canon.CoendAlgebra.isIso_freeJump`
-/

open CategoryTheory MonoidalCategory ExactPairing MonObj

noncomputable section

namespace Canon.CoendAlgebra

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C] {F : CoendAlgebra C}
  {a : Mon C} (g : F.toMon ⟶ a)

/-- The jump of `x`, with the left dual `V`, into the algebra. -/
def freeJump (V x : C) [ExactPairing V x] : (freeModule a).obj x ⟶ (freeModule a).obj x :=
  freeModuleExtend a (F.pairJump V x ≫ g.hom ▷ x)

/-- Jumps are natural; they do not depend on the chosen duals. -/
theorem freeJump_naturality {V x V₁ x₁ : C} [ExactPairing V x] [ExactPairing V₁ x₁] (f : x ⟶ x₁) :
    (freeModule a).map f ≫ freeJump g V₁ x₁ = freeJump g V x ≫ (freeModule a).map f := by
  rw [freeJump, freeJump, map_comp_freeModuleExtend, freeModuleExtend_comp_map]
  congr 1
  rw [← reassoc_of% F.pairJump_naturality f (@leftAdjointMate C _ _ x x₁ ⟨V⟩ ⟨V₁⟩ f)
      (@coevaluation_comp_leftAdjointMate C _ _ x x₁ ⟨V⟩ ⟨V₁⟩ f)
      (@leftAdjointMate_comp_evaluation C _ _ x x₁ ⟨V⟩ ⟨V₁⟩ f).symm,
    Category.assoc]
  exact congrArg (F.pairJump V x ≫ ·) (whisker_exchange g.hom f)

/-- The unit object does not jump. -/
theorem freeJump_unit :
    @freeJump C _ _ _ F a g (𝟙_ C) (𝟙_ C) exactPairingUnit = 𝟙 _ := by
  rw [freeJump, F.pairJump_unit, ← freeModuleExtend_unit]
  congr 1
  rw [Category.assoc, ← comp_whiskerRight]
  congr 2
  exact IsMonHom.one_hom g.hom

/-- Two jumps, the second object first from beneath, as one map. -/
theorem freeJump_comp_freeJump (g' : F.toMon ⟶ a) (V x W y : C) [ExactPairing V x]
    [ExactPairing W y] :
    (freeModule a).map (β_ y x).inv ≫ freeModuleTensorMap a (freeJump g' W y) x ≫
        (freeModule a).map (β_ y x).hom ≫ freeModuleTensorMap a (freeJump g V x) y =
      freeModuleExtend a
        (F.doubleJump V x W y ≫ ((g'.hom ⊗ₘ g.hom) ≫ μ[a.X]) ▷ (x ⊗ y)) := by
  simp only [freeJump, freeModuleTensorMap_extend, map_comp_freeModuleExtend,
    freeModuleExtend_comp]
  congr 1
  have hb : (β_ y x).inv ≫ (F.pairJump W y ≫ g'.hom ▷ y) ▷ x ≫ (α_ _ _ _).hom ≫
      a.X ◁ (β_ y x).hom =
      x ◁ (F.pairJump W y ≫ g'.hom ▷ y) ≫ (α_ _ _ _).inv ≫ (β_ a.X x).inv ▷ y ≫
        (α_ _ _ _).hom := by
    generalize F.pairJump W y ≫ g'.hom ▷ y = f
    rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_tensor_left_inv]
    simp
  rw [comp_whiskerRight (g'.hom ⊗ₘ g.hom), CoendCowedge.doubleJump]
  calc
    _ = ((β_ y x).inv ≫ (F.pairJump W y ≫ g'.hom ▷ y) ▷ x ≫ (α_ _ _ _).hom ≫
          a.X ◁ (β_ y x).hom) ≫ a.X ◁ ((F.pairJump V x ≫ g.hom ▷ x) ▷ y ≫ (α_ _ _ _).hom) ≫
            (α_ _ _ _).inv ≫ μ[a.X] ▷ (x ⊗ y) := by monoidal
    _ = 𝟙 _ ⊗≫ x ◁ F.pairJump W y ⊗≫ (x ◁ g'.hom ≫ (β_ a.X x).inv) ▷ y ⊗≫
          a.X ◁ ((F.pairJump V x ≫ g.hom ▷ x) ▷ y) ⊗≫ μ[a.X] ▷ (x ⊗ y) := by
      rw [hb]; monoidal
    _ = 𝟙 _ ⊗≫ x ◁ F.pairJump W y ⊗≫ (β_ F.pt x).inv ▷ y ⊗≫
          (g'.hom ▷ x ≫ a.X ◁ F.pairJump V x) ▷ y ⊗≫ a.X ◁ g.hom ▷ (x ⊗ y) ⊗≫
            μ[a.X] ▷ (x ⊗ y) := by
      rw [BraidedCategory.braiding_inv_naturality_right]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [tensorHom_def]; monoidal

/-- A product jumps with the second object first, passing beneath the first. -/
theorem freeJump_tensor (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    @freeJump C _ _ _ F a g (W ⊗ V) (x ⊗ y) ExactPairing.tensor =
      (freeModule a).map (β_ y x).inv ≫ freeModuleTensorMap a (freeJump g W y) x ≫
        (freeModule a).map (β_ y x).hom ≫ freeModuleTensorMap a (freeJump g V x) y := by
  have hμ : F.monObj.mul ≫ g.hom = (g.hom ⊗ₘ g.hom) ≫ μ[a.X] := IsMonHom.mul_hom g.hom
  rw [freeJump_comp_freeJump, freeJump, F.pairJump_tensor, Category.assoc, ← comp_whiskerRight, hμ]

/-- A product jumps with the first object first, the second then jumping beneath it. -/
theorem freeJump_tensor' (V x W y : C) [ExactPairing V x] [ExactPairing W y] :
    @freeJump C _ _ _ F a g (W ⊗ V) (x ⊗ y) ExactPairing.tensor =
      freeModuleTensorMap a (freeJump g V x) y ≫ freeModuleWhiskerAbove a x (freeJump g W y) := by
  let _ : ExactPairing (W ⊗ V) (x ⊗ y) := ExactPairing.tensor
  let _ : ExactPairing (V ⊗ W) (y ⊗ x) := ExactPairing.tensor
  rw [← cancel_mono ((freeModule a).map (β_ x y).hom),
    ← freeJump_naturality g (V := W ⊗ V) (V₁ := V ⊗ W) (β_ x y).hom,
    freeJump_tensor, freeModuleWhiskerAbove]
  simp only [Category.assoc]
  rw [← Functor.map_comp_assoc, Iso.hom_inv_id, (freeModule a).map_id, Category.id_comp,
    ← Functor.map_comp, Iso.inv_hom_id, (freeModule a).map_id, Category.comp_id]

/-- Jumps are invertible. -/
theorem isIso_freeJump (U V x : C) [ExactPairing V x] [ExactPairing U V] :
    IsIso (freeJump g V x) := by
  let k : (freeModule a).obj x ⟶ (freeModule a).obj x :=
    (freeModule a).map ((ρ_ x).inv ≫ x ◁ η_ V x ≫ (α_ _ _ _).inv) ≫
      freeModuleTensorMap a (freeModuleWhiskerAbove a x (freeJump g U V)) x ≫
        (freeModule a).map (ε_ V x ▷ x ≫ (λ_ x).hom)
  refine ⟨k, ?_, ?_⟩
  · let _ : ExactPairing (U ⊗ V) (x ⊗ V) := ExactPairing.tensor
    have hu : freeJump g V x ≫ (freeModule a).map (ρ_ x).inv =
        (freeModule a).map (ρ_ x).inv ≫ freeModuleTensorMap a (freeJump g V x) (𝟙_ C) := by
      rw [← cancel_mono ((freeModule a).map (ρ_ x).hom), Category.assoc, Category.assoc,
        freeModuleTensorMap_unit]
      simp [← Functor.map_comp, ← Functor.map_comp_assoc]
    have hα : freeModuleTensorMap a (freeJump g V x) (V ⊗ x) ≫
        (freeModule a).map (α_ x V x).inv = (freeModule a).map (α_ x V x).inv ≫
          freeModuleTensorMap a (freeModuleTensorMap a (freeJump g V x) V) x := by
      rw [← cancel_mono ((freeModule a).map (α_ x V x).hom), Category.assoc, Category.assoc,
        freeModuleTensorMap_tensor]
      simp [← Functor.map_comp, ← Functor.map_comp_assoc]
    calc
      _ = (freeModule a).map (ρ_ x).inv ≫ (freeModule a).map (x ◁ η_ V x) ≫
            (freeModule a).map (α_ x V x).inv ≫
              freeModuleTensorMap a (freeModuleTensorMap a (freeJump g V x) V ≫
                freeModuleWhiskerAbove a x (freeJump g U V)) x ≫
              (freeModule a).map (ε_ V x ▷ x ≫ (λ_ x).hom) := by
        simp only [k, Functor.map_comp, Category.assoc, freeModuleTensorMap_comp]
        rw [reassoc_of% hu, reassoc_of% freeModuleTensorMap_naturality a (freeJump g V x) (η_ V x),
          reassoc_of% hα]
      _ = (freeModule a).map (ρ_ x).inv ≫ (freeModule a).map (x ◁ η_ V x) ≫
            (freeModule a).map (α_ x V x).inv ≫
              freeModuleTensorMap a ((freeModule a).map (ε_ V x) ≫
                @freeJump C _ _ _ F a g (𝟙_ C) (𝟙_ C) exactPairingUnit) x ≫
              (freeModule a).map (λ_ x).hom := by
        rw [freeJump_naturality g (V := U ⊗ V) (x := x ⊗ V) (V₁ := 𝟙_ C) (x₁ := 𝟙_ C) (ε_ V x),
          freeJump_tensor', freeModuleTensorMap_comp (φ := _ ≫ _),
          freeModuleTensorMap_map, Functor.map_comp, Category.assoc]
      _ = _ := by
        rw [freeJump_unit, Category.comp_id, freeModuleTensorMap_map, ← Functor.map_comp,
          ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
        exact (congrArg _ (by simp)).trans ((freeModule a).map_id x)
  · let _ : ExactPairing (V ⊗ U) (V ⊗ x) := ExactPairing.tensor
    have hu : (freeModule a).map (λ_ x).hom ≫ freeJump g V x =
        freeModuleWhiskerAbove a (𝟙_ C) (freeJump g V x) ≫ (freeModule a).map (λ_ x).hom :=
      (freeModuleWhiskerAbove_unit a _).symm
    have hε : (freeModule a).map (ε_ V x ▷ x) ≫
        freeModuleWhiskerAbove a (𝟙_ C) (freeJump g V x) =
        freeModuleWhiskerAbove a (x ⊗ V) (freeJump g V x) ≫ (freeModule a).map (ε_ V x ▷ x) :=
      (freeModuleWhiskerAbove_naturality a _ _).symm
    have hα : freeModuleTensorMap a (freeModuleWhiskerAbove a x (freeJump g U V)) x ≫
        freeModuleWhiskerAbove a (x ⊗ V) (freeJump g V x) =
        (freeModule a).map (α_ x V x).hom ≫ freeModuleWhiskerAbove a x
          (freeModuleTensorMap a (freeJump g U V) x ≫
            freeModuleWhiskerAbove a V (freeJump g V x)) ≫
          (freeModule a).map (α_ x V x).inv := by
      rw [← cancel_mono ((freeModule a).map (α_ x V x).hom)]
      simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id, (freeModule a).map_id,
        Category.comp_id, freeModuleWhiskerAbove_comp]
      rw [freeModuleWhiskerAbove_tensor,
        reassoc_of% freeModuleWhiskerAbove_tensorMap a x x (freeJump g U V)]
    simp only [k, Functor.map_comp, Category.assoc]
    rw [hu, reassoc_of% hε, reassoc_of% hα, ← freeJump_tensor', ← Functor.map_comp_assoc (f := _)
      (g := (α_ x V x).hom), Iso.inv_hom_id, (freeModule a).map_id, Category.id_comp,
      ← freeModuleWhiskerAbove_map a x (η_ V x), ← reassoc_of% freeModuleWhiskerAbove_comp,
      freeJump_naturality g (V := 𝟙_ C) (x := 𝟙_ C) (V₁ := V ⊗ U) (x₁ := V ⊗ x) (η_ V x),
      freeJump_unit, Category.id_comp, freeModuleWhiskerAbove_map,
      ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp]
    exact (congrArg _ (by simp)).trans ((freeModule a).map_id x)

end Canon.CoendAlgebra

end
