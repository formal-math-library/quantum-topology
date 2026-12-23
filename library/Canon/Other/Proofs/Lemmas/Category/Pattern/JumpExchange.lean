import Canon.Other.Proofs.Lemmas.Category.Braided.PassToFront
import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpCrossing
import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpNatural

/-!
# Two jumps round the handles of a gluing pattern

When the copies of the coend algebra in an algebra are exchanged by the crossings of a pattern, the
jumps of two objects round any two handles, or round one handle, are the same in either order. Where
an object is among the others is decided by the places of the ends of the handles: it comes to the
front beneath the others by inverse braidings and goes back beneath them by braidings.

## Main results

* `Canon.CoendAlgebra.freeJump_same`, `Canon.CoendAlgebra.freeJump_unlinked`,
  `Canon.CoendAlgebra.freeJump_nested`, `Canon.CoendAlgebra.freeJump_linked`: jumps commute round
  each type of pair of handles.
-/

open CategoryTheory Limits MonoidalCategory MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]

namespace CoendAlgebra

variable {F : CoendAlgebra C} {a : Mon C} (g g' : F.toMon ⟶ a)
  (V x W y : C) [ExactPairing V x] [ExactPairing W y]

/-- Two jumps, the first object first, which then passes beneath the second. -/
theorem freeJump_then_freeJump :
    freeModuleTensorMap a (freeJump g V x) y ≫ (freeModule a).map (β_ x y).hom ≫
        freeModuleTensorMap a (freeJump g' W y) x =
      freeModuleExtend a
        (F.jumpThenJump V x W y ≫ ((g.hom ⊗ₘ g'.hom) ≫ μ[a.X]) ▷ (y ⊗ x)) := by
  simp only [freeJump, freeModuleTensorMap_extend, map_comp_freeModuleExtend,
    freeModuleExtend_comp]
  congr 1
  rw [comp_whiskerRight (g.hom ⊗ₘ g'.hom), CoendCowedge.jumpThenJump]
  calc
    _ = 𝟙 _ ⊗≫ F.pairJump V x ▷ y ⊗≫ (g.hom ▷ (x ⊗ y) ≫
          a.X ◁ ((β_ x y).hom ≫ F.pairJump W y ▷ x)) ⊗≫ a.X ◁ g'.hom ▷ (y ⊗ x) ⊗≫
            μ[a.X] ▷ (y ⊗ x) := by monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [tensorHom_def]; monoidal

/-- Two jumps, the first object first, which then stays in front. -/
theorem freeJump_before_freeJump :
    freeModuleTensorMap a (freeJump g V x) y ≫ (freeModule a).map (β_ y x).inv ≫
        freeModuleTensorMap a (freeJump g' W y) x ≫ (freeModule a).map (β_ y x).hom =
      freeModuleExtend a
        (F.jumpBeforeJump V x W y ≫ ((g.hom ⊗ₘ g'.hom) ≫ μ[a.X]) ▷ (x ⊗ y)) := by
  simp only [freeJump, freeModuleTensorMap_extend, map_comp_freeModuleExtend,
    freeModuleExtend_comp_map, freeModuleExtend_comp]
  congr 1
  have hb : (β_ y x).inv ≫ (F.pairJump W y ≫ g'.hom ▷ y) ▷ x ≫ (α_ _ _ _).hom ≫
      a.X ◁ (β_ y x).hom =
      x ◁ F.pairJump W y ≫ (α_ _ _ _).inv ≫ (β_ F.pt x).inv ▷ y ≫ g'.hom ▷ x ▷ y ≫
        (α_ _ _ _).hom := by
    have e (f : y ⟶ a.X ⊗ y) : (β_ y x).inv ≫ f ▷ x ≫ (α_ _ _ _).hom ≫ a.X ◁ (β_ y x).hom =
        x ◁ f ≫ (α_ _ _ _).inv ≫ (β_ a.X x).inv ▷ y ≫ (α_ _ _ _).hom := by
      rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
        BraidedCategory.braiding_tensor_left_inv]
      simp
    rw [e, whiskerLeft_comp, Category.assoc, associator_inv_naturality_middle_assoc,
      ← comp_whiskerRight_assoc, BraidedCategory.braiding_inv_naturality_right,
      comp_whiskerRight_assoc]
  rw [comp_whiskerRight (g.hom ⊗ₘ g'.hom), CoendCowedge.jumpBeforeJump]
  calc
    _ = (F.pairJump V x ≫ g.hom ▷ x) ▷ y ⊗≫ a.X ◁ ((β_ y x).inv ≫
          (F.pairJump W y ≫ g'.hom ▷ y) ▷ x ≫ (α_ _ _ _).hom ≫ a.X ◁ (β_ y x).hom) ⊗≫
            μ[a.X] ▷ (x ⊗ y) := by monoidal
    _ = 𝟙 _ ⊗≫ F.pairJump V x ▷ y ⊗≫ (g.hom ▷ (x ⊗ y) ≫
          a.X ◁ (x ◁ F.pairJump W y ≫ (α_ _ _ _).inv ≫ (β_ F.pt x).inv ▷ y)) ⊗≫
            a.X ◁ g'.hom ▷ (x ⊗ y) ⊗≫ μ[a.X] ▷ (x ⊗ y) := by
      rw [hb]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; simp only [tensorHom_def]; monoidal

/-- Jumps round one handle are the same in either order. -/
theorem freeJump_same :
    freeModuleTensorMap a (freeJump g V x) y ≫ (freeModule a).map (β_ x y).hom ≫
        freeModuleTensorMap a (freeJump g W y) x =
      (freeModule a).map (β_ x y).hom ≫ freeModuleTensorMap a (freeJump g W y) x ≫
        (freeModule a).map (β_ y x).hom ≫ freeModuleTensorMap a (freeJump g V x) y ≫
          (freeModule a).map (β_ y x).inv := by
  let _ : ExactPairing (W ⊗ V) (x ⊗ y) := ExactPairing.tensor
  let _ : ExactPairing (V ⊗ W) (y ⊗ x) := ExactPairing.tensor
  have h := freeJump_tensor' g V x W y
  rw [freeModuleWhiskerAbove] at h
  have h' : freeModuleTensorMap a (freeJump g V x) y ≫ (freeModule a).map (β_ x y).hom ≫
      freeModuleTensorMap a (freeJump g W y) x =
      freeJump g (W ⊗ V) (x ⊗ y) ≫ (freeModule a).map (β_ x y).hom := by
    rw [h]; simp [← Functor.map_comp]
  have hT : (freeModule a).map (β_ x y).hom ≫ freeModuleTensorMap a (freeJump g W y) x ≫
      (freeModule a).map (β_ y x).hom ≫ freeModuleTensorMap a (freeJump g V x) y =
      (freeModule a).map ((β_ x y).hom ≫ (β_ y x).hom) ≫ freeJump g (W ⊗ V) (x ⊗ y) := by
    rw [freeJump_tensor, ← Functor.map_comp_assoc, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  rw [h', reassoc_of% hT, reassoc_of% freeJump_naturality g (V := W ⊗ V) (x := x ⊗ y)
      (V₁ := W ⊗ V) (x₁ := x ⊗ y) ((β_ x y).hom ≫ (β_ y x).hom),
    ← Functor.map_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]

variable {g g' V x W y}

/-- Jumps round unlinked handles commute. -/
theorem freeJump_unlinked
    (h : (g'.hom ⊗ₘ g.hom) ≫ μ[a.X] = (β_ F.pt F.pt).hom ≫ (g.hom ⊗ₘ g'.hom) ≫ μ[a.X]) :
    freeModuleTensorMap a (freeJump g V x) y ≫ (freeModule a).map (β_ y x).inv ≫
        freeModuleTensorMap a (freeJump g' W y) x =
      (freeModule a).map (β_ y x).inv ≫ freeModuleTensorMap a (freeJump g' W y) x ≫
        (freeModule a).map (β_ y x).hom ≫ freeModuleTensorMap a (freeJump g V x) y ≫
          (freeModule a).map (β_ y x).inv := by
  rw [← cancel_mono ((freeModule a).map (β_ y x).hom)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  rw [(freeModule a).map_id, Category.comp_id, freeJump_before_freeJump, freeJump_comp_freeJump,
    (unlinked_jumps_commute_iff _ _).2 h]

/-- Jumps round nested handles commute. -/
theorem freeJump_nested {N : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hN : IsNestedCrossing F N)
    (h : (g'.hom ⊗ₘ g.hom) ≫ μ[a.X] = N.hom ≫ (g.hom ⊗ₘ g'.hom) ≫ μ[a.X]) :
    freeModuleTensorMap a (freeJump g V x) y ≫ (freeModule a).map (β_ x y).hom ≫
        freeModuleTensorMap a (freeJump g' W y) x =
      (freeModule a).map (β_ y x).inv ≫ freeModuleTensorMap a (freeJump g' W y) x ≫
        (freeModule a).map (β_ y x).hom ≫ freeModuleTensorMap a (freeJump g V x) y ≫
          (freeModule a).map (β_ x y).hom := by
  rw [freeJump_then_freeJump, reassoc_of% freeJump_comp_freeJump g g' V x W y,
    freeModuleExtend_comp_map, (nested_jumps_commute_iff hN _ _).2 h, Category.assoc]

/-- Jumps round linked handles commute. -/
theorem freeJump_linked {L : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hL : IsLinkedCrossing F L)
    (h : (g'.hom ⊗ₘ g.hom) ≫ μ[a.X] = L.hom ≫ (g.hom ⊗ₘ g'.hom) ≫ μ[a.X]) :
    freeModuleTensorMap a (freeJump g V x) y ≫ (freeModule a).map (β_ x y).hom ≫
        freeModuleTensorMap a (freeJump g' W y) x =
      (freeModule a).map (β_ y x).inv ≫ freeModuleTensorMap a (freeJump g' W y) x ≫
        (freeModule a).map (β_ y x).hom ≫ freeModuleTensorMap a (freeJump g V x) y ≫
          (freeModule a).map (β_ y x).inv := by
  rw [← cancel_mono ((freeModule a).map (β_ y x).hom)]
  simp only [Category.assoc, ← Functor.map_comp, Iso.inv_hom_id]
  rw [(freeModule a).map_id, Category.comp_id, freeJump_comp_freeJump,
    reassoc_of% freeJump_then_freeJump g g' V x W y, freeModuleExtend_comp_map, Category.assoc,
    (linked_jumps_commute_iff hL _ _).2 h]

end CoendAlgebra

end Canon

end
