import Canon.Other.Proofs.Lemmas.Category.Linear.LeftLinearOfIso
import Canon.Other.Proofs.Lemmas.Category.Rigidity.MopExactPairing
import Canon.Other.Proofs.Lemmas.Category.ModuleCategory.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Opposites

/-!
# Lax linear functors over rigid categories and mates of lineators

Over a rigid category a functor with coherent comparisons in one direction between two actions is
linear: the comparisons are invertible, as they have inverses built from the duals. Together with
the mates of lineators this makes adjoints of linear functors linear, on either side.

See more: Douglas, Schommer-Pries, Snyder, *Dualizable tensor categories*, Lemma 2.2.13.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction MonoidalRightAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear ExactPairing

namespace Canon

universe v₁ v₂ v₃ u₁ u₂ u₃

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] {N : Type u₃} [Category.{v₃} N]

section Left

variable [MonoidalLeftAction C M] [MonoidalLeftAction C N]

/-- A lax lineator at an object with a right dual is invertible. -/
theorem isIso_μₗ (G : M ⥤ N) [G.LaxLeftLinear C] (c : C) [HasRightDual c] (m : M) :
    IsIso (μₗ G c m) := by
  let Y : C := cᘁ
  let aM := actionLeftAdjunction (M := M) c Y
  let aN := actionLeftAdjunction (M := N) c Y
  let uM : c ⊙ₗ m ⟶ c ⊙ₗ (Y ⊙ₗ (c ⊙ₗ m)) := aM.unit.app (c ⊙ₗ m)
  let eM : Y ⊙ₗ (c ⊙ₗ m) ⟶ m := aM.counit.app m
  let u₁ : G.obj (c ⊙ₗ m) ⟶ c ⊙ₗ (Y ⊙ₗ G.obj (c ⊙ₗ m)) := aN.unit.app (G.obj (c ⊙ₗ m))
  let u₂ : c ⊙ₗ G.obj m ⟶ c ⊙ₗ (Y ⊙ₗ (c ⊙ₗ G.obj m)) := aN.unit.app (c ⊙ₗ G.obj m)
  let eN : Y ⊙ₗ (c ⊙ₗ G.obj m) ⟶ G.obj m := aN.counit.app (G.obj m)
  refine ⟨⟨u₁ ≫ c ⊴ₗ (μₗ G Y (c ⊙ₗ m) ≫ G.map eM), ?_, ?_⟩⟩
  · have h : Y ⊴ₗ μₗ G c m ≫ μₗ G Y (c ⊙ₗ m) ≫ G.map eM = eN := by
      change Y ⊴ₗ μₗ G c m ≫ μₗ G Y (c ⊙ₗ m) ≫
          G.map ((αₗ Y c m).inv ≫ ε_ c Y ⊵ₗ m ≫ (λₗ m).hom) =
        (αₗ Y c (G.obj m)).inv ≫ ε_ c Y ⊵ₗ G.obj m ≫ (λₗ (G.obj m)).hom
      rw [Functor.map_comp, Functor.map_comp, μₗ_associativity_inv_assoc,
        ← μₗ_naturality_left_assoc, ← μₗ_unitality]
    have hn : μₗ G c m ≫ u₁ = u₂ ≫ c ⊴ₗ (Y ⊴ₗ μₗ G c m) := aN.unit.naturality (μₗ G c m)
    rw [reassoc_of% hn, ← MonoidalLeftAction.actionHomRight_comp, h]
    exact aN.right_triangle_components (G.obj m)
  · have h : u₁ ≫ c ⊴ₗ μₗ G Y (c ⊙ₗ m) ≫ μₗ G c (Y ⊙ₗ (c ⊙ₗ m)) = G.map uM := by
      change ((λₗ (G.obj (c ⊙ₗ m))).inv ≫ η_ c Y ⊵ₗ G.obj (c ⊙ₗ m) ≫
          (αₗ c Y (G.obj (c ⊙ₗ m))).hom) ≫ c ⊴ₗ μₗ G Y (c ⊙ₗ m) ≫ μₗ G c (Y ⊙ₗ (c ⊙ₗ m)) =
        G.map ((λₗ (c ⊙ₗ m)).inv ≫ η_ c Y ⊵ₗ (c ⊙ₗ m) ≫ (αₗ c Y (c ⊙ₗ m)).hom)
      simp only [Category.assoc]
      rw [← μₗ_associativity, μₗ_naturality_left_assoc, μₗ_unitality_inv_assoc,
        ← Functor.map_comp, ← Functor.map_comp]
    rw [Category.assoc, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      μₗ_naturality_right, reassoc_of% h, ← Functor.map_comp]
    exact (congrArg G.map (aM.right_triangle_components m)).trans (G.map_id _)

/-- An oplax lineator at an object with a left dual is invertible. -/
theorem isIso_δₗ (G : M ⥤ N) [G.OplaxLeftLinear C] (c : C) [HasLeftDual c] (m : M) :
    IsIso (δₗ G c m) := by
  let X : C := ᘁc
  let aM := actionLeftAdjunction (M := M) X c
  let aN := actionLeftAdjunction (M := N) X c
  let uM : m ⟶ X ⊙ₗ (c ⊙ₗ m) := aM.unit.app m
  let eM : c ⊙ₗ (X ⊙ₗ (c ⊙ₗ m)) ⟶ c ⊙ₗ m := aM.counit.app (c ⊙ₗ m)
  let uN : G.obj m ⟶ X ⊙ₗ (c ⊙ₗ G.obj m) := aN.unit.app (G.obj m)
  let e₁ : c ⊙ₗ (X ⊙ₗ G.obj (c ⊙ₗ m)) ⟶ G.obj (c ⊙ₗ m) := aN.counit.app (G.obj (c ⊙ₗ m))
  let e₂ : c ⊙ₗ (X ⊙ₗ (c ⊙ₗ G.obj m)) ⟶ c ⊙ₗ G.obj m := aN.counit.app (c ⊙ₗ G.obj m)
  refine ⟨⟨c ⊴ₗ (G.map uM ≫ δₗ G X (c ⊙ₗ m)) ≫ e₁, ?_, ?_⟩⟩
  · have h : δₗ G c (X ⊙ₗ (c ⊙ₗ m)) ≫ c ⊴ₗ δₗ G X (c ⊙ₗ m) ≫ e₁ = G.map eM := by
      change δₗ G c (X ⊙ₗ (c ⊙ₗ m)) ≫ c ⊴ₗ δₗ G X (c ⊙ₗ m) ≫
          (αₗ c X (G.obj (c ⊙ₗ m))).inv ≫ ε_ X c ⊵ₗ G.obj (c ⊙ₗ m) ≫
            (λₗ (G.obj (c ⊙ₗ m))).hom =
        G.map ((αₗ c X (c ⊙ₗ m)).inv ≫ ε_ X c ⊵ₗ (c ⊙ₗ m) ≫ (λₗ (c ⊙ₗ m)).hom)
      rw [δₗ_associativity_inv_assoc, ← δₗ_naturality_left_assoc, δₗ_unitality_hom,
        ← Functor.map_comp, ← Functor.map_comp]
    rw [MonoidalLeftAction.actionHomRight_comp, Category.assoc, ← δₗ_naturality_right_assoc, h,
      ← Functor.map_comp]
    exact (congrArg G.map (aM.left_triangle_components m)).trans (G.map_id _)
  · have h : G.map uM ≫ δₗ G X (c ⊙ₗ m) ≫ X ⊴ₗ δₗ G c m = uN := by
      change G.map ((λₗ m).inv ≫ η_ X c ⊵ₗ m ≫ (αₗ X c m).hom) ≫
          δₗ G X (c ⊙ₗ m) ≫ X ⊴ₗ δₗ G c m =
        (λₗ (G.obj m)).inv ≫ η_ X c ⊵ₗ G.obj m ≫ (αₗ X c (G.obj m)).hom
      simp only [Functor.map_comp, Category.assoc]
      rw [← δₗ_associativity, δₗ_naturality_left_assoc, ← δₗ_unitality_inv_assoc]
    have hn : e₁ ≫ δₗ G c m = c ⊴ₗ (X ⊴ₗ δₗ G c m) ≫ e₂ :=
      (aN.counit.naturality (δₗ G c m)).symm
    rw [Category.assoc, hn, ← MonoidalLeftAction.actionHomRight_comp_assoc, Category.assoc, h]
    exact aN.left_triangle_components (G.obj m)

end Left

section Right

variable [MonoidalRightAction C M] [MonoidalRightAction C N] [RigidCategory C]

attribute [local instance] MonoidalLeftAction.monoidalOppositeLeftAction mopRigidCategory

/-- A lax right lineator over a rigid category is invertible. -/
theorem isIso_μᵣ (G : M ⥤ N) [G.LaxRightLinear C] (m : M) (c : C) : IsIso (μᵣ G m c) := by
  let _ : G.LaxLeftLinear Cᴹᵒᵖ :=
    { μₗ := fun c m => μᵣ G m c.unmop
      μₗ_naturality_left := fun f m => μᵣ_naturality_right G m f.unmop
      μₗ_naturality_right := fun c _ _ f => μᵣ_naturality_left G f c.unmop
      μₗ_associativity := fun c c' m => μᵣ_associativity G m c'.unmop c.unmop
      μₗ_unitality := fun m => μᵣ_unitality G m }
  exact isIso_μₗ (C := Cᴹᵒᵖ) G (MonoidalOpposite.mop c) m

/-- An oplax right lineator over a rigid category is invertible. -/
theorem isIso_δᵣ (G : M ⥤ N) [G.OplaxRightLinear C] (m : M) (c : C) : IsIso (δᵣ G m c) := by
  let _ : G.OplaxLeftLinear Cᴹᵒᵖ :=
    { δₗ := fun c m => δᵣ G m c.unmop
      δₗ_naturality_left := fun f m => δᵣ_naturality_right G m f.unmop
      δₗ_naturality_right := fun c _ _ f => δᵣ_naturality_left G f c.unmop
      δₗ_associativity := fun c c' m => δᵣ_associativity G m c'.unmop c.unmop
      δₗ_unitality_inv := fun m => δᵣ_unitality_inv G m }
  exact isIso_δₗ (C := Cᴹᵒᵖ) G (MonoidalOpposite.mop c) m

end Right

section Mate

variable {F : M ⥤ N} {G : N ⥤ M} (adj : F ⊣ G)

/-- The mate of the oplax lineator of a left adjoint makes the right adjoint lax linear. -/
@[instance_reducible]
def rightAdjointLaxLeftLinear [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [F.OplaxLeftLinear C] : G.LaxLeftLinear C where
  μₗ c n := adj.homEquiv _ _ (δₗ F c (G.obj n) ≫ c ⊴ₗ adj.counit.app n)
  μₗ_naturality_left f n := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right,
      δₗ_naturality_left_assoc, Category.assoc]
    exact congrArg _ (congrArg _ (MonoidalLeftAction.action_exchange f (adj.counit.app n)).symm)
  μₗ_naturality_right c n n' f := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right,
      δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      ← MonoidalLeftAction.actionHomRight_comp]
    exact congrArg _ (congrArg _ (congrArg _ (adj.counit_naturality f)))
  μₗ_associativity c c' n := by
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left,
      ← adj.homEquiv_naturality_left]
    congr 1
    have h : F.map (adj.homEquiv _ _ (δₗ F c' (G.obj n) ≫ c' ⊴ₗ adj.counit.app n)) ≫
        adj.counit.app (c' ⊙ₗ n) = δₗ F c' (G.obj n) ≫ c' ⊴ₗ adj.counit.app n := by
      exact (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [δₗ_naturality_right_assoc, ← MonoidalLeftAction.actionHomRight_comp]
    erw [h]
    rw [MonoidalLeftAction.actionHomRight_comp, ← δₗ_associativity_assoc]
    simp
  μₗ_unitality n := by
    rw [← adj.homEquiv_naturality_right, ← Equiv.symm_apply_eq, adj.homEquiv_counit]
    rw [Category.assoc]
    exact ((δₗ_unitality_hom_assoc F (G.obj n) _).symm.trans
      (congrArg (δₗ F (𝟙_ C) (G.obj n) ≫ ·)
        (MonoidalLeftAction.actionUnitIso_hom_naturality (adj.counit.app n))))

/-- The mate of the oplax right lineator of a left adjoint makes the right adjoint lax linear. -/
@[instance_reducible]
def rightAdjointLaxRightLinear [MonoidalRightAction C M] [MonoidalRightAction C N]
    [F.OplaxRightLinear C] : G.LaxRightLinear C where
  μᵣ n c := adj.homEquiv _ _ (δᵣ F (G.obj n) c ≫ adj.counit.app n ⊵ᵣ c)
  μᵣ_naturality_right n c c' f := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right,
      δᵣ_naturality_right_assoc, Category.assoc]
    exact congrArg _ (congrArg _ (MonoidalRightAction.action_exchange (adj.counit.app n) f))
  μᵣ_naturality_left f c := by
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right,
      δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft, Category.assoc,
      ← MonoidalRightAction.comp_actionHomLeft]
    exact congrArg _ (congrArg _ (congrArg (· ⊵ᵣ c) (adj.counit_naturality f)))
  μᵣ_associativity n c c' := by
    rw [← adj.homEquiv_naturality_right, ← adj.homEquiv_naturality_left,
      ← adj.homEquiv_naturality_left]
    congr 1
    have h : F.map (adj.homEquiv _ _ (δᵣ F (G.obj n) c ≫ adj.counit.app n ⊵ᵣ c)) ≫
        adj.counit.app (n ⊙ᵣ c) = δᵣ F (G.obj n) c ≫ adj.counit.app n ⊵ᵣ c := by
      exact (adj.homEquiv_counit _ _ _).symm.trans (Equiv.symm_apply_apply _ _)
    rw [δᵣ_naturality_left_assoc, ← MonoidalRightAction.comp_actionHomLeft]
    erw [h]
    rw [MonoidalRightAction.comp_actionHomLeft, ← δᵣ_associativity_assoc]
    simp
  μᵣ_unitality n := by
    rw [← adj.homEquiv_naturality_right, ← Equiv.symm_apply_eq, adj.homEquiv_counit]
    rw [Category.assoc]
    exact ((δᵣ_unitality_hom_assoc F (G.obj n) _).symm.trans
      (congrArg (δᵣ F (G.obj n) (𝟙_ C) ≫ ·)
        (MonoidalRightAction.actionUnitIso_hom_naturality (adj.counit.app n))))

/-- The mate of the lax lineator of a right adjoint makes the left adjoint oplax linear. -/
@[instance_reducible]
def leftAdjointOplaxLeftLinear [MonoidalLeftAction C M] [MonoidalLeftAction C N]
    [G.LaxLeftLinear C] : F.OplaxLeftLinear C where
  δₗ c m := (adj.homEquiv _ _).symm (c ⊴ₗ adj.unit.app m ≫ μₗ G c (F.obj m))
  δₗ_naturality_left f m := by
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm,
      ← MonoidalLeftAction.action_exchange_assoc]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [μₗ_naturality_left]
    rw [Category.assoc]
  δₗ_naturality_right c m m' f := by
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm,
      ← MonoidalLeftAction.actionHomRight_comp_assoc, ← adj.unit_naturality,
      MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_naturality_right, Category.assoc]
  δₗ_associativity c c' m := by
    rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm,
      ← adj.homEquiv_naturality_left_symm]
    congr 1
    have h : adj.unit.app (c' ⊙ₗ m) ≫
        G.map ((adj.homEquiv _ _).symm (c' ⊴ₗ adj.unit.app m ≫ μₗ G c' (F.obj m))) =
        c' ⊴ₗ adj.unit.app m ≫ μₗ G c' (F.obj m) := by
      exact (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    simp only [Category.assoc]
    rw [← μₗ_naturality_right, ← MonoidalLeftAction.actionHomRight_comp_assoc, h,
      MonoidalLeftAction.actionHomRight_comp_assoc, μₗ_associativity]
    simp
  δₗ_unitality_inv m := by
    rw [← adj.homEquiv_naturality_left_symm, Equiv.eq_symm_apply, adj.homEquiv_unit,
      MonoidalLeftAction.actionUnitIso_inv_naturality_assoc]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [μₗ_unitality_inv]

/-- The mate of the lax right lineator of a right adjoint makes the left adjoint oplax linear. -/
@[instance_reducible]
def leftAdjointOplaxRightLinear [MonoidalRightAction C M] [MonoidalRightAction C N]
    [G.LaxRightLinear C] : F.OplaxRightLinear C where
  δᵣ m c := (adj.homEquiv _ _).symm (adj.unit.app m ⊵ᵣ c ≫ μᵣ G (F.obj m) c)
  δᵣ_naturality_right m c c' f := by
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm,
      MonoidalRightAction.action_exchange_assoc]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [μᵣ_naturality_right]
    rw [Category.assoc]
  δᵣ_naturality_left f c := by
    rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm,
      ← MonoidalRightAction.comp_actionHomLeft_assoc, ← adj.unit_naturality,
      MonoidalRightAction.comp_actionHomLeft_assoc, μᵣ_naturality_left, Category.assoc]
  δᵣ_associativity m c c' := by
    rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm,
      ← adj.homEquiv_naturality_left_symm]
    congr 1
    have h : adj.unit.app (m ⊙ᵣ c) ≫
        G.map ((adj.homEquiv _ _).symm (adj.unit.app m ⊵ᵣ c ≫ μᵣ G (F.obj m) c)) =
        adj.unit.app m ⊵ᵣ c ≫ μᵣ G (F.obj m) c := by
      exact (adj.homEquiv_unit _ _ _).symm.trans (Equiv.apply_symm_apply _ _)
    simp only [Category.assoc]
    rw [← μᵣ_naturality_left, ← MonoidalRightAction.comp_actionHomLeft_assoc, h,
      MonoidalRightAction.comp_actionHomLeft_assoc, μᵣ_associativity]
    simp
  δᵣ_unitality_inv m := by
    rw [← adj.homEquiv_naturality_left_symm, Equiv.eq_symm_apply, adj.homEquiv_unit,
      MonoidalRightAction.actionUnitIso_inv_naturality_assoc]
    dsimp only [Functor.comp_obj, Functor.id_obj]
    rw [μᵣ_unitality_inv]

end Mate

end Canon
