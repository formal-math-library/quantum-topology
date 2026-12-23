import Canon.Other.Proofs.HopfAlgebra.ModuleCategory.Basic

/-!
# The category of finite-dimensional modules over a bialgebra

A morphism of modules is a linear map that commutes with the action.
-/

open CategoryTheory

namespace Canon.FinDimModule

noncomputable section

universe u v

variable {k : Type u} [Field k] {H : Type v} [Ring H] [Bialgebra k H]

/-- A morphism of modules: a linear map that commutes with the action.

-/
@[ext]
structure Hom (X Y : FinDimModule k H) where
  /-- The underlying linear map. -/
  hom : X.toFGModuleCat ⟶ Y.toFGModuleCat
  /-- It commutes with the action. -/
  comm : ∀ h, hom.hom.hom ∘ₗ X.action h = Y.action h ∘ₗ hom.hom.hom

instance : Category (FinDimModule k H) where
  Hom := Hom
  id X := ⟨𝟙 _, fun h => by simp⟩
  comp f g := ⟨f.hom ≫ g.hom, fun h => by
    rw [FGModuleCat.hom_hom_comp, LinearMap.comp_assoc, f.comm, ← LinearMap.comp_assoc, g.comm,
      LinearMap.comp_assoc]⟩

@[ext]
lemma hom_ext {X Y : FinDimModule k H} {f g : X ⟶ Y} (w : f.hom = g.hom) : f = g :=
  Hom.ext w

@[simp] lemma id_hom (X : FinDimModule k H) : (𝟙 X : X ⟶ X).hom = 𝟙 _ := rfl

@[simp] lemma comp_hom {X Y Z : FinDimModule k H} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (f ≫ g).hom = f.hom ≫ g.hom := rfl

lemma comm_apply {X Y : FinDimModule k H} (f : X ⟶ Y) (h : H) (x : X) :
    f.hom.hom.hom (X.action h x) = Y.action h (f.hom.hom.hom x) :=
  LinearMap.congr_fun (f.comm h) x

end

end Canon.FinDimModule
