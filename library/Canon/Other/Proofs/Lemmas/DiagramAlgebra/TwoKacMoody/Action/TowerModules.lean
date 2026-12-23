import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TwoKacMoody.Action.TowerGradedEvaluation
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The category of graded modules of a weight over a tower

The finitely generated graded modules of weight `x` over a graded tower, with the maps that keep
degrees, form a linear category. These are the categories on which the tower gives a
2-representation.

## Main definitions

* `Canon.TwoKacMoody.Tower.Grading.WeightModules`: the category.
-/

noncomputable section

open CategoryTheory
open scoped ModuleCat.Algebra

namespace Canon.TwoKacMoody.Tower.Grading

universe u v z

variable {k : Type z} [CommRing k] {B : Type v} [Ring B] [Algebra k B] {I : Type u} {X : Type*}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {D : CartanDatum I} {R : RootDatum D X}
  {Q : I → I → MvPolynomial (Fin 2) k} {Y : Type*} {T : Tower k B R.toGeneralized Q Y}

/-- A finitely generated graded module of weight `x` over a graded tower. -/
structure WeightModules (G : T.Grading) (x : X) where
  /-- The module. -/
  module : ModuleCat.{v} B
  /-- The elements of each degree. -/
  piece : ℤ → Submodule k module
  isGradedModule : T.IsGradedModule G x module piece

namespace WeightModules

variable {G : T.Grading} {x : X}

/-- A map: a module map that keeps degrees. -/
@[ext]
structure Hom (M N : G.WeightModules x) : Type v where
  /-- The map of modules. -/
  hom : M.module ⟶ N.module
  isHomogeneous : IsHomogeneous M.piece N.piece 0 hom

instance : Category.{v} (G.WeightModules x) where
  Hom := Hom
  id M := ⟨𝟙 M.module, isHomogeneous_id⟩
  comp f g := ⟨f.hom ≫ g.hom, f.isHomogeneous.comp g.isHomogeneous (add_zero 0)⟩

variable {M N L : G.WeightModules x}

@[ext]
lemma hom_ext {f g : M ⟶ N} (h : f.hom = g.hom) : f = g := Hom.ext h

@[simp] lemma id_hom (M : G.WeightModules x) : (𝟙 M : M ⟶ M).hom = 𝟙 M.module := rfl

@[simp] lemma comp_hom (f : M ⟶ N) (g : N ⟶ L) : (f ≫ g).hom = f.hom ≫ g.hom := rfl

variable (M N) in
/-- The maps that keep degrees, as a submodule of all maps. -/
def homSubmodule : Submodule k (M.module ⟶ N.module) where
  carrier := {f | IsHomogeneous M.piece N.piece 0 f}
  add_mem' hf hg := hf.add hg
  zero_mem' := isHomogeneous_zero 0
  smul_mem' c _ hf := hf.smul c

/-- A map as a member of the submodule. -/
def homEquiv : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.hom, f.isHomogeneous⟩
  invFun f := ⟨f.1, f.2⟩

instance : AddCommGroup (M ⟶ N) := homEquiv.addCommGroup

instance : Module k (M ⟶ N) := homEquiv.module k

@[simp] lemma add_hom (f g : M ⟶ N) : (f + g).hom = f.hom + g.hom := rfl

@[simp] lemma smul_hom (c : k) (f : M ⟶ N) : (c • f).hom = c • f.hom := rfl

@[simp] lemma zero_hom : (0 : M ⟶ N).hom = 0 := rfl

instance : Preadditive (G.WeightModules x) where
  add_comp _ _ _ f f' g := hom_ext (Preadditive.add_comp _ _ _ f.hom f'.hom g.hom)
  comp_add _ _ _ f g g' := hom_ext (Preadditive.comp_add _ _ _ f.hom g.hom g'.hom)

instance : Linear k (G.WeightModules x) where
  smul_comp _ _ _ c f g := hom_ext (Linear.smul_comp _ _ _ c f.hom g.hom)
  comp_smul _ _ _ f c g := hom_ext (Linear.comp_smul _ _ _ f.hom c g.hom)

/-- An isomorphism of modules that keeps degrees both ways gives an isomorphism. -/
def isoMk (e : M.module ≅ N.module) (h : IsHomogeneous M.piece N.piece 0 e.hom)
    (h' : IsHomogeneous N.piece M.piece 0 e.inv) : M ≅ N where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, h'⟩
  hom_inv_id := hom_ext e.hom_inv_id
  inv_hom_id := hom_ext e.inv_hom_id

@[simp] lemma isoMk_hom_hom (e : M.module ≅ N.module) (h : IsHomogeneous M.piece N.piece 0 e.hom)
    (h' : IsHomogeneous N.piece M.piece 0 e.inv) : (isoMk e h h').hom.hom = e.hom := rfl

end WeightModules

end Canon.TwoKacMoody.Tower.Grading

end
