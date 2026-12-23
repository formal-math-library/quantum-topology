/-
Isomorphic algebras have equivalent categories of right modules.
-/
import Canon.Lemmas.TensorCat.FiniteModules.VectFunctor
import Canon.TensorCat.ModuleEquivalent
import Canon.TensorCat.RightModule.LeftAction
import Mathlib.CategoryTheory.Monoidal.Linear
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# Restriction of right modules along a morphism of algebras

* `TensorCat.RightMod.restrictAlong`: restriction of the right action along a morphism of
  algebras, a module functor.
* `TensorCat.RightMod.isModuleEquivalent_of_iso`: isomorphic algebras have equivalent categories
  of right modules.
-/

universe w v u

open CategoryTheory MonoidalCategory MonoidalLeftAction MonObj

namespace TensorCat.RightMod

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {A B : C} [MonObj A] [MonObj B]

/-- Restriction of the modules along a morphism of algebras. -/
def restrictAlong (f : B ⟶ A) [IsMonHom f] : RightMod A ⥤ RightMod B where
  obj M :=
    { X := M.X
      act := M.X ◁ f ≫ M.act
      act_one := by rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.one_hom, M.act_one]
      act_mul := by
        rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsMonHom.mul_hom,
          MonoidalCategory.tensorHom_def, MonoidalCategory.whiskerLeft_comp,
          MonoidalCategory.whiskerLeft_comp, Category.assoc, Category.assoc, M.act_mul,
          comp_whiskerRight, Category.assoc, associator_inv_naturality_right_assoc,
          whisker_exchange_assoc, associator_inv_naturality_middle_assoc] }
  map {M N} g := ⟨g.1, (Category.assoc _ _ _).trans
    ((congrArg (M.X ◁ f ≫ ·) g.2).trans (whisker_exchange_assoc g.1 f N.act))⟩
  map_id _ := rfl
  map_comp _ _ := rfl

/-- Restriction along a morphism of algebras is a module functor, with identity constraints. -/
@[instance_reducible]
def restrictAlongLeftLinear (f : B ⟶ A) [IsMonHom f] : (restrictAlong f).LeftLinear C :=
  FiniteModules.leftLinearOfLineator (restrictAlong f)
    (fun c M =>
      { hom := ⟨𝟙 (c ⊗ M.X), by
          change ((α_ c M.X B).hom ≫ c ◁ (M.X ◁ f ≫ M.act)) ≫ 𝟙 (c ⊗ M.X) =
            𝟙 (c ⊗ M.X) ▷ B ≫ (c ⊗ M.X) ◁ f ≫ (α_ c M.X A).hom ≫ c ◁ M.act
          simp⟩
        inv := ⟨𝟙 (c ⊗ M.X), by
          change ((c ⊗ M.X) ◁ f ≫ (α_ c M.X A).hom ≫ c ◁ M.act) ≫ 𝟙 (c ⊗ M.X) =
            𝟙 (c ⊗ M.X) ▷ B ≫ (α_ c M.X B).hom ≫ c ◁ (M.X ◁ f ≫ M.act)
          simp⟩
        hom_inv_id := hom_ext (Category.id_comp _)
        inv_hom_id := hom_ext (Category.id_comp _) })
    (fun g M => hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun c _ _ g => hom_ext ((Category.comp_id _).trans (Category.id_comp _).symm))
    (fun c c' M => hom_ext (by
      change 𝟙 ((c ⊗ c') ⊗ M.X) ≫ (α_ c c' M.X).hom =
        (α_ c c' M.X).hom ≫ c ◁ 𝟙 (c' ⊗ M.X) ≫ 𝟙 (c ⊗ c' ⊗ M.X)
      simp))
    (fun M => hom_ext (Category.id_comp _).symm)

/-- Restriction along an isomorphism of algebras is an equivalence. -/
theorem restrictAlong_isEquivalence (f : B ⟶ A) [IsMonHom f] [IsIso f] :
    (restrictAlong f).IsEquivalence where
  faithful := ⟨fun {_ _ g g'} h => hom_ext (congrArg (fun t => t.1) h)⟩
  full := ⟨fun {M N} g => ⟨⟨g.1, by
    have h : (M.X ◁ f ≫ M.act) ≫ g.1 = g.1 ▷ B ≫ N.X ◁ f ≫ N.act := g.2
    exact (cancel_epi (M.X ◁ f)).1 (((Category.assoc _ _ _).symm.trans h).trans
      (whisker_exchange_assoc g.1 f N.act).symm)⟩, rfl⟩⟩
  essSurj := ⟨fun N => by
    let g := CategoryTheory.inv f
    have h1 : η[A] ≫ g = η[B] := by
      rw [← IsMonHom.one_hom f, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
    have h2 : μ[A] ≫ g = (g ⊗ₘ g) ≫ μ[B] := by
      rw [← cancel_mono f, Category.assoc, IsIso.inv_hom_id, Category.comp_id, Category.assoc,
        IsMonHom.mul_hom, tensorHom_comp_tensorHom_assoc, IsIso.inv_hom_id, id_tensorHom_id,
        Category.id_comp]
    have : IsMonHom g := ⟨h1, h2⟩
    have e : N.X ◁ f ≫ N.X ◁ g ≫ N.act = N.act := by
      rw [← MonoidalCategory.whiskerLeft_comp_assoc, IsIso.hom_inv_id,
        MonoidalCategory.whiskerLeft_id, Category.id_comp]
    exact ⟨(restrictAlong g).obj N,
      ⟨{ hom := ⟨𝟙 N.X, by
            change (N.X ◁ f ≫ N.X ◁ g ≫ N.act) ≫ 𝟙 N.X = 𝟙 N.X ▷ B ≫ N.act
            rw [e]; simp⟩
         inv := ⟨𝟙 N.X, by
            change N.act ≫ 𝟙 N.X = 𝟙 N.X ▷ B ≫ N.X ◁ f ≫ N.X ◁ g ≫ N.act
            rw [e]; simp⟩
         hom_inv_id := hom_ext (Category.id_comp _)
         inv_hom_id := hom_ext (Category.id_comp _) }⟩⟩⟩

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- Isomorphic algebras have equivalent categories of right modules. -/
theorem isModuleEquivalent_of_iso {A B : Mon C} (e : A ≅ B) :
    IsModuleEquivalent k C (RightMod A.X) (RightMod B.X) := by
  have : IsMonHom e.inv.hom := e.inv.isMonHom_hom
  have : IsIso e.inv.hom := (Mon.forget C).map_isIso e.inv
  refine ⟨restrictAlong e.inv.hom, restrictAlongLeftLinear _, ?_, ?_,
    restrictAlong_isEquivalence _⟩
  · exact ⟨fun {_ _ _ _} => rfl⟩
  · have : (restrictAlong e.inv.hom).Additive := ⟨fun {_ _ _ _} => rfl⟩
    exact ⟨fun {_ _} _ _ => rfl⟩

end TensorCat.RightMod
