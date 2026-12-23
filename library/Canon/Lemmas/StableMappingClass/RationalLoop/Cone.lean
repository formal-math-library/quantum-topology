import Canon.Lemmas.StableMappingClass.RationalLoop.SimplicialModule
import Mathlib.AlgebraicTopology.ExtraDegeneracy
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.RingTheory.Flat.Basic

/-!
# Kernels, cones and tensor products of simplicial rational vector spaces

A simplicial vector space without homology in degree zero is the quotient of its reduced path
object, which is contractible; the kernel is its loop object.

## Main definitions

* `StableMappingClass.RationalLoop.kerObj`, `StableMappingClass.RationalLoop.kerSES`: kernels
  and their short exact sequences.
* `StableMappingClass.RationalLoop.SES.tensor`: tensoring a short exact sequence.
* `StableMappingClass.RationalLoop.redPath`, `StableMappingClass.RationalLoop.loopObj`: the reduced
  path object and the loop object.
-/

open CategoryTheory Limits AlgebraicTopology Opposite Simplicial MonoidalCategory

noncomputable section

namespace StableMappingClass.RationalLoop

variable {M N : SMod} (f : M ⟶ N)

/-- The degreewise kernel of a map. -/
def kerObj : SMod where
  obj n := ModuleCat.of ℚ (LinearMap.ker (f.app n).hom)
  map {a b} φ := ModuleCat.ofHom ((M.map φ).hom.restrict fun x hx => by
    have e := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (f.naturality φ)) x
    simp only [LinearMap.mem_ker] at hx ⊢
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at e
    rw [e, hx, map_zero])
  map_id n := by
    ext x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.map_id n)) x.1
  map_comp φ ψ := by
    ext x
    exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (M.map_comp φ ψ)) x.1

/-- The inclusion of the kernel. -/
def kerIncl : kerObj f ⟶ M where
  app n := ModuleCat.ofHom (LinearMap.ker (f.app n).hom).subtype

/-- The inclusion of the kernel followed by the map is zero. -/
theorem kerIncl_comp : kerIncl f ≫ f = 0 := by
  ext n x
  exact x.2

/-- A map into the kernel. -/
def kerLift {T : SMod} (u : T ⟶ M) (hu : u ≫ f = 0) : T ⟶ kerObj f where
  app n := ModuleCat.ofHom ((u.app n).hom.codRestrict _ fun x =>
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app hu n)) x)
  naturality a b φ := by
    ext x
    exact Subtype.ext (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (u.naturality φ)) x)

/-- A lift followed by the inclusion. -/
@[simp]
theorem kerLift_incl {T : SMod} (u : T ⟶ M) (hu : u ≫ f = 0) : kerLift f u hu ≫ kerIncl f = u := by
  ext n x
  rfl

/-- Two maps into a kernel agree if they agree after the inclusion. -/
theorem ker_hom_ext {T : SMod} {u v : T ⟶ kerObj f} (h : u ≫ kerIncl f = v ≫ kerIncl f) :
    u = v := by
  ext n x
  exact Subtype.ext (LinearMap.congr_fun (congrArg ModuleCat.Hom.hom (NatTrans.congr_app h n)) x)

/-- The short exact sequence of a degreewise surjection. -/
def kerSES (hf : ∀ n : ℕ, Function.Surjective (f.app (op ⦋n⦌))) : SES where
  sub := kerObj f
  mid := M
  quo := N
  incl := kerIncl f
  proj := f
  incl_injective _ := Subtype.val_injective
  proj_surjective := hf
  comp_eq_zero := kerIncl_comp f
  exists_of_proj_eq_zero _ x h := ⟨⟨x, h⟩, rfl⟩

/-- A short exact sequence tensored with a fixed simplicial vector space. -/
def SES.tensor (S : SES) (T : SMod) : SES where
  sub := S.sub ⊗ T
  mid := S.mid ⊗ T
  quo := S.quo ⊗ T
  incl := S.incl ▷ T
  proj := S.proj ▷ T
  incl_injective n :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := T.obj (op ⦋n⦌))
      (S.incl.app (op ⦋n⦌)).hom (S.incl_injective n)
  proj_surjective n :=
    LinearMap.rTensor_surjective (T.obj (op ⦋n⦌)) (g := (S.proj.app (op ⦋n⦌)).hom)
      (S.proj_surjective n)
  comp_eq_zero := by
    refine NatTrans.ext (funext fun n => ?_)
    show S.incl.app n ▷ T.obj n ≫ S.proj.app n ▷ T.obj n = 0
    rw [← MonoidalCategory.comp_whiskerRight, ← NatTrans.comp_app, S.comp_eq_zero]
    exact MonoidalPreadditive.zero_whiskerRight
  exists_of_proj_eq_zero n x h := by
    have hex : Function.Exact (S.incl.app (op ⦋n⦌)).hom (S.proj.app (op ⦋n⦌)).hom := fun y =>
      ⟨fun hy => S.exists_of_proj_eq_zero n y hy, by
        rintro ⟨a, rfl⟩
        exact LinearMap.congr_fun
          (congrArg ModuleCat.Hom.hom (NatTrans.congr_app S.comp_eq_zero (op ⦋n⦌))) a⟩
    exact ((rTensor_exact (T.obj (op ⦋n⦌)) hex (S.proj_surjective n)) x).1 h

/-- The functor that adds a first vertex. -/
def coneShift : SimplexCategory ⥤ SimplexCategory where
  obj X := ⦋X.len + 1⦌
  map {X Y} φ := SimplexCategory.Hom.mk
    { toFun := Fin.cases 0 fun i => (φ.toOrderHom i).succ
      monotone' := fun i j hij => by
        cases i using Fin.cases with
        | zero => simp
        | succ i =>
          cases j using Fin.cases with
          | zero => simp at hij
          | succ j =>
            simpa using φ.toOrderHom.monotone (Fin.succ_le_succ_iff.1 hij) }
  map_id X := by
    ext i : 3
    induction i using Fin.cases <;> simp
  map_comp φ ψ := by
    ext i : 3
    induction i using Fin.cases <;> simp <;> rfl

/-- The inclusion of the old vertices. -/
def coneFace : 𝟭 SimplexCategory ⟶ coneShift where
  app X := SimplexCategory.Hom.mk
    ⟨Fin.succ, fun _ _ h => Fin.succ_le_succ_iff.2 h⟩
  naturality X Y φ := by
    ext i : 3
    rfl

/-- The inclusion of the first vertex. -/
def coneVertex : (Functor.const SimplexCategory).obj ⦋0⦌ ⟶ coneShift where
  app X := SimplexCategory.const ⦋0⦌ ⦋X.len + 1⦌ 0
  naturality X Y φ := by
    ext i : 3
    rfl

variable (M)

/-- The path object: a simplex with one more vertex in front. -/
abbrev pathObj : SMod := coneShift.op ⋙ M

/-- The first vertex of a path. -/
def pathStart : pathObj M ⟶ (SimplicialObject.const _).obj (M.obj (op ⦋0⦌)) where
  app n := M.map (coneVertex.app n.unop).op
  naturality a b φ := by
    dsimp [pathObj]
    rw [← M.map_comp, ← op_comp, ← coneVertex.naturality φ.unop]
    simp

/-- The end of a path. -/
def pathEnd : pathObj M ⟶ M where
  app n := M.map (coneFace.app n.unop).op
  naturality a b φ := by
    dsimp [pathObj]
    rw [← M.map_comp, ← M.map_comp, ← op_comp]
    conv_rhs => rw [← Quiver.Hom.op_unop φ]
    rw [← op_comp, ← coneFace.naturality φ.unop]
    rfl

/-- The reduced path object: paths from zero. -/
abbrev redPath : SMod := kerObj (pathStart M)

/-- The end of a reduced path. -/
def redEnd : redPath M ⟶ M := kerIncl (pathStart M) ≫ pathEnd M

/-- The loop object. -/
abbrev loopObj : SMod := kerObj (redEnd M)

end StableMappingClass.RationalLoop
