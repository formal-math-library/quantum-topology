/-
Skyscraper sheaves of modules over a sheaf of rings.
-/
import Mathlib.Algebra.Category.ModuleCat.Sheaf
import Mathlib.Algebra.Category.ModuleCat.Stalk
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Skyscraper modules

A module `L` over the stalk at a point `x` of a sheaf of rings gives a sheaf of modules whose
sections on the opens containing `x` are `L`. The maps into it are the linear maps of the stalk at
`x` into `L`, so a universal property of a sheaf of modules determines its stalks.

## Main definitions

* `SheafOfModules.skyscraperAt`.
* `SheafOfModules.toSkyscraperAt`: the map given by a linear map out of the stalk.
-/

universe u

noncomputable section

open CategoryTheory Opposite TopologicalSpace

namespace SheafOfModules

variable {X : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (x : X)
  (L : Type u) [AddCommGroup L]
  [Module ↑(TopCat.Presheaf.stalk (C := RingCat.{u}) R.obj x) L]

/-- The abelian groups of the skyscraper module. -/
def skyscraperAtAb : (Opens X)ᵒᵖ ⥤ Ab.{u} where
  obj U := AddCommGrpCat.of (PLift (x ∈ U.unop) → L)
  map i := AddCommGrpCat.ofHom
    (AddMonoidHom.mk' (fun s h => s ⟨i.unop.le h.down⟩) fun _ _ => rfl)
  map_id _ := rfl
  map_comp _ _ := rfl

instance skyscraperAtModule (U : (Opens X)ᵒᵖ) :
    Module (R.obj.obj U) ((skyscraperAtAb x L).obj U) where
  smul a s h := TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U.unop x h.down a • s h
  one_smul s := funext fun h => by
    show TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U.unop x h.down (1 : R.obj.obj U) • s h = _
    exact (congrArg (· • s h)
      (map_one (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U.unop x h.down).hom)).trans
        (one_smul _ _)
  mul_smul a b s := funext fun h => (congrArg (· • s h)
    (map_mul (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U.unop x h.down).hom a b)).trans
      (SemigroupAction.mul_smul _ _ _)
  smul_zero _ := funext fun _ => smul_zero _
  smul_add _ _ _ := funext fun _ => smul_add _ _ _
  add_smul a b s := funext fun h => (congrArg (· • s h)
    (map_add (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U.unop x h.down).hom a b)).trans
      (add_smul _ _ _)
  zero_smul s := funext fun h => (congrArg (· • s h)
    (map_zero (TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U.unop x h.down).hom)).trans
      (zero_smul _ _)

/-- The skyscraper module at `x` with value `L`. -/
def skyscraperAt : SheafOfModules.{u} R where
  val := PresheafOfModules.ofPresheaf (skyscraperAtAb x L) fun U V i a s => funext fun h => by
    show TopCat.Presheaf.germ (C := RingCat.{u}) R.obj U.unop x _ a • s _ =
      TopCat.Presheaf.germ (C := RingCat.{u}) R.obj V.unop x h.down (R.obj.map i a) • s _
    exact congrArg (· • _)
      (TopCat.Presheaf.germ_res_apply' (C := RingCat.{u}) R.obj i x h.down a).symm
  isSheaf := by
    change TopCat.Presheaf.IsSheaf (C := Ab.{u}) (skyscraperAtAb x L)
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro ι U sf hsf
    refine ⟨fun h ↦ sf (Opens.mem_iSup.1 h.down).choose ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩,
      fun i ↦ funext fun h ↦ ?_, fun t ht ↦ funext fun h ↦ ?_⟩
    · have hm : x ∈ iSup U := Opens.mem_iSup.2 ⟨i, h.down⟩
      exact congr_fun (hsf (Opens.mem_iSup.1 hm).choose i)
        ⟨⟨(Opens.mem_iSup.1 hm).choose_spec, h.down⟩⟩
    · exact congr_fun (ht (Opens.mem_iSup.1 h.down).choose) ⟨(Opens.mem_iSup.1 h.down).choose_spec⟩

variable {x L} {N : SheafOfModules.{u} R}

/-- The map into a skyscraper module given by a linear map out of the stalk. -/
def toSkyscraperAt
    (g : ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[
      ↑(TopCat.Presheaf.stalk (C := RingCat.{u}) R.obj x)] L) : N ⟶ skyscraperAt x L :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun n h => g (TopCat.Presheaf.germ N.val.presheaf U.unop x h.down n))
        fun a b => funext fun h =>
          (congrArg g ((TopCat.Presheaf.germ N.val.presheaf U.unop x h.down).hom.map_add a b)).trans
            (map_add g _ _))
      naturality := fun U V i => by
        ext n
        exact funext fun h =>
          congrArg g (TopCat.Presheaf.germ_res_apply' N.val.presheaf i x h.down n) }
    fun U a n => funext fun h =>
      (congrArg g (PresheafOfModules.germ_ringCat_smul N.val x U.unop h.down a n)).trans
        (map_smul g _ _)⟩

/-- The value of a map given by a linear map out of the stalk. -/
theorem toSkyscraperAt_app
    (g : ↑(TopCat.Presheaf.stalk N.val.presheaf x) →ₗ[
      ↑(TopCat.Presheaf.stalk (C := RingCat.{u}) R.obj x)] L)
    {U : Opens X} (n : N.val.obj (op U)) (h : PLift (x ∈ U)) :
    ((toSkyscraperAt g).val.app (op U)).hom n h =
      g (TopCat.Presheaf.germ N.val.presheaf U x h.down n) :=
  rfl

end SheafOfModules
