/-
Pushforward, skyscraper and zero sheaves of algebras on schemes.
-/
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Affine
import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing

/-!
# Pushforwards, skyscrapers and zero as sheaves of algebras

## Main definitions

* `ShortProofs.AlgebraSheafModels.pushforward f`: the sheaf of rings `f_* O_Y`, receiving `O_X`
  by `pushforwardMap f`.
* `ShortProofs.AlgebraSheafModels.zero X`: the sheaf of zero rings, receiving `O_X` by `zeroMap X`.
* `ShortProofs.AlgebraSheafModels.skyscraper p`: the stalk of `O_X` at `p`, placed at `p`,
  receiving `O_X` by `skyscraperMap p`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace ShortProofs.AlgebraSheafModels

variable {X Y : Scheme.{u}}

/-- The sheaf of rings `f_* O_Y`. -/
def pushforward (f : Y ⟶ X) : TopCat.Sheaf RingCat.{u} X :=
  (TopCat.Sheaf.pushforward _ f.base).obj Y.ringCatSheaf

/-- The map `O_X → f_* O_Y`. -/
def pushforwardMap (f : Y ⟶ X) : X.ringCatSheaf ⟶ pushforward f :=
  ⟨Functor.whiskerRight f.c (forget₂ CommRingCat RingCat)⟩

/-- The sheaf with value the stalk of `O_X` at `p` on the opens that contain `p` and zero on the
others. -/
def skyscraper (p : X) : TopCat.Sheaf RingCat.{u} X :=
  ⟨{ obj := fun U => RingCat.of (PLift (p ∈ U.unop) → X.presheaf.stalk p)
     map := fun h => RingCat.ofHom
      { toFun := fun s i => s ⟨h.unop.le i.down⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
     map_id := fun _ => rfl
     map_comp := fun _ _ => rfl }, by
    change TopCat.Presheaf.IsSheaf (X := X.toTopCat) _
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    intro κ U sf hsf
    classical
    refine ⟨fun i => sf (Opens.mem_iSup.1 i.down).choose ⟨(Opens.mem_iSup.1 i.down).choose_spec⟩,
      fun j => funext fun i => ?_, fun t ht => funext fun i => ?_⟩
    · exact congrFun (hsf _ j) ⟨⟨(Opens.mem_iSup.1 (Opens.mem_iSup.2 ⟨j, i.down⟩)).choose_spec,
        i.down⟩⟩
    · exact congrFun (ht (Opens.mem_iSup.1 i.down).choose)
        ⟨(Opens.mem_iSup.1 i.down).choose_spec⟩⟩

/-- The germ at `p`. -/
def skyscraperMap (p : X) : X.ringCatSheaf ⟶ skyscraper p :=
  ⟨{ app := fun U => RingCat.ofHom (RingHom.pi fun i : PLift (p ∈ U.unop) =>
      (X.presheaf.germ U.unop p i.down).hom)
     naturality := fun U V h => by
      ext1
      refine RingHom.ext fun c => funext fun i => ?_
      exact X.presheaf.germ_res_apply h.unop p i.down c }⟩

/-- The sheaf all of whose rings of sections are zero. -/
def zero (X : Scheme.{u}) : TopCat.Sheaf RingCat.{u} X :=
  ⟨(Functor.const X.Opensᵒᵖ).obj (RingCat.of PUnit.{u + 1}), by
    change TopCat.Presheaf.IsSheaf (X := X.toTopCat) _
    rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
    exact fun _ _ _ _ => ⟨PUnit.unit, fun _ => rfl, fun _ _ => rfl⟩⟩

/-- The map to the zero rings. -/
def zeroMap (X : Scheme.{u}) : X.ringCatSheaf ⟶ zero X :=
  ⟨{ app := fun _ => RingCat.ofHom
      { toFun := fun _ => PUnit.unit
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
     naturality := fun _ _ _ => rfl }⟩

end ShortProofs.AlgebraSheafModels

end
