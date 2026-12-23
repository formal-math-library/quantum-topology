/-
Families of objects concentrated in one degree.
-/
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms
import Mathlib.CategoryTheory.Pi.Basic

/-!
# Homogeneous families

* `Published5.single M g`: the functor that places an object in degree `g`.
* `Published5.isoSingle`: a family that is zero in the other degrees is of this form.
* `Published5.piFullyFaithful`: fully faithful functors give a fully faithful functor of families.
-/

noncomputable section

namespace Published5

open CategoryTheory CategoryTheory.Limits

open scoped ZeroObject

universe t v u

variable {G : Type t} {M : G → Type u} [∀ g, Category.{v} (M g)] [∀ g, HasZeroObject (M g)]

open Classical in
variable (M) in
/-- The functor that places an object in degree `g`, the other degrees being zero. -/
def single (g : G) : M g ⥤ ∀ h, M h :=
  Functor.pi' fun h =>
    if p : g = h then (Pi.eqToEquivalence M p).functor else (Functor.const _).obj 0

/-- In degree `g`, the object placed there is itself. -/
def singleSelf {g : G} (x : M g) : (single M g).obj x g ≅ x :=
  (eqToIso (dif_pos rfl) : single M g ⋙ Pi.eval M g ≅ 𝟭 (M g)).app x

@[reassoc]
theorem single_map_singleSelf {g : G} {x y : M g} (f : x ⟶ y) :
    (single M g).map f g ≫ (singleSelf y).hom = (singleSelf x).hom ≫ f :=
  (eqToIso (dif_pos rfl) : single M g ⋙ Pi.eval M g ≅ 𝟭 (M g)).hom.naturality f

theorem single_map_apply {g : G} {x y : M g} (f : x ⟶ y) :
    (single M g).map f g = (singleSelf x).hom ≫ f ≫ (singleSelf y).inv := by
  rw [← single_map_singleSelf_assoc, Iso.hom_inv_id, Category.comp_id]

theorem isZero_single {g h : G} (p : g ≠ h) (x : M g) : IsZero ((single M g).obj x h) := by
  rw [show (single M g).obj x h = 0 from congrArg (fun F : M g ⥤ M h => F.obj x) (dif_neg p)]
  exact isZero_zero _

/-- A family that is zero outside degree `g` is its part of degree `g`, placed there. -/
def isoSingle {g : G} {X : ∀ h, M h} {x : M g} (e : X g ≅ x) (hX : ∀ h, g ≠ h → IsZero (X h)) :
    X ≅ (single M g).obj x :=
  Pi.isoMk fun h =>
    open Classical in
    if p : g = h then by subst p; exact e ≪≫ (singleSelf x).symm
    else (hX h p).iso (isZero_single p x)

theorem isoSingle_hom_apply {g : G} {X : ∀ h, M h} {x : M g} (e : X g ≅ x)
    (hX : ∀ h, g ≠ h → IsZero (X h)) : (isoSingle e hX).hom g = e.hom ≫ (singleSelf x).inv :=
  congrArg Iso.hom (dif_pos rfl : _ = e ≪≫ (singleSelf x).symm)

/-- Morphisms to an object placed in degree `g` are determined in degree `g`. -/
theorem single_hom_ext {g : G} {X : ∀ h, M h} {x : M g} {φ ψ : X ⟶ (single M g).obj x}
    (e : φ g = ψ g) : φ = ψ :=
  funext fun h => by
    by_cases p : g = h
    · subst p
      exact e
    · exact (isZero_single p x).eq_of_tgt _ _

variable (M) in
/-- Placing objects in degree `g` is fully faithful. -/
def singleFullyFaithful (g : G) : (single M g).FullyFaithful where
  preimage {x y} f := (singleSelf x).inv ≫ f g ≫ (singleSelf y).hom
  map_preimage f := single_hom_ext <| by
    rw [single_map_apply, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id,
      Iso.hom_inv_id_assoc]
  preimage_map f := by rw [single_map_singleSelf, Iso.inv_hom_id_assoc]

instance preservesMonomorphisms_single (g : G) : (single M g).PreservesMonomorphisms where
  preserves {x y} f _ := ⟨fun a b h => single_hom_ext <| by
    have e := congrFun h g
    rw [Pi.comp_apply, Pi.comp_apply, single_map_apply, ← Category.assoc, ← Category.assoc,
      ← Category.assoc, ← Category.assoc, cancel_mono, cancel_mono, cancel_mono] at e
    exact e⟩

/-- Fully faithful functors give a fully faithful functor of families. -/
def piFullyFaithful {I : Type t} {C D : I → Type u} [∀ i, Category.{v} (C i)]
    [∀ i, Category.{v} (D i)] {F : ∀ i, C i ⥤ D i} (h : ∀ i, (F i).FullyFaithful) :
    (Functor.pi F).FullyFaithful where
  preimage f := fun i => (h i).preimage (f i)
  map_preimage f := funext fun i => (h i).map_preimage (f i)
  preimage_map f := funext fun i => (h i).preimage_map (f i)

end Published5

end
