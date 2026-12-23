import Canon.Other.Proofs.AlgebraicGroup.Points
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Presheaf
import Mathlib.Tactic.Group

/-!
# Quasi-coherent sheaves on the character stack

For a group `Γ` and a group functor `G` on commutative `k`-algebras, the character stack is the
quotient of the scheme of homomorphisms `Γ → G` by conjugation. It is presented by the prestack
whose points in an algebra `R` form the groupoid of homomorphisms `Γ → G(R)` and conjugations, and
has the same quasi-coherent sheaves: a module over `R` for each such point, compatible with change
of algebra and with conjugation.
-/

open CategoryTheory Opposite

namespace Canon

universe u

variable {k : Type u} [CommRing k]

/-- A trivialised point of the stack of homomorphisms of `Γ` into the group functor `G` up to
conjugation: a commutative algebra `R` and a homomorphism `Γ → G(R)`.


-/
structure CharacterStackPoint (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ] where
  /-- The algebra over which the point is defined. -/
  ring : CommAlgCat.{u} k
  /-- The representation. -/
  hom : Γ →* G.obj ring

namespace CharacterStackPoint

variable {G : CommAlgCat.{u} k ⥤ GrpCat.{u}} {Γ : Type u} [Group Γ]

/-- A map of points: a map of algebras and an element of the group which conjugates the extended
homomorphism into the target. Over one algebra these are the arrows of the action groupoid.


-/
@[ext]
structure Hom (p q : CharacterStackPoint G Γ) where
  /-- The map of algebras. -/
  ringHom : p.ring ⟶ q.ring
  /-- The conjugating element. -/
  conj : G.obj q.ring
  /-- It conjugates the extension of the source into the target. -/
  conj_hom (γ : Γ) : conj * G.map ringHom (p.hom γ) * conj⁻¹ = q.hom γ

/-- The groupoids of points over all algebras, assembled into one category. -/
instance : Category (CharacterStackPoint G Γ) where
  Hom := Hom
  id p := ⟨𝟙 _, 1, fun γ ↦ by simp⟩
  comp {p q r} f g := ⟨f.ringHom ≫ g.ringHom, g.conj * G.map g.ringHom f.conj, fun γ ↦ by
    rw [← g.conj_hom γ, ← f.conj_hom γ]
    simp only [Functor.map_comp, ConcreteCategory.comp_apply, map_mul, map_inv]
    group⟩
  id_comp f := Hom.ext (Category.id_comp _) (by simp)
  comp_id f := Hom.ext (Category.comp_id _) (by simp)
  assoc f g h := Hom.ext (Category.assoc _ _ _) (by simp [mul_assoc])

@[simp] theorem id_ringHom (p : CharacterStackPoint G Γ) : Hom.ringHom (𝟙 p) = 𝟙 p.ring := rfl

@[simp] theorem id_conj (p : CharacterStackPoint G Γ) : Hom.conj (𝟙 p) = 1 := rfl

@[simp] theorem comp_ringHom {p q r : CharacterStackPoint G Γ} (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).ringHom = f.ringHom ≫ g.ringHom := rfl

@[simp] theorem comp_conj {p q r : CharacterStackPoint G Γ} (f : p ⟶ q) (g : q ⟶ r) :
    (f ≫ g).conj = g.conj * G.map g.ringHom f.conj := rfl

variable (G Γ)

/-- The functor sending a point to the ring over which it is defined. -/
def ringFunctor : CharacterStackPoint G Γ ⥤ CommRingCat.{u} where
  obj p := CommRingCat.of p.ring
  map f := CommRingCat.ofHom f.ringHom.hom.toRingHom

/-- The structure presheaf of the character stack on the opposite of its category of points. -/
abbrev structurePresheaf : (CharacterStackPoint G Γ)ᵒᵖᵒᵖ ⥤ RingCat.{u} :=
  unopUnop _ ⋙ ringFunctor G Γ ⋙ forget₂ CommRingCat RingCat

end CharacterStackPoint

open CharacterStackPoint in
/-- A presheaf of modules on the points of the character stack is quasi-coherent if along each map
of points the module of the target is the extension of scalars of the module of the source.


-/
def isQuasicoherentOnCharacterStack (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ] :
    ObjectProperty (PresheafOfModules.{u} (structurePresheaf G Γ)) := fun M ↦
  ∀ ⦃p q : CharacterStackPoint G Γ⦄ (f : p ⟶ q),
    IsIso (((ModuleCat.extendRestrictScalarsAdj ((ringFunctor G Γ).map f).hom).homEquiv
      (M.obj (op (op p))) (M.obj (op (op q)))).symm (M.map f.op.op))

/-- The category of quasi-coherent sheaves on the character stack of the group `Γ` in the group
functor `G`: compatible families of modules over all points, with maps commuting with the changes
of point.


-/
def CharacterStackQCoh (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ] :=
  (isQuasicoherentOnCharacterStack G Γ).FullSubcategory

/-- Quasi-coherent sheaves and the maps of presheaves between them form a category. -/
instance (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ] :
    Category (CharacterStackQCoh G Γ) :=
  inferInstanceAs (Category (isQuasicoherentOnCharacterStack G Γ).FullSubcategory)

/-- The inclusion of quasi-coherent sheaves into all presheaves of modules on the points. -/
def CharacterStackQCoh.inclusion (G : CommAlgCat.{u} k ⥤ GrpCat.{u}) (Γ : Type u) [Group Γ] :
    CharacterStackQCoh G Γ ⥤ PresheafOfModules.{u} (CharacterStackPoint.structurePresheaf G Γ) :=
  ObjectProperty.ι _

end Canon
