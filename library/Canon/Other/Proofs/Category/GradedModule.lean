import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Algebra.NonUnitalHom
import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
import Mathlib.CategoryTheory.Linear.LinearFunctor
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.RingTheory.Finiteness.Basic

/-!
# Graded modules over a graded algebra

For a family `𝒜` of submodules of an algebra `A`, indexed by a group `G`, a graded module is a
left `A`-module that is the direct sum of pieces with `𝒜 i • piece j ⊆ piece (i + j)`. A map is a
degree preserving module map.

## Main definitions

* `Canon.GradedLeftModule 𝒜`: the category of graded left modules.
* `Canon.GradedLeftModule.shiftFunctor`: the grading shift.
* `Canon.GradedLeftModule.finiteDimensional`: the modules that are finite as `k`-modules.
-/

noncomputable section

open CategoryTheory

namespace Canon

universe w v u

variable {k : Type v} [CommRing k] {A : Type u} [Ring A] [Algebra k A]
  {G : Type*} [AddCommGroup G]

/-- A graded left module over an algebra graded by an abelian group `G`: a module that is the
direct sum of `k`-submodules indexed by `G`, such that multiplication by an element of degree `i`
carries degree `j` to degree `i + j`. These are the objects of the category of graded modules,
whose morphisms `GradedLeftModule.Hom` preserve the degree.


-/
structure GradedLeftModule (𝒜 : G → Submodule k A) where
  /-- The underlying type. -/
  carrier : Type w
  [addCommGroup : AddCommGroup carrier]
  [module : Module k carrier]
  [algebraModule : Module A carrier]
  [isScalarTower : IsScalarTower k A carrier]
  /-- The elements of each degree. -/
  piece : G → Submodule k carrier
  isInternal : by classical exact DirectSum.IsInternal piece
  smul_mem : ∀ {i j : G} {a : A} {x : carrier}, a ∈ 𝒜 i → x ∈ piece j → a • x ∈ piece (i + j)

namespace GradedLeftModule

variable {𝒜 : G → Submodule k A}

instance (M : GradedLeftModule.{w} 𝒜) : AddCommGroup M.carrier := M.addCommGroup

instance (M : GradedLeftModule.{w} 𝒜) : Module k M.carrier := M.module

instance (M : GradedLeftModule.{w} 𝒜) : Module A M.carrier := M.algebraModule

instance (M : GradedLeftModule.{w} 𝒜) : IsScalarTower k A M.carrier := M.isScalarTower

instance : CoeSort (GradedLeftModule.{w} 𝒜) (Type w) := ⟨carrier⟩

/-- A morphism in the category of graded modules: a module map that preserves the degree.

-/
@[ext]
structure Hom (M N : GradedLeftModule.{w} 𝒜) : Type w where
  /-- The underlying module map. -/
  toLinearMap : M.carrier →ₗ[A] N.carrier
  map_mem : ∀ {i : G} {x : M.carrier}, x ∈ M.piece i → toLinearMap x ∈ N.piece i

instance : Category.{w} (GradedLeftModule.{w} 𝒜) where
  Hom := Hom
  id M := ⟨LinearMap.id, fun h => h⟩
  comp f g := ⟨g.toLinearMap ∘ₗ f.toLinearMap, fun h => g.map_mem (f.map_mem h)⟩

variable {M N L : GradedLeftModule.{w} 𝒜}

@[ext]
lemma hom_ext {f g : M ⟶ N} (h : f.toLinearMap = g.toLinearMap) : f = g :=
  Hom.ext h

@[simp]
lemma id_toLinearMap : (𝟙 M : M ⟶ M).toLinearMap = LinearMap.id := rfl

@[simp]
lemma comp_toLinearMap (f : M ⟶ N) (g : N ⟶ L) :
    (f ≫ g).toLinearMap = g.toLinearMap ∘ₗ f.toLinearMap := rfl

instance (N : GradedLeftModule.{w} 𝒜) : SMulCommClass A k N.carrier :=
  ⟨fun a c x => by rw [← algebraMap_smul A c, ← algebraMap_smul A c (a • x), smul_smul, smul_smul,
    Algebra.commutes]⟩

variable (M N) in
/-- The module maps that preserve the degree, as a `k`-submodule of all module maps.

-/
def homSubmodule : Submodule k (M.carrier →ₗ[A] N.carrier) where
  carrier := {f | ∀ i, ∀ x ∈ M.piece i, f x ∈ N.piece i}
  add_mem' hf hg i x hx := add_mem (hf i x hx) (hg i x hx)
  zero_mem' _ _ _ := zero_mem _
  smul_mem' c _ hf i x hx := Submodule.smul_mem _ c (hf i x hx)

/-- A map as a member of the submodule of module maps. -/
def homEquiv : (M ⟶ N) ≃ homSubmodule M N where
  toFun f := ⟨f.toLinearMap, fun _ _ h => f.map_mem h⟩
  invFun f := ⟨f.1, fun h => f.2 _ _ h⟩

instance : AddCommGroup (M ⟶ N) := homEquiv.addCommGroup

instance : Module k (M ⟶ N) := homEquiv.module k

@[simp] lemma add_toLinearMap (f g : M ⟶ N) :
    (f + g).toLinearMap = f.toLinearMap + g.toLinearMap := rfl

@[simp] lemma smul_toLinearMap (c : k) (f : M ⟶ N) :
    (c • f).toLinearMap = c • f.toLinearMap := rfl

@[simp] lemma zero_toLinearMap : (0 : M ⟶ N).toLinearMap = 0 := rfl

instance : Preadditive (GradedLeftModule.{w} 𝒜) where
  add_comp _ _ _ f f' g := hom_ext (LinearMap.comp_add _ _ g.toLinearMap)
  comp_add _ _ _ f g g' := hom_ext (LinearMap.add_comp f.toLinearMap _ _)

instance : Linear k (GradedLeftModule.{w} 𝒜) where
  smul_comp _ _ _ c f g := hom_ext (LinearMap.ext fun x =>
    LinearMap.map_smul_of_tower g.toLinearMap c (f.toLinearMap x))
  comp_smul _ _ _ _ _ _ := rfl

/-- The shift `M{s}` of Khovanov and Lauda: the same module with the grading shifted up by `s`,
so that its part in degree `i` is the part of `M` in degree `i - s`.

-/
@[simps]
def shiftBy (M : GradedLeftModule.{w} 𝒜) (s : G) : GradedLeftModule.{w} 𝒜 where
  carrier := M.carrier
  piece i := M.piece (i - s)
  isInternal := by
    classical
    exact (DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top _).2
      ⟨M.isInternal.submodule_iSupIndep.comp sub_left_injective,
        ((Equiv.subRight s).iSup_comp (g := M.piece)).trans M.isInternal.submodule_iSup_eq_top⟩
  smul_mem ha hx := by rw [add_sub_assoc]; exact M.smul_mem ha hx

/-- A map keeps the degrees raised by `s`. -/
theorem shift_map_mem (f : M ⟶ N) (s : G) {i : G} {x : M.carrier}
    (h : x ∈ (M.shiftBy s).piece i) : f.toLinearMap x ∈ (N.shiftBy s).piece i :=
  f.map_mem h

/-- The shift by `s` as a functor. -/
def shiftFunctor (s : G) : GradedLeftModule.{w} 𝒜 ⥤ GradedLeftModule.{w} 𝒜 where
  obj M := M.shiftBy s
  map f := ⟨f.toLinearMap, fun h => shift_map_mem f s h⟩

instance (s : G) : (shiftFunctor (𝒜 := 𝒜) s).Additive where

instance (s : G) : Functor.Linear k (shiftFunctor (𝒜 := 𝒜) s) where

variable (𝒜) in
/-- The graded modules that are finite as modules over the ground ring: for a field the finite
dimensional ones.



-/
def finiteDimensional : ObjectProperty (GradedLeftModule.{w} 𝒜) :=
  fun M => Module.Finite k M.carrier

/-- The shift of finite dimensional graded modules.

-/
def finiteShiftFunctor (s : G) :
    (finiteDimensional.{w} 𝒜).FullSubcategory ⥤ (finiteDimensional.{w} 𝒜).FullSubcategory :=
  (finiteDimensional.{w} 𝒜).lift ((finiteDimensional.{w} 𝒜).ι ⋙ shiftFunctor s) fun M => M.property

end GradedLeftModule

end Canon
