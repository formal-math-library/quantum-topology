/-
Isomorphic copies of the ground field among the finite-dimensional vector spaces.
-/
import Canon.Lemmas.TensorCat.SphericalExamples
import Mathlib.Algebra.Module.TransferInstance

/-!
# Copies of the ground field in the category of finite-dimensional vector spaces

The category of finite-dimensional vector spaces over a field `K` is not skeletal.  This file
builds, for every `t` in `K`, a one-dimensional vector space `shiftedLine K t` on the set `K`
itself, with the structure carried over from `K` along the translation `x ↦ x + t`; its zero
vector is `-t`.  These objects are pairwise different, all isomorphic to the ground field, and
simple in the sense of spherical categories.  They serve as test objects where a construction
must not confuse a set of representatives of the isomorphism classes with the set of all objects.

* `TensorCat.shiftedLine K t`: the object; `TensorCat.shiftedLineIso K t`: its isomorphism with
  the ground field.
* `TensorCat.shiftedLine_injective`: different `t` give different objects.
* `TensorCat.isSimpleObject_shiftedLine`: its endomorphisms are the scalars.

No declaration of this file is a notion of a source.
-/

universe u

namespace TensorCat

open CategoryTheory Module

variable (K : Type u) [Field K]

/-- The set `K`, to carry the vector space structure moved along the translation `x ↦ x + t`. -/
def ShiftedLine (_t : K) : Type u := K

namespace ShiftedLine

variable {K} (t : K)

/-- The translation `x ↦ x + t`, from the shifted line to the ground field. -/
def equiv : ShiftedLine K t ≃ K := (Equiv.addRight t : K ≃ K)

instance : AddCommGroup (ShiftedLine K t) := (equiv t).addCommGroup

instance : Module K (ShiftedLine K t) := (equiv t).module K

/-- The translation `x ↦ x + t` is linear for the structure of the shifted line. -/
def linearEquiv : ShiftedLine K t ≃ₗ[K] K := (equiv t).linearEquiv K

instance : Module.Finite K (ShiftedLine K t) := Module.Finite.equiv (linearEquiv t).symm

/-- The zero vector of the shifted line is the scalar `-t`. -/
theorem zero_eq : ((0 : ShiftedLine K t) : K) = -t := by
  change (Equiv.addRight t).symm (0 : K) = -t
  rw [Equiv.addRight_symm_apply]
  exact zero_add (-t)

end ShiftedLine

/-- The one-dimensional vector space on the set `K` whose structure is carried over from `K`
along the translation `x ↦ x + t`. -/
def shiftedLine (t : K) : FGModuleCat.{u} K := FGModuleCat.of K (ShiftedLine K t)

/-- The shifted line is isomorphic to the ground field, by the translation. -/
def shiftedLineIso (t : K) : shiftedLine K t ≅ FGModuleCat.of K K :=
  (ShiftedLine.linearEquiv t).toFGModuleCatIso

/-- Shifted lines with different shifts are different objects: their zero vectors differ. -/
theorem shiftedLine_injective : Function.Injective (shiftedLine K) := by
  intro s t h
  have h1 : (shiftedLine K s).obj = (shiftedLine K t).obj := congrArg (fun X => X.obj) h
  have h3 : (inferInstance : AddCommGroup (ShiftedLine K s)) =
      (inferInstance : AddCommGroup (ShiftedLine K t)) := by
    injection h1
  have h4 : ((0 : ShiftedLine K s) : K) = ((0 : ShiftedLine K t) : K) :=
    congrArg (fun i : AddCommGroup K => (@Zero.zero K i.toAddCommMonoid.toAddMonoid.toZero : K)) h3
  rw [ShiftedLine.zero_eq, ShiftedLine.zero_eq] at h4
  exact neg_injective h4

/-- The endomorphisms of a shifted line are the scalars. -/
theorem isSimpleObject_shiftedLine (t : K) :
    Function.Bijective (algebraMap K (End (shiftedLine K t))) :=
  (fgModuleCat_bijective_algebraMap_end_iff _).2
    ((ShiftedLine.linearEquiv t).finrank_eq.trans (finrank_self K))

end TensorCat
