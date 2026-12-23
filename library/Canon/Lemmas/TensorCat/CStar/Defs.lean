import Canon.Lemmas.TensorCat.Unitary
import Canon.TensorCat.CStarPositive
import Canon.TensorCat.FPdim
import Canon.TensorCat.Scalar
import Canon.TensorCat.UnitaryEquivalence
import Canon.TensorCat.UnitaryModule
import Mathlib.Algebra.Star.Module
import Mathlib.LinearAlgebra.Trace

/-!
# C*-categories: the definitions of the unitary toolkit

Working definitions for semisimple `ℂ`-linear categories with a positive dagger: a unitary fusion
category in the sense of C*-categories and a unitary module category over it are the two
examples. The file holds definitions only; their properties are proved in the other files of
this folder.

* `TensorCat.IsCStarCat D`: the two positivity laws of the dagger of `D`.
* `TensorCat.DaggerCategory.starRingEnd Y`: the endomorphisms of an object form a star-ring, with
  the dagger as star (a local instance where it is used).
* `TensorCat.daggerInner u v`: the scalar of `u ≫ v†` for two morphisms out of a simple object.
* `TensorCat.IsometricDecomposition Y`: isometries from chosen simple objects to `Y` with
  orthogonal ranges that add up to the identity of `Y`.
* `TensorCat.wTrace w Y`: the trace on the endomorphisms of `Y` in which the class `i` of simple
  objects has the weight `w i`.
* `TensorCat.fpTrace Y`: the trace on the endomorphisms of an object of a fusion category with
  the Frobenius–Perron dimensions as weights.
* `TensorCat.moduleWeight C X m` and `TensorCat.moduleTrace C X m`: the Frobenius–Perron weight
  of an object `m` of a module category seen from an object `X`, and the trace on the
  endomorphisms of `m` with these weights.
-/

universe v u v₂ u₂

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalLeftAction DaggerCategory

section Star

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℂ D] [DaggerCategory D]

/-- With the dagger as star, the endomorphisms of an object form a star-ring. This is not a global
instance; a file that uses it writes
`attribute [local instance] TensorCat.DaggerCategory.starRingEnd`. -/
@[reducible] def DaggerCategory.starRingEnd (Y : D) : StarRing (End Y) where
  star f := dagger (C := D) (X := Y) (Y := Y) f
  star_involutive f := dagger_dagger (C := D) (X := Y) (Y := Y) f
  star_mul f g := dagger_comp (C := D) (X := Y) (Y := Y) (Z := Y) g f
  star_add f g := map_add (dagger (C := D) (X := Y) (Y := Y)) f g

attribute [local instance] DaggerCategory.starRingEnd

/-- The star of an endomorphism is its dagger. -/
theorem DaggerCategory.star_end_eq {Y : D} (f : End Y) :
    star f = dagger (C := D) (X := Y) (Y := Y) f :=
  rfl

/-- The star of the endomorphisms of an object is conjugate-linear. A file that uses it as an
instance writes `attribute [local instance] TensorCat.DaggerCategory.starModuleEnd`. -/
theorem DaggerCategory.starModuleEnd (Y : D) : StarModule ℂ (End Y) :=
  ⟨fun c f => dagger_smul (C := D) c (X := Y) (Y := Y) f⟩

/-- The two positivity laws of a dagger, as for C*-categories: `f† ≫ f = 0` only for `f = 0`,
and every `f ≫ f†` is `g ≫ g†` for an endomorphism `g`. -/
class IsCStarCat (D : Type u) [Category.{v} D] [Preadditive D] [Linear ℂ D]
    [DaggerCategory D] : Prop where
  eq_zero_of_dagger_comp_self {X Y : D} (f : X ⟶ Y) (h : dagger f ≫ f = 0) : f = 0
  cstarPositive : IsCStarPositive D

/-- The scalar of `u ≫ v†`, for two morphisms `u`, `v` from an object `S` to an object `Y`. When
`S` is simple this is the Hermitian form on the morphisms from `S` to `Y`: linear in `u` and
conjugate-linear in `v`. -/
noncomputable def daggerInner {S Y : D} (u v : S ⟶ Y) : ℂ :=
  endScalar ℂ (u ≫ dagger v)

/-- An isometric decomposition of an object `Y`: a finite family of morphisms `v a` from chosen
simple objects to `Y` which are isometries, `v a ≫ (v a)† = 𝟙`, have orthogonal ranges,
`v a ≫ (v b)† = 0` for `a ≠ b`, and add up to the identity, `∑ a, (v a)† ≫ v a = 𝟙 Y`. -/
structure IsometricDecomposition (Y : D) where
  /-- The index set of the summands. -/
  J : Type
  /-- The index set is finite. -/
  fintype : Fintype J
  /-- The index set has decidable equality. -/
  decEq : DecidableEq J
  /-- The class of the simple object of a summand. -/
  cls : J → SimpleClass D
  /-- The isometry from the chosen simple object of a summand. -/
  v : ∀ a, (cls a).out ⟶ Y
  comp_dagger_self : ∀ a, v a ≫ dagger (v a) = 𝟙 (cls a).out
  comp_dagger_of_ne : ∀ a b, a ≠ b → v a ≫ dagger (v b) = 0
  sum_dagger_comp : ∑ a, dagger (v a) ≫ v a = 𝟙 Y

/-- The index set of an isometric decomposition is finite. -/
instance IsometricDecomposition.instFintypeJ {Y : D} (d : IsometricDecomposition Y) :
    Fintype d.J :=
  d.fintype

/-- The index set of an isometric decomposition has decidable equality. -/
instance IsometricDecomposition.instDecidableEqJ {Y : D} (d : IsometricDecomposition Y) :
    DecidableEq d.J :=
  d.decEq

/-- The trace of an endomorphism `x` of `Y` acting on the morphisms from `S` to `Y` by
composition, `u ↦ u ≫ x`, as a linear functional of `x`. -/
noncomputable def homTrace (S Y : D) : End Y →ₗ[ℂ] ℂ where
  toFun x := LinearMap.trace ℂ (S ⟶ Y) (Linear.rightComp ℂ S (show Y ⟶ Y from x))
  map_add' x y := by
    rw [← map_add]
    congr 1
    ext u
    exact Preadditive.comp_add _ _ _ u x y
  map_smul' c x := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext u
    exact Linear.comp_smul _ _ _ u c x

/-- The weighted trace on the endomorphisms of `Y`: the sum over the classes `i` of simple
objects of `w i` times the trace of the action on the morphisms from the chosen object of `i`
to `Y`. -/
noncomputable def wTrace (w : SimpleClass D → ℝ) (Y : D) : End Y →ₗ[ℂ] ℂ :=
  ∑ᶠ i : SimpleClass D, (w i : ℂ) • homTrace i.out Y

end Star

section Fusion

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]

/-- The Frobenius–Perron trace on the endomorphisms of an object of a fusion category: the
weighted trace in which a simple object has its Frobenius–Perron dimension as weight. -/
noncomputable def fpTrace (Y : C) : End Y →ₗ[ℂ] ℂ :=
  wTrace (fun i => FPdim i.out) Y

variable (C) {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M]

/-- The Frobenius–Perron weight of an object `m` of a module category seen from an object `X`:
the sum over the classes `i` of simple objects of `C` of `FPdim i` times the dimension of the
space of morphisms from `i ⊙ X` to `m`. It is the Frobenius–Perron dimension of the internal Hom
from `X` to `m`. -/
noncomputable def moduleWeight (X m : M) : ℝ :=
  ∑ᶠ i : SimpleClass C, FPdim i.out * (Module.finrank ℂ (i.out ⊙ₗ X ⟶ m) : ℝ)

/-- The trace on the endomorphisms of an object `m` of a module category in which a simple
object has its Frobenius–Perron weight seen from `X` as weight. -/
noncomputable def moduleTrace (X m : M) : End m →ₗ[ℂ] ℂ :=
  wTrace (fun j => moduleWeight C X j.out) m

end Fusion

end TensorCat
