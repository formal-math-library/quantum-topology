import Canon.Lemmas.TensorCat.EndScalar
import Canon.Lemmas.TensorCat.Vec
import Canon.Lemmas.TensorCat.VecTensor
import Canon.Lemmas.TensorCat.VecTrace
import Canon.TensorCat.AdditiveSpherical
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Finite-dimensional vector spaces as a spherical category

The category `FGModuleCat K` of finite-dimensional vector spaces over a field `K` has exactly
one pivotal structure: the canonical isomorphisms from the spaces to their double duals.  This
file records, for a lemma-level use in tests of the spherical notions, what the pivotal layer
gives on it:

* `TensorCat.fgModuleCat_exists_pivotalCategory`, `TensorCat.fgModuleCat_pivotalIso_eq`: the
  pivotal structure exists and is unique;
* `TensorCat.fgModuleCat_pivotal_leftTrace`, `TensorCat.fgModuleCat_pivotal_rightTrace`: both
  traces of an endomorphism are its trace as a linear map;
* `TensorCat.fgModuleCat_scalarTrace`, `TensorCat.fgModuleCat_scalarDim`: the scalar trace is
  the trace and the dimension of a space is its dimension;
* `TensorCat.fgModuleCat_isSpherical`, `TensorCat.fgModuleCat_isNonDegenerate`,
  `TensorCat.fgModuleCat_isAdditiveSpherical`: the category is spherical, its trace pairing is
  non-degenerate, and it is an additive spherical category over `K`.
-/

universe u

namespace TensorCat

open CategoryTheory MonoidalCategory Module

variable {K : Type u} [Field K]

/-- Finite-dimensional vector spaces have a pivotal structure: the canonical isomorphisms from
the spaces to their double duals, which send a vector to the evaluation at this vector. -/
theorem fgModuleCat_exists_pivotalCategory :
    ∃ P : PivotalCategoryB (FGModuleCat.{u} K), ∀ V : FGModuleCat.{u} K,
      (P.pivotalIso V).hom.hom.hom = Module.Dual.eval K V :=
  ⟨{ pivotalIso := fun V => fgModuleCatDoubleDualIso K V
     pivotalIso_naturality := fun f => fgModuleCatDoubleDualIso_naturality K f
     pivotalIso_tensor := fun X Y => fgModuleCatDoubleDualIso_tensor K X Y },
    fun _ => rfl⟩

/-- The spaces of morphisms of finite-dimensional vector spaces are finite-dimensional. -/
theorem fgModuleCat_finite_hom (V W : FGModuleCat.{u} K) : Module.Finite K (V ⟶ W) :=
  Module.Finite.equiv
    ((InducedCategory.homLinearEquiv.trans ModuleCat.homLinearEquiv :
      (V ⟶ W) ≃ₗ[K] (V →ₗ[K] W))).symm

/-- The trace form of finite-dimensional vector spaces is non-degenerate: a linear map `f`
from `V` to `W` such that the trace of `g ∘ f` vanishes for every `g` from `W` to `V` is
zero. -/
theorem linearMap_eq_zero_of_forall_trace_comp_eq_zero {V W : Type u} [AddCommGroup V] [Module K V]
    [FiniteDimensional K V] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (f : V →ₗ[K] W) (h : ∀ g : W →ₗ[K] V, LinearMap.trace K V (g ∘ₗ f) = 0) : f = 0 := by
  ext v
  rw [LinearMap.zero_apply]
  refine (Module.forall_dual_apply_eq_zero_iff K (f v)).mp fun φ => ?_
  have h1 := h (φ.smulRight v)
  have h2 : (φ.smulRight v) ∘ₗ f = (φ ∘ₗ f).smulRight v := by
    ext w
    simp
  rw [h2, LinearMap.trace_smulRight] at h1
  exact h1

section Pivotal

variable [PivotalCategoryB (FGModuleCat.{u} K)]

/-- Finite-dimensional vector spaces have only one pivotal structure: the pivotal isomorphism
of a space is its canonical isomorphism to the double dual. -/
theorem fgModuleCat_pivotalIso_eq (V : FGModuleCat.{u} K) :
    PivotalCategoryB.pivotalIso V = fgModuleCatDoubleDualIso K V :=
  fgModuleCat_doubleDualIso_unique K (fun V => PivotalCategoryB.pivotalIso V)
    (fun f => PivotalCategoryB.pivotalIso_naturality f)
    (fun X Y => PivotalCategoryB.pivotalIso_tensor X Y) V

/-- The left trace of an endomorphism of a finite-dimensional vector space is its trace. -/
theorem fgModuleCat_pivotal_leftTrace {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    PivotalCategoryB.leftTrace f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  unfold PivotalCategoryB.leftTrace
  rw [fgModuleCat_pivotalIso_eq]
  exact fgModuleCat_loop_left K V f

/-- The right trace of an endomorphism of a finite-dimensional vector space is its trace. -/
theorem fgModuleCat_pivotal_rightTrace {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    PivotalCategoryB.rightTrace f =
      LinearMap.trace K V f.hom.hom • 𝟙 (𝟙_ (FGModuleCat.{u} K)) := by
  unfold PivotalCategoryB.rightTrace
  rw [fgModuleCat_pivotalIso_eq]
  exact fgModuleCat_loop_right K V f

/-- Finite-dimensional vector spaces form a spherical category. -/
theorem fgModuleCat_isSpherical : IsSpherical (FGModuleCat.{u} K) :=
  ⟨fun f => (fgModuleCat_pivotal_leftTrace f).trans (fgModuleCat_pivotal_rightTrace f).symm⟩

/-- The scalar trace of an endomorphism of a finite-dimensional vector space is its trace. -/
theorem fgModuleCat_scalarTrace {V : FGModuleCat.{u} K} (f : V ⟶ V) :
    PivotalCategoryB.scalarTrace K f = LinearMap.trace K V f.hom.hom := by
  unfold PivotalCategoryB.scalarTrace
  rw [fgModuleCat_pivotal_leftTrace f]
  exact endScalar_smul_id K (fgModuleCat_id_unit_ne_zero K) _

/-- The dimension of a finite-dimensional vector space, for the pivotal structure, is its
dimension as a vector space. -/
theorem fgModuleCat_scalarDim (V : FGModuleCat.{u} K) :
    PivotalCategoryB.scalarDim K V = (Module.finrank K V : K) := by
  have h := fgModuleCat_scalarTrace (𝟙 V)
  rw [FGModuleCat.hom_hom_id, LinearMap.trace_id] at h
  exact h

/-- The trace pairing of finite-dimensional vector spaces is non-degenerate. -/
theorem fgModuleCat_isNonDegenerate : IsNonDegenerate (FGModuleCat.{u} K) := by
  have key : ∀ (V W : FGModuleCat.{u} K) (f : V ⟶ W) (g : W ⟶ V),
      PivotalCategoryB.leftTrace (f ≫ g) = 0 →
        LinearMap.trace K V (g.hom.hom ∘ₗ f.hom.hom) = 0 := by
    intro V W f g h
    rw [fgModuleCat_pivotal_leftTrace] at h
    exact fgModuleCat_smul_id_unit_injective K (h.trans (zero_smul K _).symm)
  intro V W
  constructor
  · intro f hf
    apply FGModuleCat.hom_ext
    exact linearMap_eq_zero_of_forall_trace_comp_eq_zero f.hom.hom fun g =>
      key V W f (FGModuleCat.ofHom g) (hf _)
  · intro g hg
    apply FGModuleCat.hom_ext
    refine linearMap_eq_zero_of_forall_trace_comp_eq_zero g.hom.hom fun f => ?_
    rw [LinearMap.trace_comp_comm']
    exact key V W (FGModuleCat.ofHom f) g (hg _)

/-- Finite-dimensional vector spaces form an additive spherical category over the ground
field. -/
theorem fgModuleCat_isAdditiveSpherical : IsAdditiveSpherical K (FGModuleCat.{u} K) :=
  { toIsSpherical := fgModuleCat_isSpherical
    algebraMap_bijective := fgModuleCat_unit_end
    finite_hom := fgModuleCat_finite_hom }

end Pivotal

end TensorCat
