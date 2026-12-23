/-
Forms on configurations of points of a manifold with boundary and of its boundary with logarithmic
corners.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.Global.Patch
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.HalfSpaceForms

/-!
# Forms with logarithmic corners on configurations of a manifold with boundary

A form on configurations of bulk and boundary points has logarithmic corners when, read in every
patch, it has them as a form on configurations in the half space with the boundary points on the
hyperplane.  Such forms are closed under sums and products.

## Main definitions

* `QuantisationTheory.BVBFV.boundaryWall`: the boundary points among all.
* `QuantisationTheory.BVBFV.Patch.configurationDeriv`: velocities in a patch as tangent vectors.
* `QuantisationTheory.BVBFV.Patch.modelForm`: a form read in a patch.
* `QuantisationTheory.BVBFV.IsBulkLogForm`: the forms with logarithmic corners.

## Main results

* `QuantisationTheory.BVBFV.IsBulkLogForm.wedgeForm`: products.

This file contains lemmas and auxiliary definitions only.
-/

open Set
open BVBFV (HomForm ConfigurationVector PolarisedManifold horizontalPart horizontalProj)
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

/-- The boundary points among `K` bulk and `m` boundary points. -/
def boundaryWall (K m : ℕ) : Finset (Fin K ⊕ Fin m) :=
  Finset.univ.filter fun i => i.isRight

@[simp] theorem mem_boundaryWall {K m : ℕ} {i : Fin K ⊕ Fin m} :
    i ∈ boundaryWall K m ↔ i.isRight := by
  simp [boundaryWall]

variable {n K m q : ℕ} {Q : PolarisedManifold n}

namespace Patch

variable (C : Patch Q)

/-- The bulk points of a configuration in a patch. -/
def bulkPoints (X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) (v : Fin K) : Q.M :=
  C.toM (X (Sum.inl v))

/-- The boundary points of a configuration in a patch. -/
def boundaryPoints (X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) (b : Fin m) : Q.N :=
  C.toN (horizontalPart (X (Sum.inr b)))

/-- Velocities in the patch as tangent vectors of configurations. -/
def configurationDeriv (X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    (Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) →L[ℝ] ConfigurationVector n K m :=
  (ContinuousLinearMap.pi fun v : Fin K =>
      (C.tangentMap (X (Sum.inl v))).comp (ContinuousLinearMap.proj (Sum.inl v))).prod
    (ContinuousLinearMap.pi fun b : Fin m =>
      ((C.tangentMapN (horizontalPart (X (Sum.inr b)))).comp (horizontalProj n)).comp
        (ContinuousLinearMap.proj (Sum.inr b)))

/-- A form on configurations read in a patch. -/
def modelForm (γ : (Fin K → Q.M) → (Fin m → Q.N) → ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ)
    (X : Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) :
    (Fin K ⊕ Fin m → EuclideanSpace ℝ (Fin (n + 1))) [⋀^Fin q]→L[ℝ] ℝ :=
  (γ (C.bulkPoints X) (C.boundaryPoints X)).compContinuousLinearMap (C.configurationDeriv X)

end Patch

/-- The form `γ` on configurations of `K` points of `M` and `m` points of its boundary **has
logarithmic corners**: it has them in every patch. -/
def IsBulkLogForm
    (γ : (Fin K → Q.M) → (Fin m → Q.N) → ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ) : Prop :=
  ∀ C : Patch Q, IsHalfSpaceLogForm (boundaryWall K m) C.domain (C.modelForm γ)

variable {γ γ' : (Fin K → Q.M) → (Fin m → Q.N) → ConfigurationVector n K m [⋀^Fin q]→L[ℝ] ℝ}

/-- Sums. -/
theorem IsBulkLogForm.add (h : IsBulkLogForm γ) (h' : IsBulkLogForm γ') :
    IsBulkLogForm fun x y => γ x y + γ' x y := fun C =>
  ((h C).add (h' C)).congr C.isOpen_domain fun 𝒯 c _ _ => by
    ext v
    simp [ModelTree.pullbackForm, Patch.modelForm]

/-- **Products.** -/
theorem IsBulkLogForm.wedgeForm {J : Type*} (d : J → ℕ)
    (a : ∀ j, (Fin K → Q.M) → (Fin m → Q.N) → ConfigurationVector n K m [⋀^Fin (d j)]→L[ℝ] ℝ)
    (L : List J) (ha : ∀ j ∈ L, IsBulkLogForm (a j)) (N : ℕ) :
    IsBulkLogForm fun x y => _root_.BVBFV.wedgeForm N
      (L.map fun j => (⟨d j, a j x y⟩ : HomForm (ConfigurationVector n K m))) := fun C =>
  (IsHalfSpaceLogForm.wedgeForm d (fun j => C.modelForm (a j)) L (fun j hj => ha j hj C) N).congr
    C.isOpen_domain fun 𝒯 c _ _ => by
      refine ContinuousAlternatingMap.ext fun w => ?_
      simp only [ModelTree.pullbackForm, Patch.modelForm,
        ContinuousAlternatingMap.compContinuousLinearMap_apply, _root_.BVBFV.wedgeForm_apply]
      rw [← _root_.BVBFV.wedgeValue_map_comp, List.map_map]
      rfl

end QuantisationTheory.BVBFV

end
