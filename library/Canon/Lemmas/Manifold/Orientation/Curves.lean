/-
The orientation of Euclidean space and the images of curves.
-/
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.OpensExtend
import Canon.Manifold.Orientation.Euclidean

/-!
# Orientation and curves

A map between open parts of Euclidean space preserves orientation at a point if it carries curves
through this point with a positive frame of velocities to curves with a positive frame of
velocities.

## Main result

* `Manifold.Orientation.preservesAt_of_curves`: the criterion.
-/

open Function Topology

namespace Manifold

/-- **Orientation and the images of curves.** -/
theorem Orientation.preservesAt_of_curves {n : ℕ}
    {U U' : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {ψ : U → U'}
    (hψ : ContMDiff (𝓡 n) (𝓡 n) 1 ψ) {m : U} {c d : Fin n → ℝ → EuclideanSpace ℝ (Fin n)}
    {v w : Fin n → EuclideanSpace ℝ (Fin n)} (hm : ∀ i, c i 0 = m)
    (hc : ∀ i, HasDerivAt (c i) (v i) 0) (hd : ∀ i, HasDerivAt (d i) (w i) 0)
    (hcd : ∀ i, ∀ᶠ t in 𝓝 0, ∀ p : U, (p : EuclideanSpace ℝ (Fin n)) = c i t →
      (ψ p : EuclideanSpace ℝ (Fin n)) = d i t)
    (hv : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det v)
    (hw : 0 < (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.det w) :
    ((Orientation.euclidean n).restrictOpens U).PreservesAt
      ((Orientation.euclidean n).restrictOpens U') ψ m := by
  let e := (EuclideanSpace.basisFun (Fin n) ℝ).toBasis
  let Ψ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
    extend Subtype.val (fun p : U => (ψ p : EuclideanSpace ℝ (Fin n))) 0
  have h1 (p : U) : Ψ p = ψ p := Subtype.val_injective.extend_apply _ _ p
  have h2 : HasFDerivAt Ψ (fderiv ℝ Ψ m) m :=
    ((contMDiffAt_of_eq_on_opens (contMDiff_subtype_val.comp hψ) h1 m).contDiffAt.differentiableAt
      one_ne_zero).hasFDerivAt
  have h3 (i) : fderiv ℝ Ψ m (v i) = w i := by
    have h4 := ((hm i).symm ▸ h2 : HasFDerivAt Ψ (fderiv ℝ Ψ m) (c i 0)).comp_hasDerivAt 0 (hc i)
    refine h4.unique ((hd i).congr_of_eventuallyEq ?_)
    filter_upwards [hcd i, (hc i).continuousAt.eventually (by
      rw [hm i]
      exact U.isOpen.mem_nhds m.2)] with t ht hU
    exact (h1 ⟨c i t, hU⟩).trans (ht ⟨c i t, hU⟩ rfl)
  have hval {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} (p : U) :
      MDifferentiableAt (𝓡 n) (𝓡 n) (Subtype.val : U → EuclideanSpace ℝ (Fin n)) p :=
    (contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero
  have h4 (u : EuclideanSpace ℝ (Fin n)) :
      (show EuclideanSpace ℝ (Fin n) from mfderiv (𝓡 n) (𝓡 n) ψ m u) = fderiv ℝ Ψ m u := by
    have h5 := mfderiv_comp m (hval (ψ m)) (hψ.mdifferentiableAt one_ne_zero)
    rw [show Subtype.val ∘ ψ = Ψ ∘ Subtype.val from funext fun p => (h1 p).symm,
      mfderiv_comp m h2.differentiableAt.mdifferentiableAt (hval m), mfderiv_opens_subtype_val,
      mfderiv_opens_subtype_val, mfderiv_eq_fderiv] at h5
    exact (DFunLike.congr_fun h5 u).symm
  have h5 : 0 < LinearMap.det (fderiv ℝ Ψ m).toLinearMap := by
    have h6 := e.det_comp (fderiv ℝ Ψ m).toLinearMap v
    rw [show ⇑(fderiv ℝ Ψ m).toLinearMap ∘ v = w from funext h3] at h6
    exact pos_of_mul_pos_left (h6 ▸ hw) hv.le
  refine preservesAt_of_basis_det_pos (n := n) (by simp) (by simp) e e
    (Module.Basis.orientation_reindex _ _).symm (Module.Basis.orientation_reindex _ _).symm ?_
  have h6 := e.det_comp (fderiv ℝ Ψ m).toLinearMap e
  rw [e.det_self, mul_one] at h6
  exact lt_of_lt_of_eq h5 (h6.symm.trans (congrArg e.det (funext fun i => (h4 (e i)).symm)))

end Manifold
