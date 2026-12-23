import Canon.Other.Proofs.Lemmas.Knot.FramingReversal
import Canon.Other.Proofs.Lemmas.Manifold.OrientedSphereThree
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.ChartOrientation
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Existence

/-!
# The link of cores of a tube system in space

Tubes in the three-sphere missing the north pole are tubes in space, and the cores of tubes in
space form a link around which they are open tubes.

## Main definitions

* `Canon.IsTubeSystem.coreLink`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.IsTubeSystem

open SphereThree

variable {n : ℕ}

/-- Tubes in the sphere missing the north pole, read in space, are tubes. -/
theorem ofSphereThree {τ : Fin n → ℝ × ℂ → SphereThree} (h : IsTubeSystem τ)
    (hav : ∀ i p, τ i p ≠ northPole) :
    IsTubeSystem fun i p => Canon.ofSphereThree (τ i p) where
  isLocalDiffeomorph i p :=
    (isLocalDiffeomorphAt_of_injOn isOpen_univ contMDiff_toSphereThree.contMDiffOn
      toSphereThree_injective.injOn
      (fun y _ => (preservesOrientationAt_toSphereThree y).bijective) (mem_univ _)).of_comp
      (continuousOn_ofSphereThree.comp_continuous
        (h.isLocalDiffeomorph i).contMDiff.continuous (hav i)).continuousAt
      (((h.isLocalDiffeomorph i) p).congr_of_eventuallyEq
        (.of_forall fun q => toSphereThree_ofSphereThree (hav i q)))
  periodic i t z := congrArg Canon.ofSphereThree (h.periodic i t z)
  eq_imp i j p q e := h.eq_imp i j p q (by
    rw [← toSphereThree_ofSphereThree (hav i p), e, toSphereThree_ofSphereThree (hav j q)])

variable {τ : Fin n → ℝ × ℂ → EuclideanSpace ℝ (Fin 3)}

/-- A tube in space is smooth. -/
theorem contDiff (h : IsTubeSystem τ) (i : Fin n) : ContDiff ℝ ∞ (τ i) :=
  contMDiff_iff_contDiff.1 (h.isLocalDiffeomorph i).contMDiff

/-- A tube in space has bijective derivatives. -/
theorem bijective_fderiv (h : IsTubeSystem τ) (i : Fin n) (p : ℝ × ℂ) :
    Bijective (fderiv ℝ (τ i) p) := by
  have h' := bijective_differential (h.isLocalDiffeomorph i p) (by simp)
  rwa [differential, mfderiv_eq_fderiv] at h'

/-- The link formed by the cores of tubes in space. -/
def coreLink (h : IsTubeSystem τ) : Link where
  numComponents := n
  curve i t := τ i (t, 0)
  smooth i := (h.contDiff i).comp (contDiff_id.prodMk contDiff_const)
  periodic i t := h.periodic i t 0
  deriv_ne_zero i t h0 := by
    have h1 := ((h.contDiff i).differentiable (by simp) (t, (0 : ℂ))).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℂ)))
    rw [show (τ i ∘ fun x : ℝ => (id x, (0 : ℂ))) = fun x => τ i (x, 0) from rfl] at h1
    have h2 := (h.bijective_fderiv i (t, 0)).1 ((h1.deriv.symm.trans h0).trans (map_zero _).symm)
    simp at h2
  eq_imp i j s t e := ⟨(h.eq_imp i j _ _ e).1, (h.eq_imp i j _ _ e).2.2⟩

/-- Tubes in space are open tubes around the link of their cores. -/
theorem isOpenTubeFamily (h : IsTubeSystem τ) : h.coreLink.IsOpenTubeFamily τ where
  smooth := h.contDiff
  periodic := h.periodic
  deriv_bijective := h.bijective_fderiv
  eq_imp := h.eq_imp
  core _ _ := rfl

end Canon.IsTubeSystem
