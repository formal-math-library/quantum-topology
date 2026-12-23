/-
The Pontryagin form of an immersed open set in an orthonormal frame.
-/
import Canon.Lemmas.Clifford.DimensionFour.HeatDensity
import Canon.Lemmas.Manifold.SignatureFormula.FormFrame

/-!
# The Pontryagin form in an orthonormal frame

The orthogonal projections onto the tangent spaces of an immersed open set of `ℝ⁴` give the form
`tr (Π (dΠ)⁴)`.  On an orthonormal frame its value is minus the wedge square of the curvature.

## Main results

* `Supplements.altSum_pairs`: an alternating sum of terms skew in two pairs of indices.
* `Supplements.IsImmersedFrame.idemForm_eq`: the value of the form on the frame.
-/

open Set FormCoeff CliffordFour AngularForm
open scoped ContDiff Topology RealInnerProductSpace

noncomputable section

namespace Supplements

/-- An alternating sum of terms which are skew in the first and in the second pair of indices. -/
theorem altSum_pairs {f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → ℝ}
    (h12 : ∀ a b c d, f b a c d = -f a b c d) (h34 : ∀ a b c d, f a b d c = -f a b c d) :
    Manifold.altSum (fun σ => f (σ 0) (σ 1) (σ 2) (σ 3)) =
      4 * (f 0 1 2 3 - f 0 2 1 3 + f 0 3 1 2 + f 1 2 0 3 - f 1 3 0 2 + f 2 3 0 1) := by
  have h2 : ∀ {n : ℕ} (p : Fin (n + 3)) (e : Equiv.Perm (Fin (n + 2))),
      Equiv.Perm.decomposeFin.symm (p, e) 2 = Equiv.swap 0 p (e 1).succ := fun p e =>
    Equiv.Perm.decomposeFin_symm_apply_succ e p 1
  have h3 : ∀ {n : ℕ} (p : Fin (n + 4)) (e : Equiv.Perm (Fin (n + 3))),
      Equiv.Perm.decomposeFin.symm (p, e) 3 = Equiv.swap 0 p (e 2).succ := fun p e =>
    Equiv.Perm.decomposeFin_symm_apply_succ e p 2
  rw [Manifold.altSum]
  simp [Finset.univ_perm_fin_succ, Finset.sum_map, ← Finset.univ_product_univ, Finset.sum_product,
    Fin.sum_univ_succ, Equiv.swap_apply_def, h2, h3, h12 0 1, h12 0 2, h12 0 3, h12 1 2, h12 1 3,
    h12 2 3, h34 0 1 2 3, h34 0 2 1 3, h34 0 3 1 2, h34 1 2 0 3, h34 1 3 0 2, h34 2 3 0 1]
  ring

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

namespace IsImmersedFrame

/-- On the set the projections made from the frames are those made from the immersion. -/
theorem rangeProj_eq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {φ : E → F} {P : E → E →L[ℝ] E} {U : Set E} (h : IsImmersedFrame φ P U)
    {z : E} (hz : z ∈ U) :
    (immersedFrame φ P z).comp (adjointCLM (immersedFrame φ P z)) = rangeProj (fderiv ℝ φ z) := by
  have hi : Function.Injective (P z : E →ₗ[ℝ] E) :=
    LinearMap.injective_iff_surjective.2 (h.surjective_frame hz)
  let T : E ≃L[ℝ] E :=
    (LinearEquiv.ofBijective (P z : E →ₗ[ℝ] E) ⟨hi, h.surjective_frame hz⟩).toContinuousLinearEquiv
  have hT : (T : E →L[ℝ] E) = P z := rfl
  have hg : gramMap (immersedFrame φ P z) = 1 :=
    ContinuousLinearMap.ext (h.adjoint_apply_self hz)
  have hφ : fderiv ℝ φ z ∈ immersive := mem_immersive_of_injective fun v w hvw => by
    rw [← h.frame_adjoint_fderiv hz v, hvw, h.frame_adjoint_fderiv hz]
  rw [← rangeProj_comp hφ T, hT]
  show _ = rangeProj (immersedFrame φ P z)
  rw [rangeProj, leftInv, hg, Ring.inverse_one]
  rfl

variable {φ : EuclideanSpace ℝ (Fin 4) → F}
  {P : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) →L[ℝ] EuclideanSpace ℝ (Fin 4)}
  {U : Set (EuclideanSpace ℝ (Fin 4))} (h : IsImmersedFrame φ P U)
  {z : EuclideanSpace ℝ (Fin 4)} (hz : z ∈ U)
include h hz

/-- The Pontryagin integrand of the connection on the frame. -/
theorem pontryaginDensity_eq :
    Manifold.pontryaginDensity (Manifold.clmTrace (EuclideanSpace ℝ (Fin 4))) (frameConnection φ P)
        univ (fun i => P z (stdBasis 4 i)) z =
      -4 * curvatureWedge fun a b c d => (formFrame φ P U).riemann a b c d z := by
  set R := fun a b c d => (formFrame φ P U).riemann a b c d z with hR
  have h12 : ∀ a b c d, R b a c d = -R a b c d :=
    fun a b c d => Riemannian.Weitzenbock.IsDiracFrame.riemann_swap_left b a c d z
  have h34 : ∀ a b c d, R a b c d = -R a b d c := h.isDiracFrame.riemann_swap_right hz
  have hpair : ∀ a b c d, R a b c d = R c d a b :=
    Riemannian.Weitzenbock.pair_symm R (fun a b c d => h12 b a c d) h34 (h.isDiracFrame.bianchi hz)
  have ht : ∀ a b c d, Manifold.clmTrace (EuclideanSpace ℝ (Fin 4))
      (frameCurvature φ P a b z * frameCurvature φ P c d z) =
        -∑ k, ∑ l, R k l a b * R k l c d := fun a b c d => by
    rw [Manifold.clmTrace_apply, LinearMap.trace_eq_matrix_trace ℝ (stdBasis 4), Matrix.trace,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : Matrix.diag (LinearMap.toMatrix (stdBasis 4) (stdBasis 4)
        (frameCurvature φ P a b z * frameCurvature φ P c d z).toLinearMap) k =
          (frameCurvature φ P a b z * frameCurvature φ P c d z) (stdBasis 4 k) k := by
      simp [LinearMap.toMatrix_apply]
    rw [e, mul_apply_basis, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← h.riemann_eq hz, ← h.riemann_eq hz]
    show R c d k l * R a b l k = -(R k l a b * R k l c d)
    rw [h34 a b l k, hpair a b k l, hpair c d k l]
    ring
  have hp := altSum_pairs (f := fun a b c d => -∑ k, ∑ l, R k l a b * R k l c d)
    (fun a b c d => by simp only [h34 _ _ b a, neg_mul, Finset.sum_neg_distrib])
    (fun a b c d => by simp only [h34 _ _ d c, mul_neg, Finset.sum_neg_distrib])
  simp only [← ht] at hp
  refine hp.trans ?_
  simp only [ht, curvatureWedge, CliffordFour.wedge]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

/-- **The form of the projections on the frame** is minus the wedge square of the curvature. -/
theorem idemForm_eq :
    Manifold.idemForm (Manifold.clmTrace F) (rangeProj (fderiv ℝ φ z))
        (fun i => fderiv ℝ (fun y => rangeProj (fderiv ℝ φ y)) z (P z (stdBasis 4 i))) =
      -curvatureWedge fun a b c d => (formFrame φ P U).riemann a b c d z := by
  have hJ := h.contDiffOn_immersedFrame.contDiffAt (h.isOpen.mem_nhds hz)
  have hL := h.contDiffOn_adjoint.contDiffAt (h.isOpen.mem_nhds hz)
  have key := Manifold.pontryaginDensity_projectionConnection uniqueDiffOn_univ (mem_univ z)
    (by simp) (hJ.of_le (WithTop.coe_le_coe.mpr le_top)).contDiffWithinAt
    (hL.differentiableAt (by simp)).differentiableWithinAt
    (by
      rw [nhdsWithin_univ]
      exact Filter.eventually_of_mem (h.isOpen.mem_nhds hz) fun y hy => h.adjoint_apply_self hy)
    (fun i => P z (stdBasis 4 i))
  have he := h.pontryaginDensity_eq hz
  have hev : (fun y => (immersedFrame φ P y).comp (adjointCLM (immersedFrame φ P y))) =ᶠ[𝓝 z]
      fun y => rangeProj (fderiv ℝ φ y) :=
    Filter.eventually_of_mem (h.isOpen.mem_nhds hz) fun y hy => h.rangeProj_eq hy
  have e := key.symm.trans he
  simp only [fderivWithin_univ, hev.fderiv_eq, hev.self_of_nhds] at e
  linarith

end IsImmersedFrame

end Supplements
