/-
The planar determinant of the lifts of a map through the chart of a crossing.
-/
import Canon.Lemmas.Skein.Bridge.SideLift

/-!
# The planar determinant of a lift

The planar determinant `Skein.Bridge.planarDet σ s` of a map `σ` of the plane of parameters into
space only involves the first two coordinates of its two partial derivatives at `(s, 0)`, and
only the germ of `σ` at `(s, 0)`.  Two lifts of one map through a chart which is injective on
the standard ball agree near a point which they send into the open cube, so that they have the
same planar determinant there.

## Main results

* `Skein.Bridge.planarDet_eq`: the planar determinant in coordinates.
* `Skein.Bridge.planarDet_congr`: the planar determinant only depends on the germ of the map.
* `Skein.Bridge.eventuallyEq_of_lift`: two lifts through the chart agree near a point of the
  open cube.
* `Skein.Bridge.planarDet_eq_of_lift`: two lifts have the same planar determinant.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.Bridge

/-! ### The planar determinant in coordinates -/

/-- The planar determinant in coordinates: the `2 × 2` determinant of the first two coordinates
of the two partial derivatives. -/
theorem planarDet_eq (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    planarDet σ s = fderiv ℝ σ (s, 0) (1, 0) 0 * fderiv ℝ σ (s, 0) (0, 1) 1 -
      fderiv ℝ σ (s, 0) (1, 0) 1 * fderiv ℝ σ (s, 0) (0, 1) 0 := by
  rw [planarDet, Module.Basis.det_apply, Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  simp
  ring

/-- The planar determinant only depends on the germ of the map. -/
theorem planarDet_congr {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (h : σ =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] σ') : planarDet σ s = planarDet σ' s := by
  rw [planarDet, planarDet, h.fderiv_eq]

/-! ### Lifts through the chart -/

/-- The open cube of half-side `3`, the interior of the standard ball, is open. -/
theorem isOpen_setOf_forall_abs_lt_three :
    IsOpen {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} := by
  simp only [Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun k =>
    isOpen_lt (continuous_abs.comp (EuclideanSpace.proj k).continuous) continuous_const

/-- **Lifts are unique.**  Two lifts of one map through a chart which is injective on the
standard ball, both continuous at a point which they send into the open cube, agree near this
point. -/
theorem eventuallyEq_of_lift {M X : Type*} [TopologicalSpace X] {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hinj : InjOn φ standardBall) {f : X → M} {σ σ' : X → EuclideanSpace ℝ (Fin 3)} {x : X}
    (hσ : ContinuousAt σ x) (hσ' : ContinuousAt σ' x) (h3 : ∀ k, |σ x k| < 3)
    (h3' : ∀ k, |σ' x k| < 3) (h : f =ᶠ[𝓝 x] fun q => φ (σ q))
    (h' : f =ᶠ[𝓝 x] fun q => φ (σ' q)) : σ =ᶠ[𝓝 x] σ' := by
  have hsub : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 3} ⊆ standardBall :=
    fun p hp k => (hp k).le
  filter_upwards [h, h', hσ.eventually_mem (isOpen_setOf_forall_abs_lt_three.mem_nhds h3),
    hσ'.eventually_mem (isOpen_setOf_forall_abs_lt_three.mem_nhds h3')] with q hq hq' hm hm'
  exact hinj (hsub hm) (hsub hm') (hq.symm.trans hq')

/-- Two lifts of one map through the chart, continuous at a point `(s, 0)` which they send into
the open cube, have the same planar determinant. -/
theorem planarDet_eq_of_lift {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M}
    (hinj : InjOn φ standardBall) {f : ℝ × ℝ → M} {σ σ' : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {s : ℝ} (hσ : ContinuousAt σ (s, 0)) (hσ' : ContinuousAt σ' (s, 0))
    (h3 : ∀ k, |σ (s, 0) k| < 3) (h3' : ∀ k, |σ' (s, 0) k| < 3)
    (h : f =ᶠ[𝓝 (s, 0)] fun q => φ (σ q)) (h' : f =ᶠ[𝓝 (s, 0)] fun q => φ (σ' q)) :
    planarDet σ s = planarDet σ' s :=
  planarDet_congr (eventuallyEq_of_lift hinj hσ hσ' h3 h3' h h')

end Skein.Bridge
