/-
The curvature in product coordinates.
-/
import Canon.Lemmas.Riemannian.Coordinate.LineProduct

/-!
# The curvature in product coordinates

Let `e` map `ball 0 r × (-r, r)` to an open set carrying a metric `g` so that `g` pulls back to
`h + ds²`.  Then the curvature of `g` at `e p` is that of `h` at `p.1`, extended by zero.

## Main results

* `Riemannian.Coord.apply_curvature_eq_of_product`, `Riemannian.Coord.ricci_eq_of_product`.
* `Riemannian.Coord.scal_eq_of_product`, `Riemannian.Coord.curvatureNormSq_eq_of_product`.
* `Riemannian.Coord.sectionalCurvature_eq_of_product`: the planes tangent to the factor.
-/

open Set Filter Metric
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian.Coord

variable {n : ℕ} {g : Space (n + 1) → Space (n + 1) →L[ℝ] Space (n + 1) →L[ℝ] ℝ}
  {U : Set (Space (n + 1))} {h : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {r : ℝ}
  {e : Space n × ℝ → Space (n + 1)} {p : Space n × ℝ}

/-- The coordinates pull the metric back to the product metric. -/
theorem pullsBackNear_lineProduct (he : ContDiffOn ℝ ∞ e (ball 0 r ×ˢ Ioo (-r) r))
    (hprod : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, ∀ a b σ τ,
      g (e p) (fderiv ℝ e p (a, σ)) (fderiv ℝ e p (b, τ)) = h p.1 a b + σ * τ)
    (hp : p ∈ ball 0 r ×ˢ Ioo (-r) r) :
    PullsBackNear (lineProduct (snocEquiv n) h) g (e ∘ (snocEquiv n).symm) (snocEquiv n p) ∧
      ContDiffAt ℝ 3 (e ∘ (snocEquiv n).symm) (snocEquiv n p) ∧
      ∀ a, fderiv ℝ (e ∘ (snocEquiv n).symm) (snocEquiv n p) (snocEquiv n a) = fderiv ℝ e p a := by
  set L := snocEquiv n
  have hP : IsOpen (ball (0 : Space n) r ×ˢ Ioo (-r) r) := isOpen_ball.prod isOpen_Ioo
  have hd : ∀ x, L.symm x ∈ ball 0 r ×ˢ Ioo (-r) r → fderiv ℝ (e ∘ L.symm) x =
      (fderiv ℝ e (L.symm x)).comp (L.symm : Space (n + 1) →L[ℝ] Space n × ℝ) :=
    fun x hx => (((he.contDiffAt (hP.mem_nhds hx)).differentiableAt
      (by simp)).hasFDerivAt.comp x L.symm.hasFDerivAt).fderiv
  have hw : L.symm (L p) = p := L.symm_apply_apply p
  refine ⟨?_, ?_, fun a => ?_⟩
  · filter_upwards [L.symm.continuous.continuousAt.preimage_mem_nhds
      (hP.mem_nhds (hw.symm ▸ hp))] with x hx u v
    rw [hd x hx, lineProduct_apply]
    exact (hprod _ hx _ _ _ _).symm
  · have := (he.contDiffAt (hP.mem_nhds hp)).of_le (m := 3) (WithTop.coe_le_coe.2 le_top)
    rw [← hw] at this
    exact this.comp (L p) L.symm.contDiff.contDiffAt
  · rw [hd _ (hw.symm ▸ hp)]
    simp [hw]

variable (hg : IsMetricOn g U) (hh : IsMetricOn h (ball 0 r))
  (hmem : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, e p ∈ U)
  (he : ContDiffOn ℝ ∞ e (ball 0 r ×ˢ Ioo (-r) r))
  (hprod : ∀ p ∈ ball 0 r ×ˢ Ioo (-r) r, ∀ a b σ τ,
    g (e p) (fderiv ℝ e p (a, σ)) (fderiv ℝ e p (b, τ)) = h p.1 a b + σ * τ)
  (hp : p ∈ ball 0 r ×ˢ Ioo (-r) r)

include hg hh hmem he hprod hp

/-- **The curvature** in product coordinates is that of the factor. -/
theorem apply_curvature_eq_of_product (a b c d : Space n × ℝ) :
    g (e p) (curvature g (e p) (fderiv ℝ e p a) (fderiv ℝ e p b) (fderiv ℝ e p c))
        (fderiv ℝ e p d) = h p.1 (curvature h p.1 a.1 b.1 c.1) d.1 := by
  obtain ⟨hpull, hτ, hd⟩ := pullsBackNear_lineProduct he hprod hp
  have hw : ((snocEquiv n).symm (snocEquiv n p)).1 ∈ ball (0 : Space n) r := by simpa using hp.1
  have := fderiv_curvature (isMetricOn_lineProduct (snocEquiv n) hh) hg hw
    (by simpa using hmem p hp) hτ hpull (snocEquiv n a) (snocEquiv n b) (snocEquiv n c)
  rw [hd, hd, hd, curvature_lineProduct _ hh hw, hd] at this
  simp only [Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply] at this
  rw [← this]
  simpa using hprod p hp (curvature h p.1 a.1 b.1 c.1) d.1 0 d.2

/-- **The Ricci tensor** in product coordinates is that of the factor. -/
theorem ricci_eq_of_product (a b : Space n × ℝ) :
    ricci g (e p) (fderiv ℝ e p a) (fderiv ℝ e p b) = ricci h p.1 a.1 b.1 := by
  obtain ⟨hpull, hτ, hd⟩ := pullsBackNear_lineProduct he hprod hp
  have hw : ((snocEquiv n).symm (snocEquiv n p)).1 ∈ ball (0 : Space n) r := by simpa using hp.1
  have := ricci_pullback (isMetricOn_lineProduct (snocEquiv n) hh) hg hw
    (by simpa using hmem p hp) hτ hpull (snocEquiv n a) (snocEquiv n b)
  rw [ricci_lineProduct _ hh hw, hd, hd] at this
  simpa using this

/-- **The scalar curvature** in product coordinates is that of the factor. -/
theorem scal_eq_of_product : scal g (e p) = scal h p.1 := by
  obtain ⟨hpull, hτ, -⟩ := pullsBackNear_lineProduct he hprod hp
  have hw : ((snocEquiv n).symm (snocEquiv n p)).1 ∈ ball (0 : Space n) r := by simpa using hp.1
  have := scal_pullback (isMetricOn_lineProduct (snocEquiv n) hh) hg hw
    (by simpa using hmem p hp) hτ hpull
  rw [scal_lineProduct hh hw] at this
  simpa using this.symm

/-- **The norm of the curvature** in product coordinates is that of the factor. -/
theorem curvatureNormSq_eq_of_product : curvatureNormSq g (e p) = curvatureNormSq h p.1 := by
  obtain ⟨hpull, hτ, -⟩ := pullsBackNear_lineProduct he hprod hp
  have hw : ((snocEquiv n).symm (snocEquiv n p)).1 ∈ ball (0 : Space n) r := by simpa using hp.1
  have := curvatureNormSq_pullback (isMetricOn_lineProduct (snocEquiv n) hh) hg hw
    (by simpa using hmem p hp) hτ hpull
  rw [curvatureNormSq_lineProduct hh hw] at this
  simpa using this

/-- **The planes of the factor** have the sectional curvature of the factor. -/
theorem sectionalCurvature_eq_of_product (a b : Space n) :
    sectionalCurvature g (e p) (fderiv ℝ e p (a, 0)) (fderiv ℝ e p (b, 0)) =
      sectionalCurvature h p.1 a b := by
  simp [sectionalCurvature, apply_curvature_eq_of_product hg hh hmem he hprod hp,
    hprod p hp]

omit hg hmem he in
/-- Product coordinates are immersive. -/
theorem injective_fderiv_of_product : Function.Injective (fderiv ℝ e p) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  have hq := hprod p hp a.1 a.1 a.2 a.2
  simp only [Prod.mk.eta, ha, map_zero] at hq
  by_cases h1 : a.1 = 0
  · rw [h1, map_zero, zero_add, eq_comm, mul_self_eq_zero] at hq
    exact Prod.ext h1 hq
  · nlinarith [hh.pos _ hp.1 _ h1, mul_self_nonneg a.2]

/-- The factor of a metric of non-negative sectional curvature has non-negative sectional
curvature. -/
theorem sectionalCurvature_nonneg_of_product
    (hK : ∀ u v, LinearIndependent ℝ ![u, v] → 0 ≤ sectionalCurvature g (e p) u v)
    (a b : Space n) (hab : LinearIndependent ℝ ![a, b]) : 0 ≤ sectionalCurvature h p.1 a b := by
  rw [← sectionalCurvature_eq_of_product hg hh hmem he hprod hp]
  refine hK _ _ ?_
  have := hab.map' ((fderiv ℝ e p).toLinearMap.comp (LinearMap.inl ℝ (Space n) ℝ))
    (LinearMap.ker_eq_bot.2 ((injective_fderiv_of_product hh hprod hp).comp fun x y hxy =>
      (Prod.ext_iff.1 hxy).1))
  rwa [show ![fderiv ℝ e p (a, 0), fderiv ℝ e p (b, 0)] =
      ((fderiv ℝ e p).toLinearMap.comp (LinearMap.inl ℝ (Space n) ℝ)) ∘ ![a, b] from
    funext fun i => by fin_cases i <;> rfl]

end Riemannian.Coord
