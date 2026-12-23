/-
Geodesics and parallel frames of a metric written in coordinates.
-/
import Canon.Lemmas.Analysis.BoundedLinearEquation
import Canon.Lemmas.Riemannian.CurvatureNaturality
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Geodesics and parallel transport in coordinates

* `Riemannian.IsGeodesicOn g U c J`: on the open set of times `J` the curve `c` stays in `U` and
  solves `c'' = -Γ(c', c')`.
* `Riemannian.IsParallelAlong g c P J`: the family of linear maps `P t` is parallel along `c`.
* `Riemannian.IsGeodesicOn.contDiffOn`: geodesics are smooth.
* `Riemannian.IsGeodesicOn.speed_eq`, `Riemannian.IsParallelAlong.apply_eq`: speeds and inner
  products are constant.
* `Riemannian.IsGeodesicOn.comp`, `Riemannian.IsParallelAlong.comp`: both notions go over to
  other coordinates.
* `Riemannian.IsGeodesicOn.exists_isParallelAlong`: parallel transport along a geodesic.
-/

open Set Filter
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {g g' : E → E →L[ℝ] E →L[ℝ] ℝ} {U U' : Set E} {c : ℝ → E} {J : Set ℝ}

/-- On the open set of times `J` the curve `c` lies in `U` and is a geodesic of the coordinate
metric `g`. -/
structure IsGeodesicOn (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) (c : ℝ → E) (J : Set ℝ) :
    Prop where
  /-- The set of times is open. -/
  isOpen : IsOpen J
  /-- The curve lies in the domain. -/
  mem : ∀ t ∈ J, c t ∈ U
  /-- The curve is differentiable. -/
  hasDerivAt : ∀ t ∈ J, HasDerivAt c (deriv c t) t
  /-- The geodesic equation. -/
  hasDerivAt_deriv : ∀ t ∈ J,
    HasDerivAt (deriv c) (-christoffel g (c t) (deriv c t) (deriv c t)) t

/-- The family of linear maps `P t` is parallel along the curve `c` at the times in `J`: each
`t ↦ P t a` is a parallel vector field. -/
def IsParallelAlong (g : E → E →L[ℝ] E →L[ℝ] ℝ) (c : ℝ → E) (P : ℝ → E →L[ℝ] E) (J : Set ℝ) :
    Prop :=
  ∀ t ∈ J, HasDerivAt P (-(christoffelCLM g (c t) (deriv c t)).comp (P t)) t

/-- The restriction of a geodesic to an open set of times. -/
theorem IsGeodesicOn.mono (h : IsGeodesicOn g U c J) {J' : Set ℝ} (hJ' : IsOpen J')
    (hsub : J' ⊆ J) : IsGeodesicOn g U c J' :=
  ⟨hJ', fun t ht => h.mem t (hsub ht), fun t ht => h.hasDerivAt t (hsub ht),
    fun t ht => h.hasDerivAt_deriv t (hsub ht)⟩

/-- A curve that agrees with a geodesic near each time is a geodesic. -/
theorem IsGeodesicOn.congr (h : IsGeodesicOn g U c J) {c' : ℝ → E} (he : EqOn c' c J) :
    IsGeodesicOn g U c' J := by
  have hd : ∀ t ∈ J, deriv c' =ᶠ[𝓝 t] deriv c := fun t ht =>
    (he.eventuallyEq_of_mem (h.isOpen.mem_nhds ht)).deriv
  refine ⟨h.isOpen, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rw [he ht]
    exact h.mem t ht
  · rw [(hd t ht).eq_of_nhds]
    exact (h.hasDerivAt t ht).congr_of_eventuallyEq
      (he.eventuallyEq_of_mem (h.isOpen.mem_nhds ht))
  · rw [(hd t ht).eq_of_nhds, he ht]
    exact (h.hasDerivAt_deriv t ht).congr_of_eventuallyEq (hd t ht)

/-- A geodesic run from another time origin is a geodesic. -/
theorem IsGeodesicOn.comp_add_const (h : IsGeodesicOn g U c J) (a : ℝ) :
    IsGeodesicOn g U (fun t => c (t + a)) ((fun t => t + a) ⁻¹' J) := by
  have hd : deriv (fun t => c (t + a)) = fun t => deriv c (t + a) :=
    funext fun t => deriv_comp_add_const c a t
  refine ⟨h.isOpen.preimage (by fun_prop), fun t ht => h.mem _ ht, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hd]
    exact (h.hasDerivAt _ ht).comp_add_const t a
  · rw [hd]
    exact (h.hasDerivAt_deriv _ ht).comp_add_const t a

/-- The derivative of the inner product of two vector fields along a curve is the sum of the
products with their covariant derivatives. -/
theorem hasDerivAt_apply_field (hg : IsMetricOn g U) {t : ℝ} (ht : c t ∈ U) {v : E}
    (hc : HasDerivAt c v t) {A B : ℝ → E} {A' B' : E} (hA : HasDerivAt A A' t)
    (hB : HasDerivAt B B' t) :
    HasDerivAt (fun s => g (c s) (A s) (B s))
      (g (c t) (A' + christoffel g (c t) v (A t)) (B t) +
        g (c t) (A t) (B' + christoffel g (c t) v (B t))) t := by
  have hgd : HasFDerivAt g (fderiv ℝ g (c t)) (c t) :=
    ((hg.contDiffAt ht).differentiableAt (by simp)).hasFDerivAt
  have h := ((hgd.comp_hasDerivAt t hc).clm_apply hA).clm_apply hB
  refine h.congr_deriv ?_
  simp only [add_apply, map_add, fderiv_eq_christoffel hg.symm (hg.isInvertible ht),
    Function.comp_apply]
  ring

/-- **A geodesic has constant speed.** -/
theorem IsGeodesicOn.speed_eq (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hJ : IsPreconnected J) {s t : ℝ} (hs : s ∈ J) (ht : t ∈ J) :
    g (c s) (deriv c s) (deriv c s) = g (c t) (deriv c t) (deriv c t) := by
  have hd : ∀ r ∈ J, HasDerivAt (fun r => g (c r) (deriv c r) (deriv c r)) 0 r := fun r hr =>
    (hasDerivAt_apply_field hg (h.mem r hr) (h.hasDerivAt r hr) (h.hasDerivAt_deriv r hr)
      (h.hasDerivAt_deriv r hr)).congr_deriv (by simp)
  exact h.isOpen.is_const_of_deriv_eq_zero hJ (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

/-- A vector along a parallel family has vanishing covariant derivative. -/
theorem IsParallelAlong.hasDerivAt_apply {P : ℝ → E →L[ℝ] E} (hP : IsParallelAlong g c P J)
    {t : ℝ} (ht : t ∈ J) (a : E) :
    HasDerivAt (fun s => P s a) (-christoffel g (c t) (deriv c t) (P t a)) t := by
  simpa using (hP t ht).clm_apply (hasDerivAt_const t a)

/-- **Parallel fields have constant inner products.** -/
theorem IsParallelAlong.apply_eq {P : ℝ → E →L[ℝ] E} (hP : IsParallelAlong g c P J)
    (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U) (hJ : IsPreconnected J) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (a b : E) :
    g (c s) (P s a) (P s b) = g (c t) (P t a) (P t b) := by
  have hd : ∀ r ∈ J, HasDerivAt (fun r => g (c r) (P r a) (P r b)) 0 r := fun r hr =>
    (hasDerivAt_apply_field hg (h.mem r hr) (h.hasDerivAt r hr) (hP.hasDerivAt_apply hr a)
      (hP.hasDerivAt_apply hr b)).congr_deriv (by simp)
  exact h.isOpen.is_const_of_deriv_eq_zero hJ (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

/-- A parallel field makes a constant angle with the geodesic. -/
theorem IsParallelAlong.apply_deriv_eq {P : ℝ → E →L[ℝ] E} (hP : IsParallelAlong g c P J)
    (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U) (hJ : IsPreconnected J) {s t : ℝ}
    (hs : s ∈ J) (ht : t ∈ J) (a : E) :
    g (c s) (P s a) (deriv c s) = g (c t) (P t a) (deriv c t) := by
  have hd : ∀ r ∈ J, HasDerivAt (fun r => g (c r) (P r a) (deriv c r)) 0 r := fun r hr =>
    (hasDerivAt_apply_field hg (h.mem r hr) (h.hasDerivAt r hr) (hP.hasDerivAt_apply hr a)
      (h.hasDerivAt_deriv r hr)).congr_deriv (by simp)
  exact h.isOpen.is_const_of_deriv_eq_zero hJ (fun r hr => (hd r hr).differentiableAt.differentiableWithinAt)
    (fun r hr => (hd r hr).deriv) hs ht

/-- A geodesic is smooth, and so is its velocity. -/
theorem IsGeodesicOn.contDiffOn (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U) :
    ContDiffOn ℝ ∞ c J ∧ ContDiffOn ℝ ∞ (deriv c) J := by
  have key : ∀ k : ℕ, ContDiffOn ℝ k c J ∧ ContDiffOn ℝ k (deriv c) J := by
    intro k
    induction k with
    | zero =>
      exact ⟨contDiffOn_zero.2 fun t ht => (h.hasDerivAt t ht).continuousAt.continuousWithinAt,
        contDiffOn_zero.2 fun t ht => (h.hasDerivAt_deriv t ht).continuousAt.continuousWithinAt⟩
    | succ k ih =>
      have h1 : ContDiffOn ℝ ((k : ℕ∞ω) + 1) c J :=
        (contDiffOn_succ_iff_deriv_of_isOpen h.isOpen).2
          ⟨fun t ht => (h.hasDerivAt t ht).differentiableAt.differentiableWithinAt,
            by simp, ih.2⟩
      refine ⟨by exact_mod_cast h1, ?_⟩
      have h2 : ContDiffOn ℝ ((k : ℕ∞ω) + 1) (deriv c) J :=
        (contDiffOn_succ_iff_deriv_of_isOpen h.isOpen).2
          ⟨fun t ht => (h.hasDerivAt_deriv t ht).differentiableAt.differentiableWithinAt,
            by simp, by
            refine ContDiffOn.congr ?_ fun t ht => (h.hasDerivAt_deriv t ht).deriv
            exact ((((hg.contDiffOn_christoffelCLM.of_le (by exact_mod_cast le_top)).comp ih.1
              fun t ht => h.mem t ht).clm_apply ih.2).clm_apply ih.2).neg⟩
      exact_mod_cast h2
  exact ⟨contDiffOn_infty.2 fun k => (key k).1, contDiffOn_infty.2 fun k => (key k).2⟩

/-- Parallel families along a geodesic are smooth. -/
theorem IsParallelAlong.contDiffOn {P : ℝ → E →L[ℝ] E} (hP : IsParallelAlong g c P J)
    (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U) : ContDiffOn ℝ ∞ P J := by
  refine contDiffOn_infty.2 fun k => ?_
  induction k with
  | zero => exact contDiffOn_zero.2 fun t ht => (hP t ht).continuousAt.continuousWithinAt
  | succ k ih =>
    have hk : ((k : ℕ∞ω)) ≤ (∞ : ℕ∞ω) := by exact_mod_cast le_top
    have h2 : ContDiffOn ℝ ((k : ℕ∞ω) + 1) P J :=
      (contDiffOn_succ_iff_deriv_of_isOpen h.isOpen).2
        ⟨fun t ht => (hP t ht).differentiableAt.differentiableWithinAt, by simp, by
          refine ContDiffOn.congr ?_ fun t ht => (hP t ht).deriv
          exact (((((hg.contDiffOn_christoffelCLM).comp (h.contDiffOn hg).1
            fun t ht => h.mem t ht).clm_apply (h.contDiffOn hg).2).of_le hk).clm_comp ih).neg⟩
    exact_mod_cast h2

/-- **Geodesics go over to other coordinates.** -/
theorem IsGeodesicOn.comp (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    (hg' : IsMetricOn g' U') {τ : E → E} (hτ : ∀ t ∈ J, ContDiffAt ℝ 2 τ (c t))
    (hτU : ∀ t ∈ J, τ (c t) ∈ U') (hp : ∀ t ∈ J, PullsBackNear g g' τ (c t)) :
    IsGeodesicOn g' U' (τ ∘ c) J ∧
      ∀ t ∈ J, deriv (τ ∘ c) t = fderiv ℝ τ (c t) (deriv c t) := by
  have hd : ∀ t ∈ J, HasDerivAt (τ ∘ c) (fderiv ℝ τ (c t) (deriv c t)) t := fun t ht =>
    ((hτ t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (h.hasDerivAt t ht)
  refine ⟨⟨h.isOpen, hτU, fun t ht => (hd t ht).differentiableAt.hasDerivAt, fun t ht => ?_⟩,
    fun t ht => (hd t ht).deriv⟩
  have hτ2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (c t)) (c t) :=
    (((hτ t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have h2 := (hτ2.comp_hasDerivAt t (h.hasDerivAt t ht)).clm_apply (h.hasDerivAt_deriv t ht)
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq
    (Filter.eventually_of_mem (h.isOpen.mem_nhds ht) fun s hs => (hd s hs).deriv)
  rw [(hd t ht).deriv]
  simp only [Function.comp_apply]
  rw [map_neg, fderiv_christoffel hg hg' (h.mem t ht) (hτU t ht) (hτ t ht) (hp t ht)]
  abel

/-- **Parallel families go over to other coordinates.** -/
theorem IsParallelAlong.comp {P : ℝ → E →L[ℝ] E} (hP : IsParallelAlong g c P J)
    (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U) (hg' : IsMetricOn g' U') {τ : E → E}
    (hτ : ∀ t ∈ J, ContDiffAt ℝ 2 τ (c t)) (hτU : ∀ t ∈ J, τ (c t) ∈ U')
    (hp : ∀ t ∈ J, PullsBackNear g g' τ (c t)) :
    IsParallelAlong g' (τ ∘ c) (fun t => (fderiv ℝ τ (c t)).comp (P t)) J := by
  intro t ht
  have hτ2 : HasFDerivAt (fderiv ℝ τ) (fderiv ℝ (fderiv ℝ τ) (c t)) (c t) :=
    (((hτ t ht).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  refine ((hτ2.comp_hasDerivAt t (h.hasDerivAt t ht)).clm_comp (hP t ht)).congr_deriv ?_
  refine ContinuousLinearMap.ext fun a => ?_
  have e := fderiv_christoffel hg hg' (h.mem t ht) (hτU t ht) (hτ t ht) (hp t ht)
    (deriv c t) (P t a)
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.neg_apply,
    Function.comp_apply, christoffelCLM_apply, map_neg, e]
  rw [((h.comp hg hg' hτ hτU hp).2 t ht)]
  abel

/-- **Parallel transport.** Along a geodesic there is, on each compact interval of times, a
parallel family with any given value at a given time. -/
theorem IsGeodesicOn.exists_isParallelAlong (h : IsGeodesicOn g U c J) (hg : IsMetricOn g U)
    {a b : ℝ} (hab : a ≤ b) (hJ : Icc a b ⊆ J) (t₀ : ℝ) (P₀ : E →L[ℝ] E) :
    ∃ P : ℝ → E →L[ℝ] E, P t₀ = P₀ ∧ IsParallelAlong g c P (Ioo a b) := by
  set q : ℝ → E →L[ℝ] E := fun t =>
    -star (christoffelCLM g (c (projIcc a b hab t)) (deriv c (projIcc a b hab t))) with hq
  have hqc : Continuous q := by
    have h1 := (((hg.contDiffOn_christoffelCLM.continuousOn).comp (h.contDiffOn hg).1.continuousOn
      fun t ht => h.mem t ht).clm_apply (h.contDiffOn hg).2.continuousOn).mono hJ
    exact (continuous_star.comp (h1.comp_continuous
      (continuous_subtype_val.comp continuous_projIcc) fun t => (projIcc a b hab t).2)).neg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hqc.continuousOn (s := Icc a b))
  have hM : ∀ t, ‖q (t + t₀)‖₊ ≤ C.toNNReal := fun t => by
    have e : q (t + t₀) = q (projIcc a b hab (t + t₀) : ℝ) := by simp [hq, projIcc_val]
    rw [e]
    exact (Real.le_toNNReal_iff_coe_le ((norm_nonneg _).trans
      (hC _ (projIcc a b hab (t + t₀)).2))).2 (hC _ (projIcc a b hab (t + t₀)).2)
  obtain ⟨H, ⟨hH0, hH⟩, -⟩ := BoundedLinearEquation.existsUnique_solution
    (a := fun t => q (t + t₀)) (hqc.comp (continuous_id.add continuous_const))
    (M := C.toNNReal) (fun t => hM t) (star P₀)
  refine ⟨fun t => star (H (t - t₀)), by simp [hH0], fun t ht => ?_⟩
  have hd := ((hH (t - t₀)).comp_sub_const t t₀).star
  refine hd.congr_deriv ?_
  rw [sub_add_cancel, hq]
  simp only [projIcc_of_mem hab (Ioo_subset_Icc_self ht), star_mul, star_neg, star_star]
  rw [neg_mul, ContinuousLinearMap.mul_def]

end Riemannian
