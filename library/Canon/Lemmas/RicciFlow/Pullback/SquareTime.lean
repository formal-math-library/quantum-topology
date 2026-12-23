/-
Solutions of differential equations in the square root of the time.
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Extend
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Prod
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Differential equations up to the initial time

A field `F (t, z)` that is smooth for `0 ≤ t ≤ τ`, with one-sided derivatives at `0`, gives the
equation `∂ Φ / ∂t = F (t, Φ)`. In the variable `s` with `t = s ^ 2` it becomes
`∂ Ψ / ∂s = 2 s F (s ^ 2, Ψ)`, whose right hand side is smooth on both sides of `s = 0`. So the
smooth dependence on time and parameter of the flows of smooth fields applies to `Ψ`, and it
passes to `Φ (t, x) = Ψ (√t, x)`:

* `Riemannian.SquareTime.IsSolution.hasDerivWithinAt`: `Φ` solves the equation, at `t = 0`
  one-sidedly.
* `Riemannian.SquareTime.IsSolution.contDiffOn`: `Φ` is smooth up to `t = 0`.
-/

open Set Filter
open scoped ContDiff Topology

namespace Riemannian.SquareTime

universe u

variable {E X : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

/-- The derivative of a function of time and space in the space variable. -/
noncomputable def spaceDeriv (Ψ : ℝ × X → E) (p : ℝ × X) : X →L[ℝ] E :=
  (fderiv ℝ Ψ p).comp (ContinuousLinearMap.inr ℝ ℝ X)

/-- A function of `t = s ^ 2` read from a function of `s`. -/
noncomputable def sqrtTime {F : Type*} (Ψ : ℝ × X → F) (p : ℝ × X) : F := Ψ (√p.1, p.2)

/-- `Ψ` solves `∂ Ψ / ∂s = 2 s F (s ^ 2, Ψ)` for `|s| < r`, smoothly, with values in `U`; the
field `F` is smooth on `[0, τ] × U`. -/
structure IsSolution (F : ℝ × E → E) (U : Set E) (τ r : ℝ) (X' : Set X) (Ψ : ℝ × X → E) :
    Prop where
  /-- The values lie in an open set. -/
  isOpen_space : IsOpen U
  /-- The parameters form an open set. -/
  isOpen_param : IsOpen X'
  /-- The field is defined for a positive time. -/
  radius_pos : 0 < r
  /-- The squares of the parameters `s` are times of the field. -/
  sq_radius_le : r ^ 2 ≤ τ
  /-- The field is smooth. -/
  contDiffOn_field : ContDiffOn ℝ ∞ F (Icc 0 τ ×ˢ U)
  /-- The solution is smooth. -/
  contDiffOn_sol : ContDiffOn ℝ ∞ Ψ (Ioo (-r) r ×ˢ X')
  /-- The values stay in `U`. -/
  mem : ∀ s ∈ Ioo (-r) r, ∀ x ∈ X', Ψ (s, x) ∈ U
  /-- The equation. -/
  equation : ∀ s ∈ Ioo (-r) r, ∀ x ∈ X',
    HasDerivAt (fun σ => Ψ (σ, x)) ((2 * s) • F (s ^ 2, Ψ (s, x))) s

variable {F : ℝ × E → E} {U : Set E} {τ r : ℝ} {X' : Set X} {Ψ : ℝ × X → E}

/-- The square root of a time below `r ^ 2` lies below `r`. -/
theorem IsSolution.sqrt_mem (h : IsSolution F U τ r X' Ψ) {t : ℝ} (ht : t ∈ Ico 0 (r ^ 2)) :
    √t ∈ Ioo (-r) r :=
  ⟨(neg_lt_zero.2 h.radius_pos).trans_le (Real.sqrt_nonneg t),
    (Real.sqrt_lt' h.radius_pos).2 ht.2⟩

/-- The times below `r ^ 2` are times of the field. -/
theorem IsSolution.mem_Icc (h : IsSolution F U τ r X' Ψ) {t : ℝ} (ht : t ∈ Ico 0 (r ^ 2)) :
    t ∈ Icc 0 τ :=
  ⟨ht.1, ht.2.le.trans h.sq_radius_le⟩

/-- The times of the field times the space have unique derivatives. -/
theorem IsSolution.uniqueDiffOn_field (h : IsSolution F U τ r X' Ψ) :
    UniqueDiffOn ℝ (Icc 0 τ ×ˢ U) :=
  UniqueDiffOn.prod (uniqueDiffOn_Icc ((pow_pos h.radius_pos 2).trans_le h.sq_radius_le))
    h.isOpen_space.uniqueDiffOn

/-- The solution in the time `t` is continuous. -/
theorem IsSolution.continuousOn_sqrtTime (h : IsSolution F U τ r X' Ψ) :
    ContinuousOn (sqrtTime Ψ) (Ico 0 (r ^ 2) ×ˢ X') :=
  h.contDiffOn_sol.continuousOn.comp
    ((Real.continuous_sqrt.comp continuous_fst).prodMk continuous_snd).continuousOn
    fun _ hp => ⟨h.sqrt_mem hp.1, hp.2⟩

/-- The values in the time `t` lie in `U`. -/
theorem IsSolution.sqrtTime_mem (h : IsSolution F U τ r X' Ψ) {p : ℝ × X}
    (hp : p ∈ Ico 0 (r ^ 2) ×ˢ X') : (p.1, sqrtTime Ψ p) ∈ Icc 0 τ ×ˢ U :=
  ⟨h.mem_Icc hp.1, h.mem _ (h.sqrt_mem hp.1) _ hp.2⟩

/-- The right hand side of the equation in the time `t` is continuous. -/
theorem IsSolution.continuousOn_rhs (h : IsSolution F U τ r X' Ψ) :
    ContinuousOn (fun p => F (p.1, sqrtTime Ψ p)) (Ico 0 (r ^ 2) ×ˢ X') :=
  h.contDiffOn_field.continuousOn.comp (continuousOn_fst.prodMk h.continuousOn_sqrtTime)
    fun _ hp => h.sqrtTime_mem hp

/-- The equation at a positive time. -/
theorem IsSolution.hasDerivAt_of_pos (h : IsSolution F U τ r X' Ψ) {t : ℝ} (ht : t ∈ Ico 0 (r ^ 2))
    (ht0 : 0 < t) {x : X} (hx : x ∈ X') :
    HasDerivAt (fun σ => sqrtTime Ψ (σ, x)) (F (t, sqrtTime Ψ (t, x))) t := by
  have h1 := (h.equation _ (h.sqrt_mem ht) x hx).scomp t (Real.hasDerivAt_sqrt ht0.ne')
  refine h1.congr_deriv ?_
  rw [smul_smul, Real.sq_sqrt ht0.le]
  have : 1 / (2 * √t) * (2 * √t) = 1 := one_div_mul_cancel (by positivity)
  rw [this, one_smul]
  rfl

/-- **The equation in the time `t`**, at `t = 0` one-sidedly. -/
theorem IsSolution.hasDerivWithinAt (h : IsSolution F U τ r X' Ψ) {t : ℝ}
    (ht : t ∈ Ico 0 (r ^ 2)) {x : X} (hx : x ∈ X') :
    HasDerivWithinAt (fun σ => sqrtTime Ψ (σ, x)) (F (t, sqrtTime Ψ (t, x))) (Ico 0 (r ^ 2)) t := by
  obtain ht0 | rfl := ht.1.lt_or_eq
  · exact (h.hasDerivAt_of_pos ht ht0 hx).hasDerivWithinAt
  have hr : (0 : ℝ) < r ^ 2 := pow_pos h.radius_pos 2
  have hmap : MapsTo (fun σ : ℝ => (σ, x)) (Ico 0 (r ^ 2)) (Ico 0 (r ^ 2) ×ˢ X') :=
    fun σ hσ => ⟨hσ, hx⟩
  refine (hasDerivWithinAt_Ici_of_tendsto_deriv (s := Ioo 0 (r ^ 2)) ?_ ?_
    (Ioo_mem_nhdsGT hr) ?_).mono Ico_subset_Ici_self
  · exact fun σ hσ => (h.hasDerivAt_of_pos (Ioo_subset_Ico_self hσ) hσ.1
      hx).differentiableAt.differentiableWithinAt
  · exact ((h.continuousOn_sqrtTime.comp (by fun_prop) hmap) 0 (left_mem_Ico.2 hr)).mono
      Ioo_subset_Ico_self
  · have hc : ContinuousWithinAt (fun σ => F (σ, sqrtTime Ψ (σ, x))) (Ico 0 (r ^ 2)) 0 :=
      (h.continuousOn_rhs.comp (by fun_prop) hmap) 0 (left_mem_Ico.2 hr)
    have hc' : Tendsto (fun σ => F (σ, sqrtTime Ψ (σ, x))) (𝓝[>] 0)
        (𝓝 (F (0, sqrtTime Ψ (0, x)))) := by
      rw [← nhdsWithin_Ioo_eq_nhdsGT hr]
      exact hc.mono Ioo_subset_Ico_self
    refine hc'.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hr] with σ hσ
    exact ((h.hasDerivAt_of_pos (Ioo_subset_Ico_self hσ) hσ.1 hx).deriv).symm

/-- The derivative of the field in the space variable. -/
noncomputable def fieldDeriv (F : ℝ × E → E) (U : Set E) (τ : ℝ) (p : ℝ × E) : E →L[ℝ] E :=
  (fderivWithin ℝ F (Icc 0 τ ×ˢ U) p).comp (ContinuousLinearMap.inr ℝ ℝ E)

/-- The field of the equation for a solution together with its derivative in the parameter. -/
noncomputable def linearise (F : ℝ × E → E) (U : Set E) (τ : ℝ) (p : ℝ × E × (X →L[ℝ] E)) :
    E × (X →L[ℝ] E) :=
  (F (p.1, p.2.1), (fieldDeriv F U τ (p.1, p.2.1)).comp p.2.2)

/-- The derivative of the field in space is the derivative of its slice. -/
theorem IsSolution.hasFDerivAt_field (h : IsSolution F U τ r X' Ψ) {t : ℝ} (ht : t ∈ Icc 0 τ)
    {z : E} (hz : z ∈ U) :
    HasFDerivAt (fun w => F (t, w)) (fieldDeriv F U τ (t, z)) z :=
  (((h.contDiffOn_field.differentiableOn (by simp)) (t, z) ⟨ht, hz⟩).hasFDerivWithinAt.comp z
    ((hasFDerivWithinAt_const t z U).prodMk (hasFDerivWithinAt_id z U))
    fun _ hw => ⟨ht, hw⟩).hasFDerivAt (h.isOpen_space.mem_nhds hz)

/-- The derivative in the parameter of a smooth solution solves the linearised equation. -/
theorem IsSolution.linearise (h : IsSolution F U τ r X' Ψ) :
    IsSolution (linearise (X := X) F U τ) (U ×ˢ univ) τ r X'
      (fun p => (Ψ p, spaceDeriv Ψ p)) where
  isOpen_space := h.isOpen_space.prod isOpen_univ
  isOpen_param := h.isOpen_param
  radius_pos := h.radius_pos
  sq_radius_le := h.sq_radius_le
  contDiffOn_field := by
    have hm : MapsTo (fun p : ℝ × E × (X →L[ℝ] E) => (p.1, p.2.1))
        (Icc 0 τ ×ˢ (U ×ˢ (univ : Set (X →L[ℝ] E)))) (Icc 0 τ ×ˢ U) :=
      fun p hp => ⟨hp.1, hp.2.1⟩
    have hc : ContDiff ℝ ∞ (fun p : ℝ × E × (X →L[ℝ] E) => (p.1, p.2.1)) :=
      contDiff_fst.prodMk (contDiff_fst.comp contDiff_snd)
    exact (h.contDiffOn_field.comp hc.contDiffOn hm).prodMk
      ((((h.contDiffOn_field.fderivWithin h.uniqueDiffOn_field (by simp)).clm_comp
        contDiffOn_const).comp hc.contDiffOn hm).clm_comp
          (contDiff_snd.comp contDiff_snd).contDiffOn)
  contDiffOn_sol := h.contDiffOn_sol.prodMk
    ((h.contDiffOn_sol.fderiv_of_isOpen (isOpen_Ioo.prod h.isOpen_param) (by simp)).clm_comp
      contDiffOn_const)
  mem s hs x hx := ⟨h.mem s hs x hx, mem_univ _⟩
  equation s hs x hx := by
    set O : Set (ℝ × X) := Ioo (-r) r ×ˢ X'
    have hO : IsOpen O := isOpen_Ioo.prod h.isOpen_param
    have hp : (s, x) ∈ O := ⟨hs, hx⟩
    have hD : HasFDerivAt (fderiv ℝ Ψ) (fderiv ℝ (fderiv ℝ Ψ) (s, x)) (s, x) :=
      (((h.contDiffOn_sol.fderiv_of_isOpen (m := ∞) hO (by simp)).contDiffAt
        (hO.mem_nhds hp)).differentiableAt (by simp)).hasFDerivAt
    have hsym : IsSymmSndFDerivAt ℝ Ψ (s, x) :=
      (h.contDiffOn_sol.contDiffAt (hO.mem_nhds hp)).isSymmSndFDerivAt
        (by simpa using (WithTop.coe_le_coe.2 le_top : (2 : ℕ∞ω) ≤ ∞))
    have hdiff : ∀ q ∈ O, HasFDerivAt Ψ (fderiv ℝ Ψ q) q := fun q hq =>
      ((h.contDiffOn_sol.contDiffAt (hO.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have htime : ∀ y ∈ X', fderiv ℝ Ψ (s, y) (1, 0) = (2 * s) • F (s ^ 2, Ψ (s, y)) := fun y hy =>
      HasDerivAt.unique (((hdiff (s, y) ⟨hs, hy⟩).comp_hasDerivAt s
        (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s y))) :
          HasDerivAt (fun σ => Ψ (σ, y)) _ s) (h.equation s hs y hy)
    have hslice : HasFDerivAt (fun y => Ψ (s, y)) (spaceDeriv Ψ (s, x)) x :=
      (hdiff _ hp).comp x ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    have hst : s ^ 2 ∈ Icc 0 τ :=
      ⟨sq_nonneg s, (sq_le_sq' hs.1.le hs.2.le).trans h.sq_radius_le⟩
    have h1 : HasFDerivAt (fun y => (2 * s) • F (s ^ 2, Ψ (s, y)))
        ((2 * s) • (fieldDeriv F U τ (s ^ 2, Ψ (s, x))).comp (spaceDeriv Ψ (s, x))) x :=
      ((h.hasFDerivAt_field hst (h.mem s hs x hx)).comp x hslice).fun_const_smul (2 * s)
    have h2 : HasFDerivAt (fun y => fderiv ℝ Ψ (s, y) (1, 0))
        (((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : X))).comp
          (fderiv ℝ (fderiv ℝ Ψ) (s, x))).comp (ContinuousLinearMap.inr ℝ ℝ X)) x :=
      ((ContinuousLinearMap.apply ℝ E ((1 : ℝ), (0 : X))).hasFDerivAt.comp (s, x) hD).comp x
        ((hasFDerivAt_const s x).prodMk (hasFDerivAt_id x))
    have h3 := h2.unique (h1.congr_of_eventuallyEq
      (eventually_of_mem (h.isOpen_param.mem_nhds hx) htime))
    have h4 : HasDerivAt (fun σ => spaceDeriv Ψ (σ, x))
        ((fderiv ℝ (fderiv ℝ Ψ) (s, x) (1, 0)).comp (ContinuousLinearMap.inr ℝ ℝ X)) s :=
      ((ContinuousLinearMap.compL ℝ X (ℝ × X) E).flip
        (ContinuousLinearMap.inr ℝ ℝ X)).hasFDerivAt.comp_hasDerivAt s
        (hD.comp_hasDerivAt s (HasDerivAt.prodMk (hasDerivAt_id s) (hasDerivAt_const s x)))
    refine HasDerivAt.prodMk (h.equation s hs x hx) (h4.congr_deriv ?_)
    refine (ContinuousLinearMap.ext fun v => ?_).trans h3
    exact hsym.eq _ _

/-- The derivative in time and parameter of the solution in the time `t`. -/
noncomputable def totalDeriv (F : ℝ × E → E) (Ψ : ℝ × X → E) (p : ℝ × X) : ℝ × X →L[ℝ] E :=
  (ContinuousLinearMap.toSpanSingleton ℝ (F (p.1, sqrtTime Ψ p))).comp
      (ContinuousLinearMap.fst ℝ ℝ X) +
    (sqrtTime (spaceDeriv Ψ) p).comp (ContinuousLinearMap.snd ℝ ℝ X)

/-- The derivative in time and parameter at a positive time. -/
theorem IsSolution.hasFDerivAt_totalDeriv (h : IsSolution F U τ r X' Ψ) {p : ℝ × X}
    (hp : p ∈ Ico 0 (r ^ 2) ×ˢ X') (hp0 : 0 < p.1) :
    HasFDerivAt (sqrtTime Ψ) (totalDeriv F Ψ p) p := by
  have hd : HasFDerivAt Ψ (fderiv ℝ Ψ (√p.1, p.2)) (√p.1, p.2) :=
    ((h.contDiffOn_sol.contDiffAt (x := (√p.1, p.2))
      ((isOpen_Ioo.prod h.isOpen_param).mem_nhds
        ⟨h.sqrt_mem hp.1, hp.2⟩)).differentiableAt (by simp)).hasFDerivAt
  have h1 : HasFDerivAt (sqrtTime Ψ) _ p := hd.comp p (f := fun q : ℝ × X => (√q.1, q.2))
    (((Real.hasDerivAt_sqrt hp0.ne').hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd)
  have hsplit : totalDeriv F Ψ p = (fderiv ℝ Ψ (√p.1, p.2)).comp
      (((ContinuousLinearMap.toSpanSingleton ℝ (1 / (2 * √p.1))).comp
        (ContinuousLinearMap.fst ℝ ℝ X)).prod (ContinuousLinearMap.snd ℝ ℝ X)) :=
    ContinuousLinearMap.ext fun v => by
    have e1 : fderiv ℝ Ψ (√p.1, p.2) (1, 0) = (2 * √p.1) • F ((√p.1) ^ 2, Ψ (√p.1, p.2)) :=
      HasDerivAt.unique ((hd.comp_hasDerivAt (√p.1)
        (HasDerivAt.prodMk (hasDerivAt_id (√p.1)) (hasDerivAt_const (√p.1) p.2))) :
          HasDerivAt (fun σ => Ψ (σ, p.2)) _ (√p.1)) (h.equation _ (h.sqrt_mem hp.1) _ hp.2)
    show v.1 • F (p.1, sqrtTime Ψ p) + fderiv ℝ Ψ (√p.1, p.2) (0, v.2) =
      fderiv ℝ Ψ (√p.1, p.2) (v.1 • (1 / (2 * √p.1)), v.2)
    have e2 : (v.1 • (1 / (2 * √p.1)), v.2) =
        (v.1 * (1 / (2 * √p.1))) • ((1 : ℝ), (0 : X)) + ((0 : ℝ), v.2) := by simp
    rw [e2, map_add, map_smul, e1, Real.sq_sqrt hp0.le, smul_smul]
    congr 1
    rw [mul_assoc, one_div_mul_cancel (by positivity), mul_one]
    rfl
  rw [hsplit]
  exact h1

/-- The derivative in time and parameter up to the initial time. -/
theorem IsSolution.hasFDerivWithinAt_totalDeriv (h : IsSolution F U τ r X' Ψ) {p : ℝ × X}
    (hp : p ∈ Ico 0 (r ^ 2) ×ˢ X') :
    HasFDerivWithinAt (sqrtTime Ψ) (totalDeriv F Ψ p) (Ico 0 (r ^ 2) ×ˢ X') p := by
  obtain ⟨t, x⟩ := p
  obtain ht0 | rfl := hp.1.1.lt_or_eq
  · exact (h.hasFDerivAt_totalDeriv hp ht0).hasFDerivWithinAt
  have hr : (0 : ℝ) < r ^ 2 := pow_pos h.radius_pos 2
  have hcont : ContinuousOn (totalDeriv F Ψ) (Ico 0 (r ^ 2) ×ˢ X') :=
    (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).continuous.comp_continuousOn
      h.continuousOn_rhs).clm_comp continuousOn_const).add
      ((continuous_snd.comp_continuousOn h.linearise.continuousOn_sqrtTime).clm_comp
        continuousOn_const)
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 h.isOpen_param x hp.2
  set δ := r ^ 2 / 2
  have hδ : 0 < δ := half_pos hr
  set s : Set (ℝ × X) := Ioo 0 δ ×ˢ Metric.ball x (ε / 2)
  have hcl : closure s = Icc 0 δ ×ˢ Metric.closedBall x (ε / 2) := by
    rw [closure_prod_eq, closure_Ioo hδ.ne, closure_ball x (by positivity)]
  have hsub : closure s ⊆ Ico 0 (r ^ 2) ×ˢ X' := by
    rw [hcl]
    exact prod_mono (Icc_subset_Ico_right (half_lt_self hr))
      ((Metric.closedBall_subset_ball (half_lt_self hε)).trans hball)
  have hpos : ∀ q ∈ s, HasFDerivAt (sqrtTime Ψ) (totalDeriv F Ψ q) q := fun q hq =>
    h.hasFDerivAt_totalDeriv (hsub (subset_closure hq)) hq.1.1
  have hlim : Tendsto (fun q => fderiv ℝ (sqrtTime Ψ) q) (𝓝[s] (0, x))
      (𝓝 (totalDeriv F Ψ (0, x))) :=
    (((hcont (0, x) hp).mono (subset_closure.trans hsub)).tendsto).congr'
      (eventually_of_mem self_mem_nhdsWithin fun q hq => (hpos q hq).fderiv.symm)
  have key := hasFDerivWithinAt_closure_of_tendsto_fderiv
    (fun q hq => (hpos q hq).differentiableAt.differentiableWithinAt)
    ((convex_Ioo 0 δ).prod (convex_ball x (ε / 2))) (isOpen_Ioo.prod Metric.isOpen_ball)
    (fun q hq => (h.continuousOn_sqrtTime q (hsub hq)).mono (subset_closure.trans hsub)) hlim
  refine key.mono_of_mem_nhdsWithin ?_
  rw [hcl, nhdsWithin_prod_eq]
  exact prod_mem_prod (mem_of_superset (Ico_mem_nhdsGE hδ) Ico_subset_Icc_self |>
    (nhdsWithin_mono _ Ico_subset_Ici_self ·))
    (mem_nhdsWithin_of_mem_nhds (mem_of_superset (Metric.ball_mem_nhds x (half_pos hε))
      Metric.ball_subset_closedBall))

/-- The solution in the time `t` is continuously differentiable to every finite order. -/
theorem IsSolution.contDiffOn_nat (k : ℕ) (h : IsSolution F U τ r X' Ψ) :
    ContDiffOn ℝ k (sqrtTime Ψ) (Ico 0 (r ^ 2) ×ˢ X') := by
  induction k generalizing E with
  | zero => simpa using (contDiffOn_zero (𝕜 := ℝ)).2 h.continuousOn_sqrtTime
  | succ k ih =>
    have hu : UniqueDiffOn ℝ (Ico 0 (r ^ 2) ×ˢ X') :=
      UniqueDiffOn.prod (uniqueDiffOn_Ico 0 (r ^ 2)) h.isOpen_param.uniqueDiffOn
    rw [Nat.cast_succ, contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hu]
    refine ⟨by simp, totalDeriv F Ψ, ?_, fun p hp => h.hasFDerivWithinAt_totalDeriv hp⟩
    have hk : ContDiffOn ℝ k (sqrtTime Ψ) (Ico 0 (r ^ 2) ×ˢ X') := ih h
    have hk' := ih h.linearise
    have hrhs : ContDiffOn ℝ k (fun p => F (p.1, sqrtTime Ψ p)) (Ico 0 (r ^ 2) ×ˢ X') :=
      (h.contDiffOn_field.of_le (WithTop.coe_le_coe.2 le_top)).comp
        (contDiffOn_fst.prodMk hk) fun p hp => h.sqrtTime_mem hp
    exact (((ContinuousLinearMap.toSpanSingletonCLE (𝕜 := ℝ) (E := E)).contDiff.comp_contDiffOn
      hrhs).clm_comp contDiffOn_const).add
      ((contDiff_snd.comp_contDiffOn hk').clm_comp contDiffOn_const)

/-- **The solution in the time `t` is smooth up to the initial time.** -/
theorem IsSolution.contDiffOn (h : IsSolution F U τ r X' Ψ) :
    ContDiffOn ℝ ∞ (sqrtTime Ψ) (Ico 0 (r ^ 2) ×ˢ X') :=
  contDiffOn_infty.2 fun k => contDiffOn_nat k h

end Riemannian.SquareTime
