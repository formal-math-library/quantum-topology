/-
From functions with strictly pseudoconvex levels to strictly plurisubharmonic functions.
-/
import Canon.Lemmas.BordismPresentation.Generation.MorseGeneric
import Canon.Lemmas.RefinedNotions.SteinSurface.CriticalPoint
import Canon.Lemmas.RefinedNotions.SteinSurface.LeviForm
import Mathlib.Geometry.Manifold.BumpFunction

/-!
# Stein domains from functions with strictly pseudoconvex levels

A Morse function with strictly pseudoconvex levels on a compact domain of a complex surface can be
changed to a strictly plurisubharmonic function with the same domain.

## Main results

* `RefinedNotions.exists_isStrictlyPlurisubharmonicAt_exp`: exponentials of functions with strictly
  pseudoconvex levels.
* `RefinedNotions.exists_isSteinDomain`: the domain is a compact Stein domain.
-/

open Filter Set Topology SeidelSmith Manifold3
open scoped ContDiff Manifold

noncomputable section

namespace RefinedNotions

/-- The square of the distance from a point of `ℂ²` is critical at the point and strictly
plurisubharmonic. -/
theorem exists_contDiff_levi_pos (a : ℂ × ℂ) : ∃ Q : ℂ × ℂ → ℝ, ContDiff ℝ ∞ Q ∧
    fderiv ℝ Q a = 0 ∧ ∀ v, v ≠ 0 → 0 < levi Q a v := by
  let g : (ℂ × ℂ) ≃L[ℂ] WithLp 2 (ℂ × ℂ) := (WithLp.prodContinuousLinearEquiv 2 ℂ ℂ ℂ).symm
  have hg : ContDiff ℂ ∞ fun y => g (y - a) := g.contDiff.comp (contDiff_id.sub contDiff_const)
  have hN : ContDiff ℝ ∞ fun y : WithLp 2 (ℂ × ℂ) => ‖y‖ ^ 2 := by
    let := InnerProductSpace.complexToReal (G := WithLp 2 (ℂ × ℂ))
    exact contDiff_id.norm_sq ℝ
  refine ⟨fun y => ‖g (y - a)‖ ^ 2, hN.comp (hg.restrict_scalars ℝ), ?_, fun v hv => ?_⟩
  · refine IsLocalMin.fderiv_eq_zero (Eventually.of_forall fun y => ?_)
    simp
  · have h1 := levi_comp (F := fun y : WithLp 2 (ℂ × ℂ) => ‖y‖ ^ 2) (g := fun y => g (y - a))
      (y := a) (hN.contDiffAt.of_le (by norm_cast)) (hg.contDiffAt.of_le (by norm_cast)) v
    have h2 : fderiv ℂ (fun y => g (y - a)) a = g :=
      (g.hasFDerivAt.comp a ((hasFDerivAt_id a).sub_const a)).fderiv
    rw [levi_norm_sq, h2] at h1
    refine lt_of_lt_of_eq ?_ h1.symm
    have : g v ≠ 0 := (map_ne_zero_iff g g.injective).2 hv
    positivity

variable {V : Type*} [TopologicalSpace V] [ChartedSpace (ℂ × ℂ) V]
  [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] {f h : V → ℝ} {x : V}

/-- Near every point there is a function with small support that is critical and strictly
plurisubharmonic at the point. -/
theorem exists_bump_levi_pos [T2Space V] {U : Set V} (hU : U ∈ 𝓝 x) :
    ∃ h : V → ℝ, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ h ∧ tsupport h ⊆ U ∧
      fderiv ℝ (h ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) = 0 ∧
      ∀ v, v ≠ 0 → 0 < levi (h ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) v := by
  set e := chartAt (ℂ × ℂ) x
  obtain ⟨Q, hQ, hQ0, hQ1⟩ := exists_contDiff_levi_pos (e x)
  obtain ⟨χ, -, hχ⟩ := (SmoothBumpFunction.nhds_basis_tsupport (I := 𝓘(ℝ, ℂ × ℂ)) x).mem_iff.1 hU
  have h1 : (fun z => χ z • Q (e z)) ∘ e.symm =ᶠ[𝓝 (e x)] Q := by
    filter_upwards [(e.tendsto_symm (mem_chart_source _ x)).eventually χ.eventuallyEq_one,
      e.open_target.mem_nhds (e.map_source (mem_chart_source _ x))] with y hy hy'
    rw [Function.comp_apply, hy, Pi.one_apply, one_smul, e.right_inv hy']
  refine ⟨fun z => χ z • Q (e z),
    χ.contMDiff_smul (hQ.contMDiff.comp_contMDiffOn contMDiffOn_chart),
    (tsupport_smul_subset_left _ _).trans hχ, h1.fderiv_eq.trans hQ0, fun v hv => ?_⟩
  rw [levi_congr h1]
  exact hQ1 v hv

/-- For a finite set of points there is a function with support in a given neighbourhood that is
critical and strictly plurisubharmonic at the points. -/
theorem exists_contMDiff_levi_pos [T2Space V] {P : Set V} (hP : P.Finite) {U : Set V}
    (hU : IsOpen U) (hPU : P ⊆ U) :
    ∃ h : V → ℝ, ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ h ∧ tsupport h ⊆ U ∧ ∀ x ∈ P,
      fderiv ℝ (h ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) = 0 ∧
      ∀ v, v ≠ 0 → 0 < levi (h ∘ (chartAt (ℂ × ℂ) x).symm) (chartAt (ℂ × ℂ) x x) v := by
  induction P, hP using Set.Finite.induction_on generalizing U with
  | empty => exact ⟨0, contMDiff_const, by simp, by simp⟩
  | @insert p P hp hP ih =>
    obtain ⟨hpU, hPU⟩ := insert_subset_iff.1 hPU
    obtain ⟨h₁, h₁s, h₁U, h₁P⟩ := ih (hU.sdiff (isClosed_singleton (x := p)))
      fun q hq => ⟨hPU hq, fun h => hp (mem_singleton_iff.1 h ▸ hq)⟩
    obtain ⟨h₂, h₂s, h₂U, h₂P⟩ := exists_bump_levi_pos
      ((hU.sdiff hP.isClosed).mem_nhds ⟨hpU, hp⟩)
    -- away from the support of the second function the sum is the first
    have hc {k l : V → ℝ} {q : V} (hq : q ∉ tsupport l)
        (hk : fderiv ℝ (k ∘ (chartAt (ℂ × ℂ) q).symm) (chartAt (ℂ × ℂ) q q) = 0 ∧
          ∀ v, v ≠ 0 → 0 < levi (k ∘ (chartAt (ℂ × ℂ) q).symm) (chartAt (ℂ × ℂ) q q) v) :
        fderiv ℝ ((k + l) ∘ (chartAt (ℂ × ℂ) q).symm) (chartAt (ℂ × ℂ) q q) = 0 ∧
          ∀ v, v ≠ 0 → 0 < levi ((k + l) ∘ (chartAt (ℂ × ℂ) q).symm) (chartAt (ℂ × ℂ) q q) v := by
      have h1 : (k + l) ∘ (chartAt (ℂ × ℂ) q).symm =ᶠ[𝓝 (chartAt (ℂ × ℂ) q q)]
          k ∘ (chartAt (ℂ × ℂ) q).symm := by
        filter_upwards [((chartAt (ℂ × ℂ) q).tendsto_symm (mem_chart_source _ q)).eventually
          (notMem_tsupport_iff_eventuallyEq.1 hq)] with y hy
        exact (congrArg _ hy).trans (add_zero _)
      exact ⟨h1.fderiv_eq.trans hk.1, fun v hv => (hk.2 v hv).trans_eq (levi_congr h1).symm⟩
    refine ⟨h₁ + h₂, h₁s.add h₂s, (tsupport_add _ _).trans (union_subset
      (h₁U.trans sdiff_subset) (h₂U.trans sdiff_subset)), ?_⟩
    rintro q (rfl | hq)
    · rw [add_comm]
      exact hc (fun h => (h₁U h).2 rfl) h₂P
    · exact hc (fun h => (h₂U h).2 hq) (h₁P q hq)

omit [IsManifold 𝓘(ℂ, ℂ × ℂ) ω V] in
/-- A sum of smooth functions. -/
theorem contMDiff_add_mul (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ h) (ε : ℝ) :
    ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ fun z => f z + ε * h z :=
  hf.add ((contDiff_const.mul contDiff_id : ContDiff ℝ ∞ fun t : ℝ => ε * t).comp_contMDiff hh)

/-- Pseudoconvexity near a point, read in the chart at the point. -/
theorem eventually_isPseudoconvexAt_of_levi (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hh : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ h) {F H : ℂ × ℂ → ℝ}
    (hF : F = f ∘ (chartAt (ℂ × ℂ) x).symm) (hH : H = h ∘ (chartAt (ℂ × ℂ) x).symm)
    (hx : ∀ᶠ p : ℝ × ℂ × ℂ in 𝓝 (0, chartAt (ℂ × ℂ) x x), 0 < p.1 → ∀ v, v ≠ 0 →
      fderiv ℝ (fun y => F y + p.1 * H y) p.2 v = 0 →
        fderiv ℝ (fun y => F y + p.1 * H y) p.2 (Complex.I • v) = 0 →
          0 < levi (fun y => F y + p.1 * H y) p.2 v) :
    ∀ᶠ p : ℝ × V in 𝓝 (0, x), 0 < p.1 → IsPseudoconvexAt (fun z => f z + p.1 * h z) p.2 := by
  have hxs := mem_chart_source (ℂ × ℂ) x
  have h1 : Tendsto (fun p : ℝ × V => (p.1, chartAt (ℂ × ℂ) x p.2)) (𝓝 (0, x))
      (𝓝 (0, chartAt (ℂ × ℂ) x x)) :=
    continuousAt_fst.prodMk (((chartAt (ℂ × ℂ) x).continuousAt hxs).comp_of_eq continuousAt_snd rfl)
  filter_upwards [h1.eventually hx, (continuousAt_snd (p := ((0 : ℝ), x))).eventually
    ((chartAt (ℂ × ℂ) x).open_source.mem_nhds hxs)] with p hp hp' hp0
  rw [isPseudoconvexAt_iff (contMDiff_add_mul hf hh p.1) (chart_mem_atlas _ x) hp',
    isPseudoconvexAt_iff_levi]
  subst hF hH
  exact hp hp0

/-- The levels near a point, read in the chart at the point. -/
theorem eventually_levi_pos_of_isPseudoconvexAt (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    {F : ℂ × ℂ → ℝ} (hF : F = f ∘ (chartAt (ℂ × ℂ) x).symm)
    (hx : ∀ᶠ z in 𝓝[≠] x, IsPseudoconvexAt f z) :
    ∀ᶠ y in 𝓝[≠] chartAt (ℂ × ℂ) x x, ∀ v, v ≠ 0 → fderiv ℝ F y v = 0 →
      fderiv ℝ F y (Complex.I • v) = 0 → 0 < levi F y v := by
  have hxs := mem_chart_source (ℂ × ℂ) x
  rw [eventually_nhdsWithin_iff] at hx ⊢
  filter_upwards [((chartAt (ℂ × ℂ) x).tendsto_symm hxs).eventually hx,
    (chartAt (ℂ × ℂ) x).open_target.mem_nhds ((chartAt (ℂ × ℂ) x).map_source hxs)] with y hy hy' hne
  have h1 := hy fun h => hne (((chartAt (ℂ × ℂ) x).right_inv hy').symm.trans (congrArg _ h))
  rw [isPseudoconvexAt_iff hf (chart_mem_atlas _ x) ((chartAt (ℂ × ℂ) x).map_target hy'),
    (chartAt (ℂ × ℂ) x).right_inv hy', ← hF, isPseudoconvexAt_iff_levi] at h1
  exact h1

/-- The Hessian at a non-degenerate critical point is injective. -/
theorem injective_fderiv_fderiv_of_isNondegenerateCriticalPointB
    (hx : Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x) : Function.Injective
      (fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x)) := by
  refine (injective_iff_map_eq_zero _).2 fun u hu => ?_
  by_contra hu0
  obtain ⟨v, hv⟩ := hx.2.2 u hu0
  refine hv ?_
  have h1 : Manifold.chartHessianB 𝓘(ℝ, ℂ × ℂ) f x =
      fderiv ℝ (fderiv ℝ (f ∘ (chartAt (ℂ × ℂ) x).symm)) (chartAt (ℂ × ℂ) x x) := by
    simp [Manifold.chartHessianB, fderivWithin_univ]
  rw [h1, hu, zero_apply]

/-- The functions that are applied to a function with pseudoconvex levels. -/
theorem contDiff_exp_mul_sub (k : ℝ) : ContDiff ℝ ∞ fun t : ℝ => Real.exp (k * (t - 1)) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_id.sub contDiff_const))

/-- If all levels of a smooth function are strictly pseudoconvex on a compact set, its exponentials
with large factors are strictly plurisubharmonic there. -/
theorem exists_isStrictlyPlurisubharmonicAt_exp (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f) {K : Set V}
    (hK : IsCompact K) (h : ∀ x ∈ K, IsPseudoconvexAt f x) :
    ∃ k₀ : ℝ, ∀ k ≥ k₀, 0 < k → ∀ x ∈ K,
      IsSteinFillable.IsStrictlyPlurisubharmonicAt (fun z => Real.exp (k * (f z - 1))) x := by
  refine hK.induction_on (p := fun s => ∃ k₀ : ℝ, ∀ k ≥ k₀, 0 < k → ∀ x ∈ s,
    IsSteinFillable.IsStrictlyPlurisubharmonicAt (fun z => Real.exp (k * (f z - 1))) x)
      ⟨0, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨k, hk⟩
    exact ⟨k, fun l hl hl0 x hx => hk l hl hl0 x (hst hx)⟩
  · rintro s t ⟨k, hk⟩ ⟨l, hl⟩
    exact ⟨max k l, fun j hj hj0 x hx => hx.elim (hk j ((le_max_left _ _).trans hj) hj0 x)
      (hl j ((le_max_right _ _).trans hj) hj0 x)⟩
  · intro x hx
    have hxs := mem_chart_source (ℂ × ℂ) x
    have hF := (contDiffAt_comp_symm hf (chart_mem_atlas _ x) hxs).of_le (show 2 ≤ ∞ by norm_cast)
    have h1 := isPseudoconvexAt_iff_levi.1
      ((isPseudoconvexAt_iff hf (chart_mem_atlas _ x) hxs).1 (h x hx))
    obtain ⟨k₀, hk₀⟩ := exists_eventually_levi_exp_pos
      (F := fun y => (f ∘ (chartAt (ℂ × ℂ) x).symm) y - 1) (hF.sub contDiffAt_const)
      (by simpa only [fderiv_sub_const, levi_sub_const] using h1)
    refine ⟨_, mem_nhdsWithin_of_mem_nhds ((((chartAt (ℂ × ℂ) x).continuousAt
      hxs).eventually hk₀).and ((chartAt (ℂ × ℂ) x).open_source.mem_nhds hxs)), k₀,
        fun k hk hk0 y hy => ?_⟩
    rw [isStrictlyPlurisubharmonicAt_iff (f := fun z => Real.exp (k * (f z - 1)))
      ((contDiff_exp_mul_sub k).comp_contMDiff hf) (chart_mem_atlas _ x) hy.2]
    exact hy.1 k hk hk0

/-- **From pseudoconvex levels to a strictly plurisubharmonic function.**  Let the domain `{f ≤ 1}`
of a complex surface be compact with regular boundary, let the critical points of `f` in it be
non-degenerate and the levels strictly pseudoconvex away from them.  Then the domain is a compact
Stein domain: a small change of `f` near the critical points repairs the Levi form there, and an
exponential of the new function with a large factor is strictly plurisubharmonic. -/
theorem exists_isSteinDomain [T2Space V] (hf : ContMDiff 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ∞ f)
    (hc : IsCompact {x | f x ≤ 1})
    (hreg : ∀ x, f x = 1 → mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x ≠ 0)
    (hnd : ∀ x, f x ≤ 1 → Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x →
      Manifold.IsNondegenerateCriticalPointB 𝓘(ℝ, ℂ × ℂ) f x)
    (hpos : ∀ x, f x ≤ 1 → mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x ≠ 0 → IsPseudoconvexAt f x) :
    ∃ ρ : V → ℝ, IsSteinFillable.IsSteinDomain ρ 1 ∧ (∀ x, ρ x = 1 ↔ f x = 1) ∧
      ∃ k : ℝ, 0 < k ∧ ∀ x, f x = 1 → ∀ v : ℂ × ℂ,
        (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) ρ x v) =
          k * (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x v) := by
  have hcrit (x : V) : Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x ↔
      mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x = 0 := and_iff_right (hf.mdifferentiableAt (by simp))
  -- a function that is strictly plurisubharmonic at the critical points
  have hP := BordismPresentation.finite_setOf_isCriticalPoint_inter hf hc hnd
  set P := {x | f x ≤ 1} ∩ {x | Manifold.IsCriticalPoint 𝓘(ℝ, ℂ × ℂ) f x}
  have hU : IsOpen {x | f x < 1} := isOpen_lt hf.continuous continuous_const
  have hPU : P ⊆ {x | f x < 1} := fun x hx =>
    lt_of_le_of_ne hx.1 fun h => hreg x h ((hcrit x).1 hx.2)
  obtain ⟨h, hh, hhU, hhP⟩ := exists_contMDiff_levi_pos hP hU hPU
  have h1 (x : V) (hx : f x ≤ 1) : ∀ᶠ p : ℝ × V in 𝓝 (0, x), 0 < p.1 →
      IsPseudoconvexAt (fun z => f z + p.1 * h z) p.2 := by
    have hF := (contDiffAt_comp_symm hf (chart_mem_atlas _ x) (mem_chart_source _ x)).of_le
      (show 2 ≤ ∞ by norm_cast)
    have hH := (contDiffAt_comp_symm hh (chart_mem_atlas _ x) (mem_chart_source _ x)).of_le
      (show 2 ≤ ∞ by norm_cast)
    refine eventually_isPseudoconvexAt_of_levi hf hh rfl rfl ?_
    by_cases hx0 : mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x = 0
    · have hxP : x ∈ P := ⟨hx, (hcrit x).2 hx0⟩
      have hlev : ∀ᶠ z in 𝓝[≠] x, IsPseudoconvexAt f z := by
        rw [eventually_nhdsWithin_iff]
        filter_upwards [hU.mem_nhds (hPU hxP),
          (hP.subset (sdiff_subset (t := {x}))).isClosed.compl_mem_nhds (by simp)] with z hz hz' hzx
        exact hpos z (le_of_lt hz) fun h0 => hz' ⟨⟨le_of_lt hz, (hcrit z).2 h0⟩, hzx⟩
      exact eventually_levi_add_mul_pos_of_critical (by simp) hF
        ((mfderiv_eq_fderiv_chartAt ((hcrit x).2 hx0).1).symm.trans hx0)
        (injective_fderiv_fderiv_of_isNondegenerateCriticalPointB (hnd x hx ((hcrit x).2 hx0)))
        (eventually_levi_pos_of_isPseudoconvexAt hf rfl hlev) hH (hhP x hxP).1 (hhP x hxP).2
    · have h4 := (isPseudoconvexAt_iff hf (chart_mem_atlas _ x) (mem_chart_source _ x)).1
        (hpos x hx hx0)
      exact (eventually_levi_add_mul_pos hF hH (isPseudoconvexAt_iff_levi.1 h4)).mono
        fun p hp _ => hp
  have h2 := hc.eventually_forall_of_forall_eventually (x₀ := (0 : ℝ))
    (P := fun ε x => 0 < ε → IsPseudoconvexAt (fun z => f z + ε * h z) x) h1
  have h3 : ∀ᶠ ε : ℝ in 𝓝 0, ∀ x ∈ tsupport h, f x + ε * h x < 1 := by
    refine (hc.of_isClosed_subset (isClosed_tsupport h) (hhU.trans fun x (hx : f x < 1) =>
      hx.le)).eventually_forall_of_forall_eventually fun x hx => ?_
    have h4 : Continuous fun p : ℝ × V => f p.2 + p.1 * h p.2 := by
      have := hf.continuous
      have := hh.continuous
      fun_prop
    exact h4.continuousAt.eventually_lt continuousAt_const (by simpa using hhU hx)
  obtain ⟨ε, ⟨hε1, hε2⟩, hε0⟩ := (((h2.and h3).filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have hg := contMDiff_add_mul hf hh ε
  set g := fun z => f z + ε * h z with hgdef
  have hgf {x : V} (hx : x ∉ tsupport h) : g =ᶠ[𝓝 x] f := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hx] with y hy
    simp [hgdef, hy]
  have hg1 (x : V) : g x = f x ∨ g x < 1 ∧ f x < 1 := by
    by_cases hx : x ∈ tsupport h
    · exact .inr ⟨hε2 x hx, hhU hx⟩
    · exact .inl (hgf hx).self_of_nhds
  -- the exponential
  obtain ⟨k₀, hk₀⟩ := exists_isStrictlyPlurisubharmonicAt_exp hg hc fun x hx => hε1 x hx hε0
  set k := max k₀ 1
  have hk0 : 0 < k := one_pos.trans_le (le_max_right _ _)
  have hle (x : V) : Real.exp (k * (g x - 1)) ≤ 1 ↔ f x ≤ 1 := by
    rw [Real.exp_le_one_iff]
    refine ⟨fun h4 => ?_, fun h4 => mul_nonpos_of_nonneg_of_nonpos hk0.le (sub_nonpos.2 ?_)⟩
    · have h5 := sub_nonpos.1 (nonpos_of_mul_nonpos_right h4 hk0)
      exact (hg1 x).elim (fun h => h ▸ h5) fun h => h.2.le
    · exact (hg1 x).elim (fun h => h ▸ h4) fun h => h.1.le
  have heq (x : V) : Real.exp (k * (g x - 1)) = 1 ↔ f x = 1 := by
    rw [Real.exp_eq_one_iff, mul_eq_zero, or_iff_right hk0.ne', sub_eq_zero]
    rcases hg1 x with h | h
    · rw [h]
    · exact iff_of_false h.1.ne h.2.ne
  have hd (x : V) (hx : f x = 1) (v : ℂ × ℂ) :
      (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) (fun z => Real.exp (k * (g z - 1))) x v) =
        k * (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x v) := by
    have h4 : (fun z => Real.exp (k * (g z - 1))) =ᶠ[𝓝 x] fun z => Real.exp (k * (f z - 1)) := by
      filter_upwards [hgf fun h => (hhU h).ne hx] with y hy
      rw [hy]
    have h5 : HasDerivAt (fun t => Real.exp (k * (t - 1))) k (f x) := by
      have := (((hasDerivAt_id (f x)).sub_const 1).const_mul k).exp
      simpa [hx] using this
    have h6 := ((h5.hasFDerivAt.hasMFDerivAt.comp x
      (hf.mdifferentiableAt (by simp)).hasMFDerivAt).congr_of_eventuallyEq h4).mfderiv
    exact (DFunLike.congr_fun h6 v).trans
      (mul_comm (show ℝ from mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℝ) f x v) k)
  refine ⟨fun z => Real.exp (k * (g z - 1)),
    ⟨(contDiff_exp_mul_sub k).comp_contMDiff hg, ?_, ?_, ?_⟩, heq, k, hk0, hd⟩
  · simpa only [hle] using hc
  · exact fun x hx => hk₀ k (le_max_left _ _) hk0 x ((hle x).1 hx)
  · intro x hx h0
    have hx' := (heq x).1 hx
    refine hreg x hx' (ContinuousLinearMap.ext fun v => ?_)
    have h4 := hd x hx' v
    rw [h0] at h4
    exact (mul_eq_zero.1 h4.symm).resolve_left hk0.ne'

end RefinedNotions
