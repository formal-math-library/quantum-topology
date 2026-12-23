/-
Inverses of smooth families of increasing maps of an interval.
-/
import Canon.Lemmas.Analysis.Seeley.Rectangle
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# The inverse of a smooth family of changes of parameter

A smooth family `f (p, ·)` of increasing maps of `[-1, 1]` fixing the ends, `p` in a
finite-dimensional space of parameters, has inverses which form a smooth family: the restriction
of a smooth function of parameter and point.

## Main results

* `StatementNotions.exists_contDiff_inverse_family`: the inverse family.
-/

open Set Filter
open scoped ContDiff Topology

noncomputable section

namespace StatementNotions

variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {f : P × ℝ → ℝ}

/-- The inverses of a smooth family of changes of parameter of `[-1, 1]` form a smooth family,
which extends smoothly to the whole line. -/
theorem exists_contDiff_inverse_family (hf : ContDiff ℝ ∞ f)
    (hf' : ∀ p, ∀ v ∈ Icc (-1 : ℝ) 1, 0 < deriv (fun v => f (p, v)) v)
    (hf₀ : ∀ p, f (p, -1) = -1) (hf₁ : ∀ p, f (p, 1) = 1) :
    ∃ w : P × ℝ → ℝ, ContDiff ℝ ∞ w ∧ ∀ p, ∀ v ∈ Icc (-1 : ℝ) 1, w (p, f (p, v)) = v := by
  set J := Icc (-1 : ℝ) 1 with hJ
  have hlt : (-1 : ℝ) < 1 := by norm_num
  have hline : ∀ p v, HasDerivAt (fun v => f (p, v)) (fderiv ℝ f (p, v) (0, 1)) v := fun p v =>
    (hf.differentiable (by simp) (p, v)).hasFDerivAt.comp_hasDerivAt v
      ((hasDerivAt_const v p).prodMk (hasDerivAt_id v))
  have hcont : ∀ p, Continuous fun v => f (p, v) := fun p =>
    hf.continuous.comp (continuous_const.prodMk continuous_id)
  have hmono : ∀ p, StrictMonoOn (fun v => f (p, v)) J := fun p =>
    strictMonoOn_of_deriv_pos (convex_Icc _ _) (hcont p).continuousOn
      fun v hv => hf' p v (interior_subset hv)
  -- the inverse on the interval
  set w : P × ℝ → ℝ := fun q => Function.invFunOn (fun v => f (q.1, v)) J q.2 with hw
  have hsurj : ∀ p, ∀ u ∈ J, ∃ v ∈ J, f (p, v) = u := fun p u hu =>
    intermediate_value_Icc hlt.le (hcont p).continuousOn (by rwa [hf₀, hf₁])
  have hwmem : ∀ p, ∀ u ∈ J, w (p, u) ∈ J := fun p u hu => Function.invFunOn_mem (hsurj p u hu)
  have hweq : ∀ p, ∀ u ∈ J, f (p, w (p, u)) = u := fun p u hu =>
    Function.invFunOn_eq (f := fun v => f (p, v)) (hsurj p u hu)
  have hfmem : ∀ p, ∀ v ∈ J, f (p, v) ∈ J := fun p v hv =>
    ⟨(hf₀ p).ge.trans ((hmono p).monotoneOn ⟨le_rfl, hlt.le⟩ hv hv.1),
      ((hmono p).monotoneOn hv ⟨hlt.le, le_rfl⟩ hv.2).trans (hf₁ p).le⟩
  have hwleft : ∀ p, ∀ v ∈ J, w (p, f (p, v)) = v := fun p v hv =>
    (hmono p).injOn (hwmem p _ (hfmem p v hv)) hv (hweq p _ (hfmem p v hv))
  -- it is continuous on the strip
  have hwcont : ∀ q₀ ∈ (univ : Set P) ×ˢ J, ContinuousWithinAt w (univ ×ˢ J) q₀ := by
    rintro ⟨p₀, u₀⟩ ⟨-, hu₀⟩
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK : IsCompact (J \ Metric.ball (w (p₀, u₀)) ε) :=
      isCompact_Icc.diff Metric.isOpen_ball
    have hopen : ∀ v ∈ J \ Metric.ball (w (p₀, u₀)) ε,
        ∀ᶠ z : (P × ℝ) × ℝ in 𝓝 ((p₀, u₀), v), f (z.1.1, z.2) ≠ z.1.2 := fun v hv => by
      refine (isOpen_ne_fun (hf.continuous.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd))
        (continuous_snd.comp continuous_fst)).mem_nhds fun h => hv.2 ?_
      change f (p₀, v) = u₀ at h
      subst h
      rw [hwleft p₀ v hv.1]
      exact Metric.mem_ball_self hε
    filter_upwards [nhdsWithin_le_nhds (hK.eventually_forall_of_forall_eventually
      (P := fun q v => f (q.1, v) ≠ q.2) hopen), self_mem_nhdsWithin] with q hq hqJ
    by_contra hball
    exact hq _ ⟨hwmem q.1 q.2 hqJ.2, hball⟩ (hweq q.1 q.2 hqJ.2)
  -- and smooth there, by the inverse function theorem
  have hwsmooth : ContDiffOn ℝ ∞ w (univ ×ˢ J) := by
    rintro ⟨p₀, u₀⟩ hq₀
    set v₀ := w (p₀, u₀) with hv₀
    have hv₀J : v₀ ∈ J := hwmem p₀ u₀ hq₀.2
    set F : P × ℝ → P × ℝ := fun z => (z.1, f z) with hF
    have hFd : ContDiff ℝ ∞ F := contDiff_fst.prodMk hf
    set D : P × ℝ →L[ℝ] P × ℝ :=
      (ContinuousLinearMap.fst ℝ P ℝ).prod (fderiv ℝ f (p₀, v₀)) with hD
    have hDinj : Function.Injective D := by
      refine (injective_iff_map_eq_zero D).2 ?_
      rintro ⟨a, c⟩ h
      obtain rfl : a = 0 := congrArg Prod.fst h
      have h2 : fderiv ℝ f (p₀, v₀) ((0 : P), c) = 0 := congrArg Prod.snd h
      rw [show ((0 : P), c) = c • ((0 : P), (1 : ℝ)) by simp, map_smul, smul_eq_mul,
        ← (hline p₀ v₀).deriv] at h2
      rw [(mul_eq_zero.1 h2).resolve_right (hf' p₀ v₀ hv₀J).ne']
      rfl
    set D' : (P × ℝ) ≃L[ℝ] P × ℝ :=
      (LinearEquiv.ofBijective D.toLinearMap
        ⟨hDinj, LinearMap.surjective_of_injective hDinj⟩).toContinuousLinearEquiv
    have hFD : HasFDerivAt F (D' : P × ℝ →L[ℝ] P × ℝ) (p₀, v₀) := by
      have h : (D' : P × ℝ →L[ℝ] P × ℝ) = D := ContinuousLinearMap.ext fun _ => rfl
      rw [h]
      exact hasFDerivAt_fst.prodMk (hf.differentiable (by simp) _).hasFDerivAt
    have hinv := hFd.contDiffAt.hasStrictFDerivAt' hFD (by simp)
    have hFq : F (p₀, v₀) = (p₀, u₀) := Prod.ext rfl (hweq p₀ u₀ hq₀.2)
    have hg : ContDiffWithinAt ℝ ∞
        (fun q => (hinv.localInverse F D' (p₀, v₀) q).2) (univ ×ˢ J) (p₀, u₀) := by
      rw [← hFq]
      exact (hFd.contDiffAt.to_localInverse hFD (by simp)).contDiffWithinAt.snd
    refine hg.congr_of_eventuallyEq_of_mem ?_ hq₀
    have ht : Tendsto (fun q : P × ℝ => (q.1, w q)) (𝓝[univ ×ˢ J] (p₀, u₀)) (𝓝 (p₀, v₀)) :=
      (continuous_fst.continuousWithinAt.prodMk (hwcont _ hq₀)).tendsto
    filter_upwards [ht.eventually hinv.eventually_left_inverse, self_mem_nhdsWithin] with q hq hqJ
    have hFw : F (q.1, w q) = q := Prod.ext rfl (hweq q.1 q.2 hqJ.2)
    rw [hFw] at hq
    rw [hq]
  obtain ⟨W, hW, hWw⟩ := SeeleyExtension.exists_contDiffOn_extension_strip_of_convex (P := P) (V := ℝ)
    convex_univ (by rw [interior_univ]; exact ⟨0, trivial⟩) isClosed_univ hlt hwsmooth
  rw [univ_prod_univ, contDiffOn_univ] at hW
  exact ⟨W, hW, fun p v hv => (hWw p trivial _ (hfmem p v hv)).trans (hwleft p v hv)⟩

end StatementNotions
