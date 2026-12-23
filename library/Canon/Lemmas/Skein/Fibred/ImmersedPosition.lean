/-
General position of core systems with immersed shadows, through immersed shadows.
-/
import Canon.Lemmas.Skein.Fibred.GeneralPosition

/-!
# General position through immersed shadows

Let `p : M → F` be a fibred map.  Having immersed shadows is kept by every small push of a core
system in a fibre chart, so a core system with immersed shadows is joined to one with regular
shadows by a family of core systems whose shadows are all immersed.

## Main definitions and results

* `Skein.Fibred.HasImmersedShadows`: the shadows have nonzero velocity.
* `Skein.Fibred.exists_isCoreFamily_hasImmersedShadows`: general position through immersed
  shadows.
-/

open Set Filter Topology Function Metric
open scoped Manifold ContDiff
open Reidemeister (shadowL)
open Reidemeister.Smooth (staticLift staticPert pertField)

noncomputable section

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {o : Manifold.Orientation I M} {p : M → F}
  {n : ℕ} {c : Fin n → ℝ → M}

/-- The shadows of the curves `c i` have nonzero velocity in every base chart. -/
def HasImmersedShadows (o : Manifold.Orientation I M) (p : M → F) (c : Fin n → ℝ → M) : Prop :=
  ∀ e ψ, IsFibreChart o p e ψ → ∀ i s, p (c i s) ∈ e.source →
    deriv (fun t => e (p (c i t))) s ≠ 0

/-- It is enough to test the velocity in one chart at each point. -/
theorem hasImmersedShadows_of_exists (hc : IsCoreSystem I c)
    (h : ∀ i s, ∃ e ψ, IsFibreChart o p e ψ ∧ p (c i s) ∈ e.source ∧
      deriv (fun t => e (p (c i t))) s ≠ 0) : HasImmersedShadows o p c := by
  intro e ψ he i s hs
  obtain ⟨e₀, ψ₀, h₀, hs₀, hne⟩ := h i s
  obtain ⟨L, hL⟩ := h₀.exists_linearEquiv_deriv he hs₀ hs
  rw [hL (c i) s (hc.1 i).contMDiffAt (hc.2.2.2.2 i s) rfl]
  exact fun h0 => hne (L.map_eq_zero_iff.1 h0)

/-- **Small pushes keep the shadows immersed.** -/
theorem eventually_hasImmersedShadows_pushCore [T2Space F]
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → M}
    (h : IsFibreChart o p e ψ) (hp : IsFibred o p) (hc : IsCoreSystem I c)
    (himm : HasImmersedShadows o p c) (S D : ℕ) (x₀ : EuclideanSpace ℝ (Fin 2)) :
    ∀ᶠ a in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ u ∈ Icc (0 : ℝ) 1,
      IsCoreSystem I (pushCore p e ψ S D x₀ c (u • a)) →
        HasImmersedShadows o p (pushCore p e ψ S D x₀ c (u • a)) := by
  have hθ := fun i => h.contDiff_damp (x₀ := x₀) hp hc i
  have hG := fun i => h.contDiff_chartCore (x₀ := x₀) hp hc i
  have hcont : ∀ i, Continuous fun s => p (c i s) := hp.continuous_comp_core hc
  let g : Fin n → (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ →
      EuclideanSpace ℝ (Fin 2) := fun i z => pushShadow p e ψ S D x₀ c z.1 i z.2
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i => by
    have e1 : g i = fun z => shadowL (staticLift S D (damp p e x₀ c) (chartCore p e ψ x₀ c)
        z.1 i z.2) := funext fun z => (Reidemeister.Smooth.shadowL_staticLift ..).symm
    rw [e1]
    exact shadowL.contDiff.comp (Reidemeister.Smooth.contDiff_staticLift S D hθ hG i)
  have hd : ∀ i, Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
      deriv (pushShadow p e ψ S D x₀ c z.1 i) z.2 := fun i => by
    have e1 : (fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × ℝ =>
        deriv (pushShadow p e ψ S D x₀ c z.1 i) z.2) = fun z => fderiv ℝ (g i) z (0, 1) := by
      funext z
      have h0 : HasFDerivAt (g i) (fderiv ℝ (g i) z) (z.1, z.2) :=
        (((hg i).differentiable (by simp)) z).hasFDerivAt
      have h1 : HasDerivAt (fun t => g i (z.1, t)) (fderiv ℝ (g i) z (0, 1)) z.2 :=
        h0.comp_hasDerivAt z.2 ((hasDerivAt_const z.2 z.1).prodMk (hasDerivAt_id z.2))
      exact h1.deriv
    rw [e1]
    exact ((hg i).continuous_fderiv (by simp)).clm_apply continuous_const
  have hK : ∀ i, IsCompact ({t | p (c i t) ∈ chartDisc e x₀ 2} ∩ Icc (0 : ℝ) 1) := fun i =>
    isCompact_Icc.inter_left ((h.isClosed_chartDisc x₀ 2).preimage (hcont i))
  have hev : ∀ᶠ a in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ i,
      ∀ t ∈ {t | p (c i t) ∈ chartDisc e x₀ 2} ∩ Icc (0 : ℝ) 1,
        deriv (pushShadow p e ψ S D x₀ c a i) t ≠ 0 := by
    rw [eventually_all]
    intro i
    refine (hK i).eventually_forall_of_forall_eventually fun t ht =>
      (hd i).continuousAt.eventually_ne ?_
    obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 ht.1
    have e0 : pushShadow p e ψ S D x₀ c 0 i =ᶠ[𝓝 t] fun t => e (p (c i t)) := by
      refine (h.eventually_proj_pushCore (b := 0) hp hc h1 (by linarith)).symm.trans ?_
      rw [h.pushCore_zero hc]
    rw [e0.deriv_eq]
    exact himm e ψ h i t h1
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  filter_upwards [Metric.ball_mem_nhds (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) hε]
    with a ha u hu hcs
  have hua : dist (u • a) 0 < ε := by
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    rw [Metric.mem_ball, dist_zero_right] at ha
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg a) hu.2) ha
  refine hasImmersedShadows_of_exists hcs fun i s => ?_
  by_cases hs : p (c i s) ∈ chartDisc e x₀ (7 / 4)
  · obtain ⟨h1, h2⟩ := h.mem_chartDisc_iff.1 hs
    obtain ⟨h3, -⟩ := h.proj_pushCore (b := u • a) hc h1
      (by linarith : dist (e (p (c i s))) x₀ ≤ 3)
    refine ⟨e, ψ, h, h3, ?_⟩
    rw [(h.eventually_proj_pushCore hp hc h1 (by linarith)).deriv_eq]
    have hper : Function.Periodic (pushShadow p e ψ S D x₀ c (u • a) i) 1 := fun t => by
      simp only [pushShadow, staticPert]
      rw [periodic_damp hc i t, periodic_chartCore hc i t]
    have hfr : Int.fract s ∈ {t | p (c i t) ∈ chartDisc e x₀ 2} ∩ Icc (0 : ℝ) 1 := by
      refine ⟨?_, Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      have h5 := hc.apply_add_intCast i (Int.fract s) ⌊s⌋
      rw [Int.fract_add_floor] at h5
      show p (c i (Int.fract s)) ∈ chartDisc e x₀ 2
      rw [← h5]
      exact chartDisc_mono (by norm_num) hs
    have h6 := hball hua i _ hfr
    have h7 : (fun t => pushShadow p e ψ S D x₀ c (u • a) i (t + (⌊s⌋ : ℝ))) =
        pushShadow p e ψ S D x₀ c (u • a) i := funext fun t => by
      simpa using hper.int_mul ⌊s⌋ t
    rw [← h7, deriv_comp_add_const, Int.fract_add_floor] at h6
    exact h6
  · have hev' := h.eventually_pushCore_eq_self (S := S) (D := D) (b := u • a) hp hc hs
    obtain ⟨e', ψ', h', hsrc⟩ := hp (c i s) (hc.2.2.2.2 i s)
    refine ⟨e', ψ', h', by rw [hev'.eq_of_nhds]; exact hsrc, ?_⟩
    have hd' : (fun t => e' (p (pushCore p e ψ S D x₀ c (u • a) i t))) =ᶠ[𝓝 s]
        fun t => e' (p (c i t)) := hev'.mono fun _ ht => congrArg (fun x => e' (p x)) ht
    rw [hd'.deriv_eq]
    exact himm e' ψ' h' i s hsrc

/-- **General position through immersed shadows.** -/
theorem exists_isCoreFamily_hasImmersedShadows [T2Space M] [T2Space F] (hp : IsFibred o p)
    (hc : IsCoreSystem I c) (himm : HasImmersedShadows o p c) :
    ∃ C : ℝ → Fin n → ℝ → M, IsCoreFamily I C ∧ C 0 = c ∧ IsRegularOver o p (C 1) Set.univ ∧
      ∀ u ∈ Icc (0 : ℝ) 1, HasImmersedShadows o p (C u) := by
  obtain ⟨C, hC, hC0, hreg, -, hQ⟩ :=
    exists_isCoreFamily_isRegularOver_of_eventually hp hc isOpen_univ (fun _ _ => mem_univ _)
      (Q := fun d => IsCoreSystem I d → HasImmersedShadows o p d) (fun _ => himm)
      fun e ψ he x₀ d hd hQd =>
        eventually_hasImmersedShadows_pushCore he hp hd (hQd hd) 43 23 x₀
  exact ⟨C, hC, hC0, hreg, fun u hu => hQ u hu (hC.2 u hu)⟩

end Skein.Fibred

end
