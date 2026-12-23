/-
Almost every horizontal push in a fibre chart puts the shadows of the cores in general position
where it is switched on.
-/
import Canon.Lemmas.Skein.Fibred.PositionStep
import Canon.Lemmas.Skein.Fibred.Push
import Canon.Lemmas.Skein.Fibred.JoinBands
import Canon.Lemmas.Skein.BandFamilyMap

/-!
# General position of the shadows of the cores under a generic horizontal push

Let `ψ` be a fibre chart of the fibred map `p : M → F` over the chart `e` of `F`.  The horizontal
push `Skein.Fibred.pushMap ψ f μ b` moves the point with coordinates `q` by the polynomial field
with coefficients `b`, damped by the cube of a function `f` of the shadow of `q` and by a function
`μ` of its height.  For almost every `b`, if the push is a diffeomorphism of `M`, the shadows of
the pushed cores are regular over the part of the surface where `f` does not vanish, provided
that `μ` is `1` near the heights of the cores over the unit disc of the chart.

## Main results

* `Skein.Fibred.IsCoreSystem.comp_diffeomorph`: a diffeomorphism carries core systems to core
  systems.
* `Skein.Fibred.IsFibreChart.ae_isRegularOver_pushMap_of_isCoreSystem`: the statement for a core
  system.
* `Skein.Fibred.IsFibreChart.ae_isRegularOver_pushMap`: the statement for the cores of a band
  germ.
-/

open scoped Manifold ContDiff Topology
open MeasureTheory

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]

omit [IsManifold I ∞ M] in
/-- A diffeomorphism of `M` carries core systems to core systems. -/
theorem IsCoreSystem.comp_diffeomorph {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (Θ : M ≃ₘ⟮I, I⟯ M) : IsCoreSystem I fun i s => Θ (c i s) := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hc
  have hΘ : MDifferentiable I I Θ := Θ.contMDiff.mdifferentiable (by simp)
  have hΘ' : MDifferentiable I I Θ.symm := Θ.symm.contMDiff.mdifferentiable (by simp)
  refine ⟨fun i => Θ.contMDiff.comp (hsm i), fun i s => ?_, fun i s => ?_,
    fun i j s s' h => hsep i j s s' (Θ.injective h), fun i s => ?_⟩
  · show Θ (c i (s + 1)) = Θ (c i s)
    rw [hper i s]
  · have h3 : mfderiv 𝓘(ℝ, ℝ) I (fun t => Θ (c i t)) s =
        (mfderiv I I Θ (c i s)).comp (mfderiv 𝓘(ℝ, ℝ) I (c i) s) :=
      mfderiv_comp s (hΘ _) ((hsm i).mdifferentiableAt (by simp))
    rw [h3]
    exact (injective_mfderiv_of_leftInverse (hΘ _) (hΘ' _) Θ.symm_apply_apply).comp (hinj i s)
  · exact isInteriorPoint_of_rightInverse hΘ hΘ' Θ.symm_apply_apply Θ.apply_symm_apply (hint i s)

/-- **Almost every horizontal push puts the shadows of a core system in general position where
it is switched on.**  Let `μ` be `1` near the heights of the points of the core system `c` over
the closed unit disc of the base chart.  For almost every coefficient vector `b`, if the
horizontal push with coefficients `b` is a diffeomorphism `Φ` of `M`, then the shadows of the
curves `Φ ∘ c i` are regular over the set where `f` does not vanish. -/
theorem IsFibreChart.ae_isRegularOver_pushMap_of_isCoreSystem [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {μ : ℝ → ℝ}
    (hμ1 : ∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 1 →
      ∀ᶠ z in 𝓝 (fibreInv ψ (c i s) 2), μ z = 1)
    (ν : Measure (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2))) [ν.IsAddHaarMeasure] :
    ∀ᵐ b ∂ν, ∀ Φ : M ≃ₘ⟮I, I⟯ M, (∀ x, Φ x = pushMap ψ f μ b x) →
      IsRegularOver o p (fun i s => Φ (c i s)) (e.symm '' {x | f x ≠ 0}) := by
  -- the damping functions and the cores read in the fibre chart
  have hθ : ∀ i, ContDiff ℝ ∞ (cutAlong p e (fun x => f x ^ 3) (c i)) := by
    intro i
    have h1 := hψ.contDiff_cutAlong_smul hp (hc.1 i) (hc.2.2.2.2 i) (f := fun x => f x ^ 3)
      (hf.pow 3) (x₀ := 0) (r := 1)
      (fun x hx => by
        have h0 : f x = 0 := by
          by_contra hne
          exact absurd (Metric.mem_ball.1 (hf1 x hne)) (not_lt.2 hx.le)
        simp [h0])
      (B := fun _ => (1 : ℝ)) (fun _ _ => contDiffAt_const)
    have h2 : cutAlong p e (fun x => f x ^ 3) (c i) =
        fun s => cutAlong p e (fun x => f x ^ 3) (c i) s • (1 : ℝ) := by
      funext s
      simp
    rw [h2]
    exact h1
  have hG : ∀ i, ContDiff ℝ ∞ (chartCore p e ψ 0 c i) := fun i => hψ.contDiff_chartCore hp hc i
  have hσ : ∀ i, ContDiff ℝ ∞ fun t => shadowL (chartCore p e ψ 0 c i t) :=
    fun i => shadowL.contDiff.comp (hG i)
  filter_upwards [ae_regular_staticPert (S := 43) (D := 23) (by norm_num) le_rfl hθ hG hσ ν]
    with b hb
  obtain ⟨ha1, ha2, ha3⟩ := hb
  intro Φ hΦ
  -- a parameter whose pushed shadow lies where the push is switched on
  have key : ∀ i s, p (Φ (c i s)) ∈ e.symm '' {x | f x ≠ 0} →
      p (c i s) ∈ e.source ∧ dist (e (p (c i s))) 0 < 1 ∧
      cutAlong p e (fun x => f x ^ 3) (c i) s ≠ 0 ∧ p (Φ (c i s)) ∈ e.source ∧
      (fun t => e (p (Φ (c i t)))) =ᶠ[𝓝 s]
        staticPert 43 23 (fun i => cutAlong p e (fun x => f x ^ 3) (c i)) (chartCore p e ψ 0 c)
          (fun i t => shadowL (chartCore p e ψ 0 c i t)) b i := by
    intro i s hQ
    have hint : I.IsInteriorPoint (c i s) := hc.2.2.2.2 i s
    have hr : c i s ∈ Set.range ψ := by
      by_contra hr
      have h1 : Φ (c i s) = c i s := by rw [hΦ, pushMap_of_notMem f μ b hr]
      rw [h1] at hQ
      exact hr (hψ.mem_range _ hint (hψ.mem_symm_image_iff.1 hQ).1)
    have hs : p (c i s) ∈ e.source := (hψ.mem_range_iff hint).1 hr
    have hfne : f (e (p (c i s))) ≠ 0 := by
      intro h0
      have h1 : Φ (c i s) = c i s := by
        rw [hΦ, pushMap, if_pos hr, ← hψ.chart_proj_fibreInv hr, h0]
        simp [hψ.apply_fibreInv hr]
      rw [h1] at hQ
      exact (hψ.mem_symm_image_iff.1 hQ).2 h0
    have hd : dist (e (p (c i s))) 0 < 1 := Metric.mem_ball.1 (hf1 _ hfne)
    have hθs : cutAlong p e (fun x => f x ^ 3) (c i) s ≠ 0 := by
      rw [cutAlong_of_mem hs]
      exact pow_ne_zero 3 hfne
    refine ⟨hs, hd, hθs, (hψ.mem_symm_image_iff.1 hQ).1, ?_⟩
    have hμs : ∀ᶠ t in 𝓝 s, μ (fibreInv ψ (c i t) 2) = 1 := by
      have h1 : ContinuousAt (fun t => fibreInv ψ (c i t)) s :=
        (hψ.contMDiffAt_fibreInv hr).continuousAt.comp (hc.1 i).continuous.continuousAt
      have h2 : ContinuousAt (fun t => fibreInv ψ (c i t) 2) s :=
        (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp h1
      exact h2.eventually
        (hμ1 i s (hψ.mem_symm_image_iff.2 ⟨hs, Metric.mem_closedBall.2 hd.le⟩))
    filter_upwards [hp.eventually_mem_disc hc hs hd, hμs] with t ht hμt
    have hrt : c i t ∈ Set.range ψ := hψ.mem_range _ (hc.2.2.2.2 i t) ht.1
    have hGt : chartCore p e ψ 0 c i t = fibreInv ψ (c i t) :=
      chartCore_eq ht.1 (by linarith [ht.2])
    have hsh : e (p (c i t)) = shadowL (fibreInv ψ (c i t)) := hψ.chart_proj_fibreInv hrt
    rw [hΦ, pushMap, if_pos hrt, hψ.chart_proj, hμt, mul_one, map_add, map_smul,
      shadowL_horizLift, staticPert, hGt, cutAlong_of_mem ht.1, hsh]
  refine isRegularOver_of_exists_isFibreChart (hc.comp_diffeomorph Φ) (fun i s hQ => ?_)
    (fun i j s s' hQ heq hne => ?_) (fun i j k s s' s'' hQ h12 h23 => ?_)
  · obtain ⟨h1, h2, h3, h4, hev⟩ := key i s hQ
    refine ⟨e, ψ, hψ, h4, ?_⟩
    rw [hev.deriv_eq]
    exact ha1 i s h3 (hψ.deriv_chartCore_ne_zero hp hc h1 (by linarith))
  · obtain ⟨h1, h2, h3, h4, hev⟩ := key i s hQ
    obtain ⟨h1', h2', h3', -, hev'⟩ := key j s' (heq ▸ hQ)
    refine ⟨e, ψ, hψ, h4, ?_⟩
    rw [hev.deriv_eq, hev'.deriv_eq]
    apply Diagram.linearIndependent_of_planeDet_ne_zero
    refine ha2 i j s s' h3 h3' (hψ.deriv_chartCore_ne_zero hp hc h1 (by linarith))
      (hψ.deriv_chartCore_ne_zero hp hc h1' (by linarith))
      (fun hG => hne (hψ.sameParam_of_chartCore_eq hc h1 (by linarith) h1' (by linarith) hG)) ?_
    rw [← hev.eq_of_nhds, ← hev'.eq_of_nhds]
    exact congrArg e heq
  · obtain ⟨h1, h2, h3, -, hev⟩ := key i s hQ
    obtain ⟨h1', h2', h3', -, hev'⟩ := key j s' (h12 ▸ hQ)
    obtain ⟨h1'', h2'', h3'', -, hev''⟩ := key k s'' (h23 ▸ h12 ▸ hQ)
    by_contra hcon
    rw [not_or, not_or] at hcon
    obtain ⟨n1, n2, n3⟩ := hcon
    refine ha3 i j k s s' s'' h3 h3' h3'' (hψ.deriv_chartCore_ne_zero hp hc h1 (by linarith))
      (hψ.deriv_chartCore_ne_zero hp hc h1' (by linarith))
      (hψ.deriv_chartCore_ne_zero hp hc h1'' (by linarith))
      (fun hG => n1 (hψ.sameParam_of_chartCore_eq hc h1 (by linarith) h1' (by linarith) hG))
      (fun hG => n2 (hψ.sameParam_of_chartCore_eq hc h1' (by linarith) h1'' (by linarith) hG))
      (fun hG => n3 (hψ.sameParam_of_chartCore_eq hc h1 (by linarith) h1'' (by linarith) hG))
      ?_ ?_
    · rw [← hev.eq_of_nhds, ← hev'.eq_of_nhds]
      exact congrArg e h12
    · rw [← hev'.eq_of_nhds, ← hev''.eq_of_nhds]
      exact congrArg e h23

/-- **Almost every horizontal push puts the shadows of the cores in general position where it
is switched on.**  Let `μ` be `1` near the heights of the points of the cores
of the band germ `g` over the closed unit disc of the base chart.  For almost every coefficient
vector `b`, if the horizontal push with coefficients `b` is a diffeomorphism `Φ` of `M`, then the
shadows of the cores of `Φ ∘ g` are regular over the set where `f` does not vanish. -/
theorem IsFibreChart.ae_isRegularOver_pushMap [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g)
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} (hf : ContDiff ℝ ∞ f)
    (hf1 : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) {μ : ℝ → ℝ}
    (_hμ : ContDiff ℝ ∞ μ)
    (hμ1 : ∀ i s, p (g i (s, 0)) ∈ e.symm '' Metric.closedBall 0 1 →
      ∀ᶠ z in 𝓝 (fibreInv ψ (g i (s, 0)) 2), μ z = 1)
    (ν : Measure (Fin 43 → Fin (23 + 1) → EuclideanSpace ℝ (Fin 2))) [ν.IsAddHaarMeasure] :
    ∀ᵐ b ∂ν, ∀ Φ : M ≃ₘ⟮I, I⟯ M, (∀ x, Φ x = pushMap ψ f μ b x) →
      IsRegularOver o p (fun i s => Φ (g i (s, 0))) (e.symm '' {x | f x ≠ 0}) :=
  hψ.ae_isRegularOver_pushMap_of_isCoreSystem hp hg.isCoreSystem hf hf1 hμ1 ν

end Skein.Fibred
