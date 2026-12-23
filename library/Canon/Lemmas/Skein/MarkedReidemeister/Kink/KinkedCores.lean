/-
The cores of a family of bands with kinks in its windows form a core system.
-/
import Canon.Lemmas.Diagram.MarkedShadow.Realization
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Shadow

/-!
# Kinked cores are immersed

Let `win` be a system of windows of a family of bands `b` in a three-manifold fibred over a
surface, and let the curves `c'` be the cores of `b` with a kink in every window
(`Skein.FramedKink.IsKinked`).  If the curves `c'` are smooth, pairwise disjoint and embedded in
the interior, then, run through at the speed `2π`, they form a core system
(`Skein.FramedKink.IsKinked.isCoreSystem`): their velocity does not vanish, since in a window
the height in the chart of the window is the coordinate of the window, and away from the windows
the curves are the cores of the bands.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein.FramedKink

open Fibred Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] {n : ℕ}
  {o : Manifold.Orientation I M} {p : M → F} {b : Fin n → ℝ × ℝ → M} {W : Type*}
  {win : W → Window n M F} {h : W → ℤ} {c' : Fin n → ℝ → M}

/-- **The kinked cores form a core system.**  Smooth curves which are the cores of a family of
bands with kinks in the windows, pairwise disjoint and embedded in the interior, form a core
system when they are run through at the speed `2π`. -/
theorem IsKinked.isCoreSystem [Finite W] (hk : IsKinked b win h c')
    (hw : IsWindowSystem o p b win) (hb : IsTwistedBandFamily I b)
    (hc' : ∀ i, ContMDiff 𝓘(ℝ, ℝ) I ∞ (c' i)) (hint : ∀ i u, I.IsInteriorPoint (c' i u))
    (hinj : ∀ i j u t, c' i u = c' j t → SameParam i j u t) :
    IsCoreSystem I fun i s => c' i (2 * Real.pi * s) := by
  have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
  have hcb := isCoreSystem_of_isTwistedBandFamily hb
  refine ⟨fun i => (hc' i).comp (contDiff_const.mul contDiff_id).contMDiff, fun i s => ?_,
    fun i s => ?_, fun i j s s' heq => ?_, fun i s => hint i _⟩
  · -- the period
    show c' i (2 * Real.pi * (s + 1)) = c' i (2 * Real.pi * s)
    rw [← hk.periodic i (2 * Real.pi * s)]
    congr 1
    ring
  · -- the velocity
    rcases inWindow_or_far hw i (2 * Real.pi * s) with ⟨w, t, hj, ht, m, hu⟩ | hF
    · have ha := (hw.scale_pos w).ne'
      set τ : ℝ → ℝ := fun x =>
        (2 * Real.pi * x - (win w).mid - m * (2 * Real.pi)) / (win w).scale with hτ
      have hτs : τ s = t := by
        rw [hτ]
        simp only
        rw [hu]
        field_simp
        ring
      have hτd : HasDerivAt τ (2 * Real.pi / (win w).scale) s := by
        have h1 : HasDerivAt (fun x : ℝ => 2 * Real.pi * x - (win w).mid - m * (2 * Real.pi))
            (2 * Real.pi) s := by
          have h2 := (((hasDerivAt_id s).const_mul (2 * Real.pi)).sub_const
            (win w).mid).sub_const (m * (2 * Real.pi))
          simpa using h2
        exact h1.div_const _
      set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun x =>
        !₂[kinkX (τ x), h w * bump (τ x), τ x] with hΓ
      have hev : (fun x => c' i (2 * Real.pi * x)) =ᶠ[𝓝 s] fun x => (win w).chart (Γ x) := by
        have hopen : ∀ᶠ x in 𝓝 s, |τ x| < 2 := by
          have hc : ContinuousAt (fun x => |τ x|) s := hτd.continuousAt.abs
          exact hc.eventually_lt continuousAt_const (by rw [hτs]; exact ht)
        filter_upwards [hopen] with x hx
        refine hk.apply_eq ⟨hj, hx, m, ?_⟩
        rw [hτ]
        field_simp
        ring
      have hΓd : HasDerivAt Γ !₂[deriv kinkX t * (2 * Real.pi / (win w).scale),
          h w * (deriv bump t * (2 * Real.pi / (win w).scale)), 2 * Real.pi / (win w).scale] s := by
        have hX : HasDerivAt (fun x => kinkX (τ x))
            (deriv kinkX t * (2 * Real.pi / (win w).scale)) s := by
          have h1 : HasDerivAt kinkX (deriv kinkX t) (τ s) := by
            rw [hτs]
            exact (contDiff_kinkX.differentiable (by simp) t).hasDerivAt
          exact h1.comp s hτd
        have hY : HasDerivAt (fun x => (h w : ℝ) * bump (τ x))
            ((h w : ℝ) * (deriv bump t * (2 * Real.pi / (win w).scale))) s := by
          have h1 : HasDerivAt bump (deriv bump t) (τ s) := by
            rw [hτs]
            exact (differentiable_bump t).hasDerivAt
          exact (h1.comp s hτd).const_mul _
        rw [Knot.hasDerivAt_euclidean_iff]
        intro k
        fin_cases k
        · exact hX
        · exact hY
        · exact hτd
      rw [hev.mfderiv_eq]
      refine ((hw.isFibreChart w).injective_mfderiv_comp_iff hΓd.differentiableAt).2 ?_
      rw [hΓd.deriv]
      intro h0
      have h1 : 2 * Real.pi / (win w).scale = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      exact div_ne_zero hpi ha h1
    · have hcont : ContinuousAt (fun x : ℝ => 2 * Real.pi * x) s := by fun_prop
      have hev : (fun x => c' i (2 * Real.pi * x)) =ᶠ[𝓝 s] fun x => b i (2 * Real.pi * x, 0) :=
        hcont.eventually (hk.eventually_eq_of_far hw hF)
      rw [hev.mfderiv_eq]
      exact hcb.2.2.1 i s
  · -- different parameters
    obtain ⟨hij, k, hk'⟩ := hinj i j _ _ heq
    refine ⟨hij, -k, ?_⟩
    have h1 : 2 * Real.pi * (s - s') = 2 * Real.pi * k := by linarith
    have h2 := mul_left_cancel₀ hpi h1
    push_cast
    linarith

end Skein.FramedKink
