/-
A bypass round a whole period puts the knot into the nearby levels.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Sheet.Replace
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Transition.Basic
import Mathlib.Analysis.Calculus.DerivativeTest

/-!
# A loop in a level

A bypass round a whole period gives an arc of one level of the band between two copies of one
point of an edge. By itself it is a chain of arcs round the whole knot, so the knot is isotopic
into each nearby level.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsBandMap.exists_eventually_isotopic_level`
-/

open Set Function Filter Topology Manifold
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [IsManifold (𝓡 3) 1 M] [T2Space M] [CompactSpace M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ}

/-- **A bypass round a whole period carries the knot to every level near one of its heights.** -/
theorem IsBandMap.exists_eventually_isotopic_level (o : Manifold.Orientation (𝓡 3) M)
    (B : IsBandMap γ α a) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hcrit : ∀ z : ℝ × ℝ, |z.1| ≤ 1 → h (a z) ∈ range (h ∘ γ) →
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (a z) ≠ 0)
    (hmorse : ∀ s, deriv (h ∘ γ) s = 0 → deriv (deriv (h ∘ γ)) s ≠ 0)
    {e A₁ B₁ A₂ B₂ : ℝ} (he : |e| = 1) (hby : IsBypassed (h ∘ a) (α : ℝ)⁻¹ e A₁ B₁ A₂ B₂)
    (hspan : StrictAntiOn (fun θ => h (a (e, θ))) (Icc B₂ (A₁ + (α : ℝ)⁻¹))) :
    ∃ v ∈ range (h ∘ γ), ∀ᶠ t in 𝓝 v, ∃ T : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M,
      Homeomorph.IsotopicThrough ⊤ T.toHomeomorph 1 ∧ range (T ∘ γ) ⊆ h ⁻¹' {t} := by
  set lam := (α : ℝ)⁻¹
  have hα : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hlam : 0 < lam := inv_pos.2 hα
  obtain ⟨μ, hμ₀⟩ := B.exists_edgeLine ((abs_eq zero_le_one).1 he)
  have hμ : ∀ u, a (e, lam * u + μ) = γ u := hμ₀
  obtain ⟨αl, βr, hαA, hBβ, hle, hanti₁, -, hval, ⟨Λ, hΛ, hΛ₀, hΛ₁⟩, -⟩ := hby.bypass
  set s₀ := (αl - μ) * α
  have hs₀ : lam * s₀ + μ = αl := by simp only [s₀, lam]; field_simp; ring
  have hs₁ : lam * (s₀ + 1) + μ = αl + lam := by rw [mul_add, mul_one]; linarith
  have hper : h (a (e, αl + lam)) = h (a (e, αl)) := by
    rw [← hs₁, hμ, B.knot_period, ← hμ s₀, hs₀]
  have heq : βr = αl + lam := hspan.injOn ⟨hBβ.le, by linarith⟩ ⟨by linarith, by linarith⟩
    (hval.symm.trans hper.symm)
  subst heq
  set f := h ∘ γ
  have hfc : Continuous f := hh.continuous.comp B.knot_smooth.continuous
  have hedge : ∀ u, f u = h (a (e, lam * u + μ)) := fun u => congrArg h (hμ u).symm
  have hmaps : ∀ u, u + 1 ∈ Icc ((B₂ - μ) * α) ((A₁ + lam - μ) * α) →
      lam * (u + 1) + μ ∈ Icc B₂ (A₁ + lam) := fun u hu => by
    have e1 : lam * ((B₂ - μ) * α) + μ = B₂ := by simp only [lam]; field_simp; ring
    have e2 : lam * ((A₁ + lam - μ) * α) + μ = A₁ + lam := by simp only [lam]; field_simp; ring
    constructor <;> nlinarith [hu.1, hu.2]
  have hI : s₀ + 1 ∈ Ioo ((B₂ - μ) * α) ((A₁ + lam - μ) * α) := by
    have e1 : s₀ + 1 = (αl + lam - μ) * α := by simp only [s₀, lam]; field_simp; ring
    rw [e1]
    exact ⟨mul_lt_mul_of_pos_right (by linarith) hα, mul_lt_mul_of_pos_right (by linarith) hα⟩
  have hanti : StrictAntiOn f (Icc ((B₂ - μ) * α - 1) ((A₁ + lam - μ) * α - 1)) := by
    intro u hu w hw huw
    have h1 := hspan (hmaps u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (hmaps w ⟨by linarith [hw.1], by linarith [hw.2]⟩) (by nlinarith)
    simp only [hμ, B.knot_period u, B.knot_period w] at h1
    exact h1
  have hN : Icc ((B₂ - μ) * α - 1) ((A₁ + lam - μ) * α - 1) ∈ 𝓝 s₀ :=
    Icc_mem_nhds (by linarith [hI.1]) (by linarith [hI.2])
  have hd : deriv f s₀ ≠ 0 := fun hd0 => by
    obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 hN
    rcases lt_or_gt_of_ne (hmorse s₀ hd0) with hneg | hpos
    · obtain ⟨u, hu, hu1, hu2⟩ := (((isLocalMax_of_deriv_deriv_neg hneg hd0
        hfc.continuousAt).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsLT (show s₀ - ρ < s₀ by linarith))).exists
      exact (hanti (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
        (mem_of_mem_nhds hN) hu2).not_ge hu
    · obtain ⟨u, hu, hu1, hu2⟩ := (((isLocalMin_of_deriv_deriv_pos hpos hd0
        hfc.continuousAt).filter_mono nhdsWithin_le_nhds).and
        (Ioo_mem_nhdsGT (show s₀ < s₀ + ρ by linarith))).exists
      exact (hanti (mem_of_mem_nhds hN)
        (hball (by rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)) hu1
        ).not_ge hu
  have hv : f s₀ = h (a (e, αl)) := by rw [hedge, hs₀]
  have C : IsArcChain h γ α a (h (a (e, αl))) s₀ (fun _ : Unit => s₀) (fun _ => s₀ + 1)
      (fun _ => e) (fun _ => μ) fun _ => Λ :=
    { edge := fun _ => hμ
      arc := fun _ => hΛ
      left := fun _ => by rw [hΛ₀, hs₀]
      right := fun _ => by rw [hΛ₁, hs₁]
      lt := fun _ => by linarith
      window := fun _ => ⟨le_rfl, le_rfl⟩
      order := fun i j hij => absurd (Subsingleton.elim i j) hij
      apart := fun i j hij => absurd (Subsingleton.elim i j) hij
      distinct := fun _ _ _ n hn => by
        rw [hΛ₀, hΛ₁] at hn
        have h0 := congrArg Prod.snd hn
        simp only [Prod.snd_add] at h0
        have h1 : -lam = n := by linarith
        have h2 : (-1 : ℝ) < n := h1 ▸ neg_lt_neg (inv_lt_one_of_one_lt₀
          (Nat.one_lt_cast.2 (by have := B.two_le; omega)))
        have h3 : (n : ℝ) < 0 := h1 ▸ neg_lt_zero.2 hlam
        norm_cast at h2 h3
        omega
      slope := fun _ => ⟨hd, by
        rw [← deriv_comp_add_const, show (fun x => f (x + 1)) = f from
          funext (B.knot_period.comp h)]
        exact hd⟩
      regular := fun _ y hy => hcrit _ (hΛ.abs_fst_le hy) ⟨s₀, hv.trans (hΛ.level y hy).symm⟩ }
  obtain ⟨ρ, hρ, hT⟩ := C.exists_isotopic_into_level o hh B fun u =>
    ⟨(), -⌊u - s₀⌋, by push_cast; constructor <;>
      linarith [Int.floor_le (u - s₀), Int.lt_floor_add_one (u - s₀)]⟩
  refine ⟨_, ⟨s₀, hv⟩, ?_⟩
  filter_upwards [Metric.ball_mem_nhds _ hρ] with t ht
  obtain ⟨T, hT₁, hT₂⟩ := hT (t - h (a (e, αl))) (by rwa [Metric.mem_ball, Real.dist_eq] at ht)
  refine ⟨T, hT₁, ?_⟩
  rintro _ ⟨u, rfl⟩
  show h (T (γ u)) = t
  rw [hT₂, add_sub_cancel]

end Manifold3.SeifertIsotopy.Thin

end
