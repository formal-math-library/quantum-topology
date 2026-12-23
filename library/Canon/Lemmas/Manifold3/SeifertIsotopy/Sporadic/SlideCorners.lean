/-
The passes of the knot at the ends of arc charts.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Sporadic.SlideData
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.Replace

/-!
# Ends of charts on the knot

An end of a chart along an arc moves on an edge of the band with the height, so along one pass of
the knot, which it parametrises by the height. At a corner of a slide the ends of the charts of the
two arcs are one such parameter, seen across the seam.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsArcChart.exists_endParam`
* `Manifold3.SeifertIsotopy.Thin.eventually_endParam_eq`
* `Manifold3.SeifertIsotopy.Thin.eq_seam_of_corner`
* `Manifold3.SeifertIsotopy.Thin.IsSlideArcs.gap_slopes`
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {h : M → ℝ} {t ε lam : ℝ} {C : ℝ × ℝ → ℝ × ℝ}

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **An end of a chart runs along a pass of the knot**, with the height as parameter, in the
direction in which the height changes at the level. -/
theorem IsArcChart.exists_endParam (hC : IsArcChart (h ∘ a) t C ε) (hf : ContDiff ℝ ∞ (h ∘ γ))
    (hlam : lam ≠ 0) {z e μ A : ℝ} (hz : z = -1 ∨ z = 1)
    (hedge : ∀ u, a (e, lam * u + μ) = γ u) (h0 : C (z, 0) = (e, lam * A + μ)) :
    ∃ κ : ℝ → ℝ, ContDiff ℝ ∞ κ ∧ κ 0 = A ∧ (∀ τ, C (z, τ) = (e, lam * κ τ + μ)) ∧
      (∀ τ, |τ| ≤ ε → h (γ (κ τ)) = t + τ) ∧
      ∀ τ ∈ Ioo (-ε) ε, 0 < deriv (h ∘ γ) A * deriv κ τ := by
  set κ : ℝ → ℝ := fun τ => ((C (z, τ)).2 - μ) / lam
  have hκ : ContDiff ℝ ∞ κ :=
    (((contDiff_snd.comp (hC.smooth.comp (contDiff_const.prodMk contDiff_id)))).sub
      contDiff_const).div_const _
  have hκ0 : κ 0 = A := by
    simp only [κ, h0]
    field_simp
    ring
  have hCκ : ∀ τ, C (z, τ) = (e, lam * κ τ + μ) := fun τ => Prod.ext
    (by rw [hC.fst_end z τ hz, h0]) (by simp only [κ]; field_simp; ring)
  have hzI : z ∈ Icc (-1 : ℝ) 1 := by rcases hz with rfl | rfl <;> norm_num
  have hlev : ∀ τ, |τ| ≤ ε → h (γ (κ τ)) = t + τ := fun τ hτ => by
    rw [← hedge (κ τ), ← hCκ]
    exact hC.height z hzI τ hτ
  have hprod : ∀ τ ∈ Ioo (-ε) ε, deriv (h ∘ γ) (κ τ) * deriv κ τ = 1 := fun τ hτ => by
    have hd := ((hf.differentiable (by simp) (κ τ)).hasDerivAt).comp τ
      (hκ.differentiable (by simp) τ).hasDerivAt
    have hev : ((h ∘ γ) ∘ κ) =ᶠ[𝓝 τ] fun r => t + r :=
      eventually_of_mem (Ioo_mem_nhds hτ.1 hτ.2) fun r hr =>
        hlev r (abs_le.2 ⟨hr.1.le, hr.2.le⟩)
    exact hd.unique (((hasDerivAt_id' τ).const_add t).congr_of_eventuallyEq hev)
  refine ⟨κ, hκ, hκ0, hCκ, hlev, fun τ hτ => ?_⟩
  have hne : ∀ r ∈ Ioo (-ε) ε, deriv (h ∘ γ) A * deriv κ r ≠ 0 := fun r hr => by
    have h1 := hprod r hr
    have h2 := hprod 0 ⟨by linarith [hC.pos], hC.pos⟩
    rw [hκ0] at h2
    exact mul_ne_zero (left_ne_zero_of_mul (h2.trans_ne one_ne_zero))
      (right_ne_zero_of_mul (h1.trans_ne one_ne_zero))
  have h00 : (0 : ℝ) ∈ Ioo (-ε) ε := ⟨by linarith [hC.pos], hC.pos⟩
  by_contra hneg
  obtain ⟨r, hr, hr0⟩ := isPreconnected_Ioo.intermediate_value hτ h00
    (continuous_const.mul (hκ.continuous_deriv (by simp))).continuousOn
    (show (0 : ℝ) ∈ Icc _ _ from ⟨(lt_of_le_of_ne (not_lt.1 hneg) (hne τ hτ)).le, by
      have := hprod 0 h00
      rw [hκ0] at this
      simp only [Pi.mul_apply, this, zero_le_one]⟩)
  exact hne r hr hr0

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- Near the level the parameter is the inverse of the height along the knot. -/
theorem eventually_endParam_eq {A : ℝ} {κ : ℝ → ℝ} (hf : ContDiff ℝ ∞ (h ∘ γ))
    (hd : deriv (h ∘ γ) A ≠ 0) (hκ : ContinuousAt κ 0) (hκ0 : κ 0 = A) (hA : h (γ A) = t)
    (hlev : ∀ᶠ τ in 𝓝 0, h (γ (κ τ)) = t + τ) : ∀ᶠ u in 𝓝 A, κ (h (γ u) - t) = u := by
  have hstrict := hf.contDiffAt.hasStrictDerivAt (x := A) (by simp)
  set e := hstrict.hasStrictFDerivAt_equiv hd |>.toOpenPartialHomeomorph (h ∘ γ)
  have hA' : A ∈ e.source := (hstrict.hasStrictFDerivAt_equiv hd).mem_toOpenPartialHomeomorph_source
  have hlim : Tendsto (fun u => h (γ u) - t) (𝓝 A) (𝓝 0) := by
    have := (hf.continuous.tendsto A).sub_const t
    rwa [show (h ∘ γ) A = t from hA, sub_self] at this
  have hlim' : Tendsto (fun u => κ (h (γ u) - t)) (𝓝 A) (𝓝 A) := by
    have := hκ.tendsto.comp hlim
    rwa [hκ0] at this
  filter_upwards [hlim.eventually hlev, e.open_source.mem_nhds hA',
    hlim'.eventually (e.open_source.mem_nhds hA')] with u h1 h2 h3
  refine e.injOn h3 h2 ?_
  show h (γ (κ (h (γ u) - t))) = h (γ u)
  rw [h1]
  ring

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] in
/-- **Across the seam.** Two parameters of one pass on the two edges at a corner differ by the
shift. -/
theorem eq_seam_of_corner {δ : ℝ} {f f' : ℝ → ℝ} (hlam : lam ≠ 0) (hf : ContinuousOn f (Icc (-ε) ε))
    (hf' : ContinuousOn f' (Icc (-ε) ε)) (h0 : f 0 + δ = f' 0)
    (hk : ∀ τ ∈ Icc (-ε) ε, ∃ k : ℤ, f τ + δ = f' τ + lam * k) {τ : ℝ} (hτ : τ ∈ Icc (-ε) ε) :
    f τ + δ = f' τ := by
  set g : ℝ → ℝ := fun r => (f r + δ - f' r) / lam
  have hg : ∀ r ∈ Icc (-ε) ε, g r ∈ range ((↑) : ℤ → ℝ) := fun r hr => by
    obtain ⟨k, hk⟩ := hk r hr
    exact ⟨k, by simp only [g, hk]; field_simp; ring⟩
  have h0ε : (0 : ℝ) ∈ Icc (-ε) ε := by
    constructor <;> linarith [hτ.1, hτ.2]
  by_contra hne
  have hgτ : g τ ≠ 0 := div_ne_zero (sub_ne_zero.2 hne) hlam
  have hg0 : g 0 = 0 := by simp [g, h0]
  obtain ⟨k, hkτ⟩ := hg τ hτ
  have hk0 : k ≠ 0 := fun h => hgτ (by rw [← hkτ, h, Int.cast_zero])
  have hgc : ContinuousOn g (uIcc 0 τ) :=
    (((hf.add continuousOn_const).sub hf').div_const _).mono (uIcc_subset_Icc h0ε hτ)
  obtain ⟨r, hr, hr'⟩ := intermediate_value_uIcc hgc
    (show ((k : ℝ) / |(k : ℝ)| / 2) ∈ uIcc (g 0) (g τ) by
      rw [hg0, ← hkτ, mem_uIcc]
      rcases lt_or_gt_of_ne hk0 with hlt | hgt
      · right
        have : (k : ℝ) ≤ -1 := by exact_mod_cast (show k ≤ -1 by omega)
        rw [abs_of_neg (by linarith), div_neg, div_self (by linarith)]
        constructor <;> linarith
      · left
        have : (1 : ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
        rw [abs_of_pos (by linarith), div_self (by linarith)]
        constructor <;> linarith)
  obtain ⟨j, hj⟩ := hg r (uIcc_subset_Icc h0ε hτ hr)
  rw [hr'] at hj
  rcases lt_or_gt_of_ne hk0 with hlt | hgt
  · rw [abs_of_neg (by exact_mod_cast hlt), div_neg, div_self (by exact_mod_cast hk0)] at hj
    have : (2 * j : ℝ) = ((-1 : ℤ) : ℝ) := by push_cast; linarith
    have := (Int.cast_inj (α := ℝ)).1 (by exact_mod_cast this : ((2 * j : ℤ) : ℝ) = ((-1 : ℤ) : ℝ))
    omega
  · rw [abs_of_pos (by exact_mod_cast hgt), div_self (by exact_mod_cast hk0)] at hj
    have : (2 * j : ℝ) = ((1 : ℤ) : ℝ) := by push_cast; linarith
    have := (Int.cast_inj (α := ℝ)).1 (by exact_mod_cast this : ((2 * j : ℤ) : ℝ) = ((1 : ℤ) : ℝ))
    omega

/-- **The knot falls into the segment of a slide and rises out of it.** -/
theorem IsSlideArcs.gap_slopes {δ pA pB p₀ q₀ : ℝ} {wA wl wB : ℝ → ℝ × ℝ} (B : IsBandMap γ α a)
    (H : IsSlideArcs h a lam t δ pA pB p₀ q₀ wA wl wB) (hreg : IsRegularLevel (h ∘ a) t) :
    h (γ (α * pA)) = t ∧ h (γ (α * pB)) = t ∧
      (∀ u ∈ Ioo (α * pA : ℝ) (α * pB), h (γ u) < t) ∧
      deriv (h ∘ γ) (α * pA) < 0 ∧ 0 < deriv (h ∘ γ) (α * pB) := by
  have hα : (0 : ℝ) < α := Nat.cast_pos.2 (by have := B.two_le; omega)
  have hl : ∀ θ, h (γ (α * θ)) = h (a (-1, θ)) := fun θ => by rw [B.left_edge]
  have hA : h (γ (α * pA)) = t := by
    rw [hl, ← H.first_left]; exact H.first.level (-1) (by norm_num)
  have hB : h (γ (α * pB)) = t := by
    rw [hl, ← H.second_left]; exact H.second.level (-1) (by norm_num)
  have hin : ∀ u ∈ Ioo (α * pA : ℝ) (α * pB), h (γ u) < t := fun u hu => by
    rw [show u = α * (u / α) by field_simp, hl]
    exact H.below _ ⟨by rw [lt_div_iff₀ hα]; linarith [hu.1],
      by rw [div_lt_iff₀ hα]; linarith [hu.2]⟩
  have hfe : (h ∘ γ) = fun u => h (a (-1, (α : ℝ)⁻¹ * u)) := funext fun u => by
    rw [comp_apply, B.left_edge]
    congr 2
    field_simp
  have hd : ∀ u, HasDerivAt (h ∘ γ) ((α : ℝ)⁻¹ * fderiv ℝ (h ∘ a) (-1, (α : ℝ)⁻¹ * u) (0, 1)) u :=
    fun u => by
    have h1 : HasDerivAt (fun u : ℝ => ((-1 : ℝ), (α : ℝ)⁻¹ * u)) ((α : ℝ)⁻¹ • ((0 : ℝ), (1 : ℝ))) u :=
      ((hasDerivAt_const u (-1 : ℝ)).prodMk ((hasDerivAt_id u).const_mul (α : ℝ)⁻¹)).congr_deriv
        (by simp)
    have h2 := (hreg.smooth.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u h1
    rw [map_smul, smul_eq_mul] at h2
    rw [hfe]
    exact h2
  have hne : ∀ θ, h (a (-1, θ)) = t → deriv (h ∘ γ) (α * θ) ≠ 0 := fun θ hθ => by
    rw [(hd _).deriv, inv_mul_cancel_left₀ hα.ne']
    exact mul_ne_zero (inv_ne_zero hα.ne') (hreg.edge _ (by simp) hθ)
  have hAB : (α : ℝ) * pA < α * pB := mul_lt_mul_of_pos_left H.gap_lt hα
  refine ⟨hA, hB, hin, lt_of_le_of_ne ?_ (hne pA (hl pA ▸ hA)),
    lt_of_le_of_ne ?_ (hne pB (hl pB ▸ hB)).symm⟩
  · refine le_of_tendsto (hd _).differentiableAt.hasDerivAt.tendsto_slope_zero_right ?_
    filter_upwards [Ioo_mem_nhdsGT (sub_pos.2 hAB)] with s hs
    rw [smul_eq_mul, comp_apply, comp_apply, hA]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.2 hs.1.le)
      (sub_nonpos.2 (hin _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).le)
  · refine ge_of_tendsto (hd _).differentiableAt.hasDerivAt.tendsto_slope_zero_left ?_
    filter_upwards [Ioo_mem_nhdsLT (sub_neg.2 hAB)] with s hs
    rw [smul_eq_mul, comp_apply, comp_apply, hB]
    exact mul_nonneg_of_nonpos_of_nonpos (inv_nonpos.2 hs.2.le)
      (sub_nonpos.2 (hin _ ⟨by linarith [hs.1], by linarith [hs.2]⟩).le)

end Manifold3.SeifertIsotopy.Thin
