/-
The degrees of solutions of bounded energy along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.OrbitPeriods
import Canon.Lemmas.SeibergWitten.LargeField.StableField
import Canon.Lemmas.SeibergWitten.VortexLine.NearVortices
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFrame

/-!
# Solutions of bounded energy and closed orbits

Let `l` be a contact form and `v` its Reeb field, in a metric that is flat near all closed orbits of
period less than `L`. A solution of the Seiberg-Witten equations for a large perturbation along `v`,
of energy less than `L`, has degrees along these orbits, and in a suitable gauge it is near the
vortices of these degrees.

## Main results

* `SeibergWitten.VortexLine.exists_degrees`: this statement.
-/

open Complex Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten

namespace VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The return maps of a nondegenerate orbit in normal form. -/
theorem IsFlatBelow.exists_exp_ne_one {v : Y → Fin 3 → ℝ} {L : ℝ} {ι : Type*} {T : ι → LinearTube e}
    (h : IsFlatBelow v L T) (i : ι) : (∃ k : ℝ, (∀ m : ℕ, 0 < m →
      exp (I * k * (T i).period * m) ≠ 1) ∧ ∀ t, (T i).rotation t = k ∧ (T i).shear t = 0) ∨
      ∃ k c : ℝ, 0 < c ∧ exp (2 * I * k * (T i).period) = 1 ∧
        ∀ t, (T i).rotation t = k ∧ (T i).shear t = c * exp (2 * I * k * t) := by
  refine (h.normalForm i).imp_left fun ⟨k, hk⟩ => ⟨k, fun m hm h1 => ?_, hk⟩
  have h2 := congrFun (h.isNondegenerate i m hm (fun t => exp (I * k * t)) (fun t => ?_)
    fun t => ?_) 0
  · simp at h2
  · have h3 : HasDerivAt (fun t : ℝ => I * k * t) (I * k) t := by
      simpa using (hasDerivAt_id t).ofReal_comp.const_mul (I * k)
    convert h3.cexp using 1
    rw [(hk t).1, (hk t).2, flow, zero_mul, add_zero, mul_comm]
  · have h3 : I * k * ((t + m * (T i).period : ℝ) : ℂ) = I * k * t + I * k * (T i).period * m := by
      push_cast
      ring
    rw [h3, exp_add, h1, mul_one]

end VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b l W : Y → Fin 3 → ℝ} [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y]

/-- **The energy bounds the mass.** -/
theorem LargeField.exists_integral_le (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (hl : Continuous l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hW : Continuous W) (E : ℝ) : ∃ C, ∀ r, C ≤ r → ∀ x, IsPath he u v b r (fun _ => x) →
      ∫ y, l y ⬝ᵥ (W y - starCurvature he u x.1 y) ∂frameVolume e ≤ E →
        ∫ y, r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) ∂frameVolume e ≤ C := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨C, hC, h⟩ := exists_le_dotProduct_curvature hdir hn hv hv1 hb hl hlv hW
    (δ := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨max C (2 * (E + C * (frameVolume e).real univ)), fun r hr x hx hE => ?_⟩
  have hi {f : Y → ℝ} (hf : Continuous f) : Integrable f (frameVolume e) :=
    hf.integrable_of_hasCompactSupport (.of_compactSpace f)
  have h1 : Continuous fun y => l y ⬝ᵥ (W y - starCurvature he u x.1 y) := by
    have h1 (k : Fin 3) : Continuous fun y => starCurvature he u x.1 y k :=
      (contMDiff_starCurvature_family (he := he) hdir hx.smooth k).continuous.comp
        (Continuous.prodMk_right (0 : ℝ))
    exact continuous_finsetSum _ fun k _ => ((continuous_apply k).comp hl).mul
      (((continuous_apply k).comp hW).sub (h1 k))
  have h2 : Continuous fun y => r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) :=
    continuous_const.mul (continuous_const.sub (((isSmoothFunctionFamily_alphaPath hdir hv
      hx.smooth).contMDiff 0).continuous.norm.pow 2))
  refine (integral_mono (hi h2) (((hi h1).add (integrable_const C)).const_mul 2) fun y => ?_).trans
    (le_trans ?_ (le_max_right _ _))
  · have h3 := h r ((le_max_left _ _).trans hr) x hx y
    have h4 := le_max_right 0 (r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2))
    simp only [Pi.add_apply]
    linarith
  · rw [integral_const_mul, integral_add' (hi h1) (integrable_const C), integral_const, smul_eq_mul]
    linarith

namespace VortexLine

variable [T2Space Y] {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- **The degrees of a solution.** -/
theorem exists_degrees {κ E L : ℝ} {g : ℕ → ℂ → ℝ} (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hcurl : ∀ y k, frameCurl he (fun i y => l y i) k y = v y k)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    (hT : ∀ i, (T i).IsAdapted he u v b) (hL : IsFlatBelow v L T) (hE : E < L) :
    ∃ N : ℕ, ∀ δ > 0, ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ x, IsPath he u v b (2 * κ * ρ ^ 2) (fun _ => x) →
      energy he u l W x ≤ E → ∃ d : ι → ℕ, (∀ i, d i ≤ N ∧ ((T i).shear ≠ 0 → d i ≤ 1)) ∧
        HasVortexNorm T g d δ ρ (alphaPath he u v (fun _ => x) 0) ∧
        (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 4)) →
          1 - δ ≤ ‖alphaPath he u v (fun _ => x) 0 y‖) ∧
        (∀ i, ∃ w : ℝ → ℂ, SmoothEulerStructure.HasTurns w (d i) ∧ ∀ t : ℝ,
          alphaPath he u v (fun _ => x) 0 (T i (0, (T i).radius / 2 * exp (2 * Real.pi * t * I))) =
            orbitSpinor (w t)) ∧
        ∀ x₀, IsVacuum he u v (⋃ i, (T i).orbit) x₀ →
          (∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius →
            x₀.2 (T i p) = orbitSpinor ((p.2 / ‖p.2‖) ^ d i)) →
          ∃ γ ∈ gaugeGroup Y, IsNear T κ (fun i => realConnection (g (d i)))
            (fun i z => z ^ d i * Real.exp (g (d i) z)) x₀ δ ρ
            (gaugeField he u γ (x.1, √(2 * κ * ρ ^ 2) • x.2)) := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : Y) : direction he u y ⬝ᵥ direction he u y = 1 := by
    have h1 := direction_sq_add_sq_add_sq he u (hu0 y)
    simpa [dotProduct, Fin.sum_univ_three, sq] using h1
  have hR (i : ι) := (T i).radius_pos
  -- the mass is bounded
  have hdiv (y : Y) :
      ∑ i, (frameDeriv e i (fun y => v y i) y + frameDivergence he i y * v y i) = 0 := by
    have h1 := hv.codifferential_eq_zero y
    simpa only [FrameHodge.codifferential, neg_eq_zero] using h1
  have hWc : Continuous W := by
    obtain ⟨W', hW', h1⟩ := exists_vacuumCurvature (he := he) hdir hn hv.smooth hv.dotProduct_self
      hdiv
    have h2 : W = W' := funext fun y => by
      obtain ⟨U, hU, hy, x, hx⟩ := exists_isVacuum (he := he) hdir hn hv.smooth hv.dotProduct_self
        hdiv y
      rw [← hW U hU x hx y hy, h1 U hU x hx y hy]
    exact h2 ▸ hW'.continuous
  obtain ⟨C, hC⟩ := exists_integral_le hdir hn hv.smooth hv.dotProduct_self hb hl.continuous hlv hWc
    (4 * Real.pi * E)
  obtain ⟨K, hK⟩ := exists_forall_notMem_le hdir hn hv.smooth hv.dotProduct_self hb hl hlv hcurl hW
    E
  obtain ⟨N, η, hη, h⟩ := exists_forall_isNear hT hL.disjoint hL.exists_exp_ne_one hκ hg hdir hn
    hv.smooth hv.dotProduct_self hb K C
  obtain ⟨r₀, hr₀⟩ := hK (⋃ i, (T i).image (η i)) (isOpen_iUnion fun i =>
    (T i).isOpen_image he (by linarith [(hη i).2, hR i])) fun γ hγ τ hτ hγτ => by
      obtain ⟨i, t, h1⟩ := hL.exists_eq γ hγ τ ⟨hτ.1, hτ.2.trans_lt hE⟩ hγτ
      exact mem_iUnion.2 ⟨i, (t, 0), by simpa using (hη i).1, h1.symm⟩
  refine ⟨N, fun δ hδ => ?_⟩
  obtain ⟨ρ₀, hρ₀⟩ := h δ hδ
  refine ⟨max (max ρ₀ 1) (max (C / (2 * κ)) (r₀ / (2 * κ))), fun ρ hρ x hx hxE => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ0, hρ1⟩, hρ2, hρ3⟩ := hρ
  have hρr : 2 * κ * ρ ≤ 2 * κ * ρ ^ 2 :=
    mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
  rw [div_le_iff₀' (by positivity)] at hρ2 hρ3
  have hxE' : ∫ y, l y ⬝ᵥ (W y - starCurvature he u x.1 y) ∂frameVolume e ≤ 4 * Real.pi * E := by
    rwa [energy, inv_mul_le_iff₀ (by positivity)] at hxE
  obtain ⟨d, h1, h2, h3, h4, h5⟩ := hρ₀ ρ _ hρ0 rfl x hx (hC _ (hρ2.trans hρr) x hx hxE')
    fun y hy => hr₀ _ (hρ3.trans hρr) x hx hxE' y (by simpa using hy)
  refine ⟨d, h1, h2, fun y hy => h3 y fun i hi => hy i ?_, fun i => ?_, h5⟩
  · obtain ⟨p, hp : ‖p.2‖ < η i, h6⟩ := hi
    exact ⟨p, show ‖p.2‖ < (T i).radius / 4 by linarith [(hη i).2, hR i], h6⟩
  · simpa using h4 i ((T i).radius / 2) ⟨by linarith [(hη i).2, hR i], by linarith [hR i]⟩

end VortexLine

end SeibergWitten
