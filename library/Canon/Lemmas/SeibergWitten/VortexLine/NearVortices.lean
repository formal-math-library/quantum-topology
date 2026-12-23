/-
Solutions with a large perturbation are near vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.GaugeDistance
import Canon.Lemmas.SeibergWitten.LargeField.Vacuum
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexLine.GaugeGluing
import Canon.Lemmas.SeibergWitten.VortexLine.TubeVortex
import Canon.Lemmas.SeibergWitten.VortexLine.VortexNorm

/-!
# Solutions near vortices

Let a solution of the Seiberg-Witten equations with a large perturbation along a unit field have no
zeros off tubes about nondegenerate closed orbits. Then it has a degree in each tube, and in a
suitable gauge it is near the vortices of these degrees and near a vacuum elsewhere.

## Main results

* `SeibergWitten.VortexLine.exists_forall_isNear`: this statement.
-/

open Complex Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open SeibergWitten.LargeField SeibergWitten.PlaneVortex SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ}

/-- The length of a vortex near infinity. -/
theorem IsRadialVortex.exists_abs_sub_one_le (hκ : 0 < κ) {d : ℕ} {g : ℂ → ℝ}
    (h : IsRadialVortex κ d g) {ε : ℝ} (hε : 0 < ε) :
    ∃ R : ℝ, ∀ z, R ≤ ‖z‖ → |‖z‖ ^ d * Real.exp (g z) - 1| ≤ ε := by
  have h1 := (Metric.tendsto_nhds.1 (h.isVortex.tendsto_norm hκ) ε hε)
  obtain ⟨R, hR⟩ := (Filter.hasBasis_cocompact.eventually_iff.1 h1)
  obtain ⟨r, hr⟩ := hR.1.isBounded.subset_ball 0
  refine ⟨r, fun z hz => ?_⟩
  have h2 := hR.2 (x := z) fun h3 => (mem_ball_zero_iff.1 (hr h3)).not_ge hz
  rw [norm_mul, norm_pow, norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Real.dist_eq] at h2
  exact h2.le

variable [T2Space Y] {ι : Type*} [Finite ι] {T : ι → LinearTube e}

/-- **Solutions with given degrees** are near vortices of these degrees, in a suitable gauge. -/
theorem exists_isNear (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) {d : ι → ℕ} {g : ℕ → ℂ → ℝ} (hg : ∀ d, IsRadialVortex κ d (g d))
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) {K δ : ℝ}
    (hK : 0 ≤ K) (hδ : 0 < δ) : ∃ ε ρ₀ : ℝ, 0 < ε ∧ ∀ ρ r : ℝ, ρ₀ ≤ ρ → r = 2 * κ * ρ ^ 2 → ∀ x,
      IsBoundedSolution he u v b K r x →
      HasVortexNorm T g d ε ρ (alphaPath he u v (fun _ => x) 0) →
      (∀ y, (∀ i, y ∉ (T i).image ((T i).radius / 5)) →
        1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ K / r) →
      ∀ x₀, IsVacuum he u v (⋃ i, (T i).orbit) x₀ →
        (∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius →
          x₀.2 (T i p) = orbitSpinor ((p.2 / ‖p.2‖) ^ d i)) →
        ∃ γ ∈ gaugeGroup Y, IsNear T κ (fun i => realConnection (g (d i)))
          (fun i z => z ^ d i * Real.exp (g (d i) z)) x₀ δ ρ
            (gaugeField he u γ (x.1, √r • x.2)) := by
  have hR (i : ι) := (T i).radius_pos
  choose ε ρ₀ hε hc using fun i => (hT i).exists_forall_gauge hκ (hg (d i)).contDiff
    (hg (d i)).isVortex hdir K
    (η := (T i).radius / 5) (by linarith [hR i]) (by linarith [hR i]) hδ
  obtain ⟨ε', hε', hεi⟩ : ∃ ε', 0 < ε' ∧ ∀ i, ε' ≤ ε i := by
    have h1 : ∀ᶠ ε' in 𝓝[>] (0 : ℝ), 0 < ε' ∧ ∀ i, ε' ≤ ε i :=
      Filter.Eventually.and self_mem_nhdsWithin (Filter.eventually_all.2 fun i =>
        Filter.mem_of_superset (Ioc_mem_nhdsGT (hε i)) fun _ h => h.2)
    exact h1.exists
  obtain ⟨ρ₁, hρ₁⟩ := Filter.eventually_atTop.1
    (Filter.eventually_all.2 fun i => Filter.eventually_ge_atTop (ρ₀ i))
  refine ⟨ε', max (max 1 ρ₁) (max (36 * (K + 1) / δ) ((K + 1) / κ)), hε',
    fun ρ r hρ hr x hx hxα hxU x₀ hx₀ hx₀' => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ := hρ
  have hρ0 : 0 < ρ := by linarith
  have hr0 : 0 < r := by rw [hr]; positivity
  set α := alphaPath he u v (fun _ => x) 0 with hαd
  set S := ⋃ i, (T i).orbit
  have hα : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ α :=
    (isSmoothFunctionFamily_alphaPath hdir hv hx.isPath.smooth).contMDiff 0
  have hrK : 2 * (K + 1) ≤ r := by
    rw [div_le_iff₀ hκ] at hρ4
    rw [hr]
    nlinarith [mul_le_mul_of_nonneg_left hρ1 (by positivity : 0 ≤ κ * ρ)]
  have hKr : K / r ≤ 1 / 2 := by
    rw [div_le_iff₀ hr0]
    linarith
  have hα1 (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 5)) : 1 / 2 ≤ ‖α y‖ := by
    have h1 : 1 - ‖α y‖ ^ 2 ≤ K / r := hxU y hy
    exact abs_le_of_sq_le_sq' (by linarith) (norm_nonneg _) |>.2
  have hS : IsClosed S := by
    refine isClosed_iUnion_of_finite fun i => ?_
    have h1 := LinearTube.isClosed_image (T := T i) (d := 0) (hR i)
    simpa only [norm_le_zero_iff, LinearTube.orbit] using h1
  choose c hc1 hc2 hc3 hc4 hc5 using fun i => hc i ρ r (hρ₁ ρ hρ2 i) hr x hx
    fun p hp => (hxα i p (by linarith [hR i])).trans (hεi i)
  have hyS (y : Y) (hy : ∀ i, y ∉ (T i).image ((T i).radius / 5)) : y ∉ S ∧ α y ≠ 0 := by
    refine ⟨fun h1 => ?_, norm_pos_iff.1 (one_half_pos.trans_le (hα1 y hy))⟩
    obtain ⟨i, p, hp : p.2 = 0, h1⟩ := mem_iUnion.1 h1
    exact hy i ⟨p, show ‖p.2‖ < _ by rw [hp, norm_zero]; linarith [hR i], h1⟩
  obtain ⟨γ, hγ, hγc, hγα⟩ := exists_mem_gaugeGroup (he := he) (v := v) (φ := x₀.2) (S := S)
    (η := fun i => (T i).radius / 5) hd hdir hn hα
    (fun y => imQ_mul_alphaPart (hv1 y) (hn y))
    (fun y hy => hx₀.contMDiffOn_spinor.contMDiffAt (hS.isOpen_compl.mem_nhds hy))
    (fun y hy => ⟨hx₀.imQ_mul y hy, hx₀.norm_eq_one y hy⟩)
    (fun i => ⟨by linarith [hR i], by linarith [hR i]⟩) hyS hc1 hc2 hc3 fun i p hp hp' => by
      rw [hx₀' i p (norm_pos_iff.1 (by linarith [hR i])) (by linarith [hR i])]
      exact hc4 i p hp hp'
  have hu (y : Y) : u y ≠ 0 := fun h => by simpa [direction, h] using hn y
  have hsm : IsSmoothField (x.1, √r • x.2) :=
    ⟨(isPath_const_iff.1 hx.isPath).1.1,
      (√r • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp (isPath_const_iff.1 hx.isPath).1.2⟩
  refine ⟨γ, hγ, isSmoothField_gaugeField (he := he) hdir hγ hsm, fun i p hp =>
    hc5 i γ hγ (hγc i) p (by linarith [hR i]), fun y hy => ?_⟩
  have hev : ∀ᶠ y' in 𝓝 y, ∀ i, y' ∉ (T i).image ((T i).radius / 5) := by
    refine Filter.eventually_all.2 fun i => ?_
    have h1 := (LinearTube.isClosed_image (T := T i) (d := (T i).radius / 5)
      (by linarith [hR i])).isOpen_compl.mem_nhds (x := y) fun ⟨p, (hp : ‖p.2‖ ≤ _), h⟩ =>
        hy i ⟨p, show ‖p.2‖ < (T i).radius / 4 by linarith [hR i], h⟩
    filter_upwards [h1] with y' hy' ⟨p, hp, h⟩ using hy' ⟨p, (show ‖p.2‖ < _ from hp).le, h⟩
  have hy0 := hev.self_of_nhds
  obtain ⟨h1, h2⟩ := hyS y hy0
  have h3 := norm_mul_norm_gaugeField_sub_le (he := he) (φ := x₀.2) hdir hn hv hx.isPath hγ h2
    (hev.mono fun y' hy' => hγα y' hy') ((hx₀.contMDiffOn_spinor.contMDiffAt
      (hS.isOpen_compl.mem_nhds h1)).mdifferentiableAt (by simp)) (hx₀.dirac_eq_zero y h1)
  have h4 : 1 - ‖α y‖ ^ 2 ≤ K / r := hxU y hy0
  have h5 : K * (1 - ‖α y‖ ^ 2 + K / r) ≤ (2 * K) ^ 2 / r := by
    have h6 : K * (1 - ‖α y‖ ^ 2 + K / r) ≤ K * (2 * (K / r)) :=
      mul_le_mul_of_nonneg_left (by linarith) hK
    have h7 : K * (2 * (K / r)) = 2 * K ^ 2 / r := by ring
    have h8 : 2 * K ^ 2 / r ≤ (2 * K) ^ 2 / r :=
      div_le_div_of_nonneg_right (by nlinarith [sq_nonneg K]) hr0.le
    linarith
  constructor
  · have h6 : gradientNorm he u (fun _ => x.1) (alphaPath he u v fun _ => x) 0 y ≤ 2 * K := by
      refine abs_le_of_sq_le_sq' ((hx.gradientNorm_alpha_sq_le y).trans ?_) (by positivity) |>.2
      have h7 := mul_le_mul_of_nonneg_left h5 hr0.le
      rw [mul_div_cancel₀ _ hr0.ne'] at h7
      linarith
    have h7 := hx.gradientNorm_beta_le y
    have h8 := mul_le_mul_of_nonneg_right (hα1 y hy0)
      (norm_nonneg ((gaugeField he u γ x).1 y - x₀.1 y))
    rw [div_le_iff₀ hδ] at hρ3
    change ‖(gaugeField he u γ x).1 y - x₀.1 y‖ ≤ δ * ρ
    linarith
  · have h6 : gaugeField he u γ (x.1, √r • x.2) = (_, fun y =>
        spinorSMul (direction he u y) (γ y) (√r • x.2 y)) := rfl
    have h7 : x.2 y = α y + betaPath he u v (fun _ => x) 0 y :=
      (alphaPath_add_betaPath (z := fun _ => x) 0 y).symm
    have hr1 : √r = ρ * √(2 * κ) := by
      rw [hr, Real.sqrt_mul' _ (sq_nonneg ρ), Real.sqrt_sq hρ0.le, mul_comm]
    have h8 : spinorSMul (direction he u y) (γ y) (√r • x.2 y) - √r • x₀.2 y =
        √r • ((‖α y‖ - 1) • x₀.2 y +
          spinorSMul (direction he u y) (γ y) (betaPath he u v (fun _ => x) 0 y)) := by
      rw [spinorSMul_smul, h7, spinorSMul_add, hγα y hy0]
      module
    have h9 : ‖betaPath he u v (fun _ => x) 0 y‖ ≤ 2 * K / r := by
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      have h10 := (hx.norm_beta_sq_le y).trans h5
      rw [div_pow, le_div_iff₀ (by positivity)]
      rw [le_div_iff₀ hr0] at h10
      linarith
    have h10 : |‖α y‖ - 1| ≤ K / r := by
      have h11 := hx.norm_alpha_sq_le y
      have h12 := norm_nonneg (α y)
      rw [abs_le]
      constructor <;> nlinarith
    have h11 : √r * (3 * K / r) ≤ 3 * K := by
      have h12 : √r ≤ r := Real.sqrt_le_iff.2 ⟨hr0.le, by nlinarith⟩
      calc √r * (3 * K / r) ≤ r * (3 * K / r) := by gcongr
        _ = 3 * K := mul_div_cancel₀ _ hr0.ne'
    rw [h6, ← hr1, h8, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    have h12 := norm_add_le ((‖α y‖ - 1) • x₀.2 y)
      (spinorSMul (direction he u y) (γ y) (betaPath he u v (fun _ => x) 0 y))
    rw [norm_smul, hx₀.norm_eq_one y h1, mul_one, Real.norm_eq_abs,
      norm_spinorSMul (direction_sq_add_sq_add_sq he u (hu y)) (hγ.2 y)] at h12
    have h13 := mul_le_mul_of_nonneg_left (h12.trans (add_le_add h10 h9)) (Real.sqrt_nonneg r)
    have h14 : K / r + 2 * K / r = 3 * K / r := by ring
    rw [h14] at h13
    rw [div_le_iff₀ hδ] at hρ3
    linarith

variable [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- **Solutions without zeros off small tubes** about nondegenerate closed orbits are near vortices
along these orbits. -/
theorem exists_forall_isNear (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hν : ∀ i, (∃ k : ℝ, (∀ m : ℕ, 0 < m → exp (I * k * (T i).period * m) ≠ 1) ∧
      ∀ t, (T i).rotation t = k ∧ (T i).shear t = 0) ∨ ∃ k c : ℝ, 0 < c ∧
        exp (2 * I * k * (T i).period) = 1 ∧
        ∀ t, (T i).rotation t = k ∧ (T i).shear t = c * exp (2 * I * k * t))
    (hκ : 0 < κ) {g : ℕ → ℂ → ℝ} (hg : ∀ d, IsRadialVortex κ d (g d))
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (K E : ℝ) :
    ∃ (N : ℕ) (η : ι → ℝ), (∀ i, η i ∈ Ioc 0 ((T i).radius / 5)) ∧ ∀ δ, 0 < δ → ∃ ρ₀,
      ∀ ρ r : ℝ, ρ₀ ≤ ρ → r = 2 * κ * ρ ^ 2 → ∀ x, IsPath he u v b r (fun _ => x) →
      ∫ y, r * (1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2) ∂frameVolume e ≤ E →
      (∀ y, (∀ i, y ∉ (T i).image (η i)) →
        1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ K / r) →
      ∃ d : ι → ℕ, (∀ i, d i ≤ N ∧ ((T i).shear ≠ 0 → d i ≤ 1)) ∧
        HasVortexNorm T g d δ ρ (alphaPath he u v (fun _ => x) 0) ∧
        (∀ y, (∀ i, y ∉ (T i).image (η i)) →
          1 - δ ≤ ‖alphaPath he u v (fun _ => x) 0 y‖) ∧
        (∀ i, ∀ s ∈ Ico (η i) (T i).radius, ∃ w, SmoothEulerStructure.HasTurns w (d i) ∧
          ∀ t : ℝ, alphaPath he u v (fun _ => x) 0 (T i (0, s * exp (2 * Real.pi * t * I))) =
            orbitSpinor (w t)) ∧
        ∀ x₀, IsVacuum he u v (⋃ i, (T i).orbit) x₀ →
          (∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius →
            x₀.2 (T i p) = orbitSpinor ((p.2 / ‖p.2‖) ^ d i)) →
          ∃ γ ∈ gaugeGroup Y, IsNear T κ (fun i => realConnection (g (d i)))
            (fun i z => z ^ d i * Real.exp (g (d i) z)) x₀ δ ρ
              (gaugeField he u γ (x.1, √r • x.2)) := by
  have hR (i : ι) := (T i).radius_pos
  obtain ⟨K₀, hK₀, hb'⟩ := exists_isBoundedSolution hdir hn hv hv1 hb
  set K₁ := |K| + K₀
  have hK₁ : 0 ≤ K₁ := by positivity
  choose N η₀ hη₀ hdeg using fun i => (hT i).exists_forall_degree hκ (fun d => (hg d).contDiff)
    (fun d => (hg d).isVortex) hdir hv (hν i) K₁ E
  obtain ⟨M, hM⟩ := (finite_range N).bddAbove
  have hD : {d : ι → ℕ | ∀ i, d i ≤ N i}.Finite := by
    have := Set.Finite.pi' fun i => finite_Iic (N i)
    exact this
  set η : ι → ℝ := fun i => min (η₀ i) ((T i).radius / 5)
  have hη (i) : 0 < η i := lt_min (hη₀ i) (by linarith [hR i])
  have hηR (i) : η i ≤ (T i).radius / 5 := min_le_right _ _
  refine ⟨M, η, fun i => ⟨hη i, hηR i⟩, fun δ hδ => ?_⟩
  choose ε' ρ' hε' hnear using fun d : ι → ℕ => exists_isNear (d := d) hT hd hκ hg hdir hn hv hv1
    hK₁ hδ
  -- the constants
  obtain ⟨ε, hε, hεδ, hεd⟩ : ∃ ε, 0 < ε ∧ ε ≤ δ ∧ ∀ d : ι → ℕ, (∀ i, d i ≤ N i) → ε ≤ ε' d := by
    have h1 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε ∧ ε ≤ δ ∧
        ∀ d ∈ {d : ι → ℕ | ∀ i, d i ≤ N i}, ε ≤ ε' d :=
      Filter.Eventually.and self_mem_nhdsWithin (.and
        (Filter.mem_of_superset (Ioc_mem_nhdsGT hδ) fun _ h => h.2)
        ((Filter.eventually_all_finite hD).2 fun d _ =>
          Filter.mem_of_superset (Ioc_mem_nhdsGT (hε' d)) fun _ h => h.2))
    exact h1.exists
  choose ρ₁ hdeg using fun i => hdeg i (η i) ⟨hη i, min_le_left _ _⟩ (ε / 2) (half_pos hε)
  choose R hR' using fun n => (hg n).exists_abs_sub_one_le hκ (half_pos hε)
  obtain ⟨ρ₀, hρ₀⟩ : ∃ ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → (1 ≤ ρ ∧ K₀ / κ ≤ ρ ∧ K₁ / (ε * κ) ≤ ρ) ∧
      (∀ i, ρ₁ i ≤ ρ ∧ ∀ n ≤ N i, R n / η i ≤ ρ) ∧
      ∀ d ∈ {d : ι → ℕ | ∀ i, d i ≤ N i}, ρ' d ≤ ρ :=
    Filter.eventually_atTop.1 (.and (.and (Filter.eventually_ge_atTop _) (.and
      (Filter.eventually_ge_atTop _) (Filter.eventually_ge_atTop _))) (.and
        (Filter.eventually_all.2 fun i => .and (Filter.eventually_ge_atTop _)
          ((Filter.eventually_all_finite (finite_Iic (N i))).2 fun n _ =>
            Filter.eventually_ge_atTop _))
        ((Filter.eventually_all_finite hD).2 fun d _ => Filter.eventually_ge_atTop _)))
  refine ⟨ρ₀, fun ρ r hρ hr x hx hxE hxU => ?_⟩
  obtain ⟨⟨hρ1, hρ2, hρ3⟩, hρ4, hρ5⟩ := hρ₀ ρ hρ
  have hρ0 : 0 < ρ := by linarith
  have hρr : 2 * κ * ρ ≤ r := by
    rw [hr]
    nlinarith [mul_le_mul_of_nonneg_left hρ1 (by positivity : 0 ≤ κ * ρ)]
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) hρr
  have hx' : IsBoundedSolution he u v b K₁ r x := by
    refine (hb' r ?_ x hx).mono hr0 (le_add_of_nonneg_left (abs_nonneg K)) hK₁
    rw [div_le_iff₀ hκ] at hρ2
    nlinarith
  have hKr : K₁ / r ≤ ε / 2 := by
    rw [div_le_iff₀ (by positivity)] at hρ3
    rw [div_le_iff₀ hr0]
    nlinarith [mul_le_mul_of_nonneg_left hρr hε.le]
  have hxU' (y : Y) (hy : ∀ i, y ∉ (T i).image (η i)) :
      1 - ‖alphaPath he u v (fun _ => x) 0 y‖ ^ 2 ≤ K₁ / r :=
    (hxU y hy).trans (div_le_div_of_nonneg_right ((le_abs_self K).trans
      (le_add_of_nonneg_right hK₀.le)) hr0.le)
  have hnorm (y : Y) (hy : ∀ i, y ∉ (T i).image (η i)) :
      |‖alphaPath he u v (fun _ => x) 0 y‖ - 1| ≤ ε / 2 := by
    have h1 := hxU' y hy
    have h2 := hx'.norm_alpha_sq_le y
    have h3 := norm_nonneg (alphaPath he u v (fun _ => x) 0 y)
    rw [abs_le]
    constructor <;> nlinarith
  choose d hdN hd1 hdw hdα using fun i => hdeg i ρ r (hρ4 i).1 hr x hx' hxE fun p hp hp' =>
    hxU' _ (notMem_image hd hp' (fun j => by linarith [hηR j, hR j]) hp)
  have hα : HasVortexNorm T g d ε ρ (alphaPath he u v (fun _ => x) 0) := by
    intro i p hp
    rcases lt_or_ge ‖p.2‖ (η i) with hp' | hp'
    · exact (hdα i p (by linarith [hη i])).trans (half_le_self hε.le)
    · have h1 := hnorm _ (notMem_image hd hp (fun j => by linarith [hηR j, hR j]) hp')
      have h2 : ‖(ρ * p.2 : ℂ)‖ = ρ * ‖p.2‖ := by
        rw [norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
      have h3 := hR' (d i) (ρ * p.2) (by
        rw [h2]
        exact ((div_le_iff₀ (hη i)).1 ((hρ4 i).2 _ (hdN i))).trans
          (mul_le_mul_of_nonneg_left hp' hρ0.le))
      rw [h2] at h3
      rw [abs_le] at h1 h3 ⊢
      constructor <;> linarith
  refine ⟨d, fun i => ⟨(hdN i).trans (hM (mem_range_self i)), hd1 i⟩,
    fun i p hp => (hα i p hp).trans hεδ, fun y hy => by linarith [(abs_le.1 (hnorm y hy)).1],
    hdw, fun x₀ hx₀ hx₀' =>
    hnear d ρ r (hρ5 d hdN) hr x hx' (fun i p hp => (hα i p hp).trans (hεd d hdN))
      (fun y hy => hxU' y fun i hi => hy i ?_) x₀ hx₀ hx₀'⟩
  obtain ⟨p, hp : ‖p.2‖ < η i, h1⟩ := hi
  exact ⟨p, hp.trans_le (hηR i), h1⟩

end SeibergWitten.VortexLine
