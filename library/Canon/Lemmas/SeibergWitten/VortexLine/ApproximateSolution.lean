/-
Approximate solutions of the Seiberg-Witten equations with vortices along closed orbits.
-/
import Canon.Lemmas.SeibergWitten.LargeField.StableField
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexLine.CutVacuum
import Canon.Lemmas.SeibergWitten.VortexLine.GluedField
import Canon.Lemmas.SeibergWitten.VortexLine.Multiplier
import Canon.Lemmas.SeibergWitten.VortexLine.RealPart
import Canon.Lemmas.SeibergWitten.VortexLine.TubeApproximation

/-!
# Approximate solutions

In linear tubes about closed orbits we take vortices with the terms of formal solutions, off the
tubes the expansion of the vacuum. These fields solve the Seiberg-Witten equations with a large
perturbation up to any negative power of its size.

## Main results

* `SeibergWitten.VortexLine.LinearTube.IsAdapted.exists_bounds`: the fields in the tubes.
* `SeibergWitten.VortexLine.exists_bounds_off`: the fields off the tubes.
* `SeibergWitten.VortexLine.exists_isApproximate`: **approximate solutions**.
-/

open Complex Manifold MonopoleFloer FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex
open SeibergWitten.LargeField
open FarTopology.InstantonClosed (jetNorm meanNorm meanNorm_le_mul)
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v b : Y → Fin 3 → ℝ} {κ : ℝ}

/-- **The bounds in a tube** for a field that is the vortex with the terms of a formal solution near
the orbit and the vacuum elsewhere. -/
theorem LinearTube.IsAdapted.exists_bounds {T : LinearTube e} {m : ℕ} {q α : ℂ → ℂ}
    (hT : T.IsAdapted he u v b) (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (h : IsFramed κ m q α) (hκ : 0 < κ) {X Z : ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)}
    (hXZ : IsFormalSolution κ q α T.period T.rotation T.shear X Z) {S : Set Y} (hS : IsClosed S)
    {x : MonopoleFloer.Field Y} (hx : IsVacuum he u v S x)
    (hTS : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius → T p ∉ S)
    (hx' : ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < T.radius →
      x.2 (T p) = ⟨0, 0, ((p.2 / ‖p.2‖) ^ m).re, -((p.2 / ‖p.2‖) ^ m).im⟩) (n : ℕ) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w : Extended Y, IsSmoothExtended w →
      (∀ p, ‖p.2‖ < T.radius → extendedSection w (T p) =
        (1 - T.cutoff p.2) • extendedSection (0, (x.1, (ρ * √(2 * κ)) • x.2)) (T p) +
          T.cutoff p.2 • T.nearField κ q α X Z (n + 2) ρ p) →
      (∀ p : ℝ × ℂ, ‖p.2‖ < T.radius / 3 → ‖extendedSection (0, w.2) (T p) -
        vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2 -
          √(2 * κ) • pairValue 0 (Z 1 p.1 (ρ * p.2))‖ * ρ ≤ C) ∧
      (∀ p : ℝ × ℂ, T.radius / 4 ≤ ‖p.2‖ → ‖p.2‖ < T.radius →
        ‖w.2.1 (T p) - x.1 (T p)‖ ≤ C ∧ ‖w.2.2 (T p) - (ρ * √(2 * κ)) • x.2 (T p)‖ ≤ C) ∧
      (∀ R, 0 < R → ∀ p : ℝ × ℂ, R ≤ ρ * ‖p.2‖ → ‖p.2‖ < T.radius →
        ρ * √(2 * κ) * (1 - C / R - C / ρ) ≤ ‖w.2.2 (T p)‖ ∧ ‖w.2.1 (T p)‖ ≤ C * (1 + ρ / R) ∧
          ∀ k, ‖frameDeriv e k w.2.2 (T p)‖ ≤ C * ρ * (1 + ρ / R)) ∧
      ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → ‖extendedSection (0,
        gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w.2 + orbitDirection he u w.2 w.1)
          (T p)‖ ≤ C * ρ⁻¹ ^ n := by
  obtain ⟨f, g, hf, hg, hfg⟩ := hT.exists_vacuum_eq hn h hκ hS hx hTS hx'
  have hX := T.isSmallFamily_gluedSeries 0 hf (fun k => (hXZ.isDecaying k).1) hXZ.first_zero (n + 2)
  have hZ := T.isSmallFamily_gluedSeries 1 hg (fun k => (hXZ.isDecaying k).2) hXZ.second_zero
    (n + 2)
  have hsum (ρ : ℝ) (hρ : 0 < ρ) (p : ℝ × ℂ) (hp : ‖p.2‖ ≤ ρ * (T.radius / 3)) :
      T.gluedSeries 0 f X (n + 2) ρ p = ∑ k ∈ Finset.range (n + 2), ρ⁻¹ ^ k • X k p.1 p.2 ∧
        T.gluedSeries 1 g Z (n + 2) ρ p = ∑ k ∈ Finset.range (n + 2), ρ⁻¹ ^ k • Z k p.1 p.2 :=
    ⟨T.gluedSeries_eq 0 hρ hp, T.gluedSeries_eq 1 hρ hp⟩
  obtain ⟨C₁, ρ₁, hC₁, h1⟩ := hT.exists_norm_gradient_le hn h hκ hXZ (n + 1) hX hZ hsum
  obtain ⟨C₂, hC₂, h2⟩ := LinearTube.exists_le_norm (T := T) h hκ hX hZ
  have hcor : IsCorrection T κ q α (Z 1) := hXZ.isCorrection h.isVortex hκ.le
  obtain ⟨C₃, hC₃, h3⟩ := LinearTube.exists_norm_sub_le (T := T) hXZ hcor.re_eq_zero n hsum
  obtain ⟨C₄, ρ₄, hC₄, h4⟩ := LinearTube.exists_norm_vacuum_le (x := x) hf hg hX hZ
    (div_pos T.radius_pos four_pos) hfg
  refine ⟨C₁ + C₂ + C₃ + C₄, max (max 1 ρ₁) (max ρ₄ (3 / T.radius)), by positivity,
    fun ρ hρ w hw hwT => ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ : (1 ≤ ρ ∧ ρ₁ ≤ ρ) ∧ ρ₄ ≤ ρ ∧ 3 / T.radius ≤ ρ := by
    simpa only [max_le_iff] using hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  have hw' (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) := (hwT p hp).trans (T.smul_add_smul_nearField hρ0
    ((div_le_iff₀ T.radius_pos).1 hρ4) (hfg ρ hρ0 p · hp))
  refine ⟨fun p hp => (h3 ρ hρ1 w hw' p hp).trans (by linarith), fun p hp hp' => ?_,
    fun R hR p hpR hp => ?_, fun p hp => (h1 ρ hρ2 w hw hw' p hp).trans ?_⟩
  · obtain ⟨h5, h6⟩ := h4 ρ hρ3 w hw' p hp hp'
    exact ⟨h5.trans (by linarith), h6.trans (by linarith)⟩
  · obtain ⟨h5, h6, h7⟩ := h2 ρ hρ1 w hw hw' R hR p hpR hp
    have h8 : C₂ ≤ C₁ + C₂ + C₃ + C₄ := by linarith
    refine ⟨le_trans ?_ h5, h6.trans ?_, fun k => (h7 k).trans ?_⟩ <;> gcongr
  · rw [pow_succ', mul_assoc, mul_inv_cancel_left₀ hρ0.ne']
    gcongr
    linarith

/-- **The bounds off the tubes** for a field that is there the expansion of the vacuum. -/
theorem exists_bounds_off [CompactSpace Y] (hκ : 0 < κ) {a : ℕ → Y → Fin 3 → ℝ} {φ : ℕ → Y → ℍ[ℝ]}
    (ha : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k))
    (hφ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ k)) {x : MonopoleFloer.Field Y} {P : Y → Prop}
    (hx : ∀ y, P y → a 0 y = x.1 y ∧ φ 0 y = x.2 y) (hx1 : ∀ y, P y → ‖x.2 y‖ = 1) {n : ℕ}
    (h : ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r → ∀ y, P y →
      ‖extendedSection (0, gradient he u (perturbation v b r) (truncatedSeries a φ n r)) y‖ ≤
        C * r⁻¹ ^ n) :
    ∃ C ρ₀ : ℝ, 0 ≤ C ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ (w : Extended Y) (y : Y), P y → (w.1 =ᶠ[𝓝 y] 0 ∧
        w.2.1 =ᶠ[𝓝 y] (truncatedSeries a φ n (2 * κ * ρ ^ 2)).1 ∧
        w.2.2 =ᶠ[𝓝 y] (truncatedSeries a φ n (2 * κ * ρ ^ 2)).2) →
      (‖w.2.1 y - x.1 y‖ ≤ C ∧ ‖w.2.2 y - (ρ * √(2 * κ)) • x.2 y‖ ≤ C) ∧
      (∀ R, 0 < R → ρ * √(2 * κ) * (1 - C / R - C / ρ) ≤ ‖w.2.2 y‖ ∧ ‖w.2.1 y‖ ≤ C * (1 + ρ / R) ∧
        ∀ k, ‖frameDeriv e k w.2.2 y‖ ≤ C * ρ * (1 + ρ / R)) ∧
      ‖extendedSection (0, gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w.2 +
        orbitDirection he u w.2 w.1) y‖ ≤ C * ρ⁻¹ ^ n := by
  obtain ⟨C₁, hC₁, h1⟩ := exists_norm_truncatedSeries_le (he := he) ha hφ n
  obtain ⟨C₂, hC₂, h2⟩ := h
  have hs : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
  set s := √(2 * κ)
  set C := C₁ * (1 + s + s⁻¹) + C₂ with hC
  have hC0 : 0 ≤ C := by positivity
  have hC1 : C₁ ≤ C ∧ C₁ * s ≤ C ∧ C₁ * s⁻¹ ≤ C ∧ C₂ ≤ C := by
    have h3 : 0 ≤ C₁ * s := by positivity
    have h4 : 0 ≤ C₁ * s⁻¹ := by positivity
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  refine ⟨C, max (max 1 s⁻¹) (2 * κ)⁻¹, hC0, fun ρ hρ w y hy hw => ?_⟩
  obtain ⟨⟨hρ1, hρs⟩, hρκ⟩ : (1 ≤ ρ ∧ s⁻¹ ≤ ρ) ∧ (2 * κ)⁻¹ ≤ ρ := by
    simpa only [max_le_iff] using hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  replace hρs : 1 ≤ ρ * s := (inv_le_iff_one_le_mul₀ hs).1 hρs
  have hr : ρ ≤ 2 * κ * ρ ^ 2 := by
    have h3 : 1 ≤ ρ * (2 * κ) := (inv_le_iff_one_le_mul₀ (by positivity)).1 hρκ
    nlinarith
  have hsr : √(2 * κ * ρ ^ 2) = ρ * s := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hρ0.le, mul_comm]
  obtain ⟨hw0, hw1, hw2⟩ := hw
  obtain ⟨h3, h4, h5, h6⟩ := h1 (2 * κ * ρ ^ 2) (hρ1.trans hr) y
  rw [← hw1.eq_of_nhds, (hx y hy).1] at h3
  rw [← hw1.eq_of_nhds] at h4
  rw [hsr, ← hw2.eq_of_nhds, (hx y hy).2] at h5
  replace h6 (k : Fin 3) : ‖frameDeriv e k w.2.2 y‖ ≤ C₁ * (ρ * s) := by
    rw [frameDeriv_eq_of_eventuallyEq hw2, ← hsr]
    exact h6 k
  have h7 := (le_mul_of_one_le_right (norm_nonneg _) hρs).trans h5
  refine ⟨⟨h3.trans hC1.1, ?_⟩, fun R hR => ⟨?_, ?_, fun k => (h6 k).trans ?_⟩, ?_⟩
  · exact h7.trans hC1.1
  · have h8 := norm_sub_norm_le ((ρ * s) • x.2 y) (w.2.2 y)
    rw [norm_sub_rev, norm_smul, hx1 y hy, mul_one, Real.norm_of_nonneg (by positivity)] at h8
    have h9 : C₁ ≤ s * C := by
      have h10 := mul_le_mul_of_nonneg_left hC1.2.2.1 hs.le
      rwa [mul_left_comm, mul_inv_cancel₀ hs.ne', mul_one] at h10
    have h10 : ρ * s * (1 - C / R - C / ρ) = ρ * s - ρ * s * (C / R) - s * C := by
      field_simp
    have h11 : 0 ≤ ρ * s * (C / R) := by positivity
    linarith
  · exact (h4.trans hC1.1).trans (le_mul_of_one_le_right hC0 (by
      have : 0 ≤ ρ / R := by positivity
      linarith))
  · have h8 : 1 ≤ 1 + ρ / R := by
      have : 0 ≤ ρ / R := by positivity
      linarith
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h8)
    rw [mul_left_comm, mul_comm]
    exact mul_le_mul_of_nonneg_right hC1.2.1 hρ0.le
  · obtain ⟨h8, h9⟩ := gradient_eq_of_eventuallyEq (he := he) (u := u) (v := v) (b := b) hw1 hw2
      (2 * κ * ρ ^ 2)
    have h10 : (orbitDirection he u w.2 w.1).1 y = 0 ∧ (orbitDirection he u w.2 w.1).2 y = 0 := by
      refine ⟨funext fun k => ?_, ?_⟩
      · change -2 * frameDeriv e k w.1 y = 0
        rw [frameDeriv_eq_of_eventuallyEq hw0 k]
        exact mul_eq_zero_of_right _ (frameDeriv_fun_const e k 0 y)
      · change w.1 y • _ = _
        rw [hw0.eq_of_nhds, Pi.zero_apply, zero_smul]
    have h11 : extendedSection (0, gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w.2 +
        orbitDirection he u w.2 w.1) y = extendedSection (0, gradient he u
          (perturbation v b (2 * κ * ρ ^ 2)) (truncatedSeries a φ n (2 * κ * ρ ^ 2))) y := by
      rw [extendedSection_apply, extendedSection_apply]
      simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h8, h9, h10, add_zero]
    rw [h11]
    refine (h2 _ (hρ1.trans hr) y hy).trans (mul_le_mul hC1.2.2.2 (pow_le_pow_left₀ (by positivity)
      (inv_anti₀ hρ0 hr) n) (by positivity) hC0)

variable [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y] {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e} {q α : ι → ℂ → ℂ} {d : ι → ℕ}

/-- **Approximate solutions.** Formal solutions near vortices along closed orbits extend to fields
that solve the Seiberg-Witten equations with a perturbation of size `ρ ^ 2` up to any negative power
of `ρ`. -/
theorem exists_isApproximate (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (h : ∀ i, IsFramed κ (d i) (q i) (α i))
    {X Z : ι → ℕ → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hXZ : ∀ i, IsFormalSolution κ (q i) (α i)
      (T i).period (T i).rotation (T i).shear (X i) (Z i))
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0) {x : MonopoleFloer.Field Y}
    (hx : IsVacuum he u v (⋃ i, T i '' {p | p.2 = 0}) x)
    (hx' : ∀ i, ∀ p : ℝ × ℂ, p.2 ≠ 0 → ‖p.2‖ < (T i).radius → x.2 (T i p) =
      ⟨0, 0, ((p.2 / ‖p.2‖) ^ d i).re, -((p.2 / ‖p.2‖) ^ d i).im⟩) :
    (∀ i, IsCorrection (T i) κ (q i) (α i) (Z i 1)) ∧ ∃ m : ℕ → ℕ,
      ∀ N : ℕ, ∃ (C : ℕ → ℝ) (ρ₀ : ℝ), ∀ ρ, ρ₀ ≤ ρ → ∃ w,
        IsApproximate T κ q α x (fun i => Z i 1) (C 0) ρ w ∧
        (∀ j, jetNorm e j (extendedSection (0, w)) ≤ C j * ρ ^ m j) ∧
        meanNorm e (extendedSection
          (0, gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w)) * ρ ^ N ≤ C 0 := by
  refine ⟨fun i => (hXZ i).isCorrection (h i).isVortex hκ.le, fun j => j + 1, fun N => ?_⟩
  have hdir := contMDiff_direction he u hu hu0
  have hS : IsClosed (⋃ i, T i '' {p | p.2 = 0}) :=
    isClosed_iUnion_of_finite fun i => (T i).isCompact_orbit.isClosed
  have hmem {y : Y} (hy : ∀ i, y ∉ (T i).image (T i).radius) : y ∉ ⋃ i, T i '' {p | p.2 = 0} := by
    rintro ⟨_, ⟨i, rfl⟩, p, hp : p.2 = 0, rfl⟩
    refine hy i ⟨p, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, hp, norm_zero]
    exact (T i).radius_pos
  obtain ⟨a, φ, ha, hφ, haφ, h0, hres⟩ := exists_smooth_series hT hd hu hu0 hb hb0 hx hx'
  obtain ⟨C₁, ρ₁, hC₁, h1⟩ := exists_bounds_off (P := fun y => ∀ i, y ∉ (T i).image (T i).radius)
    hκ ha hφ h0 (fun y hy => hx.norm_eq_one y (hmem hy)) (hres N)
  choose C₂ ρ₂ hC₂ h2 using fun i => (hT i).exists_bounds hdir (h i) hκ (hXZ i) hS hx
    (fun p h0 hp => notMem_orbits hd h0 hp) (hx' i) N
  obtain ⟨C₃, hC₃, ρ₃, h3⟩ := exists_glued_field (he := he) hd hκ h hXZ ha hφ
    (fun i p hp r => haφ i p hp N r) (N + 1)
  set M := meanNorm e fun _ : Y => (1 : ℝ)
  have hM : 0 ≤ M := ENNReal.toReal_nonneg
  set K := C₁ + ∑ i, C₂ i
  have hK (i : ι) : C₂ i ≤ K :=
    (Finset.single_le_sum (fun i _ => hC₂ i) (Finset.mem_univ i)).trans (le_add_of_nonneg_left hC₁)
  have hK1 : C₁ ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => hC₂ i)
  have hK0 : 0 ≤ K := hC₁.trans hK1
  have hKM : K ≤ C₃ 0 + K * (1 + M) := by
    have := hC₃ 0
    nlinarith
  refine ⟨fun j => C₃ j + K * (1 + M), max (max 1 ρ₁) (max ρ₃ (∑ i, |ρ₂ i|)), fun ρ hρ => ?_⟩
  obtain ⟨⟨hρ1, hρ2⟩, hρ3, hρ4⟩ : (1 ≤ ρ ∧ ρ₁ ≤ ρ) ∧ ρ₃ ≤ ρ ∧ ∑ i, |ρ₂ i| ≤ ρ := by
    simpa only [max_le_iff] using hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨w, hw, hwT, hwo, hwj⟩ := h3 ρ hρ3
  have hin (i : ι) := h2 i ρ ((le_abs_self _).trans ((Finset.single_le_sum
    (fun i _ => abs_nonneg (ρ₂ i)) (Finset.mem_univ i)).trans hρ4)) w hw (hwT i)
  have hoff (y : Y) (hy : ∀ i, y ∉ (T i).image (T i).radius) := h1 ρ hρ2 w y hy (hwo y hy)
  set K' := C₃ 0 + K * (1 + M)
  have hmono {R c A B : ℝ} {D : Fin 3 → ℝ} (hR : 0 < R) (hc : c ≤ K')
      (h : ρ * √(2 * κ) * (1 - c / R - c / ρ) ≤ A ∧ B ≤ c * (1 + ρ / R) ∧
        ∀ k, D k ≤ c * ρ * (1 + ρ / R)) :
      ρ * √(2 * κ) * (1 - K' / R - K' / ρ) ≤ A ∧ B ≤ K' * (1 + ρ / R) ∧
        ∀ k, D k ≤ K' * ρ * (1 + ρ / R) := by
    refine ⟨le_trans ?_ h.1, h.2.1.trans ?_, fun k => (h.2.2 k).trans ?_⟩ <;> gcongr
  refine ⟨w.2, ⟨hw.2, fun i p hp => ((hin i).1 p hp).trans ((hK i).trans hKM), fun y hy => ?_,
    fun R hR y hy => ?_⟩, fun j => (hwj j).trans ?_, ?_⟩
  · by_cases hy' : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := hy'
      obtain ⟨h4, h5⟩ := (hin i).2.1 p (not_lt.1 fun h => hy i ⟨p, h, rfl⟩) hp
      exact ⟨h4.trans ((hK i).trans hKM), h5.trans ((hK i).trans hKM)⟩
    · obtain ⟨h4, h5⟩ := (hoff y (not_exists.1 hy')).1
      exact ⟨h4.trans (hK1.trans hKM), h5.trans (hK1.trans hKM)⟩
  · by_cases hy' : ∃ i, y ∈ (T i).image (T i).radius
    · obtain ⟨i, p, hp, rfl⟩ := hy'
      exact hmono hR ((hK i).trans hKM) ((hin i).2.2.1 R hR p
        ((div_le_iff₀' hρ0).1 (not_lt.1 fun h => hy i ⟨p, h, rfl⟩)) hp)
    · exact hmono hR (hK1.trans hKM) ((hoff y (not_exists.1 hy')).2.1 R hR)
  · have : 0 ≤ K * (1 + M) := by positivity
    gcongr
    linarith
  · have h4 : meanNorm e (extendedSection
        (0, gradient he u (perturbation v b (2 * κ * ρ ^ 2)) w.2)) ≤ K * ρ⁻¹ ^ N * M := by
      refine (meanNorm_gradient_le hu hu0 hv.smooth hv.codifferential_eq_zero hb hb0 hw.2 hw.1
        _).trans (meanNorm_le_mul he continuous_const (by positivity) fun y => ?_)
      rw [norm_one, mul_one]
      by_cases hy' : ∃ i, y ∈ (T i).image (T i).radius
      · obtain ⟨i, p, hp, rfl⟩ := hy'
        exact ((hin i).2.2.2 p hp).trans (mul_le_mul_of_nonneg_right (hK i) (by positivity))
      · exact (hoff y (not_exists.1 hy')).2.2.trans
          (mul_le_mul_of_nonneg_right hK1 (by positivity))
    refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans ?_
    have h5 := hC₃ 0
    rw [mul_right_comm, mul_assoc K, ← mul_pow, inv_mul_cancel₀ hρ0.ne', one_pow, mul_one]
    change _ ≤ C₃ 0 + K * (1 + M)
    linarith

end SeibergWitten.VortexLine
