/-
Approximate solutions near vortices with small multiples of their cores.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SeriesBounds
import Canon.Lemmas.SeibergWitten.SpinorFlow.CoreBound
import Canon.Lemmas.SeibergWitten.SpinorFlow.LineMode
import Canon.Lemmas.SeibergWitten.VortexLine.Approximate
import Canon.Lemmas.SeibergWitten.VortexLine.VortexNorm

/-!
# Approximate solutions with cores

The spinor of an approximate solution near vortices vanishes at the vortices. The second sections of
the vortices are added to it, with a small factor.

## Main results

* `SeibergWitten.SpinorFlow.exists_isNearVortex`: the pair is near the vortices with these sections.
* `SeibergWitten.SpinorFlow.exists_eventually_le_norm`: the spinor is large off small tubes.
-/

open Complex Filter Manifold Set
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open SeibergWitten.LargeField (norm_extendedSection_le)
open scoped ContDiff Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube e} {κ ε ρ : ℝ} {d : ι → ℕ} {g : ι → ℂ → ℝ} {x w : MonopoleFloer.Field Y}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {φ : Y → ℍ[ℝ]}

/-- The pair with multiples of the cores of vortices. -/
theorem extendedSection_add_core
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hφ : φ = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) {i : ι} {p : ℝ × ℂ}
    (hp : ‖p.2‖ < (T i).radius) : extendedSection (0, w.1, φ) (T i p) =
      extendedSection (0, w) (T i p) + √(2 * κ) •
        pairValue 0 ((ε * ρ * (T i).cutoff p.2) • !₂[0, (Real.exp (g i (ρ * p.2)) : ℂ)]) := by
  have h1 : φ (T i p) = w.2 (T i p) + ε • (T i).core κ (g i) ρ p := by
    rw [hφ]
    dsimp only
    rw [sum_extend_apply (F := fun i => (T i).core κ (g i) ρ) hd (fun _ _ => rfl) hp]
  have h2 : √(2 * κ) • pairValue 0 ((ε * ρ * (T i).cutoff p.2) •
      !₂[0, (Real.exp (g i (ρ * p.2)) : ℂ)]) = pairValue 0 !₂[0, (ε * (ρ * √(2 * κ) *
        (T i).cutoff p.2 * Real.exp (g i (ρ * p.2))) : ℝ)] := by
    have h3 (y : EuclideanSpace ℂ (Fin 2)) :
        √(2 * κ) • pairValue 0 y = pairValue 0 (√(2 * κ) • y) :=
      (map_smul pairEquiv (√(2 * κ)) ((0 : EuclideanSpace ℂ (Fin 2)), y)).symm.trans
        (congrArg (fun x => pairValue x (√(2 * κ) • y)) (smul_zero _))
    rw [h3]
    congr 1
    ext i
    fin_cases i
    · simp
    · simp only [Fin.mk_one, PiLp.smul_apply, Matrix.cons_val_one, real_smul]
      push_cast
      ring
  rw [h2, extendedSection_apply, extendedSection_apply]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ (h1.trans (congrArg _ ?_)))
  · refine (add_zero _).symm.trans (congrArg _ ?_)
    ext <;> simp [pairValue]
  · rw [LinearTube.core]
    generalize ρ * √(2 * κ) * (T i).cutoff p.2 * Real.exp (g i (ρ * p.2)) = t
    ext <;> simp [pairValue]

variable [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {q α : ι → ℂ → ℂ}

omit [Fintype ι] [IsManifold (𝓡 3) ∞ Y] in
/-- The vacuum near an approximate solution is bounded off the orbits. -/
private theorem exists_norm_vacuum_le {C : ℝ} (hκ : 0 < κ) (hρ : 0 < ρ)
    (hw : IsApproximate T κ q α x η C ρ w) : ∃ X, 0 ≤ X ∧ ∀ y,
      (∀ i, y ∉ (T i).image ((T i).radius / 4)) → ‖x.1 y‖ ≤ X ∧ ‖x.2 y‖ ≤ X := by
  have hY := isCompact_univ (X := Y)
  obtain ⟨M₁, hM₁⟩ := hY.exists_bound_of_continuousOn hw.smooth.1.continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hY.exists_bound_of_continuousOn hw.smooth.2.continuous.continuousOn
  have h0 : 0 < ρ * √(2 * κ) := by positivity
  refine ⟨|M₁| + |C| + (|M₂| + |C|) / (ρ * √(2 * κ)), by positivity, fun y hy => ?_⟩
  obtain ⟨h1, h2⟩ := hw.norm_vacuum_le y hy
  constructor
  · have h3 := norm_sub_norm_le (x.1 y) (w.1 y)
    rw [norm_sub_rev] at h3
    have h4 : 0 ≤ (|M₂| + |C|) / (ρ * √(2 * κ)) := by positivity
    linarith [hM₁ y (mem_univ y), le_abs_self M₁, le_abs_self C]
  · have h3 := norm_sub_norm_le ((ρ * √(2 * κ)) • x.2 y) (w.2 y)
    rw [norm_sub_rev, norm_smul, Real.norm_of_nonneg h0.le] at h3
    refine le_trans ?_ (le_add_of_nonneg_left (by positivity))
    rw [le_div_iff₀' h0]
    linarith [hM₂ y (mem_univ y), le_abs_self M₂, le_abs_self C]

omit [Fintype ι] [IsManifold (𝓡 3) ∞ Y] in
/-- An approximate solution is bounded off the orbits. -/
private theorem exists_norm_extendedSection_le (hκ : 0 < κ) (x : MonopoleFloer.Field Y) (C : ℝ) :
    ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ w, IsApproximate T κ q α x η C ρ w → ∀ y,
      (∀ i, y ∉ (T i).image ((T i).radius / 4)) → ‖extendedSection (0, w) y‖ ≤ K * ρ := by
  by_cases h : ∃ ρ w, 0 < ρ ∧ IsApproximate T κ q α x η C ρ w
  · obtain ⟨ρ₁, w₁, hρ₁, hw₁⟩ := h
    obtain ⟨X, hX0, hX⟩ := exists_norm_vacuum_le hκ hρ₁ hw₁
    refine ⟨‖imQCLM‖ * (|C| + X) + (|C| + √(2 * κ) * X), by positivity, fun ρ hρ w hw y hy => ?_⟩
    obtain ⟨h1, h2⟩ := hw.norm_vacuum_le y hy
    obtain ⟨h3, h4⟩ := hX y hy
    have h5 := norm_sub_norm_le (w.1 y) (x.1 y)
    have h6 := norm_sub_norm_le (w.2 y) ((ρ * √(2 * κ)) • x.2 y)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)] at h6
    have h7 : ‖w.1 y‖ ≤ (|C| + X) * ρ := by
      have : |C| + X ≤ (|C| + X) * ρ := le_mul_of_one_le_right (by positivity) hρ
      linarith [le_abs_self C]
    have h8 : ‖w.2 y‖ ≤ (|C| + √(2 * κ) * X) * ρ := by
      have e1 : |C| ≤ |C| * ρ := le_mul_of_one_le_right (abs_nonneg C) hρ
      have e2 : ρ * √(2 * κ) * ‖x.2 y‖ ≤ ρ * √(2 * κ) * X := by gcongr
      linarith [le_abs_self C]
    refine (norm_extendedSection_le w y).trans ?_
    have h9 := mul_le_mul_of_nonneg_left h7 (norm_nonneg imQCLM)
    linarith
  · exact ⟨0, le_rfl, fun ρ hρ w hw => absurd ⟨ρ, w, one_pos.trans_le hρ, hw⟩ h⟩

omit [Fintype ι] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- The vortex along a closed orbit with its correction is bounded. -/
private theorem exists_norm_vortexSection_add_le {T : LinearTube e} {q α : ℂ → ℂ}
    {η : ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} (hκ : 0 < κ) (hα : IsVortex κ q α)
    (hq : ∃ C, ∀ z, ‖q z‖ ≤ C) (hη : IsDecaying η) : ∃ K, 0 ≤ K ∧ ∀ ρ, 1 ≤ ρ → ∀ p : ℝ × ℂ,
      ‖p.2‖ < T.radius → ‖vortexSection κ q α ρ (T.rotation p.1) (T.shear p.1) p.2‖ +
        ‖√(2 * κ) • pairValue 0 (η p.1 (ρ * p.2))‖ ≤ K * ρ := by
  obtain ⟨A, hA⟩ := hq
  obtain ⟨B, hB⟩ := T.exists_norm_le
  obtain ⟨c, E, hc, hE0, hE⟩ := (isDecaying_iff.1 hη).exists_norm_le_exp
  have hA0 : 0 ≤ A := (norm_nonneg _).trans (hA 0)
  have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB 0).2
  have hr := T.radius_pos
  set D := A ^ 2 + 2 * κ + (2 * B * A * T.radius + B) ^ 2 with hD
  refine ⟨√D + √(2 * κ) * E, by positivity, fun ρ hρ p hp => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  rw [add_mul]
  refine add_le_add ?_ ?_
  · have h1 := norm_vortexSection_sq_le (q := q) (α := α) (R := ρ * T.radius) hκ.le hρ0 (hA _)
      (hα.norm_le_one _) (hB p.1).1 (hB p.1).2 (by rw [mul_div_cancel_left₀ _ hρ0.ne']; exact hp.le)
    have h2 : ρ ^ 2 * (A ^ 2 + 2 * κ) + (2 * B * A * (ρ * T.radius) + B) ^ 2 ≤ D * ρ ^ 2 := by
      have h3 : 2 * B * A * (ρ * T.radius) + B ≤ (2 * B * A * T.radius + B) * ρ := by nlinarith
      have h4 := pow_le_pow_left₀ (by positivity) h3 2
      rw [hD]
      nlinarith
    rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    exact h1.trans h2
  · have h1 : ‖pairValue 0 (η p.1 (ρ * p.2))‖ ≤ E * 1 := by
      refine (norm_pairValue_le _ _).trans ?_
      rw [norm_zero, zero_add]
      refine (hE (p.1, ρ * p.2)).1.trans ?_
      gcongr
      exact Real.exp_le_one_iff.2 (by nlinarith [norm_nonneg (ρ * p.2 : ℂ)])
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    gcongr
    exact h1.trans (by gcongr)

omit [IsManifold (𝓡 3) ∞ Y] in
/-- An approximate solution with multiples of the cores is near the vortices with these cores. -/
theorem exists_isNearVortex
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hα : ∀ i, IsVortex κ (q i) (α i)) (hq : ∀ i, ∃ C, ∀ z, ‖q i z‖ ≤ C)
    (hη : ∀ i, IsDecaying (η i)) (x : MonopoleFloer.Field Y) (C : ℝ) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ ρ, 1 ≤ ρ → ∀ w, IsApproximate T κ q α x η C ρ w → ∀ (ε : ℝ) (φ : Y → ℍ[ℝ]),
      (φ = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) → ∀ i,
        IsNearVortex (T i) κ (q i) (α i) (η i) (fun z => !₂[0, (Real.exp (g i z) : ℂ)]) C' ρ (ε * ρ)
          (w.1, φ) := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_extendedSection_le (T := T) (q := q) (α := α) (η := η) hκ x C
  choose K' hK0' hK' using fun i =>
    exists_norm_vortexSection_add_le (T := T i) hκ (hα i) (hq i) (hη i)
  have hr (i) := (T i).radius_pos
  have h0 (i) : 0 ≤ 9 * (K + K' i) / (T i).radius ^ 2 := by
    have := hK0' i
    positivity
  refine ⟨|C| + ∑ i, 9 * (K + K' i) / (T i).radius ^ 2,
    add_nonneg (abs_nonneg C) (Finset.sum_nonneg fun i _ => h0 i),
    fun ρ hρ w hw ε φ hφ i p hp => ?_⟩
  have hρ0 : 0 < ρ := one_pos.trans_le hρ
  have h1 : extendedSection (0, w.1, φ) (T i p) -
      vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
      √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2) +
        (ε * ρ * (T i).cutoff p.2) • !₂[0, (Real.exp (g i (ρ * p.2)) : ℂ)]) =
      extendedSection (0, w) (T i p) -
        vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
        √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2)) := by
    have h2 (y y' : EuclideanSpace ℂ (Fin 2)) :
        pairValue 0 (y + y') = pairValue 0 y + pairValue 0 y' :=
      (congrArg (fun x => pairValue x (y + y')) (add_zero _).symm).trans
        (map_add pairEquiv ((0 : EuclideanSpace ℂ (Fin 2)), y) (0, y'))
    rw [extendedSection_add_core hd hφ hp, h2, smul_add]
    abel
  have h2 : |C| ≤ |C| + ∑ i, 9 * (K + K' i) / (T i).radius ^ 2 :=
    le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => h0 i)
  rw [h1]
  rcases lt_or_ge ‖p.2‖ ((T i).radius / 3) with h | h
  · refine (hw.norm_sub_le i p h).trans ((le_abs_self C).trans (h2.trans ?_))
    exact le_mul_of_one_le_right ((abs_nonneg C).trans h2) (le_add_of_nonneg_right (sq_nonneg _))
  · have h3 := hK ρ hρ w hw (T i p) (notMem_image hd hp (s := fun j => (T j).radius / 4)
      (fun j => by linarith [hr j]) (by linarith [hr i]))
    have h4 := hK' i ρ hρ p hp
    have h5 : ‖extendedSection (0, w) (T i p) -
        vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2 -
        √(2 * κ) • pairValue 0 (η i p.1 (ρ * p.2))‖ ≤ (K + K' i) * ρ := by
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_sub_le (extendedSection (0, w) (T i p))
        (vortexSection κ (q i) (α i) ρ ((T i).rotation p.1) ((T i).shear p.1) p.2)]
    have h6 : (K + K' i) * ρ ^ 2 ≤ 9 * (K + K' i) / (T i).radius ^ 2 * ‖(ρ * p.2 : ℂ)‖ ^ 2 := by
      have h7 : (K + K' i) * ρ ^ 2 = 9 * (K + K' i) / (T i).radius ^ 2 *
          (ρ * ((T i).radius / 3)) ^ 2 := by
        have := (hr i).ne'
        field_simp
        norm_num
      rw [h7, norm_mul, norm_real, Real.norm_of_nonneg hρ0.le]
      have := h0 i
      have := hr i
      gcongr
    have h8 : 9 * (K + K' i) / (T i).radius ^ 2 ≤ |C| + ∑ i, 9 * (K + K' i) / (T i).radius ^ 2 :=
      (Finset.single_le_sum (f := fun i => 9 * (K + K' i) / (T i).radius ^ 2) (fun i _ => h0 i)
        (Finset.mem_univ i)).trans (le_add_of_nonneg_left (abs_nonneg C))
    calc _ ≤ (K + K' i) * ρ * ρ := by gcongr
      _ = (K + K' i) * ρ ^ 2 := by ring
      _ ≤ _ := h6
      _ ≤ (|C| + ∑ i, 9 * (K + K' i) / (T i).radius ^ 2) * ‖(ρ * p.2 : ℂ)‖ ^ 2 := by gcongr
      _ ≤ _ := by
          have := (abs_nonneg C).trans h2
          gcongr
          exact le_add_of_nonneg_left zero_le_one

omit [Fintype ι] [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] in
/-- Off small tubes the spinor of an approximate solution is large. -/
private theorem eventually_le_norm {δ : ℝ} (hδ : 0 < δ) (C : ℝ) :
    ∀ᶠ R : ℝ in atTop, ∀ᶠ ρ : ℝ in atTop, ∀ w, IsApproximate T κ q α x η C ρ w →
      ∀ y, (∀ i, y ∉ (T i).image (R / ρ)) → ρ * √(2 * κ) * (1 - δ) ≤ ‖w.2 y‖ ∧
        ‖w.1 y‖ ≤ δ * ρ ∧ ∀ k, ‖frameDeriv e k w.2 y‖ ≤ δ * ρ ^ 2 := by
  filter_upwards [eventually_ge_atTop (2 * |C| / δ + 1)] with R hR
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  filter_upwards [eventually_ge_atTop (2 * |C| / δ + 1)] with ρ hρ w hw y hy
  have hρ0 : 0 < ρ := lt_of_lt_of_le (by positivity) hρ
  have h (t : ℝ) (ht : 2 * |C| / δ + 1 ≤ t) : C / t ≤ δ / 2 := by
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht
    have h1 : 2 * |C| / δ ≤ t := by linarith
    rw [div_le_iff₀ hδ] at h1
    rw [div_le_iff₀ ht0]
    linarith [le_abs_self C]
  obtain ⟨h1, h2, h3⟩ := hw.le_norm R hR0 y hy
  have h4 := h R hR
  have h5 := h ρ hρ
  have h6 : C * (1 + ρ / R) ≤ δ * ρ := by
    have h7 : C * (1 + ρ / R) = (C / ρ + C / R) * ρ := by field_simp
    rw [h7]
    gcongr
    linarith
  refine ⟨(mul_le_mul_of_nonneg_left (by linarith) (by positivity)).trans h1, h2.trans h6,
    fun k => (h3 k).trans ?_⟩
  nlinarith

omit [CompactSpace Y] in
/-- Off small tubes the spinor of an approximate solution with small multiples of the cores is
large. -/
theorem exists_eventually_le_norm [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) (hκ : 0 < κ)
    (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ i, IsVortex κ (realConnection (g i)) fun z => z ^ d i * Real.exp (g i z)) (C : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ δ, 0 < δ → ∀ᶠ R : ℝ in atTop, ∀ᶠ ρ : ℝ in atTop, ∀ w,
      IsApproximate T κ (fun i => realConnection (g i)) (fun i z => z ^ d i * Real.exp (g i z))
        x η C ρ w → ∀ ε, 0 ≤ ε → ε ≤ ε₀ → ∀ φ : Y → ℍ[ℝ],
      (φ = fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y) →
        ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ ∧ ∀ y, (∀ i, y ∉ (T i).image (R / ρ)) →
          ρ * √(2 * κ) / 2 ≤ ‖φ y‖ ∧ ‖w.1 y‖ ≤ δ * ρ ∧
            ∀ k, ‖frameDeriv e k φ y‖ ≤ δ * ρ ^ 2 := by
  choose E hE hE' using fun i => (T i).exists_norm_extend_core_le (hg i) (h i)
  have hE0 : 0 ≤ ∑ i, E i := Finset.sum_nonneg fun i _ => hE i
  refine ⟨1 / (4 * (∑ i, E i + 1)), by positivity, fun δ hδ => ?_⟩
  filter_upwards [eventually_le_norm (T := T) (κ := κ) (x := x) (η := η)
    (q := fun i => realConnection (g i)) (α := fun i z => z ^ d i * Real.exp (g i z))
      (lt_min (half_pos hδ) (by norm_num : (0 : ℝ) < 1 / 4)) C,
    eventually_all.2 fun i => (T i).eventually_norm_frameDeriv_core_le he hκ (hg i) (h i)
      (δ := δ / 2 / (Fintype.card ι + 1)) (by positivity)] with R hR1 hR2
  filter_upwards [eventually_gt_atTop 0, hR1, eventually_all.2 hR2]
    with ρ hρ a1 a2 w hw ε hε hε' φ hφ
  rw [le_div_iff₀ (by positivity)] at hε'
  have hε1 : ε ≤ 1 := by nlinarith
  have hB (i) := (T i).contMDiff_extend_core he (κ := κ) (hg i) ρ
  have hBs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
    ∑ i, (T i).extend ((T i).core κ (g i) ρ) y := contMDiff_finsetSum fun i _ => hB i
  refine ⟨hφ ▸ hw.smooth.2.add ((contDiff_const_smul ε).comp_contMDiff hBs), fun y hy => ?_⟩
  obtain ⟨b1, b2, b3⟩ := a1 w hw y hy
  refine ⟨?_, b2.trans ?_, fun k => ?_⟩
  · have b4 : ‖ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y‖ ≤ ρ * √(2 * κ) / 4 := by
      have b5 := (norm_sum_le Finset.univ fun i => (T i).extend ((T i).core κ (g i) ρ) y).trans
        (Finset.sum_le_sum fun i _ => hE' i ρ y hρ.le)
      rw [← Finset.sum_mul] at b5
      rw [norm_smul, Real.norm_of_nonneg hε]
      refine (mul_le_mul_of_nonneg_left b5 hε).trans ?_
      have b7 : 0 ≤ ρ * √(2 * κ) := by positivity
      nlinarith
    have b5 := norm_sub_le (φ y) (ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y)
    rw [hφ, add_sub_cancel_right, ← hφ] at b5
    have b6 : ρ * √(2 * κ) * (3 / 4) ≤ ρ * √(2 * κ) * (1 - min (δ / 2) (1 / 4)) :=
      mul_le_mul_of_nonneg_left (by linarith [min_le_right (δ / 2) (1 / 4)]) (by positivity)
    linarith
  · exact mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (half_le_self hδ.le)) hρ.le
  · have b4 : frameDeriv e k φ y = frameDeriv e k w.2 y +
        ε • ∑ i, frameDeriv e k ((T i).extend ((T i).core κ (g i) ρ)) y := by
      have b5 := frameDeriv_fun_add e k (hw.smooth.2.mdifferentiableAt (x := y) (by simp))
        (((contDiff_const_smul ε).comp_contMDiff hBs).mdifferentiableAt (x := y) (by simp))
      have b6 := frameDeriv_clm_apply e k (ε • ContinuousLinearMap.id ℝ ℍ[ℝ])
        (hBs.mdifferentiableAt (x := y) (by simp))
      have b7 := frameDeriv_finsetSum e k Finset.univ fun i _ =>
        (hB i).mdifferentiableAt (x := y) (by simp)
      rw [hφ, ← b7]
      exact b5.trans (congrArg _ b6)
    have b5 := (norm_sum_le Finset.univ fun i =>
      frameDeriv e k ((T i).extend ((T i).core κ (g i) ρ)) y).trans
        (Finset.sum_le_sum fun i _ => a2 i y (hy i) k)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at b5
    have b6 : Fintype.card ι * (δ / 2 / (Fintype.card ι + 1) * ρ ^ 2) ≤ δ / 2 * ρ ^ 2 := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg ρ)
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    rw [b4]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg hε]
    have b7 := mul_le_mul hε1 (b5.trans b6) (norm_nonneg _) zero_le_one
    have b8 := (b3 k).trans (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ρ))
    linarith

end SeibergWitten.SpinorFlow
