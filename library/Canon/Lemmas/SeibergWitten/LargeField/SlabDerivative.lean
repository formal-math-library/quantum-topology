/-
The derivatives in the mean of solutions for all times.
-/
import Canon.Lemmas.SeibergWitten.LargeField.TimeDerivative

/-!
# The derivatives in the mean of solutions for all times

Bounds for integrals over a piece of the cylinder hold with the same constant for all its
translates, as the equations do not depend on the time.

## Main results

* `SeibergWitten.LargeField.isPathOn_comp_add_half`: translated solutions.
* `SeibergWitten.LargeField.exists_integral_mul_norm_deriv_le_of_forall`: the derivative of the
  connection in the time.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix Topology
open Filter Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {r : ℝ}
  {z : ℝ → MonopoleFloer.Field Y}

/-- Translated solutions near a point. -/
theorem IsPathAt.comp_add_const {c t : ℝ} {y : Y} (h : IsPathAt he u v b r z (t + c) y) :
    IsPathAt he u v b r (fun t => z (t + c)) t y where
  smooth := by
    have h1 : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞
        fun p : ℝ × Y => (p.1 + c, p.2) :=
      (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd
    exact ⟨h.smooth.1.comp h1, h.smooth.2.comp h1⟩
  deriv_form := by
    have h1 : Tendsto (fun p : ℝ × Y => (p.1 + c, p.2)) (𝓝 (t, y)) (𝓝 (t + c, y)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [h1.eventually h.deriv_form] with p hp k
    exact (deriv_comp_add_const (fun s => (z s).1 p.2 k) c p.1).trans (hp k)
  deriv_spinor := by
    have h1 : Tendsto (fun p : ℝ × Y => (p.1 + c, p.2)) (𝓝 (t, y)) (𝓝 (t + c, y)) :=
      Continuous.tendsto (by fun_prop) _
    filter_upwards [h1.eventually h.deriv_spinor] with p hp
    exact (deriv_comp_add_const (fun s => (z s).2 p.2) c p.1).trans hp

/-- Integrals over a piece of length three, moved to the time zero. -/
theorem integral_comp_add_half (F : ℝ → ℝ) (s : ℝ) :
    ∫ t in (-(3 / 2))..(3 / 2), F (t + (s + 1 / 2)) = ∫ t in (s - 1)..(s + 2), F t := by
  rw [intervalIntegral.integral_comp_add_right]
  congr 1 <;> ring

variable [MeasurableSpace Y] [BorelSpace Y] {U : Set Y}

/-- A piece of length three of a solution for all times, moved to the time zero. -/
theorem isPathOn_comp_add_half (hz : ∀ t, ∀ y ∈ U, IsPathAt he u v b r z t y)
    (hφ : ∀ t, ∀ y ∈ U, ‖(z t).2 y‖ ≤ 2) {s D : ℝ} (hD : ∫ t in (s - 1)..(s + 2), ∫ y in U,
      (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 + r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2)
        ∂frameVolume e ≤ D * r) :
    IsPathOn he u v b r D (3 / 2) U fun t => z (t + (s + 1 / 2)) where
  isPathAt t _ y hy := (hz _ y hy).comp_add_const
  norm_le t _ y hy := hφ _ y hy
  integral_le := by
    rw [← integral_comp_add_half] at hD
    refine Eq.trans_le (intervalIntegral.integral_congr fun t _ => ?_) hD
    refine integral_congr_ae (.of_forall fun y => ?_)
    have h1 : (fun k => deriv (fun s' => (z (s' + (s + 1 / 2))).1 y k) t) =
        fun k => deriv (fun s => (z s).1 y k) (t + (s + 1 / 2)) :=
      funext fun k => deriv_comp_add_const (fun s => (z s).1 y k) _ t
    have h2 := deriv_comp_add_const (fun s => (z s).2 y) (s + 1 / 2) t
    simp only [h1, h2]

section Slab

variable [CompactSpace Y] {w : ℝ → ℝ} {F : C(ℝ × Y, ℝ)}

/-- An integral over a piece of length one is at most one with a weight over a longer piece. -/
theorem slabIntegral_le_integral_mul (hw : Continuous w) (hw0 : ∀ t, 0 ≤ w t)
    (hw1 : ∀ t, |t| ≤ 1 / 2 → w t = 1) (hU : MeasurableSet U) (hF : ∀ t, ∀ y ∈ U, 0 ≤ F (t, y))
    (s : ℝ) : slabIntegral he U s (s + 1) F ≤
      ∫ t in (-(3 / 2))..(3 / 2), ∫ y in U, w t * F (t + (s + 1 / 2), y) ∂frameVolume e := by
  let G : C(ℝ × Y, ℝ) := ⟨fun p => F (p.1 + (s + 1 / 2), p.2), F.continuous.comp (by fun_prop)⟩
  let H : C(ℝ × Y, ℝ) := ⟨fun p => w p.1 * F (p.1 + (s + 1 / 2), p.2),
    (hw.comp continuous_fst).mul G.continuous⟩
  have h1 : slabIntegral he U (-(1 / 2)) (1 / 2) G = slabIntegral he U s (s + 1) F := by
    refine (intervalIntegral.integral_comp_add_right
      (fun t => ∫ y in U, F (t, y) ∂frameVolume e) (s + 1 / 2)).trans ?_
    change _ = ∫ t in s..(s + 1), ∫ y in U, F (t, y) ∂frameVolume e
    congr 1 <;> ring
  rw [← h1]
  refine (slabIntegral_mono hU (by norm_num) fun t ht y _ => ?_).trans
    (slabIntegral_le_of_subset (F := H) hU (by norm_num) (by norm_num) (by norm_num)
      fun t _ y hy => mul_nonneg (hw0 t) (hF _ y hy))
  change F (t + (s + 1 / 2), y) ≤ w t * F (t + (s + 1 / 2), y)
  rw [hw1 t (abs_le.2 ⟨ht.1.le, ht.2.le⟩), one_mul]

/-- An integral with a weight is at most that over the piece. -/
theorem integral_mul_le_slabIntegral (hw : Continuous w) (hw1 : ∀ t, w t ≤ 1)
    (hU : MeasurableSet U) (hF : ∀ t, ∀ y ∈ U, 0 ≤ F (t, y)) (s : ℝ) :
    ∫ t in (-(3 / 2))..(3 / 2), ∫ y in U, w t * F (t + (s + 1 / 2), y) ∂frameVolume e ≤
      slabIntegral he U (s - 1) (s + 2) F := by
  let G : C(ℝ × Y, ℝ) := ⟨fun p => F (p.1 + (s + 1 / 2), p.2), F.continuous.comp (by fun_prop)⟩
  let H : C(ℝ × Y, ℝ) := ⟨fun p => w p.1 * F (p.1 + (s + 1 / 2), p.2),
    (hw.comp continuous_fst).mul G.continuous⟩
  refine (slabIntegral_mono (he := he) (F := H) (G := G) hU (by norm_num) fun t _ y hy =>
    mul_le_of_le_one_left (hF _ y hy) (hw1 t)).trans_eq ?_
  exact integral_comp_add_half (fun t => ∫ y in U, F (t, y) ∂frameVolume e) s

end Slab

/-- The density of the mass without the absolute value. -/
theorem mul_abs_one_sub_norm_sq_le {v n : Fin 3 → ℝ} {φ : ℍ[ℝ]} {κ : ℝ} (hv : v ⬝ᵥ v = 1)
    (hn : n ⬝ᵥ n = 1) (hr : 0 < r) (hκ : |κ| ≤ r) (h : ‖φ‖ ^ 2 ≤ 1 + κ / r) :
    r * |1 - ‖alphaPart v n φ‖ ^ 2| ≤ r * (1 - ‖alphaPart v n φ‖ ^ 2) + 2 * |κ| := by
  obtain ⟨-, h1, h2⟩ := norm_sq_le_and_mul_one_sub_norm_sq hv hn hr hκ h
  rcases abs_cases (1 - ‖alphaPart v n φ‖ ^ 2) with h3 | h3 <;> rw [h3.1] <;>
    linarith [abs_nonneg κ]

variable [CompactSpace Y] [T2Space Y] {ζ : Y → ℝ}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)

include hdir hn hv hb in
/-- **The derivative of the connection in the time** for solutions over a part of the manifold for
all times has an integral that is bounded by the root of the mass. -/
theorem exists_integral_mul_norm_deriv_le_of_forall (hU : IsOpen U)
    (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) (hζ0 : ∀ y, 0 ≤ ζ y) (hζU : tsupport ζ ⊆ U)
    (hvU : ∀ y ∈ U, v y ⬝ᵥ v y = 1)
    (hv0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => v x k) y = 0)
    (hb0 : ∀ y ∈ U, FrameHodge.codifferential he (fun k x => b x k) y = 0) (D κ : ℝ) :
    ∃ C, 0 < C ∧ ∀ r, C ≤ r → ∀ z, MonopoleFloer.IsSmoothFamily z →
      (∀ t, ∀ y ∈ U, IsPathAt he u v b r z t y) →
      (∀ t, ∀ y ∈ U, ‖(z t).2 y‖ ^ 2 ≤ 1 + κ / r) →
      (∀ s, ∫ t in s..(s + 1), ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
        r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e ≤ D * r) → ∀ s,
      ∫ t in s..(s + 1), ∫ y in U, ζ y * ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖
        ∂frameVolume e ≤
      C * √(C + ∫ t in (s - 1)..(s + 2), ∫ y in U,
        ζ y ^ 2 * (r * (1 - ‖alphaPath he u v z t y‖ ^ 2)) ∂frameVolume e) := by
  obtain ⟨χ, hχ, hχc, hχS, hχ0, hχ1, hχ2⟩ := exists_timeCutOff (by norm_num : (1 / 2 : ℝ) < 3 / 2)
    (by norm_num)
  obtain ⟨K, hK⟩ := exists_isCutOff_mul (he := he) (ζ := fun _ => ζ) hχ hχc hχ0
    (hζ.comp contMDiff_snd) (fun _ => hζ0) 0 0 (3 / 2) U
  have hη := hK 0 (by simpa using hχS) 0 (by simp) hζU
  simp only [add_zero] at hη
  obtain ⟨C, hC, h⟩ := exists_integral_mul_norm_deriv_le (he := he) hdir hn hv hvU hb
    (by norm_num : (0 : ℝ) < 3 / 2) hU hv0 hb0 K (3 * D) κ
  obtain ⟨Z, hZ, h₁⟩ := exists_norm_le_of_continuous fun _ : Fin 1 => hζ.continuous
  set V := (frameVolume e).real U
  have hV : 0 ≤ V := measureReal_nonneg
  refine ⟨1 + C + |κ| + 2 * |κ| * (Z ^ 2 * (3 * V)), by positivity,
    fun r hr z hs hz hφ hD s => ?_⟩
  have hr1 : C + |κ| + 1 ≤ r := by
    linarith [(by positivity : 0 ≤ 2 * |κ| * (Z ^ 2 * (3 * V)))]
  have hr0 : 0 < r := by linarith [abs_nonneg κ]
  have hκr : |κ| ≤ r := by linarith
  set c := s + 1 / 2
  have hα := isSmoothFunctionFamily_alphaPath (he := he) (u := u) hdir hv hs
  have hA : IsSmoothFunctionFamily fun t y => imQ (connectionDeriv z t y) :=
    (isSmoothFunctionFamily_connectionDeriv hs).clm_comp imQCLM
  have hE : Continuous fun t => ∫ y in U, (‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 y) t‖ ^ 2) ∂frameVolume e := by
    have hφs : IsSmoothFunctionFamily fun t => (z t).2 := hs.2
    exact continuous_setIntegral_frameVolume he U ⟨fun p => ‖imQ (connectionDeriv z p.1 p.2)‖ ^ 2 +
      r * ‖deriv (fun s => (z s).2 p.2) p.1‖ ^ 2, (hA.continuous.norm.pow 2).add
        (continuous_const.mul (hφs.deriv.continuous.norm.pow 2))⟩
  have hP := isPathOn_comp_add_half hz (fun t y hy => by
    have h2 := (norm_sq_le_and_mul_one_sub_norm_sq (hvU y hy) (hn y) hr0 hκr (hφ t y hy)).1
    exact abs_le_of_sq_le_sq' (by linarith) zero_le_two |>.2) (s := s) (D := 3 * D) (by
      have h2 := hD (s - 1)
      have h3 := hD s
      have h4 := hD (s + 1)
      rw [sub_add_cancel] at h2
      rw [add_assoc, one_add_one_eq_two] at h4
      rw [← intervalIntegral.integral_add_adjacent_intervals (b := s) (hE.intervalIntegrable _ _)
        (hE.intervalIntegrable _ _), ← intervalIntegral.integral_add_adjacent_intervals (a := s)
          (b := s + 1) (hE.intervalIntegrable _ _) (hE.intervalIntegrable _ _)]
      linarith)
  have h2 := h _ hη r (by linarith [abs_nonneg κ]) _ hP fun t _ y hy => hφ (t + c) y hy
  have hζ' : Continuous fun p : ℝ × Y => ζ p.2 := hζ.continuous.comp continuous_snd
  let P : C(ℝ × Y, ℝ) := ⟨fun p => ζ p.2 * ‖imQ (connectionDeriv z p.1 p.2)‖,
    hζ'.mul hA.continuous.norm⟩
  let M : C(ℝ × Y, ℝ) := ⟨fun p => ζ p.2 ^ 2 * (r * (1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2)),
    (hζ'.pow 2).mul (continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)))⟩
  let M' : C(ℝ × Y, ℝ) := ⟨fun p => ζ p.2 ^ 2 * (r * |1 - ‖alphaPath he u v z p.1 p.2‖ ^ 2|),
    (hζ'.pow 2).mul (continuous_const.mul (continuous_const.sub (hα.continuous.norm.pow 2)).abs)⟩
  have h3 := slabIntegral_le_integral_mul (he := he) (F := P) hχ.continuous hχ0 hχ2
    hU.measurableSet (fun t y _ => mul_nonneg (hζ0 y) (norm_nonneg _)) s
  have h4 : ∫ t in (-(3 / 2))..(3 / 2), ∫ y in U, χ t ^ 2 * M' (t + c, y) ∂frameVolume e ≤
      slabIntegral he U (s - 1) (s + 2) M' := integral_mul_le_slabIntegral (hχ.continuous.pow 2)
    (fun t => pow_le_one₀ (hχ0 t) (hχ1 t)) hU.measurableSet
    (fun t y _ => by
      change 0 ≤ ζ y ^ 2 * (r * |1 - ‖alphaPath he u v z t y‖ ^ 2|)
      positivity) s
  have h5 : slabIntegral he U (s - 1) (s + 2) M' ≤
      slabIntegral he U (s - 1) (s + 2) (M + (2 * |κ| * Z ^ 2) • 1) :=
    slabIntegral_mono hU.measurableSet (by linarith) fun t _ y hy => by
      have h8 := mul_abs_one_sub_norm_sq_le (hvU y hy) (hn y) hr0 hκr (hφ t y hy)
      have h9 := mul_le_mul_of_nonneg_left h8 (sq_nonneg (ζ y))
      have h10 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (hζ0 y)
        ((le_abs_self _).trans (h₁ 0 y)) 2) (by positivity : 0 ≤ 2 * |κ|)
      change ζ y ^ 2 * (r * |1 - ‖alphaPart (v y) (direction he u y) ((z t).2 y)‖ ^ 2|) ≤
        ζ y ^ 2 * (r * (1 - ‖alphaPart (v y) (direction he u y) ((z t).2 y)‖ ^ 2)) +
          2 * |κ| * Z ^ 2 * 1
      linarith
  rw [map_add, map_smul, slabIntegral_one, smul_eq_mul] at h5
  have h6 : ∫ t in (-(3 / 2))..(3 / 2), ∫ y in U, χ t * P (t + c, y) ∂frameVolume e ≤
      C * √(1 + ∫ t in (-(3 / 2))..(3 / 2), ∫ y in U, χ t ^ 2 * M' (t + c, y) ∂frameVolume e) := by
    refine (Eq.trans_le (intervalIntegral.integral_congr fun t _ => ?_) h2).trans_eq
      (congrArg (fun x => C * √(1 + x)) (intervalIntegral.integral_congr fun t _ => ?_))
    · refine integral_congr_ae (.of_forall fun y => ?_)
      have h7 : (fun k => deriv (fun s' => (z (s' + c)).1 y k) t) = connectionDeriv z (t + c) y :=
        funext fun k => deriv_comp_add_const (fun s => (z s).1 y k) c t
      change χ t * (ζ y * _) = χ t * ζ y * ‖imQ fun k => deriv _ _‖
      rw [mul_assoc]
      exact congrArg (fun x => χ t * (ζ y * ‖imQ x‖)) h7.symm
    · refine integral_congr_ae (.of_forall fun y => ?_)
      change (χ t * ζ y) ^ 2 * _ = χ t ^ 2 * (ζ y ^ 2 * _)
      rw [mul_pow, mul_assoc]
      rfl
  refine (h3.trans h6).trans (mul_le_mul ?_ (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    (by positivity))
  · linarith [abs_nonneg κ, (by positivity : 0 ≤ 2 * |κ| * (Z ^ 2 * (3 * V)))]
  · change _ ≤ _ + slabIntegral he U (s - 1) (s + 2) M
    have h8 : 2 * |κ| * Z ^ 2 * ((s + 2 - (s - 1)) * V) = 2 * |κ| * (Z ^ 2 * (3 * V)) := by ring
    linarith [abs_nonneg κ]

end SeibergWitten.LargeField
