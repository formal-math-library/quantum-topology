/-
The curvature of a solution over an open set of the cylinder.
-/
import Canon.Lemmas.SeibergWitten.Compactness.FrameFamily
import Canon.Lemmas.SeibergWitten.LargeField.CylinderCurvature
import Canon.Lemmas.SeibergWitten.LargeField.InteriorBarrier
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.SeibergWitten.LargeField.CylinderCurvature.Basic

/-!
# The curvature inside an open set

Let `(a, φ)` be a solution with the perturbation `r v - b` near the points of a compact set of the
cylinder, for large `r`.  If its energy is at most a multiple of `r²`, the excess of its curvature
is at most a multiple of `r` inside.  If moreover the integral of `r |1 - |α|²|` is bounded, the
excess is at most a multiple of `√r`.  The constants are the same for a compact family of
structures.

## Main results

* `SeibergWitten.LargeField.exists_curvatureExcess_le_mul_inside`: the bound from the energy.
* `SeibergWitten.LargeField.exists_curvatureExcess_le_sqrt_inside`: the bound from the integral.
-/

open scoped Manifold ContDiff RealInnerProductSpace Matrix
open Set Quaternion Manifold MeasureTheory FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- An exponential function is small inside a level set which is not too small. -/
theorem four_mul_mul_exp_le_one {D δ d r Λ : ℝ} (hδ : 0 < δ) (hd : 0 < d) (hr : 1 ≤ r)
    (h : 96 * D * (8 / δ) ^ 4 ≤ Λ) (hΛ : Λ ≤ d ^ 4 * √r) :
    4 * (D * r) * Real.exp (-(δ * √r * (d / 8))) ≤ 1 := by
  have hr0 : 0 < r := by linarith
  have hq : √r ^ 2 = r := Real.sq_sqrt hr0.le
  have hq1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  have h1 := Real.pow_div_factorial_le_exp (δ * √r * (d / 8)) (by positivity) 4
  have h2 : (δ * √r * (d / 8)) ^ 4 / (Nat.factorial 4 : ℝ) =
      (δ / 8) ^ 4 * (d ^ 4 * √r) * √r * r / 24 := by
    rw [← hq]
    norm_num [Nat.factorial]
    ring
  rw [h2] at h1
  rw [Real.exp_neg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
  refine le_trans ?_ h1
  have h3 : 96 * D ≤ (δ / 8) ^ 4 * (d ^ 4 * √r) := by
    have h4 := mul_le_mul_of_nonneg_left (h.trans hΛ) (by positivity : 0 ≤ (δ / 8) ^ 4)
    have h5 : (δ / 8) ^ 4 * (96 * D * (8 / δ) ^ 4) = 96 * D := by field_simp
    linarith
  have h4 : 96 * D * 1 ≤ (δ / 8) ^ 4 * (d ^ 4 * √r) * √r := by gcongr
  have h5 := mul_le_mul_of_nonneg_right h4 hr0.le
  linarith

/-- The scale `ρ` is small compared with a level which is not too small. -/
theorem le_mul_of_level {d l r ε ρ Λ : ℝ} (hd : 0 < d) (hr : 1 ≤ r) (hε : 0 < ε)
    (hl : ρ ^ 2 * √r = l) (h : l ^ 2 / ε ^ 4 ≤ Λ) (hΛ : Λ ≤ d ^ 4 * √r) : ρ ≤ ε * d := by
  have hq1 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  refine le_of_pow_le_pow_left₀ four_ne_zero (by positivity) ?_
  have h1 := (div_le_iff₀ (by positivity)).1 (h.trans hΛ)
  have h2 : √r * (ρ ^ 4 * √r) ≤ √r * (ε * d) ^ 4 := by
    rw [← hl] at h1
    linarith
  refine le_trans ?_ (le_of_mul_le_mul_left h2 (by positivity))
  exact le_mul_of_one_le_right (by positivity) hq1

/-- The barrier bounds the smooth positive part of the excess `x`; here `A` is the square of the
length of the spinor. -/
theorem smoothPositivePart_le_of_barrier {κ l r N x A k : ℝ} (hκ : 0 ≤ κ) (hl : 0 ≤ l) (hN : 0 ≤ N)
    (hr : 0 < r) (hk : κ + l + 1 ≤ k) (hA : A ≤ 1 + l / r)
    (h : x ≤ 3 * N * (1 - A + κ / r) + κ + 1) :
    smoothPositivePart (r * (x - k)) ≤ 6 * N * (r * |1 - A|) + (6 * N * k + 1) := by
  have h1 := mul_le_mul_of_nonneg_left hA hr.le
  have h2 : r * (1 + l / r) = r + l := by field_simp
  have h3 : 0 ≤ r * (1 - A) + k := by linarith
  have h4 := mul_le_mul_of_nonneg_left h hr.le
  have h5 : r * (3 * N * (1 - A + κ / r) + κ + 1) = 3 * N * (r * (1 - A) + κ) + r * (κ + 1) := by
    field_simp
    ring
  have h6 := mul_le_mul_of_nonneg_left hk hr.le
  have h7 := mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 3 * N)
  have h8 : 0 ≤ r * l := by positivity
  have h9 : 0 ≤ 3 * N * l := by positivity
  have h10 := smoothPositivePart_le (x := r * (x - k)) (y := 3 * N * (r * (1 - A) + k))
    (by positivity) (by linarith)
  have h11 : 6 * N * (r * (1 - A)) ≤ 6 * N * (r * |1 - A|) := by
    gcongr
    exact le_abs_self _
  linarith

section Single

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ}
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)

include hn hv1 in
/-- The excess of a solution is bounded by the derivative of the connection in the time. -/
theorem mul_curvatureExcess_le {K r : ℝ} (hr : 1 ≤ r) {z : ℝ → MonopoleFloer.Field Y} {t : ℝ}
    {y : Y} (hz : IsPathAt he u v b r z t y) (hφ : ‖(z t).2 y‖ ^ 2 ≤ 2) (hb : ‖b y‖ ≤ K) :
    smoothPositivePart (r * curvatureExcess he u v r z t y) ≤
      4 * (∑ k, deriv (fun s => (z s).1 y k) t ^ 2) + (35 + 4 * K) * r ^ 2 := by
  have hr0 : 0 < r := zero_lt_one.trans_le hr
  have hr2 : r ≤ r ^ 2 := le_self_pow₀ hr two_ne_zero
  have hK : 0 ≤ K := (norm_nonneg _).trans hb
  have hf0 : 0 ≤ ∑ k, deriv (fun s => (z s).1 y k) t ^ 2 := Finset.sum_nonneg fun k _ => sq_nonneg _
  set f := ∑ k, deriv (fun s => (z s).1 y k) t ^ 2
  have h1 (k : Fin 3) : |antiSelfDual he u (fun t => (z t).1) t y k| ≤ f / r + 4 * r + K := by
    have h2 := abs_le.1 (abs_deriv_add_starCurvature_le hn hv1 hr0.le hz k)
    have h3 := mul_le_mul_of_nonneg_left hφ hr0.le
    have h5 : deriv (fun s => (z s).1 y k) t ^ 2 / r ≤ f / r := by
      gcongr
      exact Finset.single_le_sum (f := fun k => deriv (fun s => (z s).1 y k) t ^ 2)
        (fun k _ => sq_nonneg _) (Finset.mem_univ k)
    have h6 (x : ℝ) : 2 * x ≤ x ^ 2 / r + r := by
      rw [div_add' _ _ _ hr0.ne', le_div_iff₀ hr0]
      linarith [sq_nonneg (x - r)]
    have h7 := h6 (deriv (fun s => (z s).1 y k) t)
    have h8 := h6 (-deriv (fun s => (z s).1 y k) t)
    rw [neg_sq] at h8
    rw [antiSelfDual]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have h2 := mul_le_mul_of_nonneg_left
    (curvatureExcess_le_of_abs_le (v := v) hn hv1 hr h1) hr0.le
  have h3 := mul_le_mul_of_nonneg_left hφ (by positivity : 0 ≤ r * (4 * r))
  have h4 : r * (f / r) = f := mul_div_cancel₀ _ hr0.ne'
  have h5 : K * r ≤ K * r ^ 2 := by gcongr
  have h6 := smoothPositivePart_le (x := r * curvatureExcess he u v r z t y)
    (y := 2 * f + (17 + 2 * K) * r ^ 2) (by positivity) (by linarith)
  linarith

end Single

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {M : Set W}
  {e : W → Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : ∀ w, IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ (e w) univ}
  {u : W → (x : Y) → TangentSpace (𝓡 3) x} {v b : W → Y → Fin 3 → ℝ} (hE : IsFrameFamily e)
  (hdir : ∀ w, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction (he w) (u w)))
  (hn : ∀ w y, direction (he w) (u w) y ⬝ᵥ direction (he w) (u w) y = 1) (hM : IsCompact M)
  (hv : IsSmoothFunctionFamily v) (hv1 : ∀ w y, v w y ⬝ᵥ v w y = 1) (hb : IsSmoothFunctionFamily b)
  {A B : Set (ℝ × Y)} (hB : IsCompact B) (hA : IsCompact A) (hAB : A ⊆ interior B)

omit [T2Space Y] in
include he hE hM hB in
/-- The volume of a compact set, for a compact family of frames. -/
theorem exists_measureReal_le : ∃ V, 0 ≤ V ∧ ∀ w ∈ M,
    (volume.prod (frameVolume (e w))).real B ≤ V := by
  obtain ⟨R, hR⟩ := hB.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨e₀, he₀, h⟩ := hE
  obtain ⟨C, hC, h1⟩ := exists_bound_frameVolume_family he₀ he h hM
  refine ⟨2 * |R| * (C * (frameVolume e₀).real univ), by positivity, fun w hw => ?_⟩
  have := isLocallyFiniteMeasure_frameVolume (he w)
  have h2 : B ⊆ Icc (-|R|) |R| ×ˢ univ := fun p hp =>
    ⟨abs_le.1 ((hR p hp).trans (le_abs_self R)), mem_univ _⟩
  have h3 : (volume.prod (frameVolume (e w))).real (Icc (-|R|) |R| ×ˢ univ) =
      2 * |R| * (frameVolume (e w)).real univ := by
    rw [measureReal_prod_prod, Real.volume_real_Icc_of_le (neg_le_self (abs_nonneg R))]
    ring
  refine (measureReal_mono h2 ?_).trans (h3.trans_le (by gcongr; exact (h1 w hw).2))
  exact (isCompact_Icc.prod isCompact_univ).measure_lt_top.ne

include hE hdir hn hM hv hv1 hb hB hA hAB in
/-- **The excess inside a compact set is at most a multiple of `r`** if the energy is at most a
multiple of `r ^ 2`. -/
theorem exists_curvatureExcess_le_mul_inside (E : ℝ) : ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ z,
    (∀ p ∈ B, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) →
    (∀ p ∈ B, ‖(z p.1).2 p.2‖ ^ 2 ≤ 2) →
    ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 ∂(volume.prod (frameVolume (e w))) ≤
      E * r ^ 2 →
    ∀ p ∈ A, curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤ κ * r := by
  obtain ⟨f, hf, hf01, hfA, L, hL, hLB, hfL⟩ := exists_cutoff isOpen_interior hA hAB
  obtain ⟨D, hD, h⟩ := exists_le_metricLaplacian_curvatureExcess_family (he := he) hE hdir hn hM hv
    hv1 hb
  have hfT : tsupport (fun p : ℝ × Y => f p.1 p.2) ⊆ L :=
    closure_minimal (fun p hp => by_contra fun h => hp (hfL p h)) hL.isClosed
  have hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2 :=
    hL.of_isClosed_subset (isClosed_tsupport _) hfT
  have hTB := hfT.trans (hLB.trans interior_subset)
  obtain ⟨C, hC, H⟩ := exists_pow_mul_le_integral he hE hM hf hf01 hfc
  obtain ⟨K, hK, hbK⟩ := exists_norm_le_of_isCompact hM (f := fun _ : Unit => b) fun _ => hb
  obtain ⟨V, hV, hVB⟩ := exists_measureReal_le (he := he) hE hM hB
  set Q := C * ((1 + D ^ 2) * (4 * |E| + (35 + 4 * K) * V) + (3 * D + 2))
  have hQ : 0 ≤ Q := by positivity
  refine ⟨Q + D + 1, by positivity, fun w hw r hr z hz hφ hI p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hzs := (hz p (interior_subset (hAB hp))).smooth
  have hws : IsSmoothFunctionFamily (curvatureExcess (he w) (u w) (v w) r z) :=
    isSmoothFunctionFamily_curvatureExcess (hdir w) (hv.contMDiff w) hzs
  have hg : IsSmoothFunctionFamily fun t y => r * curvatureExcess (he w) (u w) (v w) r z t y :=
    hws.const_smul r
  have hu : IsSmoothFunctionFamily fun t y =>
      smoothPositivePart (r * curvatureExcess (he w) (u w) (v w) r z t y) :=
    (isSmoothFunctionFamily_sqrt_one_add_sq hg).add hg
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hzs.1
  have hd : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
    continuous_finsetSum _ fun k _ => (ha.clm_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv.continuous.pow 2
  have := isLocallyFiniteMeasure_frameVolume (he w)
  have hT : IsCompact (tsupport fun p : ℝ × Y => f p.1 p.2) := hfc
  have hI' : ∫ p in tsupport fun p : ℝ × Y => f p.1 p.2,
      smoothPositivePart (r * curvatureExcess (he w) (u w) (v w) r z p.1 p.2)
        ∂(volume.prod (frameVolume (e w))) ≤ (4 * |E| + (35 + 4 * K) * V) * r ^ 2 := by
    have h1 : Continuous fun p : ℝ × Y => 4 * (∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2) +
        (35 + 4 * K) * r ^ 2 := (continuous_const.mul hd).add continuous_const
    refine (setIntegral_mono_on (hu.continuous.continuousOn.integrableOn_compact hT)
      (h1.continuousOn.integrableOn_compact hT) hT.measurableSet fun p hp =>
        mul_curvatureExcess_le (hn w) (hv1 w) hr1 (hz p (hTB hp)) (hφ p (hTB hp))
          (hbK () w hw p.2)).trans ?_
    refine (setIntegral_mono_set (h1.continuousOn.integrableOn_compact hB)
      (.of_forall fun p => ?_) hTB.eventuallyLE).trans ?_
    · have := Finset.sum_nonneg fun k (_ : k ∈ Finset.univ) =>
        sq_nonneg (deriv (fun s => (z s).1 p.2 k) p.1)
      positivity
    · have h4 : IntegrableOn (fun p : ℝ × Y => 4 * ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2) B
          (volume.prod (frameVolume (e w))) :=
        (continuous_const.mul hd).continuousOn.integrableOn_compact hB
      rw [integral_add h4 (integrableOn_const hB.measure_lt_top.ne), integral_const_mul,
        setIntegral_const, smul_eq_mul]
      have h2 := mul_le_mul_of_nonneg_right (le_abs_self E) (sq_nonneg r)
      have h3 := mul_le_mul_of_nonneg_right (hVB w hw)
        (by positivity : 0 ≤ (35 + 4 * K) * r ^ 2)
      linarith
  have key := H w hw _ hu (fun t y => (smoothPositivePart_pos _).le) ((3 * D + 2) * r ^ 2) D
    (by positivity) hD.le (fun q hq => ?_) p.1 p.2
  · rw [hfA p hp, one_pow, one_mul] at key
    have h1 := mul_le_mul_of_nonneg_left hI' (by positivity : 0 ≤ C * (1 + D ^ 2))
    have h3 := two_mul_le_smoothPositivePart (r * curvatureExcess (he w) (u w) (v w) r z p.1 p.2)
    have h4 : r * (2 * curvatureExcess (he w) (u w) (v w) r z p.1 p.2) ≤ r * (Q * r) := by
      simp only [Q]
      linarith
    have h5 := le_of_mul_le_mul_left h4 hr0
    have h6 : 0 ≤ Q * r := by positivity
    have h7 : 0 ≤ (D + 1) * r := by positivity
    linarith
  · have hq' := hTB hq
    have h1 := le_of_smoothPositivePart_bounds (k := 0)
      (w := curvatureExcess (he w) (u w) (v w) r z q.1 q.2) hD.le le_rfl hr1
      (m := ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖) ?_
      (h w hw r (by linarith) z q.1 q.2 (hz q hq') (hφ q hq')) (L' := metricLaplacian (he w)
        (fun t y => smoothPositivePart (r * curvatureExcess (he w) (u w) (v w) r z t y)) q.1 q.2) ?_
    · simpa using h1
    · have h1 := norm_sq_spinor_eq (he := he w) (u := u w) (z := z) (hn w) (hv1 w) q.1 q.2
      linarith [hφ q hq', sq_nonneg ‖betaPath (he w) (u w) (v w) z q.1 q.2‖]
    · have h1 := mul_metricLaplacian_le_smoothPositivePart (he w) hg q.1 q.2
      rw [metricLaplacian_const_mul (he w) hws] at h1
      simpa using h1

include hE hdir hn hM hv hv1 hb hB in
/-- **The improved bound of the excess** at a point of a level set which is not too small, where the
excess is comparable with its maximum over the points of similar height. -/
theorem exists_curvatureExcess_le_of_level {f : ℝ → Y → ℝ} (hf : IsSmoothFunctionFamily f)
    (hf1 : ∀ t y, f t y ≤ 1) (hfc : HasCompactSupport fun p : ℝ × Y => f p.1 p.2)
    (hfB : (tsupport fun p : ℝ × Y => f p.1 p.2) ⊆ B) {l : ℝ} (hl : 0 ≤ l) (D E : ℝ) :
    ∃ κ Λ, 0 < κ ∧ 0 ≤ Λ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ z,
    (∀ p ∈ B, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) →
    (∀ p ∈ B, ‖(z p.1).2 p.2‖ ^ 2 ≤ 1 + l / r) →
    (∀ p ∈ B, r * ‖betaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 ≤ l) →
    ∫ p in B, r * |1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2|
      ∂(volume.prod (frameVolume (e w))) ≤ E → ∀ p : ℝ × Y, 0 < f p.1 p.2 →
    Λ ≤ f p.1 p.2 ^ 4 * √r → 0 ≤ curvatureExcess (he w) (u w) (v w) r z p.1 p.2 →
    curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤ D * r →
    (∀ q : ℝ × Y, 3 / 4 * f p.1 p.2 ≤ f q.1 q.2 → curvatureExcess (he w) (u w) (v w) r z q.1 q.2 ≤
      4 * curvatureExcess (he w) (u w) (v w) r z p.1 p.2) →
    curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤ κ * √r := by
  obtain ⟨D₀, hD₀, h⟩ := exists_le_metricLaplacian_curvatureExcess_family (he := he) hE hdir hn hM
    hv hv1 hb
  obtain ⟨κ₁, hκ₁, hbar⟩ :=
    exists_curvatureExcess_le_barrier_inside (he := he) hE hdir hn hM hv hv1 hb hl
  obtain ⟨δ, hδ, hX⟩ := exists_levelBarrier (he := he) hE hM hf hfc
  obtain ⟨C, ρ₀, hC, hρ₀, H⟩ := exists_le_integral_level he hE hM hf hf1 hfc
  obtain ⟨V, hV, hVB⟩ := exists_measureReal_le (he := he) hE hM hB
  set k := κ₁ + l + 1
  have hk : 0 < k := by positivity
  set E' := |E| + k * V
  have hE' : 0 ≤ E' := by positivity
  set l' := 48 * C * E' + 1
  have hl' : 1 ≤ l' := by
    have : 0 ≤ 48 * C * E' := by positivity
    exact le_add_of_nonneg_left this
  set P := 2 * D₀ * k + 3 * D₀ + 2
  set ε := min ρ₀ (1 / (32 * C))
  have hε0 : 0 < ε := by positivity
  set Λ := l' ^ 2 / ε ^ 4 + 96 * |D| * (8 / δ) ^ 4
  have hΛ1 : l' ^ 2 / ε ^ 4 ≤ Λ := le_add_of_nonneg_right (by positivity)
  have hΛ2 : 96 * |D| * (8 / δ) ^ 4 ≤ Λ := le_add_of_nonneg_left (by positivity)
  set Q := k + C * (1 + D₀ ^ 2) * V + C * l' * |P|
  have hQ : 0 ≤ Q := by positivity
  have p2 : 0 ≤ 48 * C * E' * D₀ ^ 2 := by positivity
  refine ⟨3 * (1 + Q) + κ₁ + l + D₀ + 48 * C * E' * D₀ ^ 2, Λ, by positivity, by positivity,
    fun w hw r hr z hz hφ hβ hI p hd hΛ hx hxD hxN => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hq1 : 1 ≤ √r := Real.one_le_sqrt.2 hr1
  have hq0 : 0 < √r := zero_lt_one.trans_le hq1
  have hdB : {q : ℝ × Y | 3 / 4 * f p.1 p.2 ≤ f q.1 q.2} ⊆ tsupport fun p : ℝ × Y => f p.1 p.2 :=
    fun q (hq : 3 / 4 * f p.1 p.2 ≤ f q.1 q.2) => subset_tsupport _ (ne_of_gt
        ((mul_pos (by norm_num) hd).trans_le hq))
  have hdd : {q : ℝ × Y | 7 / 8 * f p.1 p.2 ≤ f q.1 q.2} ⊆
      {q : ℝ × Y | 3 / 4 * f p.1 p.2 ≤ f q.1 q.2} :=
    fun q (hq : 7 / 8 * f p.1 p.2 ≤ f q.1 q.2) =>
      show 3 / 4 * f p.1 p.2 ≤ f q.1 q.2 from (mul_le_mul_of_nonneg_right (by norm_num) hd.le).trans
          hq
  have hT : IsCompact {q : ℝ × Y | 7 / 8 * f p.1 p.2 ≤ f q.1 q.2} :=
    hfc.isCompact.of_isClosed_subset (isClosed_le continuous_const hf.continuous) (hdd.trans hdB)
  have hpd : 3 / 4 * f p.1 p.2 ≤ f p.1 p.2 := mul_le_of_le_one_left hd.le (by norm_num)
  have hzs := (hz p (hfB (hdB hpd))).smooth
  have hws : IsSmoothFunctionFamily (curvatureExcess (he w) (u w) (v w) r z) :=
    isSmoothFunctionFamily_curvatureExcess (hdir w) (hv.contMDiff w) hzs
  have hα1 (q : ℝ × Y) (hq : q ∈ B) :
      ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2 ≤ 1 + l / r := by
    have h1 := norm_sq_spinor_eq (he := he w) (u := u w) (z := z) (hn w) (hv1 w) q.1 q.2
    linarith [hφ q hq, sq_nonneg ‖betaPath (he w) (u w) (v w) z q.1 q.2‖]
  set x := curvatureExcess (he w) (u w) (v w) r z
  obtain ⟨hXs, hXΔ⟩ := hX w hw r hr1 (4 * x p.1 p.2) (3 / 4 * f p.1 p.2) (by positivity) _ rfl
  have key1 := hbar w hw r (by linarith) z (4 * x p.1 p.2) _
    {q : ℝ × Y | 3 / 4 * f p.1 p.2 ≤ f q.1 q.2} {q : ℝ × Y | 3 / 4 * f p.1 p.2 < f q.1 q.2}
    (hfc.isCompact.of_isClosed_subset (isClosed_le continuous_const hf.continuous) hdB)
    (isOpen_lt continuous_const hf.continuous) (fun q (hq : _ < f q.1 q.2) => hq.le) (by positivity)
    hXs (fun _ _ => by positivity) hXΔ (fun q hq => hz q (hfB (hdB hq)))
    (fun q hq => hφ q (hfB (hdB hq))) (fun q hq => hβ q (hfB (hdB hq))) hxN
    (fun q hq hq' => by
      have h2 : f q.1 q.2 - 3 / 4 * f p.1 p.2 = 0 := sub_eq_zero.2 (le_antisymm (not_lt.1 hq') hq)
      simpa [h2] using hxN q hq)
  have hle (q : ℝ × Y) (hq : q ∈ {q : ℝ × Y | 7 / 8 * f p.1 p.2 ≤ f q.1 q.2}) :
      smoothPositivePart (r * (x q.1 q.2 - k)) ≤ 6 * (4 * x p.1 p.2) *
        (r * |1 - ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2|) +
          (6 * (4 * x p.1 p.2) * k + 1) := by
    refine smoothPositivePart_le_of_barrier hκ₁.le hl (by positivity) hr0 le_rfl
      (hα1 q (hfB (hdB (hdd hq)))) ((key1 q (hdd hq)).trans (add_le_add le_rfl ?_))
    refine le_trans ?_ (four_mul_mul_exp_le_one hδ hd hr1 hΛ2 hΛ)
    have h4 := hxD.trans (mul_le_mul_of_nonneg_right (le_abs_self D) hr0.le)
    gcongr
    linarith [show 7 / 8 * f p.1 p.2 ≤ f q.1 q.2 from hq]
  have hc : IsSmoothFunctionFamily fun (_ : ℝ) (_ : Y) => k := contMDiff_const
  have hg : IsSmoothFunctionFamily fun t y => r * (x t y - k) := (hws.sub hc).const_smul r
  have hu : IsSmoothFunctionFamily fun t y => smoothPositivePart (r * (x t y - k)) :=
    (isSmoothFunctionFamily_sqrt_one_add_sq hg).add hg
  have hI' : ∫ q in {q : ℝ × Y | 7 / 8 * f p.1 p.2 ≤ f q.1 q.2},
      smoothPositivePart (r * (x q.1 q.2 - k)) ∂(volume.prod (frameVolume (e w))) ≤
        6 * (4 * x p.1 p.2) * E' + V := by
    have := isLocallyFiniteMeasure_frameVolume (he w)
    have h1 : Continuous fun q : ℝ × Y => 6 * (4 * x p.1 p.2) *
        (r * |1 - ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2|) :=
      continuous_const.mul (continuous_const.mul (continuous_const.sub
        (isSmoothFunctionFamily_norm_sq (isSmoothFunctionFamily_alphaPath (he := he w) (u := u w)
          (hdir w) (hv.contMDiff w) hzs)).continuous).abs)
    have h2 : Continuous fun q : ℝ × Y => 6 * (4 * x p.1 p.2) *
        (r * |1 - ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖ ^ 2|) + (6 * (4 * x p.1 p.2) * k + 1) :=
      h1.add continuous_const
    refine (setIntegral_mono_on (hu.continuous.continuousOn.integrableOn_compact hT)
      (h2.continuousOn.integrableOn_compact hT) hT.measurableSet hle).trans ?_
    refine (setIntegral_mono_set (h2.continuousOn.integrableOn_compact hB)
      (.of_forall fun q => by positivity) ((hdd.trans hdB).trans hfB).eventuallyLE).trans ?_
    rw [integral_add (h1.continuousOn.integrableOn_compact hB)
      (integrableOn_const hB.measure_lt_top.ne), integral_const_mul, setIntegral_const, smul_eq_mul]
    have h4 := mul_le_mul_of_nonneg_left (hI.trans (le_abs_self E))
      (by positivity : 0 ≤ 6 * (4 * x p.1 p.2))
    have h5 := mul_le_mul_of_nonneg_right (hVB w hw)
      (by positivity : 0 ≤ 6 * (4 * x p.1 p.2) * k + 1)
    simp only [E']
    linarith
  set ρ := √(l' / √r) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ2 : ρ ^ 2 * √r = l' := by
    rw [hρ, Real.sq_sqrt (by positivity), div_mul_cancel₀ _ hq0.ne']
  have hρε := le_mul_of_level hd hr1 hε0 hρ2 hΛ1 hΛ
  have key := H w hw _ hu (fun t y => (smoothPositivePart_pos _).le) p _ (P * r ^ 2) D₀
    (2 * (r * (4 * x p.1 p.2)) + 1) ρ rfl hd (by positivity) hD₀.le (by positivity) hρ0
    (hρε.trans (by gcongr; exact min_le_left _ _)) fun q hq => ⟨?_, ?_⟩
  · have h1 : C * (ρ / f p.1 p.2) ≤ 1 / 32 := by
      have h2 : ρ / f p.1 p.2 ≤ 1 / (32 * C) :=
        (div_le_iff₀ hd).2 (hρε.trans (by gcongr; exact min_le_right _ _))
      have h3 := mul_le_mul_of_nonneg_left h2 hC.le
      have h4 : C * (1 / (32 * C)) = 1 / 32 := by field_simp
      exact h3.trans h4.le
    have h2 := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ 2 * (r * (4 * x p.1 p.2)) + 1)
    have h3 := mul_le_mul_of_nonneg_left hI' (by positivity : 0 ≤ C * ((ρ ^ 4)⁻¹ + D₀ ^ 2))
    have h4 := two_mul_le_smoothPositivePart (r * (x p.1 p.2 - k))
    have h5 := le_eighth_of_mean_value (C := C) (D := D₀) (k := k) (E := E') (V := V)
      (M := 4 * x p.1 p.2) (B := P) (l := l') (ρ := ρ) (r := r) (w := x p.1 p.2 - x p.1 p.2 / 8 - 1)
      hC.le hk.le hE' hV (by positivity) hr1 rfl (by linarith) hρ2 (by linarith)
    have h6 : x p.1 p.2 ≤ 3 * (1 + Q) * √r := by
      simp only [Q]
      linarith
    have h7 : 0 ≤ (κ₁ + l + D₀ + 48 * C * E' * D₀ ^ 2) * √r := by positivity
    linarith
  · refine smoothPositivePart_le (by positivity) (mul_le_mul_of_nonneg_left ?_ hr0.le)
    linarith [hxN q (hdd hq)]
  · have hq' := hfB (hdB (hdd hq))
    have h1 : l / r ≤ 1 := (div_le_one hr0).2 (by linarith)
    refine le_of_smoothPositivePart_bounds (w := x q.1 q.2)
      (m := ‖alphaPath (he w) (u w) (v w) z q.1 q.2‖) hD₀.le hk.le hr1 ?_
      (h w hw r (by linarith) z q.1 q.2 (hz q hq') ?_) ?_
    · linarith [hα1 q hq']
    · linarith [hφ q hq']
    · have h2 := mul_metricLaplacian_le_smoothPositivePart (he w) hg q.1 q.2
      rwa [metricLaplacian_const_mul (he w) (hws.sub hc), metricLaplacian_sub (he w) hws hc,
        metricLaplacian_const, sub_zero] at h2

include hE hdir hn hM hv hv1 hb hB hA hAB in
/-- **The excess inside a compact set is at most a multiple of `√r`** if the integral of
`r |1 - |α|²|` is bounded. -/
theorem exists_curvatureExcess_le_sqrt_inside {l D : ℝ} (hl : 0 ≤ l) (hD : 0 ≤ D) (E : ℝ) :
    ∃ κ, 0 < κ ∧ ∀ w ∈ M, ∀ r, κ ≤ r → ∀ z,
    (∀ p ∈ B, IsPathAt (he w) (u w) (v w) (b w) r z p.1 p.2) →
    (∀ p ∈ B, ‖(z p.1).2 p.2‖ ^ 2 ≤ 1 + l / r) →
    (∀ p ∈ B, r * ‖betaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2 ≤ l) →
    (∀ p ∈ B, curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤ D * r) →
    ∫ p in B, r * |1 - ‖alphaPath (he w) (u w) (v w) z p.1 p.2‖ ^ 2|
      ∂(volume.prod (frameVolume (e w))) ≤ E →
    ∀ p ∈ A, curvatureExcess (he w) (u w) (v w) r z p.1 p.2 ≤ κ * √r := by
  obtain ⟨f, hf, hf01, hfA, L, hL, hLB, hfL⟩ := exists_cutoff isOpen_interior hA hAB
  have hfT : tsupport (fun p : ℝ × Y => f p.1 p.2) ⊆ L :=
    closure_minimal (fun p hp => by_contra fun h => hp (hfL p h)) hL.isClosed
  have hLB' := hLB.trans interior_subset
  obtain ⟨κ, Λ, hκ, hΛ, h⟩ := exists_curvatureExcess_le_of_level (he := he) hE hdir hn hM hv hv1 hb
    hB hf (fun t y => (hf01 t y).2) (hL.of_isClosed_subset (isClosed_tsupport _) hfT)
    (hfT.trans hLB') hl D E
  refine ⟨κ + D * Λ, by positivity, fun w hw r hr z hz hφ hβ hD' hI p hp => ?_⟩
  have hDΛ : 0 ≤ D * Λ := by positivity
  have hr0 : 0 < r := (add_pos_of_pos_of_nonneg hκ hDΛ).trans_le hr
  have hws : IsSmoothFunctionFamily (curvatureExcess (he w) (u w) (v w) r z) :=
    isSmoothFunctionFamily_curvatureExcess (hdir w) (hv.contMDiff w)
      (hz p (interior_subset (hAB hp))).smooth
  set x := curvatureExcess (he w) (u w) (v w) r z
  have hpL : p ∈ L := by_contra fun h => by simpa [hfA p hp] using hfL p h
  obtain ⟨p₀, hp₀, hm⟩ := hL.exists_isMaxOn ⟨p, hpL⟩
    ((hf.continuous.pow 4).mul hws.continuous).continuousOn
  have hm' (q : ℝ × Y) (hq : q ∈ L) :
      f q.1 q.2 ^ 4 * x q.1 q.2 ≤ f p₀.1 p₀.2 ^ 4 * x p₀.1 p₀.2 := hm hq
  have h1 := hm' p hpL
  rw [hfA p hp, one_pow, one_mul] at h1
  refine h1.trans ?_
  obtain ⟨hd0, hd1⟩ := hf01 p₀.1 p₀.2
  have hκr : 0 ≤ κ * √r := by positivity
  have hDr : 0 ≤ D * Λ * √r := by positivity
  rcases le_or_gt (x p₀.1 p₀.2) 0 with hx | hx
  · linarith [mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hd0 4) hx]
  rcases le_or_gt (f p₀.1 p₀.2 ^ 4 * √r) Λ with hd | hd
  · have h2 := mul_le_mul_of_nonneg_left (hD' p₀ (hLB' hp₀)) (pow_nonneg hd0 4)
    have h3 := mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ D * √r)
    have h4 : D * √r * (f p₀.1 p₀.2 ^ 4 * √r) = f p₀.1 p₀.2 ^ 4 * (D * r) := by
      linear_combination D * f p₀.1 p₀.2 ^ 4 * Real.sq_sqrt hr0.le
    linarith
  have hd' : 0 < f p₀.1 p₀.2 := hd0.lt_of_ne' fun h => by
    rw [h] at hd
    norm_num at hd
    exact hΛ.not_gt hd
  have key := h w hw r ((le_add_of_nonneg_right hDΛ).trans hr) z hz hφ hβ hI p₀ hd' hd.le hx.le
      (hD' p₀ (hLB' hp₀))
    fun q hq => ?_
  · have h2 := mul_le_of_le_one_left hx.le (pow_le_one₀ hd0 hd1 : f p₀.1 p₀.2 ^ 4 ≤ 1)
    linarith
  · rcases le_total (x q.1 q.2) 0 with h2 | h2
    · exact h2.trans (mul_nonneg (by norm_num) hx.le)
    have hqL : q ∈ L := by_contra fun h => by
      rw [hfL q h] at hq
      linarith
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq 4) h2
    have h4 : f p₀.1 p₀.2 ^ 4 * (81 / 256 * x q.1 q.2) ≤ f p₀.1 p₀.2 ^ 4 * x p₀.1 p₀.2 := by
      linarith [h3.trans (hm' q hqL)]
    linarith [le_of_mul_le_mul_left h4 (by positivity)]

end SeibergWitten.LargeField
