/-
The excess of the curvature inside a compact set, for a field that changes in time.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.Excess
import Canon.Lemmas.SeibergWitten.MovingPath.PointBounds
import Canon.Lemmas.SeibergWitten.MovingPath.SharpExcess

/-!
# The excess inside a compact set for a moving field

Let `(a, φ)` be a solution with the perturbation `r l v`, where the unit field `v` and the length
`l` change in time. If the energy is at most a multiple of `r²`, the excess of the curvature is at
most a multiple of `r` inside. The constant depends only on the bounds for the derivatives of the
field.

## Main results

* `SeibergWitten.MovingPath.exists_excess_le_mul_inside`: the bound from the energy.
* `SeibergWitten.MovingPath.exists_isExcessAt`: the inequalities of the sharp bound.
-/

open Manifold MeasureTheory MonopoleFloer Quaternion FurtherProofs.MonopoleKnot Set
open SeibergWitten.LargeField
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.MovingPath

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {r D : ℝ}
  {z : ℝ → MonopoleFloer.Field Y} {t : ℝ} {y : Y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

omit [IsManifold (𝓡 3) ∞ Y] in
theorem IsFieldAt.mono {D' : ℝ} (h : IsFieldAt e D l v t y) (hD : D ≤ D') :
    IsFieldAt e D' l v t y :=
  ⟨h.smooth_length, h.smooth_direction, h.eventually_dotProduct_self,
    h.one_le.trans (mul_le_mul_of_nonneg_right hD h.length_bounds.2.1.le),
    h.derivSize_length_le.trans hD, h.derivSize_direction_le.trans hD⟩

omit [IsManifold (𝓡 3) ∞ Y] in
theorem isSmoothFunctionFamily_defect (hl : IsSmoothFunctionFamily l) (hz : IsSmoothFamily z) :
    IsSmoothFunctionFamily (defect l z) :=
  hl.sub (isSmoothFunctionFamily_norm_sq (f := fun t => (z t).2) hz.2)

include hdir in
theorem isSmoothFunctionFamily_excess (hl : IsSmoothFunctionFamily l) (hz : IsSmoothFamily z) :
    IsSmoothFunctionFamily (excess he u l r z) :=
  (isSmoothFunctionFamily_smoothNorm ((isSmoothFunctionFamily_antiSelfDual hdir
    (a := fun t => (z t).1) hz.1).clm_comp imQCLM)).sub
      ((isSmoothFunctionFamily_defect hl hz).const_smul r)

include hn in
/-- The anti-self-dual part of the curvature is bounded by the derivative in the time. -/
theorem norm_antiSelfDual_le (hr : 0 < r) (hv : v t y ⬝ᵥ v t y = 1) (hl : 0 ≤ l t y)
    (hz : IsPathAt he u l v r z t y) : ‖imQ (antiSelfDual he u (fun t => (z t).1) t y)‖ ≤
      (∑ k, deriv (fun s => (z s).1 y k) t ^ 2) / r + r * (1 + ‖(z t).2 y‖ ^ 2 + l t y) := by
  set f := ∑ k, deriv (fun s => (z s).1 y k) t ^ 2
  have h1 : imQ (antiSelfDual he u (fun t => (z t).1) t y) =
      (2 : ℝ) • imQ (fun k => deriv (fun s => (z s).1 y k) t) -
        r • (imQ (spinorVector (direction he u y) ((z t).2 y)) - l t y • imQ (v t y)) := by
    rw [← hz.selfDual_eq]
    ext <;> simp [antiSelfDual, imQ_re, imQ_imI, imQ_imJ, imQ_imK] <;> ring
  have h2 : ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖ ^ 2 = f := by
    rw [← real_inner_self_eq_norm_sq, inner_imQ]
    exact Finset.sum_congr rfl fun k _ => (sq _).symm
  have h3 : ‖imQ (spinorVector (direction he u y) ((z t).2 y))‖ = ‖(z t).2 y‖ ^ 2 := by
    rw [imQ_spinorVector, norm_mul, norm_mul, norm_imQ (hn y), norm_star, mul_one, sq]
  have h4 : ‖l t y • imQ (v t y)‖ = l t y := by
    rw [norm_smul, norm_imQ hv, mul_one, Real.norm_of_nonneg hl]
  have h5 (x : ℝ) : 2 * x ≤ x ^ 2 / r + r := by
    rw [div_add' _ _ _ hr.ne', le_div_iff₀ hr]
    linarith [sq_nonneg (x - r)]
  have h6 := h5 ‖imQ fun k => deriv (fun s => (z s).1 y k) t‖
  rw [h2] at h6
  have h7 := mul_le_mul_of_nonneg_left (norm_sub_le
    (imQ (spinorVector (direction he u y) ((z t).2 y))) (l t y • imQ (v t y))) hr.le
  rw [h3, h4] at h7
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_two, Real.norm_of_nonneg hr.le]
  linarith

/-- The smooth positive part of a function with a bounded Laplacian. -/
theorem neg_sub_le_mul {K g q s : ℝ} (hK : 0 ≤ K) (hq : 0 ≤ q) (hs : 0 ≤ s) :
    -(q + 2 * s) - K * smoothPositivePart g ≤
      (1 + g / √(1 + g ^ 2)) * (q * g - (K * |g| + s)) := by
  have hS := abs_le.1 (abs_lt_sqrt_one_add_sq g).le
  have hS' := (abs_lt_sqrt_one_add_sq g).le
  have hS0 := sqrt_one_add_sq_pos g
  have hS2 : √(1 + g ^ 2) ^ 2 = 1 + g ^ 2 := Real.sq_sqrt (by positivity)
  rw [smoothPositivePart]
  set S := √(1 + g ^ 2)
  have h1 : 1 + g / S ≤ 2 := by
    have : g / S ≤ 1 := (div_le_one hS0).2 hS.2
    linarith
  have h2 : -1 ≤ (1 + g / S) * g := by
    have h4 : (1 + g / S) * g = (g * S + g ^ 2) / S := by field_simp
    rw [h4, le_div_iff₀ hS0]
    nlinarith [mul_nonneg hS0.le (by linarith : 0 ≤ g + S)]
  have h3 : (1 + g / S) * |g| ≤ S + g := by
    have h4 : (1 + g / S) * |g| = (S + g) * (|g| / S) := by field_simp
    rw [h4]
    exact mul_le_of_le_one_right (by linarith) ((div_le_one hS0).2 hS')
  have h4 := mul_le_mul_of_nonneg_left h2 hq
  have h5 := mul_le_mul_of_nonneg_left h3 hK
  have h6 := mul_le_mul_of_nonneg_right h1 hs
  linarith

variable [CompactSpace Y] [T2Space Y]

include hdir hn in
/-- The excess and the defect of a solution satisfy the inequalities of the sharp bound. -/
theorem exists_isExcessAt (D κ : ℝ) : ∃ C, ∀ l v r z t y, 1 ≤ r → IsFieldAt e D l v t y →
    IsPathAt he u l v r z t y → ‖(z t).2 y‖ ≤ D → 0 ≤ defect l z t y + κ / r →
    excess he u l r z t y ≤ κ * r →
      IsExcessAt he C r (excess he u l r z) (defect l z) (fun t y => ‖(z t).2 y‖ ^ 2) (t, y) := by
  obtain ⟨K, hK, h₁⟩ := exists_le_metricLaplacian_excess (he := he) (u := u) hdir hn D
  obtain ⟨C, hC, h₂⟩ := exists_abs_metricLaplacian_norm_sq_sub_le (he := he) (u := u) hdir hn
  obtain ⟨M, hM, h₃⟩ := exists_abs_metricLaplacian_le he
  refine ⟨D ^ 2 + |D| + |κ| + K * (|κ| + |D| + 1 + D ^ 2) + M * |D| + C * D ^ 2,
    fun l v r z t y hr hf hz hφ hd hE => ?_⟩
  have hr0 : 0 < r := by linarith
  have hq : ‖(z t).2 y‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hφ 2
  have hl0 := hf.length_bounds.2.1.le
  have hlD := hf.length_bounds.2.2.trans (le_abs_self D)
  have hl1 := hf.one_le
  have p1 : 0 ≤ K * (|κ| + |D| + 1 + D ^ 2) := by positivity
  have p2 : 0 ≤ M * |D| + C * D ^ 2 := by positivity
  have p3 : 0 ≤ D ^ 2 := sq_nonneg D
  have p4 := abs_nonneg D
  have p5 := abs_nonneg κ
  have hdr : -κ ≤ r * defect l z t y := by
    have h1 := mul_nonneg hr0.le hd
    rw [mul_add, mul_div_cancel₀ _ hr0.ne'] at h1
    linarith
  refine ⟨sq_nonneg _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · dsimp only
    linarith
  · have h1 : ‖(z t).2 y‖ ^ 2 + defect l z t y = l t y := by
      rw [defect]
      ring
    dsimp only
    rw [h1]
    refine hl1.trans (mul_le_mul_of_nonneg_right ?_ hl0)
    linarith [le_abs_self D]
  · dsimp only
    linarith [le_abs_self κ]
  · refine hE.trans (mul_le_mul_of_nonneg_right ?_ hr0.le)
    linarith [le_abs_self κ]
  · have h1 := h₁ l v r z t y hr hf hz
    refine le_trans ?_ h1
    have h2 : |excess he u l r z t y| ≤ (|κ| + |D|) * r := by
      have h3 := smoothNorm_pos (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) t y
      have h4 := mul_le_mul_of_nonneg_left hlD hr0.le
      have h5 : 0 ≤ r * ‖(z t).2 y‖ ^ 2 := by positivity
      have h6 := mul_le_mul_of_nonneg_right (le_abs_self κ) hr0.le
      refine abs_le.2 ⟨?_, by linarith [mul_nonneg p4 hr0.le]⟩
      rw [excess, defect]
      linarith [mul_nonneg p5 hr0.le]
    have h3 := mul_le_mul_of_nonneg_left hq hr0.le
    have h4 : K * (|excess he u l r z t y| + r * (1 + ‖(z t).2 y‖ ^ 2)) ≤
        K * (|κ| + |D| + 1 + D ^ 2) * r := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hK
    have h5 : 0 ≤ (D ^ 2 + |D| + |κ| + M * |D| + C * D ^ 2) * r := by positivity
    dsimp only
    linarith
  · have h1 := h₂ l v r z t y hz hf.eventually_dotProduct_self.self_of_nhds
    have h2 := (abs_le.1 (h₃ l t y).2).2
    have h3 := mul_le_mul_of_nonneg_left ((derivSize_mono (e := e) (Nat.le_succ 2) l t y).trans
      (hf.derivSize_length_le.trans (le_abs_self D))) hM
    have h4 := mul_le_mul_of_nonneg_left hq hC
    have h5 : metricLaplacian he (defect l z) t y = metricLaplacian he l t y -
        metricLaplacian he (fun t y => ‖(z t).2 y‖ ^ 2) t y :=
      metricLaplacian_sub he hf.smooth_length (isSmoothFunctionFamily_norm_sq
        (f := fun t => (z t).2) hz.smooth.2) t y
    have h6 : 0 ≤ r * l t y * ‖betaField he u v z t y‖ ^ 2 := by positivity
    have h7 := sq_nonneg (gradientNorm he u (fun t => (z t).1) (fun t => (z t).2) t y)
    dsimp only
    rw [h5]
    linarith [(abs_le.1 h1).1]

variable [MeasurableSpace Y] [BorelSpace Y] {A B : Set (ℝ × Y)}

include hdir hn in
/-- **The excess inside a compact set is at most a multiple of `r`** if the energy is at most a
multiple of `r ^ 2`. -/
theorem exists_excess_le_mul_inside (D E : ℝ) (hB : IsCompact B) (hA : IsCompact A)
    (hAB : A ⊆ interior B) : ∃ κ, 0 < κ ∧ ∀ l v r z, κ ≤ r →
      (∀ p ∈ B, IsFieldAt e D l v p.1 p.2 ∧ IsPathAt he u l v r z p.1 p.2 ∧ ‖(z p.1).2 p.2‖ ≤ D) →
      ∫ p in B, ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 ∂(volume.prod (frameVolume e)) ≤
        E * r ^ 2 → ∀ p ∈ A, excess he u l r z p.1 p.2 ≤ κ * r := by
  obtain ⟨f, hf, hf01, hfA, L, hL, hLB, hfL⟩ := exists_cutoff isOpen_interior hA hAB
  obtain ⟨K, hK, h⟩ := exists_le_metricLaplacian_excess (he := he) (u := u) hdir hn D
  have hfT : tsupport (fun p : ℝ × Y => f p.1 p.2) ⊆ L :=
    closure_minimal (fun p hp => by_contra fun h => hp (hfL p h)) hL.isClosed
  have hT : IsCompact (tsupport fun p : ℝ × Y => f p.1 p.2) :=
    hL.of_isClosed_subset (isClosed_tsupport _) hfT
  have hTB := hfT.trans (hLB.trans interior_subset)
  obtain ⟨C, hC, H⟩ := exists_pow_mul_le_integral (fun _ : ℝ => he) (isFrameFamily_const he)
    (isCompact_singleton (x := (0 : ℝ))) hf hf01 hT
  have := isLocallyFiniteMeasure_frameVolume he
  set V := (volume.prod (frameVolume e)).real B
  have hV : 0 ≤ V := measureReal_nonneg
  set P := D ^ 2 + 2 * (K * (1 + D ^ 2))
  set Q := C * ((1 + K ^ 2) * (2 * |E| + (5 + 4 * D ^ 2 + 2 * |D|) * V) + P)
  have hQ : 0 ≤ Q := by positivity
  refine ⟨Q + 1, by positivity, fun l v r z hr hz hI p hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  obtain ⟨hf', hz', -⟩ := hz p (interior_subset (hAB hp))
  have hE := isSmoothFunctionFamily_excess (he := he) (u := u) (r := r) hdir hf'.smooth_length
    hz'.smooth
  have hg : IsSmoothFunctionFamily fun t y => smoothPositivePart (excess he u l r z t y) :=
    (isSmoothFunctionFamily_sqrt_one_add_sq hE).add hE
  have ha : IsSmoothFunctionFamily fun t => (z t).1 := hz'.smooth.1
  have hd : Continuous fun p : ℝ × Y => ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2 :=
    continuous_finsetSum _ fun k _ => (ha.clm_comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) k)).deriv.continuous.pow 2
  have hφ {q : ℝ × Y} (hq : q ∈ B) : ‖(z q.1).2 q.2‖ ^ 2 ≤ D ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) (hz q hq).2.2 2
  have hle (q : ℝ × Y) (hq : q ∈ B) : smoothPositivePart (excess he u l r z q.1 q.2) ≤
      2 / r * (∑ k, deriv (fun s => (z s).1 q.2 k) q.1 ^ 2) +
        (5 + 4 * D ^ 2 + 2 * |D|) * r := by
    obtain ⟨h1, h2, -⟩ := hz q hq
    have h3 := norm_antiSelfDual_le hn hr0 h1.eventually_dotProduct_self.self_of_nhds
      h1.length_bounds.2.1.le h2
    have h4 : smoothNorm (fun t y => imQ (antiSelfDual he u (fun t => (z t).1) t y)) q.1 q.2 ≤
        1 + ‖imQ (antiSelfDual he u (fun t => (z t).1) q.1 q.2)‖ :=
      Real.sqrt_le_iff.2 ⟨by positivity, by
        nlinarith [norm_nonneg (imQ (antiSelfDual he u (fun t => (z t).1) q.1 q.2))]⟩
    have h5 : 0 ≤ ∑ k, deriv (fun s => (z s).1 q.2 k) q.1 ^ 2 :=
      Finset.sum_nonneg fun k _ => sq_nonneg _
    have h6 := mul_le_mul_of_nonneg_left (hφ hq) hr0.le
    have h7 := mul_le_mul_of_nonneg_left (h1.length_bounds.2.2.trans (le_abs_self D)) hr0.le
    have h8 := mul_nonneg hr0.le h1.length_bounds.2.1.le
    set F := ∑ k, deriv (fun s => (z s).1 q.2 k) q.1 ^ 2
    have h9 := smoothPositivePart_le (x := excess he u l r z q.1 q.2)
      (y := F / r + r * (1 + 2 * D ^ 2 + |D|) + 1) (by positivity) (by
        rw [excess, defect]
        linarith)
    have h10 : 2 / r * F = 2 * (F / r) := by ring
    linarith
  have hI' : ∫ p in tsupport fun p : ℝ × Y => f p.1 p.2,
      smoothPositivePart (excess he u l r z p.1 p.2) ∂(volume.prod (frameVolume e)) ≤
        (2 * |E| + (5 + 4 * D ^ 2 + 2 * |D|) * V) * r := by
    refine (setIntegral_mono_set (hg.continuous.continuousOn.integrableOn_compact hB)
      (.of_forall fun p => (smoothPositivePart_pos _).le) hTB.eventuallyLE).trans ?_
    have h1 : IntegrableOn (fun p : ℝ × Y => 2 / r * ∑ k, deriv (fun s => (z s).1 p.2 k) p.1 ^ 2) B
        (volume.prod (frameVolume e)) :=
      (continuous_const.mul hd).continuousOn.integrableOn_compact hB
    have h2 : IntegrableOn (fun _ => (5 + 4 * D ^ 2 + 2 * |D|) * r) B
        (volume.prod (frameVolume e)) := integrableOn_const hB.measure_lt_top.ne
    refine (setIntegral_mono_on (hg.continuous.continuousOn.integrableOn_compact hB) (h1.add h2)
      hB.measurableSet hle).trans ?_
    rw [integral_add' h1 h2, integral_const_mul, setIntegral_const, smul_eq_mul]
    have h3 := mul_le_mul_of_nonneg_left (hI.trans (mul_le_mul_of_nonneg_right (le_abs_self E)
      (sq_nonneg r))) (by positivity : 0 ≤ 2 / r)
    have h4 : 2 / r * (|E| * r ^ 2) = 2 * |E| * r := by field_simp
    linarith
  have key := H 0 rfl _ hg (fun t y => (smoothPositivePart_pos _).le) (P * r) K (by positivity) hK
    (fun q hq => ?_) p.1 p.2
  · rw [hfA p hp, one_pow, one_mul] at key
    have h1 := mul_le_mul_of_nonneg_left hI' (by positivity : 0 ≤ C * (1 + K ^ 2))
    have h3 := two_mul_le_smoothPositivePart (excess he u l r z p.1 p.2)
    have h4 : 2 * excess he u l r z p.1 p.2 ≤ Q * r := by
      simp only [Q]
      linarith
    have h6 : 0 ≤ Q * r := by positivity
    linarith
  · obtain ⟨h1, h2, -⟩ := hz q (hTB hq)
    have h3 := h l v r z q.1 q.2 hr1 h1 h2
    have h4 := mul_metricLaplacian_le_smoothPositivePart he hE q.1 q.2
    have h5 := hφ (hTB hq)
    refine le_trans ?_ ((mul_le_mul_of_nonneg_left h3 ?_).trans h4)
    · have h6 := neg_sub_le_mul (g := excess he u l r z q.1 q.2) hK
        (by positivity : 0 ≤ r * ‖(z q.1).2 q.2‖ ^ 2)
        (by positivity : 0 ≤ K * (r * (1 + ‖(z q.1).2 q.2‖ ^ 2)))
      have h7 := mul_le_mul_of_nonneg_left h5 hr0.le
      have h8 := mul_le_mul_of_nonneg_left h7 hK
      rw [mul_add K]
      simp only [P]
      linarith
    · rw [← neg_le_iff_add_nonneg', le_div_iff₀ (sqrt_one_add_sq_pos _)]
      linarith [(abs_le.1 (abs_lt_sqrt_one_add_sq (excess he u l r z q.1 q.2)).le).1]

end SeibergWitten.MovingPath
