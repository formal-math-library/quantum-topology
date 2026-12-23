/-
Cut-off functions on the cylinder over a closed three-manifold.
-/
import Canon.Lemmas.SeibergWitten.LargeField.SlabIntegral

/-!
# Cut-off functions on a cylinder

## Main definition

* `SeibergWitten.LargeField.IsCutOff he K S U η`: the function `η` has compact support in
  `(-S, S) × U` and size `K`, with its derivatives.

## Main results

* `SeibergWitten.LargeField.exists_timeCutOff`: cut-off functions on the line.
* `SeibergWitten.LargeField.exists_isCutOff`: smooth functions with compact support.
* `SeibergWitten.LargeField.exists_isCutOff_mul`: products of functions of the time and of a compact
  family of functions of the point.
-/

open scoped Manifold ContDiff Topology
open Set Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot

noncomputable section

namespace SeibergWitten.LargeField

/-- Cut-off functions on the line. -/
theorem exists_timeCutOff {S' S : ℝ} (h : S' < S) (hS : 0 < S) : ∃ χ : ℝ → ℝ, ContDiff ℝ ∞ χ ∧
    HasCompactSupport χ ∧ tsupport χ ⊆ Ioo (-S) S ∧ (∀ t, 0 ≤ χ t) ∧ (∀ t, χ t ≤ 1) ∧
      ∀ t, |t| ≤ S' → χ t = 1 := by
  have hm : max S' 0 < S := max_lt h hS
  let χ : ContDiffBump (0 : ℝ) := ⟨(2 * max S' 0 + S) / 3, (max S' 0 + 2 * S) / 3,
    by linarith [le_max_right S' 0], by linarith⟩
  refine ⟨χ, χ.contDiff, χ.hasCompactSupport, fun t ht => ?_, fun _ => χ.nonneg, fun _ => χ.le_one,
    fun t ht => χ.one_of_mem_closedBall ?_⟩
  · rw [χ.tsupport_eq, Metric.mem_closedBall, Real.dist_0_eq_abs] at ht
    exact abs_lt.1 (ht.trans_lt (by linarith [show χ.rOut = (max S' 0 + 2 * S) / 3 from rfl]))
  · rw [Metric.mem_closedBall, Real.dist_0_eq_abs]
    exact ht.trans (by linarith [le_max_left S' 0,
      show χ.rIn = (2 * max S' 0 + S) / 3 from rfl])

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

/-- A *cut-off* of size `K` on `(-S, S) × U`: a smooth function with support there that is not
negative. The function, its derivatives and its Laplacian are at most `K`. -/
structure IsCutOff (K S : ℝ) (U : Set Y) (η : ℝ → Y → ℝ) : Prop where
  smooth : IsSmoothFunctionFamily η
  nonneg (t : ℝ) (y : Y) : 0 ≤ η t y
  tsupport_subset : tsupport (fun p : ℝ × Y => η p.1 p.2) ⊆ Ioo (-S) S ×ˢ U
  le (t : ℝ) (y : Y) : η t y ≤ K
  abs_pathDeriv_le (i : Option (Fin 3)) (t : ℝ) (y : Y) : |pathDeriv e i η t y| ≤ K
  metricLaplacian_le (t : ℝ) (y : Y) : metricLaplacian he η t y ≤ K

variable {he} {K S : ℝ} {U : Set Y} {η : ℝ → Y → ℝ}

/-- The derivatives of the square of a cut-off. -/
theorem IsCutOff.pathDeriv_sq (h : IsCutOff he K S U η) (i : Option (Fin 3)) (t : ℝ) (y : Y) :
    pathDeriv e i (fun t y => η t y ^ 2) t y = 2 * η t y * pathDeriv e i η t y := by
  rw [pathDeriv_comp (e := e) (φ := fun x => x ^ 2) (by fun_prop) h.smooth i]
  simp

/-- The Laplacian of the square of a cut-off. -/
theorem IsCutOff.metricLaplacian_sq_le (h : IsCutOff he K S U η) (t : ℝ) (y : Y) :
    metricLaplacian he (fun t y => η t y ^ 2) t y ≤ 10 * K ^ 2 := by
  have h1 : deriv (fun x : ℝ => x ^ 2) = fun x => 2 * x := funext fun x => by simp
  have h2 : deriv (deriv fun x : ℝ => x ^ 2) = fun _ => 2 := by
    rw [h1]
    exact funext fun x => by simp
  rw [metricLaplacian_comp he (φ := fun x => x ^ 2) (by fun_prop) h.smooth, h2, h1]
  have h3 : ∑ i, pathDeriv e i η t y ^ 2 ≤ 4 * K ^ 2 :=
    (Finset.sum_le_card_nsmul _ _ (K ^ 2) fun i _ => sq_le_sq'
      (abs_le.1 (h.abs_pathDeriv_le i t y)).1 (abs_le.1 (h.abs_pathDeriv_le i t y)).2).trans_eq
        (by simp)
  have h4 := mul_le_mul_of_nonneg_left (h.metricLaplacian_le t y) (h.nonneg t y)
  have h5 := mul_le_mul_of_nonneg_right (h.le t y) ((h.nonneg t y).trans (h.le t y))
  linarith

/-- **Smooth functions with compact support** that are not negative are cut-offs. -/
theorem exists_isCutOff (hη : IsSmoothFunctionFamily η) (h0 : ∀ t y, 0 ≤ η t y)
    (hηc : HasCompactSupport fun p : ℝ × Y => η p.1 p.2)
    (hηS : tsupport (fun p : ℝ × Y => η p.1 p.2) ⊆ Ioo (-S) S ×ˢ U) : ∃ K, IsCutOff he K S U η := by
  have hd (p : ℝ × Y) (hp : p ∉ tsupport fun p : ℝ × Y => η p.1 p.2) :=
    notMem_tsupport_iff_eventuallyEq.1 hp
  have h1 {Q : ℝ × Y → ℝ} (hQ : Continuous Q)
      (h : ∀ p, (p ∉ tsupport fun p : ℝ × Y => η p.1 p.2) → Q p = 0) : ∃ K, ∀ p, ‖Q p‖ ≤ K :=
    (HasCompactSupport.intro' hηc (isClosed_tsupport _) h).exists_bound_of_continuous hQ
  obtain ⟨K₀, h₀⟩ := h1 hη.continuous fun p hp =>
    image_eq_zero_of_notMem_tsupport (f := fun p : ℝ × Y => η p.1 p.2) hp
  choose K₁ h₁ using fun i => h1 (hη.pathDeriv he i).continuous fun p hp =>
    (pathDeriv_congr (e := e) (g := fun _ _ => 0) (hd p hp) i).trans (by rw [pathDeriv_const])
  obtain ⟨K₂, h₂⟩ := h1 (continuous_metricLaplacian he hη) fun p hp =>
    (metricLaplacian_congr he (g := fun _ _ => 0) (hd p hp)).trans
      (metricLaplacian_const he 0 p.1 p.2)
  have h3 (i : Option (Fin 3)) : |K₁ i| ≤ ∑ i, |K₁ i| :=
    Finset.single_le_sum (f := fun i => |K₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h4 : 0 ≤ ∑ i, |K₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨|K₀| + ∑ i, |K₁ i| + |K₂|, hη, h0, hηS, fun t y => ?_, fun i t y => ?_, fun t y => ?_⟩
  · linarith [(le_abs_self _).trans ((h₀ (t, y)).trans (le_abs_self K₀)), abs_nonneg K₂]
  · linarith [(h₁ i (t, y)).trans ((le_abs_self _).trans (h3 i)), abs_nonneg K₂, abs_nonneg K₀,
      Real.norm_eq_abs (pathDeriv e i η t y)]
  · linarith [(le_abs_self _).trans ((h₂ (t, y)).trans (le_abs_self K₂)), abs_nonneg K₀]

/-- The Laplacian of the product of a function of the time and one of the point. -/
theorem metricLaplacian_time_mul (χ : ℝ → ℝ) {ζ : Y → ℝ} (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) (t : ℝ)
    (y : Y) : metricLaplacian he (fun t y => χ t * ζ y) t y =
      deriv (deriv χ) t * ζ y + χ t * metricLaplacian he (fun _ => ζ) t y := by
  have h1 {ζ : Y → ℝ} (hζ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ζ) (j : Fin 3) (t : ℝ) :
      frameDeriv e j (fun y => χ t * ζ y) = fun y => χ t * frameDeriv e j ζ y :=
    funext fun y => frameDeriv_clm_apply e j (χ t • ContinuousLinearMap.id ℝ ℝ)
      (hζ.mdifferentiableAt (x := y) (by simp))
  have h2 (j : Fin 3) := contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hζ
  simp only [metricLaplacian, pathLaplacian, Fintype.sum_option, pathDeriv, h1 hζ, h1 (h2 _),
    deriv_mul_const_field, deriv_const, zero_add, mul_add, Finset.mul_sum, mul_left_comm (χ t),
    add_assoc]

/-- **Cut-offs from the translates of a function of the time** and a compact family of functions of
the point. -/
theorem exists_isCutOff_mul [CompactSpace Y] {χ : ℝ → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχc : HasCompactSupport χ) (hχ0 : ∀ t, 0 ≤ χ t) {ζ : ℝ → Y → ℝ}
    (hζ : IsSmoothFunctionFamily ζ) (hζ0 : ∀ s y, 0 ≤ ζ s y) (a b S : ℝ) (U : Set Y) :
    ∃ K, ∀ c, tsupport (fun t => χ (t + c)) ⊆ Ioo (-S) S → ∀ s ∈ Icc a b, tsupport (ζ s) ⊆ U →
      IsCutOff he K S U fun t y => χ (t + c) * ζ s y := by
  have hc : IsCompact (Icc a b ×ˢ (univ : Set Y)) := isCompact_Icc.prod isCompact_univ
  have h1 (i : Fin 3) : IsSmoothFunctionFamily fun s y => frameDeriv e i (ζ s) y :=
    hζ.pathDeriv he (some i)
  have h2 : Continuous fun p : ℝ × Y => metricLaplacian he (fun _ => ζ p.1) 0 p.2 := by
    simp only [metricLaplacian, pathLaplacian, Fintype.sum_option, pathDeriv, deriv_const, zero_add]
    exact (continuous_finsetSum _ fun i _ => ((h1 i).pathDeriv he (some i)).continuous).add
      (continuous_finsetSum _ fun i _ =>
        ((continuous_frameDivergence he i).comp continuous_snd).mul (h1 i).continuous)
  obtain ⟨K₀, h₀⟩ := hc.exists_bound_of_continuousOn hζ.continuous.continuousOn
  choose K₁ h₁ using fun i => hc.exists_bound_of_continuousOn (h1 i).continuous.continuousOn
  obtain ⟨K₂, h₂⟩ := hc.exists_bound_of_continuousOn h2.continuousOn
  have hχ' : ContDiff ℝ ∞ (deriv χ) := (contDiff_infty_iff_deriv.1 hχ).2
  obtain ⟨B₀, hB₀⟩ := hχc.exists_bound_of_continuous hχ.continuous
  obtain ⟨B₁, hB₁⟩ := hχc.deriv.exists_bound_of_continuous hχ'.continuous
  obtain ⟨B₂, hB₂⟩ := hχc.deriv.deriv.exists_bound_of_continuous
    (contDiff_infty_iff_deriv.1 hχ').2.continuous
  set B := |B₀| + |B₁| + |B₂|
  have hB : 0 ≤ B := by positivity
  refine ⟨B * (|K₀| + ∑ i, |K₁ i| + |K₂|), fun c hχS s hs hζU => ?_⟩
  have hζs : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ (ζ s) := hζ.contMDiff s
  have hχB (t : ℝ) : χ (t + c) ≤ B := by
    linarith [le_abs_self (χ (t + c)), hB₀ (t + c), Real.norm_eq_abs (χ (t + c)), le_abs_self B₀,
      abs_nonneg B₁, abs_nonneg B₂]
  have hχ1 (t : ℝ) : |deriv χ (t + c)| ≤ B := by
    linarith [hB₁ (t + c), Real.norm_eq_abs (deriv χ (t + c)), le_abs_self B₁, abs_nonneg B₀,
      abs_nonneg B₂]
  have hχ2 (t : ℝ) : deriv (deriv χ) (t + c) ≤ B := by
    linarith [le_abs_self (deriv (deriv χ) (t + c)), hB₂ (t + c),
      Real.norm_eq_abs (deriv (deriv χ) (t + c)), le_abs_self B₂, abs_nonneg B₀, abs_nonneg B₁]
  have hd (χ : ℝ → ℝ) : deriv (fun t => χ (t + c)) = fun t => deriv χ (t + c) :=
    funext fun t => deriv_comp_add_const χ c t
  have h3 (i : Fin 3) : |K₁ i| ≤ ∑ i, |K₁ i| :=
    Finset.single_le_sum (f := fun i => |K₁ i|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have h4 : 0 ≤ ∑ i, |K₁ i| := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have h5 (y : Y) : ζ s y ≤ |K₀| :=
    (le_abs_self _).trans ((h₀ (s, y) ⟨hs, mem_univ y⟩).trans (le_abs_self K₀))
  have h6 {c : ℝ} (hc : c ≤ |K₀| + ∑ i, |K₁ i| + |K₂|) {x z : ℝ} (hx : x ≤ B) (hz : 0 ≤ z)
      (hzc : z ≤ c) : x * z ≤ B * (|K₀| + ∑ i, |K₁ i| + |K₂|) :=
    (mul_le_mul_of_nonneg_right hx hz).trans (mul_le_mul_of_nonneg_left (hzc.trans hc) hB)
  have h7 : |K₀| ≤ |K₀| + ∑ i, |K₁ i| + |K₂| := by linarith [abs_nonneg K₂]
  refine ⟨((hχ.comp (contDiff_id.add contDiff_const)).contMDiff.comp contMDiff_fst).mul
      (hζs.comp contMDiff_snd),
    fun t y => mul_nonneg (hχ0 _) (hζ0 s y), ?_, fun t y => h6 h7 (hχB t) (hζ0 s y) (h5 y),
    fun i t y => ?_, fun t y => ?_⟩
  · refine (closure_minimal (fun p hp => ?_) ((isClosed_tsupport fun t => χ (t + c)).prod
      (isClosed_tsupport (ζ s)))).trans (prod_mono hχS hζU)
    exact ⟨subset_tsupport (fun t => χ (t + c)) fun h => hp (by simp_all),
      subset_tsupport _ fun h => hp (by simp [h])⟩
  · cases i with
    | none =>
      rw [show pathDeriv e none (fun t y => χ (t + c) * ζ s y) t y = deriv χ (t + c) * ζ s y from
        (deriv_mul_const_field _).trans (by rw [hd]), abs_mul, abs_of_nonneg (hζ0 s y)]
      exact h6 h7 (hχ1 t) (hζ0 s y) (h5 y)
    | some i =>
      rw [show pathDeriv e (some i) (fun t y => χ (t + c) * ζ s y) t y =
        χ (t + c) * frameDeriv e i (ζ s) y from
          frameDeriv_clm_apply e i (χ (t + c) • ContinuousLinearMap.id ℝ ℝ)
            (hζs.mdifferentiableAt (x := y) (by simp)), abs_mul, abs_of_nonneg (hχ0 _)]
      exact h6 (by linarith [h3 i, abs_nonneg K₀, abs_nonneg K₂]) (hχB t) (abs_nonneg _)
        ((h₁ i (s, y) ⟨hs, mem_univ y⟩).trans (le_abs_self _))
  · rw [metricLaplacian_time_mul (fun t => χ (t + c)) hζs, hd, hd]
    have h8 : metricLaplacian he (fun _ => ζ s) t y = metricLaplacian he (fun _ => ζ s) 0 y := by
      simp only [metricLaplacian, pathLaplacian, Fintype.sum_option, pathDeriv, deriv_const]
    have h9 := mul_le_mul_of_nonneg_left ((le_abs_self _).trans
      ((h₂ (s, y) ⟨hs, mem_univ y⟩).trans (le_abs_self K₂))) (hχ0 (t + c))
    have h10 := mul_le_mul_of_nonneg_right (hχB t) (abs_nonneg K₂)
    have h11 := mul_le_mul_of_nonneg_right (hχ2 t) (hζ0 s y)
    have h12 := mul_le_mul_of_nonneg_left (h5 y) hB
    rw [h8]
    linarith [mul_nonneg hB h4]

end SeibergWitten.LargeField
