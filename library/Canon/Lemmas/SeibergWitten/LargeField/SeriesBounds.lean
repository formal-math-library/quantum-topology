/-
The size of truncated series of solutions of the Seiberg-Witten equations.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonFloer.FrameFieldLimit
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Solvable
import Canon.Lemmas.SeibergWitten.LargeField.TruncatedSeries

/-!
# The size of truncated series

The pair of a truncated series of smooth connections and spinors, for the perturbation `r`, is near
its first terms, its derivatives are at most of size `√r`, and it solves the equations up to terms
of size `r⁻¹ ^ n`.

## Main results

* `SeibergWitten.LargeField.exists_norm_truncatedSeries_le`: the size.
* `SeibergWitten.LargeField.exists_jetNorm_truncatedSeries_le`: the derivatives.
* `SeibergWitten.LargeField.norm_gradient_truncatedSeries_section_le`: the equations.
-/

open Manifold MonopoleFloer FurtherProofs.MonopoleKnot
open Finset.HasAntidiagonal (antidiagonal)
open FarTopology.InstantonClosed (jetNorm jetNorm_add_le jetNorm_const_smul jetNorm_nonneg
  jetNorm_sum_le)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {a : ℕ → Y → Fin 3 → ℝ}
  {φ : ℕ → Y → ℍ[ℝ]}

/-- Sums of the terms of a series after the first one. -/
private theorem norm_sum_sub_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℕ → F}
    {K τ : ℝ} {n : ℕ} (hK : ∀ k ≤ n, ‖f k‖ ≤ K) (h0 : 0 ≤ τ) (h1 : τ ≤ 1) :
    ‖∑ k ∈ Finset.range (n + 1), τ ^ k • f k - f 0‖ ≤ n * K * τ := by
  rw [Finset.sum_range_succ', pow_zero, one_smul, add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k hk => ?_).trans_eq (b := ∑ _k ∈
    Finset.range n, K * τ) (by simp; ring))
  rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h0 _), mul_comm]
  exact mul_le_mul (hK _ (Finset.mem_range.1 hk)) (pow_le_of_le_one h0 h1 k.succ_ne_zero)
    (pow_nonneg h0 _) ((norm_nonneg _).trans (hK 0 n.zero_le))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Finitely many continuous functions on a compact space have a common bound. -/
theorem exists_forall_norm_le [CompactSpace Y] {F : Type*} [NormedAddCommGroup F]
    {f : ℕ → Y → F} (hf : ∀ k, Continuous (f k)) (n : ℕ) :
    ∃ K, 0 ≤ K ∧ ∀ k ≤ n, ∀ y, ‖f k y‖ ≤ K := by
  choose K hK using fun k => isCompact_univ.exists_bound_of_continuousOn (hf k).continuousOn
  refine ⟨∑ k ∈ Finset.range (n + 1), |K k|, Finset.sum_nonneg fun k _ => abs_nonneg _,
    fun k hk y => (hK k y (Set.mem_univ y)).trans ((le_abs_self _).trans ?_)⟩
  exact Finset.single_le_sum (f := fun k => |K k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_range.2 (Nat.lt_succ_of_le hk))

include he in
/-- The size of truncated series. -/
theorem exists_norm_truncatedSeries_le [CompactSpace Y]
    (ha : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k))
    (hφ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ k)) (n : ℕ) : ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r → ∀ y,
      ‖(truncatedSeries a φ n r).1 y - a 0 y‖ ≤ C ∧ ‖(truncatedSeries a φ n r).1 y‖ ≤ C ∧
      ‖(truncatedSeries a φ n r).2 y - √r • φ 0 y‖ * √r ≤ C ∧
      ∀ k, ‖frameDeriv e k (truncatedSeries a φ n r).2 y‖ ≤ C * √r := by
  obtain ⟨K₁, hK₁, h1⟩ := exists_forall_norm_le (fun k => (ha k).continuous) n
  obtain ⟨K₂, hK₂, h2⟩ := exists_forall_norm_le (fun k => (hφ k).continuous) n
  have hd (i : Fin 3) (k : ℕ) : Continuous (frameDeriv e i (φ k)) :=
    (contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he i) (hφ k)).continuous
  choose K₃ hK₃ h3 using fun i => exists_forall_norm_le (hd i) n
  have hS : 0 ≤ ∑ i, K₃ i := Finset.sum_nonneg fun i _ => hK₃ i
  refine ⟨(n + 1) * (K₁ + K₂ + ∑ i, K₃ i), by positivity, fun r hr y => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have hτ0 : 0 ≤ r⁻¹ := inv_nonneg.2 hr0.le
  have hτ1 : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hr
  have hn : (0 : ℝ) ≤ n := n.cast_nonneg
  have h4 := norm_sum_sub_le (fun k hk => h1 k hk y) hτ0 hτ1
  have h5 := norm_sum_sub_le (fun k hk => h2 k hk y) hτ0 hτ1
  have h6 : n * K₁ * r⁻¹ ≤ n * K₁ := mul_le_of_le_one_right (by positivity) hτ1
  have h7 : 0 ≤ (n + 1) * (K₂ + ∑ i, K₃ i) := by positivity
  have h8 : 0 ≤ (n + 1) * (K₁ + ∑ i, K₃ i) := by positivity
  have h9 : 0 ≤ (n + 1) * (K₁ + K₂) := by positivity
  refine ⟨?_, ?_, ?_, fun i => ?_⟩
  · exact h4.trans (by linarith)
  · have h10 := norm_le_norm_add_norm_sub' ((truncatedSeries a φ n r).1 y) (a 0 y)
    have h11 := h1 0 n.zero_le y
    have h12 : ‖(truncatedSeries a φ n r).1 y - a 0 y‖ ≤ n * K₁ * r⁻¹ := h4
    linarith
  · have h10 : (truncatedSeries a φ n r).2 y - √r • φ 0 y =
        √r • (∑ k ∈ Finset.range (n + 1), r⁻¹ ^ k • φ k y - φ 0 y) := (smul_sub _ _ _).symm
    rw [h10, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r)]
    have h11 : √r * (n * K₂ * r⁻¹) * √r = n * K₂ := by
      rw [mul_right_comm, Real.mul_self_sqrt hr0.le]
      field_simp
    have h12 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h5 (Real.sqrt_nonneg r))
      (Real.sqrt_nonneg r)
    linarith
  · have h10 : frameDeriv e i (truncatedSeries a φ n r).2 y =
        √r • ∑ k ∈ Finset.range (n + 1), r⁻¹ ^ k • frameDeriv e i (φ k) y := by
      have h11 := frameDeriv_finsetSum e i (Finset.range (n + 1))
        (f := fun k x => (√r * r⁻¹ ^ k) • φ k x) (x := y)
        fun k _ => ((hφ k).mdifferentiableAt (by simp)).const_smul _
      have h12 : (truncatedSeries a φ n r).2 =
          fun y => ∑ k ∈ Finset.range (n + 1), (√r * r⁻¹ ^ k) • φ k y := by
        funext y
        simp only [truncatedSeries, Finset.smul_sum, smul_smul]
      rw [h12, h11, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
      exact frameDeriv_const_smul i _ ((hφ k).mdifferentiableAt (by simp))
    have h11 := norm_sum_sub_le (fun k hk => h3 i k hk y) hτ0 hτ1
    have h12 := norm_le_norm_add_norm_sub' (∑ k ∈ Finset.range (n + 1),
      r⁻¹ ^ k • frameDeriv e i (φ k) y) (frameDeriv e i (φ 0) y)
    have h13 := h3 i 0 n.zero_le y
    have h14 : n * K₃ i * r⁻¹ ≤ n * K₃ i := mul_le_of_le_one_right (mul_nonneg hn (hK₃ i)) hτ1
    have h15 : K₃ i ≤ ∑ i, K₃ i := Finset.single_le_sum (fun i _ => hK₃ i) (Finset.mem_univ i)
    have h16 := mul_le_mul_of_nonneg_left h15 hn
    rw [h10, norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg r), mul_comm]
    exact mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg r)

theorem norm_extendedSection_le {Y : Type*} (w : MonopoleFloer.Field Y) (y : Y) :
    ‖extendedSection (0, w) y‖ ≤ ‖imQCLM‖ * ‖w.1 y‖ + ‖w.2 y‖ := by
  have h1 : extendedSection (0, w) y = WithLp.toLp 2 ((1 / 2 : ℝ) • imQ (w.1 y), 0) +
      WithLp.toLp 2 (0, w.2 y) := by
    rw [extendedSection_apply]
    refine (WithLp.ofLp_injective 2) (Prod.ext ?_ ?_) <;> simp
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add ?_ (WithLp.norm_toLp_snd ..).le)
  rw [WithLp.norm_toLp_fst, norm_smul, Real.norm_of_nonneg one_half_pos.le]
  refine (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (imQCLM.le_opNorm _)

/-- **The equations** for a truncated series whose terms are bounded. -/
theorem norm_gradient_truncatedSeries_section_le {y : Y} {n : ℕ} {r K : ℝ}
    (hn : direction he u y ⬝ᵥ direction he u y = 1)
    (ha : ∀ k ≤ n, MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (a k) y)
    (hφ : ∀ k ≤ n, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (φ k) y)
    (h0 : ∀ k, ⟪imQ (Pi.single k 1) * φ 0 y, φ 0 y * imQ (direction he u y)⟫ = v y k)
    (h1 : ∀ m, ∀ k, (if m = 0 then starCurvature he u (a 0) y k - b y k
        else frameCurl he (fun l x => a m x l) k y) = ∑ p ∈ antidiagonal (m + 1),
        ⟪imQ (Pi.single k 1) * φ p.1 y, φ p.2 y * imQ (direction he u y)⟫)
    (h2 : ∀ m, dirac he u y (a 0 y) (φ m y) (fun i => frameDeriv e i (φ m) y) =
        ∑ p ∈ (antidiagonal m).filter (·.1 ≠ 0),
          (1 / 2 : ℝ) • (imQ (a p.1 y) * φ p.2 y * imQ (direction he u y)))
    (hK : ∀ k ≤ n + 1, ‖a k y‖ ≤ K ∧ ‖φ k y‖ ≤ K) (hr : 1 ≤ r) :
    ‖extendedSection (0, gradient he u (perturbation v b r) (truncatedSeries a φ n r)) y‖ ≤
      3 * (‖imQCLM‖ * ((n + 2 : ℕ) * K) ^ 2) * r⁻¹ ^ n := by
  have hτ : 0 ≤ r⁻¹ ^ n := pow_nonneg (inv_nonneg.2 (one_pos.trans_le hr).le) n
  have h3 : ∑ k ∈ Finset.range (n + 2), ‖φ k y‖ ≤ (n + 2 : ℕ) * K := by
    refine (Finset.sum_le_sum fun k hk => (hK k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).2
      ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h4 : ∑ k ∈ Finset.range (n + 2), ‖a k y‖ ≤ (n + 2 : ℕ) * K := by
    refine (Finset.sum_le_sum fun k hk => (hK k (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))).1
      ).trans_eq ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h5 : 0 ≤ ∑ k ∈ Finset.range (n + 2), ‖φ k y‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have h6 : ‖(gradient he u (perturbation v b r) (truncatedSeries a φ n r)).1 y‖ ≤
      r⁻¹ ^ n * (2 * ((n + 2 : ℕ) * K) ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => ?_
    refine (abs_gradient_truncatedSeries_le hn ha h0 h1 hr k).trans ?_
    gcongr
  have h7 := norm_gradient_truncatedSeries_le (v := v) (b := b) hn hφ h2 hr
  have h8 := (norm_extendedSection_le _ y).trans
    (add_le_add (mul_le_mul_of_nonneg_left h6 (norm_nonneg imQCLM)) h7)
  have h9 : (∑ k ∈ Finset.range (n + 2), ‖a k y‖) * ∑ k ∈ Finset.range (n + 2), ‖φ k y‖ ≤
      ((n + 2 : ℕ) * K) ^ 2 := by
    rw [sq]
    exact mul_le_mul h4 h3 h5 (h5.trans h3)
  have h10 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 (norm_nonneg imQCLM)) hτ
  linarith

/-- The derivatives of truncated series. -/
theorem exists_jetNorm_truncatedSeries_le [T2Space Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ)
    (ha : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a k))
    (hφ : ∀ k, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ k)) (n j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ r, 1 ≤ r →
      jetNorm e j (extendedSection (0, truncatedSeries a φ n r)) ≤ C * √r := by
  set A : ℕ → Y → SpinorPair := fun k => extendedSection (0, (a k, 0)) with hA
  set B : ℕ → Y → SpinorPair := fun k => extendedSection (0, (0, φ k)) with hB
  have hA' (k : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (A k) :=
    contMDiff_extendedSection ⟨contMDiff_const, ha k, contMDiff_const⟩
  have hB' (k : ℕ) : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (B k) :=
    contMDiff_extendedSection ⟨contMDiff_const, contMDiff_const, hφ k⟩
  have hs (c : ℝ) {f : Y → SpinorPair} (hf : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ f) :
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ (c • f) := (contDiff_const_smul c).contMDiff.comp hf
  refine ⟨∑ k ∈ Finset.range (n + 1), (jetNorm e j (A k) + jetNorm e j (B k)),
    Finset.sum_nonneg fun k _ => add_nonneg (jetNorm_nonneg j _) (jetNorm_nonneg j _),
    fun r hr => ?_⟩
  have hr0 : 0 < r := one_pos.trans_le hr
  have h1 : extendedSection (0, truncatedSeries a φ n r) =
      ∑ k ∈ Finset.range (n + 1), (r⁻¹ ^ k • A k + (√r * r⁻¹ ^ k) • B k) := by
    simp only [hA, hB, ← map_smul, ← map_add, ← map_sum]
    congr 1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · simp [Prod.fst_sum]
    · funext y
      simp [truncatedSeries, Prod.fst_sum, Prod.snd_sum]
    · funext y
      simp [truncatedSeries, Prod.snd_sum, Finset.smul_sum, smul_smul]
  rw [h1]
  refine (jetNorm_sum_le he j _ fun k => (hs _ (hA' k)).add (hs _ (hB' k))).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (jetNorm_add_le he j (hs _ (hA' k)) (hs _ (hB' k))).trans ?_
  rw [jetNorm_const_smul _ _ (hA' k) he, jetNorm_const_smul _ _ (hB' k) he, add_mul]
  have h2 : r⁻¹ ^ k ≤ 1 := pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hr)
  have h3 : 1 ≤ √r := Real.one_le_sqrt.2 hr
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity), mul_comm (jetNorm e j (A k)),
    mul_comm (jetNorm e j (B k))]
  refine add_le_add (mul_le_mul_of_nonneg_right (h2.trans h3) (jetNorm_nonneg j _))
    (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) h2) (jetNorm_nonneg j _))

end SeibergWitten.LargeField
