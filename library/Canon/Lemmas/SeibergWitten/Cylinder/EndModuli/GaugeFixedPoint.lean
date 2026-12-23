/-
The phase which moves a configuration near a base into the slice of the base.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Perturbed
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.Phase
import Mathlib.Topology.MetricSpace.Contracting

/-!
# The exact slice phase

A phase of angle `k` about the direction moves `p + d` to a configuration whose difference from
`p` is, to first order, `d` plus the gauge direction of `k` at `p`.  The rest is quadratic in the
spinor of `d` and in `k`, so it is small in `L²` for small arguments of class `L²_1` when these
lie in `L⁶`.  Where the gauge part at `p = c + B` is bounded below, a contraction then gives the
phase for which the moved difference is orthogonal to all gauge directions at `p`, and it depends
on `d` in a Lipschitz way.

## Main definitions

* `SeibergWitten.Cylinder.gaugeIncrement`: the moved difference.

## Main results

* `SeibergWitten.Cylinder.norm_phaseQuat_remainder_le`: the Taylor remainder of a phase.
* `SeibergWitten.Cylinder.exists_orthogonal_fixedPoint`: the contraction.
* `SeibergWitten.Cylinder.exists_uniform_orthogonal`: its radius and constants for bounded data.
* `SeibergWitten.Cylinder.exists_gaugePhase`: the phase.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology ENNReal NNReal
open Set Quaternion Manifold MeasureTheory Module Filter

noncomputable section

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

/-- The transform of `p + d` by the phase of angle `k` and differential `dk` about `n`, less `p`. -/
def gaugeIncrement (n : Fin 3 → ℝ) (p d : C₇) (k : ℝ) (dk : Fin 3 → ℝ) : C₇ :=
  ((p.1 + d.1) * phaseQuat n k - p.1, d.2 + (2 : ℝ) • dk)

section Pointwise

/-- What is left of the increment beside its linear part. -/
private def incrementRemainder (n : Fin 3 → ℝ) (p d : ℍ[ℝ]) (k : ℝ) : ℍ[ℝ] :=
  (p + d) * (phaseQuat n k - 1 - k • imQ n) + k • (d * imQ n)

private theorem pairToTriple_gaugeIncrement (n : Fin 3 → ℝ) (p d : C₇) (k : ℝ)
    (dk : Fin 3 → ℝ) : pairToTriple (gaugeIncrement n p d k dk) =
      pairToTriple d + (k • (p.1 * imQ n), (2 : ℝ) • dk, 0) +
        (incrementRemainder n p.1 d.1 k, 0, 0) := by
  simp only [pairToTriple_apply, gaugeIncrement, incrementRemainder, Prod.mk_add_mk, add_zero]
  refine Prod.ext ?_ rfl
  simp only [mul_sub, mul_one, mul_smul_comm, add_mul, smul_add]
  abel

/-- **The Taylor remainder of a phase** about a unit vector is quadratic. -/
theorem norm_phaseQuat_remainder_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (k l : ℝ) :
    ‖(phaseQuat n k - 1 - k • imQ n) - (phaseQuat n l - 1 - l • imQ n)‖ ≤
      2 * (|k| + |l|) * |k - l| := by
  set s := Icc (-(|k| + |l|)) (|k| + |l|)
  have hk : k ∈ s := abs_le.1 (le_add_of_nonneg_right (abs_nonneg l))
  have hl : l ∈ s := abs_le.1 (le_add_of_nonneg_left (abs_nonneg k))
  have habs : ∀ t ∈ s, |t| ≤ |k| + |l| := fun t ht => abs_le.2 ht
  have h1 : ‖Real.cos k - Real.cos l‖ ≤ (|k| + |l|) * ‖k - l‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun t _ => (Real.hasDerivAt_cos t).hasDerivWithinAt)
      (fun t ht => by
        rw [norm_neg, Real.norm_eq_abs]
        exact Real.abs_sin_le_abs.trans (habs t ht)) hl hk
  have h2 : ‖(Real.sin k - k) - (Real.sin l - l)‖ ≤ (|k| + |l|) * ‖k - l‖ :=
    (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun t => Real.sin t - t)
      (fun t _ => ((Real.hasDerivAt_sin t).sub (hasDerivAt_id t)).hasDerivWithinAt)
      (fun t ht => by
        have h := Real.abs_cos_sub_cos_le t 0
        rw [Real.cos_zero, sub_zero] at h
        exact (Real.norm_eq_abs _).trans_le (h.trans (habs t ht))) hl hk
  rw [show (phaseQuat n k - 1 - k • imQ n) - (phaseQuat n l - 1 - l • imQ n) =
      ((Real.cos k - Real.cos l : ℝ) : ℍ[ℝ]) +
        ((Real.sin k - k) - (Real.sin l - l)) • imQ n by
    simp only [phaseQuat, Quaternion.coe_sub, sub_smul]
    abel]
  refine (norm_add_le _ _).trans ?_
  have hN : ‖imQ n‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, pow_two,
      ← Quaternion.normSq_eq_norm_mul_self, ← hn]
    simp [Quaternion.normSq_def', dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ,
      imQ_imK]
    ring
  rw [norm_smul, hN, mul_one, Quaternion.norm_coe]
  rw [Real.norm_eq_abs] at h1 h2
  simp only [Real.norm_eq_abs] at h1 h2 ⊢
  linarith

private theorem norm_incrementRemainder_sub_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1)
    (p d d' : ℍ[ℝ]) (k l : ℝ) :
    ‖incrementRemainder n p d k - incrementRemainder n p d' l‖ ≤
      2 * (‖p‖ + ‖d‖) * (|k| + |l|) * |k - l| + ‖d‖ * |k - l| +
        (2 * ‖d - d'‖ * |l| * |l| + ‖d - d'‖ * |l|) := by
  set G := fun t : ℝ => phaseQuat n t - 1 - t • imQ n
  have hG0 : G 0 = 0 := by simp [G]
  have hGl : ‖G l‖ ≤ 2 * |l| * |l| := by
    have h := norm_phaseQuat_remainder_le hn l 0
    simpa [hG0, G] using h
  have hN : ∀ q : ℍ[ℝ], ‖q * imQ n‖ = ‖q‖ := fun q => by
    have : ‖imQ n‖ = 1 := by
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, pow_two,
        ← Quaternion.normSq_eq_norm_mul_self, ← hn]
      simp [Quaternion.normSq_def', dotProduct, Fin.sum_univ_three, imQ_re, imQ_imI, imQ_imJ,
        imQ_imK]
      ring
    rw [norm_mul, this, mul_one]
  have he : incrementRemainder n p d k - incrementRemainder n p d' l =
      ((p + d) * (G k - G l) + (k - l) • (d * imQ n)) +
        ((d - d') * G l + l • ((d - d') * imQ n)) := by
    simp only [incrementRemainder, G, sub_mul, mul_sub, add_mul, sub_smul, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_))
    ((norm_add_le _ _).trans (add_le_add ?_ ?_)))
  · rw [norm_mul]
    calc ‖p + d‖ * ‖G k - G l‖ ≤ (‖p‖ + ‖d‖) * (2 * (|k| + |l|) * |k - l|) :=
          mul_le_mul (norm_add_le _ _) (norm_phaseQuat_remainder_le hn k l) (norm_nonneg _)
            (by positivity)
      _ = _ := by ring
  · rw [norm_smul, hN, Real.norm_eq_abs, mul_comm]
  · rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left hGl (norm_nonneg _)).trans_eq (by ring)
  · rw [norm_smul, hN, Real.norm_eq_abs, mul_comm]

end Pointwise

section Abstract

variable {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y] (P : X →L[ℝ] Y) {C : ℝ}

omit [CompleteSpace X] [CompleteSpace Y] in
/-- Points of the range orthogonal to it after a translation differ by at most the translations. -/
theorem norm_sub_le_of_orthogonal (hC : 0 ≤ C) (hP : ∀ x, ‖x‖ ≤ C * ‖P x‖) {w w' : Y} {k l : X}
    (hk : ∀ η, ⟪w + P k, P η⟫ = 0) (hl : ∀ η, ⟪w' + P l, P η⟫ = 0) :
    ‖k - l‖ ≤ C * ‖w - w'‖ := by
  refine (hP (k - l)).trans (mul_le_mul_of_nonneg_left ?_ hC)
  have h : ‖P (k - l)‖ ^ 2 = -⟪w - w', P (k - l)⟫ := by
    have h1 := hk (k - l)
    have h2 := hl (k - l)
    have h3 : ⟪P (k - l), P (k - l)⟫ = ⟪P k, P (k - l)⟫ - ⟪P l, P (k - l)⟫ := by
      rw [← inner_sub_left, ← map_sub]
    rw [inner_add_left] at h1 h2
    rw [← real_inner_self_eq_norm_sq, inner_sub_left, h3]
    linarith
  rcases (norm_nonneg (P (k - l))).eq_or_lt with h0 | h0
  · exact h0 ▸ norm_nonneg _
  · refine le_of_mul_le_mul_right ?_ h0
    rw [← sq, h]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)

/-- **The contraction**: an operator bounded below, perturbed by a map with small Lipschitz
constant, hits the orthogonal complement of its range after a small translation. -/
theorem exists_orthogonal_fixedPoint (hC : 0 ≤ C) (hP : ∀ x, ‖x‖ ≤ C * ‖P x‖) {Z : X → Y}
    (hZ0 : Z 0 = 0) {a ρ : ℝ} (hρ : 0 ≤ ρ)
    (hZ : ∀ k l, ‖k‖ ≤ ρ → ‖l‖ ≤ ρ → ‖Z k - Z l‖ ≤ a * ‖k - l‖) (ha : C * a ≤ 1 / 2) {w : Y}
    (hw : C * ‖w‖ ≤ ρ / 2) :
    ∃ k, ‖k‖ ≤ ρ ∧ ‖k‖ ≤ 2 * C * ‖w‖ ∧ ∀ η, ⟪w + Z k + P k, P η⟫ = 0 := by
  choose Φ hΦ hΦn using fun k : X => exists_inner_eq_of_bound P hP
    (-((innerSL ℝ (w + Z k)) ∘L P)) (norm_nonneg (w + Z k)) fun η => by
      rw [neg_apply, abs_neg]
      exact abs_real_inner_le_norm (w + Z k) (P η)
  have horth : ∀ k η, ⟪w + Z k + P (Φ k), P η⟫ = 0 := fun k η => by
    rw [inner_add_left, hΦ, neg_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      add_neg_cancel]
  have hZn : ∀ k, ‖k‖ ≤ ρ → C * ‖Z k‖ ≤ 1 / 2 * ‖k‖ := fun k hk => by
    have h := hZ k 0 hk (by simpa using hρ)
    rw [hZ0, sub_zero, sub_zero] at h
    refine (mul_le_mul_of_nonneg_left h hC).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg k)
  have hbd : ∀ k, ‖k‖ ≤ ρ → ‖Φ k‖ ≤ C * ‖w‖ + 1 / 2 * ‖k‖ := fun k hk =>
    calc ‖Φ k‖ ≤ C * ‖P (Φ k)‖ := hP _
      _ ≤ C * (‖w‖ + ‖Z k‖) := mul_le_mul_of_nonneg_left ((hΦn k).trans (norm_add_le _ _)) hC
      _ ≤ _ := by rw [mul_add]; linarith [hZn k hk]
  set s := Metric.closedBall (0 : X) ρ
  have hs : MapsTo Φ s s := fun k hk => by
    rw [mem_closedBall_zero_iff] at hk ⊢
    linarith [hbd k hk]
  have hcon : ContractingWith (1 / 2) (hs.restrict Φ s s) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    have hx := mem_closedBall_zero_iff.1 x.2
    have hy := mem_closedBall_zero_iff.1 y.2
    rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
    refine (norm_sub_le_of_orthogonal P hC hP (horth x.1) (horth y.1)).trans ?_
    rw [add_sub_add_left_eq_sub]
    refine (mul_le_mul_of_nonneg_left (hZ _ _ hx hy) hC).trans ?_
    rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_eq (by norm_num)
  obtain ⟨k, hk, hfix, -, -⟩ := hcon.exists_fixedPoint' Metric.isClosed_closedBall.isComplete hs
    ((mem_closedBall_zero_iff (a := (0 : X))).2 (by simpa using hρ)) (edist_ne_top _ _)
  rw [mem_closedBall_zero_iff] at hk
  have h := hbd k hk
  rw [hfix.eq] at h
  refine ⟨k, hk, by linarith, fun η => ?_⟩
  have := horth k η
  rwa [hfix.eq] at this

/-- **Orthogonal representatives depend on the data in a Lipschitz way.** -/
private theorem exists_orthogonal_lipschitz {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (ι : W →L[ℝ] Y) {N R a a' b ε ρ : ℝ} (hN : 0 ≤ N) (hR : 0 ≤ R) (ha' : 0 ≤ a') (hb : 0 ≤ b)
    (hι : ∀ d, ‖ι d‖ ≤ N * ‖d‖) (hC : 0 ≤ C) (hP : ∀ x, ‖x‖ ≤ C * ‖P x‖)
    (hPR : ∀ x, ‖P x‖ ≤ R * ‖x‖) {Z : W → X → Y} (hZ0 : ∀ d, Z d 0 = 0)
    (hρ : 0 ≤ ρ) (hZ : ∀ d d' k l, ‖d‖ < ε → ‖k‖ ≤ ρ → ‖l‖ ≤ ρ →
      ‖Z d k - Z d' l‖ ≤ a * ‖k - l‖ + b * ‖d - d'‖)
    (ha : C * a ≤ 1 / 2) (haa : a ≤ a') (hερ : C * (N * ε) ≤ ρ / 2) {L : ℝ}
    (hL : 2 * C * (N + b) + (N + R * (2 * C * (N + b)) + a' * (2 * C * (N + b)) + b) ≤ L) :
    (∀ d, ‖d‖ < ε → ∃ k, ‖k‖ ≤ ρ ∧ ‖k‖ ≤ L * ‖d‖ ∧ ‖ι d + Z d k + P k‖ ≤ L * ‖d‖ ∧
      ∀ η, ⟪ι d + Z d k + P k, P η⟫ = 0) ∧
    ∀ d d' k k', ‖d‖ < ε → ‖k‖ ≤ ρ → ‖k'‖ ≤ ρ →
      (∀ η, ⟪ι d + Z d k + P k, P η⟫ = 0) → (∀ η, ⟪ι d' + Z d' k' + P k', P η⟫ = 0) →
      ‖k - k'‖ ≤ L * ‖d - d'‖ ∧
        ‖(ι d + Z d k + P k) - (ι d' + Z d' k' + P k')‖ ≤ L * ‖d - d'‖ := by
  set Lk := 2 * C * (N + b)
  have hLk : 0 ≤ Lk := by positivity
  have hcmp : ∀ d d' k k', ‖d‖ < ε → ‖k‖ ≤ ρ → ‖k'‖ ≤ ρ →
      (∀ η, ⟪ι d + Z d k + P k, P η⟫ = 0) → (∀ η, ⟪ι d' + Z d' k' + P k', P η⟫ = 0) →
      ‖k - k'‖ ≤ L * ‖d - d'‖ ∧
        ‖(ι d + Z d k + P k) - (ι d' + Z d' k' + P k')‖ ≤ L * ‖d - d'‖ := by
    intro d d' k k' hd hk hk' ho ho'
    have h1 : ‖ι d + Z d k - (ι d' + Z d' k')‖ ≤
        N * ‖d - d'‖ + (a * ‖k - k'‖ + b * ‖d - d'‖) := by
      rw [add_sub_add_comm, ← map_sub]
      exact norm_add_le_of_le (hι _) (hZ d d' k k' hd hk hk')
    have h2 := (norm_sub_le_of_orthogonal P hC hP ho ho').trans (mul_le_mul_of_nonneg_left h1 hC)
    have hk2 : ‖k - k'‖ ≤ Lk * ‖d - d'‖ := by
      have := mul_le_mul_of_nonneg_right ha (norm_nonneg (k - k'))
      simp only [Lk]
      linarith
    refine ⟨hk2.trans (mul_le_mul_of_nonneg_right (by
      linarith [(by positivity : 0 ≤ N + R * Lk + a' * Lk + b)]) (norm_nonneg _)), ?_⟩
    rw [add_sub_add_comm, ← map_sub P]
    refine (norm_add_le_of_le h1 (hPR _)).trans ?_
    calc N * ‖d - d'‖ + (a * ‖k - k'‖ + b * ‖d - d'‖) + R * ‖k - k'‖
        ≤ N * ‖d - d'‖ + (a' * (Lk * ‖d - d'‖) + b * ‖d - d'‖) + R * (Lk * ‖d - d'‖) := by
          gcongr
      _ = (N + R * Lk + a' * Lk + b) * ‖d - d'‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
  refine ⟨fun d hd => ?_, hcmp⟩
  obtain ⟨k, hkρ, -, hk⟩ := exists_orthogonal_fixedPoint P hC hP (hZ0 d) hρ
    (fun k l hk hl => by simpa using hZ d d k l hd hk hl) ha (w := ι d)
    (le_trans (mul_le_mul_of_nonneg_left ((hι d).trans (mul_le_mul_of_nonneg_left hd.le hN)) hC)
      hερ)
  have h0 := hcmp d 0 k 0 hd hkρ (by simpa using hρ) hk fun η => by simp [hZ0]
  simp only [sub_zero, map_zero, hZ0, add_zero] at h0
  exact ⟨k, hkρ, h0.1, h0.2, hk⟩

/-- Radii small against given constants. -/
private theorem exists_small_radii {Cp a₁ a₂ N : ℝ} (hCp : 0 ≤ Cp) (h₁ : 0 ≤ a₁) (h₂ : 0 ≤ a₂)
    (hN : 0 ≤ N) :
    ∃ ρ ε : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ 0 < ε ∧ ε ≤ 1 ∧ Cp * (a₁ * ρ + a₂ * ε) ≤ 1 / 2 ∧
      Cp * (N * ε) ≤ ρ / 2 := by
  set ρ := min 1 (1 / (4 * (Cp * a₁) + 1))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  set ε := min 1 (min (1 / (4 * (Cp * a₂) + 1)) (ρ / (2 * (Cp * N) + 1)))
  refine ⟨ρ, ε, hρ, min_le_left _ _, lt_min one_pos (lt_min (by positivity) (by positivity)),
    min_le_left _ _, ?_, ?_⟩
  · have h1 : Cp * a₁ * ρ ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have h2 : Cp * a₂ * ε ≤ 1 / 4 := by
      refine (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans (min_le_left _ _))
        (by positivity)).trans ?_
      rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    linarith
  · refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans (min_le_right _ _)) hN) hCp).trans ?_
    rw [← mul_assoc, mul_div, div_le_div_iff₀ (by positivity) two_pos]
    linarith

/-- **Uniformity**: where the perturbations are quadratically small, orthogonal representatives
for the operators `T + Q B ∘L F` with `B` bounded exist on a ball whose radius depends only on
the bounds, and depend on the data in a Lipschitz way. -/
theorem exists_uniform_orthogonal {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (T : X →L[ℝ] Y) (Q : W →L[ℝ] W →L[ℝ] Y) (F : X →L[ℝ] W) (ι : W →L[ℝ] Y) {A m : ℝ}
    (hC : 0 ≤ C) (hA : 0 ≤ A) (hm : 0 ≤ m) {Z : W → W → X → Y} (hZ0 : ∀ B d, Z B d 0 = 0)
    (hZ : ∀ B d d' k l, ‖Z B d k - Z B d' l‖ ≤
      A * ((1 + ‖B‖ + ‖d‖) * (‖k‖ + ‖l‖) + ‖d‖) * ‖k - l‖ + A * (‖l‖ + 1) * ‖l‖ * ‖d - d'‖)
    (Inc : W → W → X → Y → Prop)
    (hInc : ∀ B d k y, Inc B d k y ↔ y = ι d + Z B d k + (T + Q B ∘L F) k) :
    ∃ ε L ρ : ℝ, 0 < ε ∧ 0 < L ∧ 0 < ρ ∧ ∀ B, ‖B‖ ≤ m →
      (∀ x, ‖x‖ ≤ C * ‖(T + Q B ∘L F) x‖) →
      (∀ d, ‖d‖ < ε → ∃ k y, ‖k‖ ≤ ρ ∧ ‖k‖ ≤ L * ‖d‖ ∧ ‖y‖ ≤ L * ‖d‖ ∧ Inc B d k y ∧
        ∀ η, ⟪y, (T + Q B ∘L F) η⟫ = 0) ∧
      ∀ d d' k k' y y', ‖d‖ < ε → ‖d'‖ < ε → ‖k‖ ≤ ρ → ‖k'‖ ≤ ρ →
        Inc B d k y → Inc B d' k' y' →
        (∀ η, ⟪y, (T + Q B ∘L F) η⟫ = 0) → (∀ η, ⟪y', (T + Q B ∘L F) η⟫ = 0) →
        ‖k - k'‖ ≤ L * ‖d - d'‖ ∧ ‖y - y'‖ ≤ L * ‖d - d'‖ := by
  obtain ⟨ρ, ε, hρ, hρ1, hε, hε1, hsmall, hερ⟩ := exists_small_radii (Cp := C)
    (a₁ := A * ((1 + m + 1) * 2)) (a₂ := A) (N := ‖ι‖) hC (by positivity) hA (norm_nonneg ι)
  refine ⟨ε, 2 * C * (‖ι‖ + A * 2) + (‖ι‖ + (‖T‖ + ‖Q‖ * m * ‖F‖) * (2 * C * (‖ι‖ + A * 2)) +
      (A * ((1 + m + 1) * 2) + A) * (2 * C * (‖ι‖ + A * 2)) + A * 2) + 1, ρ, hε, by positivity, hρ,
    fun B hB hP => ?_⟩
  have hPR : ∀ x, ‖(T + Q B ∘L F) x‖ ≤ (‖T‖ + ‖Q‖ * m * ‖F‖) * ‖x‖ := fun x => by
    refine (norm_add_le_of_le (T.le_opNorm x) ((Q.le_opNorm₂ B (F x)).trans ?_)).trans_eq
      (add_mul _ _ _).symm
    calc ‖Q‖ * ‖B‖ * ‖F x‖ ≤ ‖Q‖ * m * (‖F‖ * ‖x‖) := by gcongr; exact F.le_opNorm x
      _ = _ := by ring
  have hZB : ∀ d d' k l, ‖d‖ < ε → ‖k‖ ≤ ρ → ‖l‖ ≤ ρ → ‖Z B d k - Z B d' l‖ ≤
      (A * ((1 + m + 1) * 2) * ρ + A * ε) * ‖k - l‖ + A * 2 * ‖d - d'‖ := by
    intro d d' k l hd hk hl
    refine (hZ B d d' k l).trans (add_le_add (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)))
    · calc A * ((1 + ‖B‖ + ‖d‖) * (‖k‖ + ‖l‖) + ‖d‖) ≤ A * ((1 + m + 1) * (ρ + ρ) + ε) := by
            gcongr
            exact hd.le.trans hε1
        _ = _ := by ring
    · calc A * (‖l‖ + 1) * ‖l‖ ≤ A * (1 + 1) * 1 := by gcongr <;> linarith
        _ = A * 2 := by ring
  obtain ⟨hex, hcmp⟩ := exists_orthogonal_lipschitz (T + Q B ∘L F) ι
    (a' := A * ((1 + m + 1) * 2) + A) (norm_nonneg ι) (by positivity) (by positivity)
    (by positivity) ι.le_opNorm hC hP hPR (hZ0 B) hρ.le hZB hsmall
    (add_le_add (mul_le_of_le_one_right (by positivity) hρ1) (mul_le_of_le_one_right hA hε1))
    hερ (le_add_of_nonneg_right zero_le_one)
  refine ⟨fun d hd => ?_, fun d d' k k' y y' hd hd' hk hk' hy hy' ho ho' => ?_⟩
  · obtain ⟨k, hkρ, hkL, hyL, hk⟩ := hex d hd
    exact ⟨k, _, hkρ, hkL, hyL, (hInc B d k _).2 rfl, hk⟩
  · obtain rfl := (hInc B d k y).1 hy
    obtain rfl := (hInc B d' k' y').1 hy'
    exact hcmp d d' k k' hd hk hk' ho ho'

end Abstract

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {c : M → C₇}

section Bounds

variable {ν : Measure M} {f g h : M → ℝ} {a b b' : ℝ}

omit [TopologicalSpace M] [BorelSpace M] in
/-- A product of two functions of class `L⁴`. -/
private theorem eLpNorm_mul_two_le (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (ha : 0 ≤ a) (hf4 : eLpNorm f 4 ν ≤ ENNReal.ofReal a)
    (hg4 : eLpNorm g 4 ν ≤ ENNReal.ofReal b) :
    eLpNorm (fun x => f x * g x) 2 ν ≤ ENNReal.ofReal (a * b) := by
  have : ENNReal.HolderTriple 4 4 2 := holderTriple_four
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 4) (q := 4) hg hf).trans ?_
  rw [ENNReal.ofReal_mul ha]
  exact mul_le_mul' hf4 hg4

omit [TopologicalSpace M] [BorelSpace M] in
/-- A product of three functions of class `L⁶`. -/
private theorem eLpNorm_mul_three_le (hf : AEStronglyMeasurable f ν)
    (hg : AEStronglyMeasurable g ν) (hh : AEStronglyMeasurable h ν) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf6 : eLpNorm f 6 ν ≤ ENNReal.ofReal a) (hg6 : eLpNorm g 6 ν ≤ ENNReal.ofReal b)
    (hh6 : eLpNorm h 6 ν ≤ ENNReal.ofReal b') :
    eLpNorm (fun x => f x * g x * h x) 2 ν ≤ ENNReal.ofReal (a * b * b') := by
  have : ENNReal.HolderTriple 6 6 3 := ⟨by
    rw [← two_mul, show (6 : ℝ≥0∞) = 2 * 3 by norm_num, ENNReal.mul_inv (by norm_num) (by norm_num),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  have : ENNReal.HolderTriple 3 6 2 := ⟨by
    rw [← ENNReal.toReal_eq_toReal_iff' (by norm_num) (by norm_num),
      ENNReal.toReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hfg : eLpNorm (f • g) 3 ν ≤ ENNReal.ofReal (a * b) := by
    refine (eLpNorm_smul_le_mul_eLpNorm (p := 6) (q := 6) hg hf).trans ?_
    rw [ENNReal.ofReal_mul ha]
    exact mul_le_mul' hf6 hg6
  refine (eLpNorm_smul_le_mul_eLpNorm (p := 3) (q := 6) (r := 2) hh (hf.mul hg)).trans ?_
  rw [ENNReal.ofReal_mul (mul_nonneg ha hb)]
  exact mul_le_mul' hfg hh6

omit [TopologicalSpace M] [BorelSpace M] in
/-- A function below the five products which bound the remainder. -/
private theorem eLpNorm_le_of_products {V : Type*} [NormedAddCommGroup V] {G : M → V}
    {α β γ φ ψ χ : M → ℝ} {w K A nα nβ nγ nφ nψ nχ : ℝ} (hw : 0 ≤ w) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (h0 : 0 ≤ nα ∧ 0 ≤ nβ ∧ 0 ≤ nγ ∧ 0 ≤ nφ ∧ 0 ≤ nψ ∧ 0 ≤ nχ)
    (hα : AEStronglyMeasurable α ν ∧ eLpNorm α 4 ν ≤ ENNReal.ofReal (A * nα) ∧
      eLpNorm α 6 ν ≤ ENNReal.ofReal (A * nα))
    (hβ : AEStronglyMeasurable β ν ∧ eLpNorm β 4 ν ≤ ENNReal.ofReal (A * nβ) ∧
      eLpNorm β 6 ν ≤ ENNReal.ofReal (A * nβ))
    (hγ : AEStronglyMeasurable γ ν ∧ eLpNorm γ 4 ν ≤ ENNReal.ofReal (A * nγ) ∧
      eLpNorm γ 6 ν ≤ ENNReal.ofReal (A * nγ))
    (hφ : AEStronglyMeasurable φ ν ∧ eLpNorm φ 4 ν ≤ ENNReal.ofReal (A * nφ) ∧
      eLpNorm φ 6 ν ≤ ENNReal.ofReal (A * nφ))
    (hψ : AEStronglyMeasurable ψ ν ∧ eLpNorm ψ 4 ν ≤ ENNReal.ofReal (A * nψ) ∧
      eLpNorm ψ 6 ν ≤ ENNReal.ofReal (A * nψ))
    (hχ : AEStronglyMeasurable χ ν ∧ eLpNorm χ 4 ν ≤ ENNReal.ofReal (A * nχ) ∧
      eLpNorm χ 6 ν ≤ ENNReal.ofReal (A * nχ))
    (hG : ∀ᵐ x ∂ν, ‖G x‖ ≤ w * (2 * (K + (φ x + ψ x)) * (α x + β x) * γ x + ψ x * γ x +
      (2 * χ x * β x * β x + χ x * β x))) :
    eLpNorm G 2 ν ≤ ENNReal.ofReal (w * (2 * K + 5) * (A + 1) ^ 3 *
      (((1 + nφ + nψ) * (nα + nβ) + nψ) * nγ + (nβ + 1) * nβ * nχ)) := by
  obtain ⟨a0, b0, c0, f0, p0, x0⟩ := h0
  have hab : ∀ q, 1 ≤ q → eLpNorm α q ν ≤ ENNReal.ofReal (A * nα) →
      eLpNorm β q ν ≤ ENNReal.ofReal (A * nβ) →
      eLpNorm (α + β) q ν ≤ ENNReal.ofReal (A * (nα + nβ)) := fun q hq h1 h2 => by
    refine (eLpNorm_add_le hα.1 hβ.1 hq).trans ?_
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add h1 h2
  have hfp : eLpNorm (φ + ψ) 6 ν ≤ ENNReal.ofReal (A * (nφ + nψ)) := by
    refine (eLpNorm_add_le hφ.1 hψ.1 (by norm_num)).trans ?_
    rw [mul_add, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add hφ.2.2 hψ.2.2
  have mab := hα.1.add hβ.1
  have n₁ := eLpNorm_mul_two_le mab hγ.1 (by positivity) (hab 4 (by norm_num) hα.2.1 hβ.2.1) hγ.2.1
  have n₂ := eLpNorm_mul_three_le (hφ.1.add hψ.1) mab hγ.1 (by positivity) (by positivity) hfp
    (hab 6 (by norm_num) hα.2.2 hβ.2.2) hγ.2.2
  have n₃ := eLpNorm_mul_two_le hψ.1 hγ.1 (by positivity) hψ.2.1 hγ.2.1
  have n₄ := eLpNorm_mul_three_le hχ.1 hβ.1 hβ.1 (by positivity) (by positivity) hχ.2.2 hβ.2.2
    hβ.2.2
  have n₅ := eLpNorm_mul_two_le hχ.1 hβ.1 (by positivity) hχ.2.1 hβ.2.1
  have m₁ := mab.mul hγ.1
  have m₂ := ((hφ.1.add hψ.1).mul mab).mul hγ.1
  have m₃ := hψ.1.mul hγ.1
  have m₄ := (hχ.1.mul hβ.1).mul hβ.1
  have m₅ := hχ.1.mul hβ.1
  have hsm : ∀ (r : ℝ) (T : M → ℝ) (q : ℝ), 0 ≤ r →
      eLpNorm T 2 ν ≤ ENNReal.ofReal q →
      eLpNorm (r • T) 2 ν ≤ ENNReal.ofReal (r * q) := fun r T q hr hT => by
    rw [eLpNorm_const_smul, Real.enorm_eq_ofReal hr, ENNReal.ofReal_mul hr]
    exact mul_le_mul_right hT _
  refine (eLpNorm_mono_ae_real (g := (2 * K * w) • ((α + β) * γ) +
    (2 * w) • ((φ + ψ) * (α + β) * γ) + w • (ψ * γ) + ((2 * w) • (χ * β * β) + w • (χ * β)))
    (hG.mono fun x hx => hx.trans_eq ?_)).trans ?_
  · simp only [Pi.add_apply, Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
    ring
  refine (eLpNorm_add_le (((m₁.const_smul _).add (m₂.const_smul _)).add (m₃.const_smul _))
    ((m₄.const_smul _).add (m₅.const_smul _)) one_le_two).trans ?_
  refine (add_le_add ((eLpNorm_add_le ((m₁.const_smul _).add (m₂.const_smul _)) (m₃.const_smul _)
    one_le_two).trans (add_le_add ((eLpNorm_add_le (m₁.const_smul _) (m₂.const_smul _)
      one_le_two).trans (add_le_add (hsm _ _ _ (by positivity) n₁) (hsm _ _ _ (by positivity) n₂)))
        (hsm _ _ _ hw n₃)))
    ((eLpNorm_add_le (m₄.const_smul _) (m₅.const_smul _) one_le_two).trans
      (add_le_add (hsm _ _ _ (by positivity) n₄) (hsm _ _ _ hw n₅)))).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set C := (2 * K + 5) * (A + 1) ^ 3
  have h2 : A ^ 2 ≤ (A + 1) ^ 3 := by nlinarith
  have h3 : A ^ 3 ≤ (A + 1) ^ 3 := pow_le_pow_left₀ hA (by linarith) 3
  have e1 : 2 * K * A ^ 2 ≤ C := mul_le_mul (by linarith) h2 (by positivity) (by positivity)
  have e2 : 2 * A ^ 3 ≤ C := mul_le_mul (by linarith) h3 (by positivity) (by positivity)
  have e3 : A ^ 2 ≤ C := h2.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  calc _ = w * (2 * K * A ^ 2 * ((nα + nβ) * nγ) +
        2 * A ^ 3 * ((nφ + nψ) * (nα + nβ) * nγ) + A ^ 2 * (nψ * nγ) +
        (2 * A ^ 3 * (nχ * nβ * nβ) + A ^ 2 * (nχ * nβ))) := by ring
    _ ≤ w * (C * ((nα + nβ) * nγ) + C * ((nφ + nψ) * (nα + nβ) * nγ) + C * (nψ * nγ) +
        (C * (nχ * nβ * nβ) + C * (nχ * nβ))) := by gcongr
    _ = _ := by simp only [C]; ring

end Bounds

/-- The zero jet vanishes. -/
private theorem coeFn_zero_jet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] :
    ∀ᵐ x ∂frameVolume e, (0 : ↥(frameSobolevJets V he)).1 x = 0 :=
  Lp.coeFn_zero _ _ _

/-- The norms of the values of jets in `L⁴` and `L⁶`. -/
private theorem exists_valueBound {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ J : ↥(frameSobolevJets V₈ he),
      AEStronglyMeasurable (fun x => ‖(J.1 x).1‖) (frameVolume e) ∧
      eLpNorm (fun x => ‖(J.1 x).1‖) 4 (frameVolume e) ≤ ENNReal.ofReal (A * ‖J‖) ∧
      eLpNorm (fun x => ‖(J.1 x).1‖) 6 (frameVolume e) ≤ ENNReal.ofReal (A * ‖J‖) := by
  set A := max (S : ℝ) 1
  refine ⟨A, le_max_of_le_right zero_le_one, fun J => ?_⟩
  have hm := ((ContinuousLinearMap.fst ℝ V₈ (Fin 3 → V₈)).comp_memLp' (Lp.memLp J.1)).1
  have h2 : eLpNorm (fun x => (J.1 x).1) 2 (frameVolume e) ≤ ENNReal.ofReal (A * ‖J‖) := by
    refine (eLpNorm_mono fun x => norm_fst_le (J.1 x)).trans ?_
    rw [← ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top J.1), ← Lp.norm_def]
    exact ENNReal.ofReal_le_ofReal
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))
  have h6 : eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ ENNReal.ofReal (A * ‖J‖) := by
    refine (hsob J).trans ?_
    rw [ENNReal.ofReal_mul (le_max_of_le_right zero_le_one), ← ENNReal.ofReal_coe_nnreal (p := S)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (le_max_left _ _)) _
  refine ⟨hm.norm, ?_, (eLpNorm_norm _).trans_le h6⟩
  refine (eLpNorm_norm _).trans_le ((Manifold.SobolevEmbedding.eLpNorm_four_le_interpolation
    hm).trans ?_)
  refine (mul_le_mul' (ENNReal.rpow_le_rpow h2 (by norm_num))
    (ENNReal.rpow_le_rpow h6 (by norm_num))).trans ?_
  rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
  norm_num

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)


/-- The remainder of the increment at jets. -/
private def jetRemainder (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (c : M → C₇) (B D : ↥(frameSobolevJets V₈ he)) (k : ↥(frameSobolevJets ℝ he)) (x : M) : ℍ[ℝ] :=
  incrementRemainder (direction he u x) ((c x).1 + (B.1 x).1.1) (D.1 x).1.1 (k.1 x).1

include hu in
private theorem aestronglyMeasurable_jetRemainder (hcm : Continuous c)
    (B D : ↥(frameSobolevJets V₈ he)) (k : ↥(frameSobolevJets ℝ he)) :
    AEStronglyMeasurable (jetRemainder he u c B D k) (frameVolume e) := by
  have hB : AEStronglyMeasurable (fun x => (B.1 x).1.1) (frameVolume e) :=
    ((continuous_fst (X := ℍ[ℝ]) (Y := (Fin 3 → ℝ) × ℝ)).comp
      (continuous_fst (X := V₈) (Y := Fin 3 → V₈))).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable B.1)
  have hD : AEStronglyMeasurable (fun x => (D.1 x).1.1) (frameVolume e) :=
    ((continuous_fst (X := ℍ[ℝ]) (Y := (Fin 3 → ℝ) × ℝ)).comp
      (continuous_fst (X := V₈) (Y := Fin 3 → V₈))).comp_aestronglyMeasurable
        (Lp.aestronglyMeasurable D.1)
  have hk : AEStronglyMeasurable (fun x => (k.1 x).1) (frameVolume e) :=
    (continuous_fst (X := ℝ) (Y := Fin 3 → ℝ)).comp_aestronglyMeasurable
      (Lp.aestronglyMeasurable k.1)
  have hG : Continuous fun p : (Fin 3 → ℝ) × ℍ[ℝ] × ℍ[ℝ] × ℝ =>
      incrementRemainder p.1 p.2.1 p.2.2.1 p.2.2.2 := by
    have hi : Continuous imQ := continuous_imQ
    have hc' : Continuous fun t : ℝ => (t : ℍ[ℝ]) := Quaternion.continuous_coe
    simp only [incrementRemainder, phaseQuat, ← Quaternion.coe_mul_eq_smul]
    fun_prop
  have hc1 : AEStronglyMeasurable (fun x => (c x).1 + (B.1 x).1.1) (frameVolume e) :=
    (continuous_fst.comp hcm).aestronglyMeasurable.add hB
  have hd : AEStronglyMeasurable (direction he u) (frameVolume e) :=
    (contMDiff_direction he u hu.1 hu.2).continuous.aestronglyMeasurable
  have h4 := hd.prodMk (hc1.prodMk (hD.prodMk hk))
  exact hG.comp_aestronglyMeasurable (f := fun x => (direction he u x,
    (c x).1 + (B.1 x).1.1, (D.1 x).1.1, (k.1 x).1)) h4

include hu in
private theorem eLpNorm_jetRemainder_sub_le {K A : ℝ} (hK0 : 0 ≤ K) (hK : ∀ x, ‖(c x).1‖ ≤ K)
    (hA : 0 ≤ A) (hv : ∀ J : ↥(frameSobolevJets V₈ he),
      AEStronglyMeasurable (fun x => ‖(J.1 x).1‖) (frameVolume e) ∧
      eLpNorm (fun x => ‖(J.1 x).1‖) 4 (frameVolume e) ≤ ENNReal.ofReal (A * ‖J‖) ∧
      eLpNorm (fun x => ‖(J.1 x).1‖) 6 (frameVolume e) ≤ ENNReal.ofReal (A * ‖J‖))
    (L : ℍ[ℝ] →L[ℝ] TripleSpace) (B D D' : ↥(frameSobolevJets V₈ he))
    (k l : ↥(frameSobolevJets ℝ he)) :
    eLpNorm (fun x => L (jetRemainder he u c B D k x - jetRemainder he u c B D' l x)) 2
        (frameVolume e) ≤
      ENNReal.ofReal (‖L‖ * (2 * K + 5) * (A + 1) ^ 3 *
        (((1 + ‖B‖ + ‖D‖) * (‖jetCompL he functionTriple k‖ + ‖jetCompL he functionTriple l‖) +
            ‖D‖) * ‖jetCompL he functionTriple (k - l)‖ +
          (‖jetCompL he functionTriple l‖ + 1) * ‖jetCompL he functionTriple l‖ * ‖D - D'‖)) := by
  refine eLpNorm_le_of_products (norm_nonneg L) hK0 hA (by simp [norm_nonneg])
    (hv (jetCompL he functionTriple k)) (hv (jetCompL he functionTriple l))
    (hv (jetCompL he functionTriple (k - l))) (hv B) (hv D) (hv (D - D')) ?_
  filter_upwards [coeFn_jetCompL he functionTriple k, coeFn_jetCompL he functionTriple l,
    coeFn_jetCompL he functionTriple (k - l), Lp.coeFn_sub k.1 l.1, Lp.coeFn_sub D.1 D'.1]
    with x h1 h2 h3 h4 h5
  have hnorm : ∀ t : ℝ, |t| ≤ ‖((0, 0, t) : V₈)‖ := fun t =>
    (norm_snd_le ((0 : Fin 3 → ℝ), t)).trans (norm_snd_le ((0 : ℍ[ℝ]), (0 : Fin 3 → ℝ), t))
  have hk : |(k.1 x).1| ≤ ‖((jetCompL he functionTriple k).1 x).1‖ := by
    rw [h1]
    exact hnorm _
  have hl : |(l.1 x).1| ≤ ‖((jetCompL he functionTriple l).1 x).1‖ := by
    rw [h2]
    exact hnorm _
  have hkl : |(k.1 x).1 - (l.1 x).1| ≤ ‖((jetCompL he functionTriple (k - l)).1 x).1‖ := by
    rw [h3, AddSubgroupClass.coe_sub, h4, Pi.sub_apply, Prod.fst_sub]
    exact hnorm _
  have hd : ‖(D.1 x).1.1 - (D'.1 x).1.1‖ ≤ ‖((D - D').1 x).1‖ := by
    rw [AddSubgroupClass.coe_sub, h5, Pi.sub_apply, Prod.fst_sub]
    exact norm_fst_le ((D.1 x).1 - (D'.1 x).1)
  have hd1 : ‖(D.1 x).1.1‖ ≤ ‖(D.1 x).1‖ := norm_fst_le _
  have hp : ‖(c x).1 + (B.1 x).1.1‖ + ‖(D.1 x).1.1‖ ≤ K + (‖(B.1 x).1‖ + ‖(D.1 x).1‖) := by
    linarith [norm_add_le_of_le (hK x) (norm_fst_le (B.1 x).1)]
  refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left
    ((norm_incrementRemainder_sub_le (dotProduct_direction_self he u (hu.2 x)) _ _ _ _ _).trans ?_)
    (norm_nonneg L))
  have h2p := mul_le_mul_of_nonneg_left hp (two_pos (α := ℝ)).le
  have hp0 : 0 ≤ 2 * (K + (‖(B.1 x).1‖ + ‖(D.1 x).1‖)) := le_trans (by positivity) h2p
  exact add_le_add (add_le_add (mul_le_mul (mul_le_mul h2p (add_le_add hk hl) (by positivity) hp0)
      hkl (abs_nonneg _) (mul_nonneg hp0 (add_nonneg (norm_nonneg _) (norm_nonneg _))))
      (mul_le_mul hd1 hkl (abs_nonneg _) (norm_nonneg _)))
    (add_le_add (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hd two_pos.le) hl (abs_nonneg _)
        (mul_nonneg two_pos.le (norm_nonneg _))) hl (abs_nonneg _)
        (mul_nonneg (mul_nonneg two_pos.le (norm_nonneg _)) (norm_nonneg _)))
      (mul_le_mul hd hl (abs_nonneg _) (norm_nonneg _)))

omit [TopologicalSpace M] [BorelSpace M] in
/-- The constants of the bound of the remainder. -/
private theorem remainder_bound_le {a f b d pk pl pe δ qk ql qe : ℝ} (ha : 0 ≤ a) (hf : 1 ≤ f)
    (hb : 0 ≤ b) (hd : 0 ≤ d) (hδ : 0 ≤ δ) (h0 : 0 ≤ qk ∧ 0 ≤ ql ∧ 0 ≤ qe)
    (hk : qk ≤ f * pk) (hl : ql ≤ f * pl) (he' : qe ≤ f * pe) :
    a * (((1 + b + d) * (qk + ql) + d) * qe + (ql + 1) * ql * δ) ≤
      a * f ^ 2 * ((1 + b + d) * (pk + pl) + d) * pe + a * f ^ 2 * (pl + 1) * pl * δ := by
  obtain ⟨h1, h2, h3⟩ := h0
  calc a * (((1 + b + d) * (qk + ql) + d) * qe + (ql + 1) * ql * δ)
      ≤ a * (((1 + b + d) * (f * pk + f * pl) + f * d) * (f * pe) +
        (f * pl + f) * (f * pl) * δ) := by
        have h4 : 0 ≤ f * pk + f * pl := by linarith
        refine mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (add_le_add
          (mul_le_mul_of_nonneg_left (add_le_add hk hl) (by linarith))
          (le_mul_of_one_le_left hd hf)) he' h3 (by positivity)) (mul_le_mul_of_nonneg_right
          (mul_le_mul (add_le_add hl hf) hl h2 (by linarith)) hδ)) ha
    _ = _ := by ring

include hu in
/-- The remainder of the increment at jets is a map to `L²`, Lipschitz with small constant near
zero. -/
private theorem exists_remainder (hcm : Continuous c) {K : ℝ} (hK : ∀ x, ‖(c x).1‖ ≤ K)
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖) :
    ∃ (Z : ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets V₈ he) → ↥(frameSobolevJets ℝ he) →
        Lp TripleSpace 2 (frameVolume e)) (A : ℝ), 0 ≤ A ∧
      (∀ B D k, Z B D k =ᵐ[frameVolume e] fun x =>
        tripleEquiv (jetRemainder he u c B D k x, 0, 0)) ∧
      (∀ B D, Z B D 0 = 0) ∧
      ∀ B D D' k l, ‖Z B D k - Z B D' l‖ ≤
        A * ((1 + ‖B‖ + ‖D‖) * (‖k‖ + ‖l‖) + ‖D‖) * ‖k - l‖ +
          A * (‖l‖ + 1) * ‖l‖ * ‖D - D'‖ := by
  obtain ⟨A, hA, hv⟩ := exists_valueBound hsob
  have hK' : ∀ x, ‖(c x).1‖ ≤ max K 0 := fun x => (hK x).trans (le_max_left _ _)
  let ι : ℍ[ℝ] →L[ℝ] TripleSpace :=
    (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L ContinuousLinearMap.inl ℝ ℍ[ℝ] ((Fin 3 → ℝ) × ℝ)
  have hbd := eLpNorm_jetRemainder_sub_le hu (le_max_right K 0) hK' hA hv ι
  have hz : ∀ B D, ∀ᵐ x ∂frameVolume e, jetRemainder he u c B D 0 x = 0 := fun B D => by
    filter_upwards [coeFn_zero_jet (he := he) (V := ℝ)] with x hx
    simp only [jetRemainder, hx]
    simp [incrementRemainder]
  have hmem : ∀ B D k, MemLp (fun x => ι (jetRemainder he u c B D k x)) 2 (frameVolume e) :=
    fun B D k => by
      refine ⟨ι.continuous.comp_aestronglyMeasurable
        (aestronglyMeasurable_jetRemainder hu hcm B D k), ?_⟩
      refine (le_of_eq (eLpNorm_congr_ae ?_)).trans_lt ((hbd B D D k 0).trans_lt
        ENNReal.ofReal_lt_top)
      filter_upwards [hz B D] with x hx
      rw [hx, sub_zero]
  refine ⟨fun B D k => (hmem B D k).toLp _,
    ‖ι‖ * (2 * max K 0 + 5) * (A + 1) ^ 3 * (‖jetCompL (V := ℝ) he functionTriple‖ + 1) ^ 2,
    by positivity, fun B D k => (hmem B D k).coeFn_toLp, fun B D => ?_, fun B D D' k l => ?_⟩
  · refine Lp.ext ((hmem B D 0).coeFn_toLp.trans ?_)
    filter_upwards [hz B D, Lp.coeFn_zero TripleSpace 2 (frameVolume e)] with x hx hy
    rw [hx, map_zero, hy, Pi.zero_apply]
  rw [← MemLp.toLp_sub, Lp.norm_toLp]
  refine (ENNReal.toReal_mono ENNReal.ofReal_ne_top ((le_of_eq (congrArg
    (eLpNorm · 2 (frameVolume e)) (funext fun x => (map_sub ι _ _).symm))).trans
      (hbd B D D' k l))).trans ?_
  rw [ENNReal.toReal_ofReal (by positivity)]
  have hF : ∀ j, ‖jetCompL he functionTriple j‖ ≤
      (‖jetCompL (V := ℝ) he functionTriple‖ + 1) * ‖j‖ := fun j =>
    ((jetCompL he functionTriple).le_opNorm j).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg j))
  exact remainder_bound_le (by positivity)
    (le_add_of_nonneg_left (ContinuousLinearMap.opNorm_nonneg _)) (norm_nonneg _)
    (norm_nonneg _) (norm_nonneg _) ⟨norm_nonneg _, norm_nonneg _, norm_nonneg _⟩ (hF k) (hF l)
    (hF _)

variable {Q : ↥(frameSobolevJets V₈ he) →L[ℝ] ↥(frameSobolevJets V₈ he) →L[ℝ]
    Lp TripleSpace 2 (frameVolume e)}
  (hc : MemLp (linearizationField he u c) ∞ (frameVolume e))
  (hQ : ∀ J K, ⇑(Q J K) =ᵐ[frameVolume e] fun x => tripleCross he u x (J.1 x).1 (K.1 x).1)

include hQ in
/-- The gauge part at a perturbed configuration. -/
private theorem coeFn_gaugeImage_add (B : ↥(frameSobolevJets V₈ he))
    (k : ↥(frameSobolevJets ℝ he)) :
    (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) k =ᵐ[frameVolume e] fun x =>
      tripleEquiv ((k.1 x).1 • ((c x + tripleToPair (B.1 x).1).1 * imQ (direction he u x)),
        (2 : ℝ) • (k.1 x).2, 0) := by
  rw [_root_.add_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_add (gaugeImage he u c hc k) (Q B (jetCompL he functionTriple k)),
    coeFn_gaugeImage hc k, hQ B (jetCompL he functionTriple k),
    coeFn_jetCompL he functionTriple k] with x h1 h2 h3 h4
  rw [h1, Pi.add_apply, h2, h3, h4, tripleCross_apply, ← map_add]
  rw [← linearizationSymbol_function_jet he x (c x + tripleToPair (B.1 x).1) (k.1 x).1 (k.1 x).2,
    ← linearizationSymbol_function_jet he x (c x) (k.1 x).1 (k.1 x).2,
    linearizationSymbol_add_cross]
  simp

include hQ in
/-- The parts of the increment. -/
private theorem coeFn_increment {B D : ↥(frameSobolevJets V₈ he)} {k : ↥(frameSobolevJets ℝ he)}
    {z : Lp TripleSpace 2 (frameVolume e)} (hz : z =ᵐ[frameVolume e] fun x =>
      tripleEquiv (jetRemainder he u c B D k x, 0, 0)) :
    ⇑((tripleIncl he ∘L jetCompL he (pairToTriple ∘L tripleToPair)) D + z +
        (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) k) =ᵐ[frameVolume e]
      fun x => tripleEquiv (pairToTriple (gaugeIncrement (direction he u x)
        (c x + tripleToPair (B.1 x).1) (tripleToPair (D.1 x).1) (k.1 x).1 (k.1 x).2)) := by
  filter_upwards [Lp.coeFn_add ((tripleIncl he ∘L jetCompL he (pairToTriple ∘L tripleToPair)) D + z)
      ((gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) k),
    Lp.coeFn_add ((tripleIncl he ∘L jetCompL he (pairToTriple ∘L tripleToPair)) D) z,
    coeFn_tripleIncl he (jetCompL he (pairToTriple ∘L tripleToPair) D),
    coeFn_jetCompL he (pairToTriple ∘L tripleToPair) D, hz, coeFn_gaugeImage_add hc hQ B k]
    with x h1 h2 h3 h4 h5 h6
  rw [h1, Pi.add_apply, h2, Pi.add_apply, ContinuousLinearMap.comp_apply, h3, h4, h5, h6,
    pairToTriple_gaugeIncrement, map_add tripleEquiv, map_add tripleEquiv]
  simp only [jetRemainder, tripleToPair_apply, Prod.fst_add, ContinuousLinearMap.comp_apply]
  abel

include hu hQ in
/-- **The exact slice phase**: near a base `c + B` at which the gauge part is bounded below each
difference has a small phase after which it is orthogonal to the gauge directions, and this phase
and the moved difference depend on it in a Lipschitz way. -/
theorem exists_gaugePhase (hcm : Continuous c) {K : ℝ} (hK : ∀ x, ‖(c x).1‖ ≤ K)
    {S : ℝ≥0} (hsob : ∀ J : ↥(frameSobolevJets V₈ he),
      eLpNorm (fun x => (J.1 x).1) 6 (frameVolume e) ≤ S * ENNReal.ofReal ‖J‖)
    {Cp m : ℝ} (hCp : 0 ≤ Cp) (hm : 0 ≤ m) :
    ∃ ε L ρ : ℝ, 0 < ε ∧ 0 < L ∧ 0 < ρ ∧ ∀ B : ↥(frameSobolevJets V₈ he), ‖B‖ ≤ m →
      (∀ k, ‖k‖ ≤ Cp * ‖(gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) k‖) →
      (∀ D : ↥(frameSobolevJets V₈ he), ‖D‖ < ε →
        ∃ (k : ↥(frameSobolevJets ℝ he)) (Y : Lp TripleSpace 2 (frameVolume e)),
          ‖k‖ ≤ ρ ∧ ‖k‖ ≤ L * ‖D‖ ∧ ‖Y‖ ≤ L * ‖D‖ ∧
          (Y =ᵐ[frameVolume e] fun x => tripleEquiv (pairToTriple (gaugeIncrement (direction he u x)
            (c x + tripleToPair (B.1 x).1) (tripleToPair (D.1 x).1) (k.1 x).1 (k.1 x).2))) ∧
          ∀ η, ⟪Y, (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) η⟫ = 0) ∧
      ∀ (D D' : ↥(frameSobolevJets V₈ he)) (k k' : ↥(frameSobolevJets ℝ he))
        (Y Y' : Lp TripleSpace 2 (frameVolume e)),
        ‖D‖ < ε → ‖D'‖ < ε → ‖k‖ ≤ ρ → ‖k'‖ ≤ ρ →
        (Y =ᵐ[frameVolume e] fun x => tripleEquiv (pairToTriple (gaugeIncrement (direction he u x)
            (c x + tripleToPair (B.1 x).1) (tripleToPair (D.1 x).1) (k.1 x).1 (k.1 x).2))) →
        (Y' =ᵐ[frameVolume e] fun x => tripleEquiv (pairToTriple (gaugeIncrement (direction he u x)
            (c x + tripleToPair (B.1 x).1) (tripleToPair (D'.1 x).1) (k'.1 x).1 (k'.1 x).2))) →
        (∀ η, ⟪Y, (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) η⟫ = 0) →
        (∀ η, ⟪Y', (gaugeImage he u c hc + Q B ∘L jetCompL he functionTriple) η⟫ = 0) →
        ‖k - k'‖ ≤ L * ‖D - D'‖ ∧ ‖Y - Y'‖ ≤ L * ‖D - D'‖ := by
  have := completeSpace_frameSobolevJets (V := ℝ) he
  obtain ⟨Z, A, hA, hZ, hZ0, hZb⟩ := exists_remainder hu hcm hK hsob
  exact exists_uniform_orthogonal (gaugeImage he u c hc) Q (jetCompL he functionTriple)
    (tripleIncl he ∘L jetCompL he (pairToTriple ∘L tripleToPair)) hCp hA hm hZ0 hZb
    (fun B D k Y => Y =ᵐ[frameVolume e] fun x => tripleEquiv (pairToTriple (gaugeIncrement
      (direction he u x) (c x + tripleToPair (B.1 x).1) (tripleToPair (D.1 x).1)
      (k.1 x).1 (k.1 x).2)))
    fun B D k Y => ⟨fun h => Lp.ext (h.trans (coeFn_increment hc hQ (hZ B D k)).symm),
      fun h => h ▸ coeFn_increment hc hQ (hZ B D k)⟩

end SeibergWitten.Cylinder
