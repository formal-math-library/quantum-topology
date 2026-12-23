/-
Solutions for large moving fields have a limit current.
-/
import Canon.Lemmas.SeibergWitten.MovingPath.CurrentExtension
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroForm
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormPositive
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormSize

/-!
# The limit current

Let `z n` be solutions for the perturbations `r n • F n`, where `r n` tends to infinity and the
fields `F n` tend to `F₀`. Off the zeros of `F₀` the two-forms of the zeros have, along an
ultrafilter, a limit: a current that is closed and positive for the field `F₀`.

The two-form of the zeros vanishes where the spinor has nearly the right length. Where it does not
vanish, the density of the energy is large. So its mass is bounded by the energy, and the errors in
the positivity tend to zero.

## Main results

* `SeibergWitten.MovingPath.IsLargeSequence.eventually_integrable`
* `SeibergWitten.MovingPath.IsLargeSequence.exists_isPositiveCurrent`
-/

open EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- Properties at times in bounded intervals. -/
private theorem eventually_Icc {P : ℕ → ℝ → Prop}
    (h : ∀ s, ∀ᶠ n in atTop, ∀ t ∈ Icc s (s + 1), P n t) (a b : ℝ) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc a b, P n t := by
  filter_upwards [(Finset.eventually_all (Finset.Icc ⌊a⌋ ⌊b⌋)).2 fun k _ => h k] with n hn t ht
  exact hn ⌊t⌋ (Finset.mem_Icc.2 ⟨Int.floor_mono ht.1, Int.floor_mono ht.2⟩) t
    ⟨Int.floor_le t, (Int.lt_floor_add_one t).le⟩

/-- The size of the product of two two-forms. -/
private theorem abs_wedge_le {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] (θ τ : PathForm Y) (t : ℝ) (y : Y) :
    |θ.wedge τ t y| ≤ 3 * ((‖θ.1 t y‖ + ‖θ.2 t y‖) * (‖τ.1 t y‖ + ‖τ.2 t y‖)) := by
  refine (abs_add_le _ _).trans ((add_le_add (abs_dotProduct_le _ _)
    (abs_dotProduct_le _ _)).trans ?_)
  nlinarith [mul_nonneg (norm_nonneg (θ.1 t y)) (norm_nonneg (τ.1 t y)),
    mul_nonneg (norm_nonneg (θ.2 t y)) (norm_nonneg (τ.2 t y))]

/-- The product with a two-form that changes a little. -/
private theorem neg_le_wedge_of_add {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] {θ τ : PathForm Y} {v : ℝ → Y → Fin 3 → ℝ}
    {A x : ℝ} {t : ℝ} {y : Y} (hA : 0 ≤ A) (hx : 0 ≤ x) (hv : ‖v t y‖ ≤ 1)
    (h : -(A * (‖θ.1 t y + x • v t y‖ + ‖θ.2 t y + x • v t y‖)) ≤
      PathForm.wedge (fun t y => θ.1 t y + x • v t y, fun t y => θ.2 t y + x • v t y) τ t y) :
    -(A * (‖θ.1 t y‖ + ‖θ.2 t y‖ + 2 * x) + 6 * x * (‖τ.1 t y‖ + ‖τ.2 t y‖)) ≤ θ.wedge τ t y := by
  have h1 (a : Fin 3 → ℝ) : ‖a + x • v t y‖ ≤ ‖a‖ + x := by
    refine (norm_add_le _ _).trans (add_le_add_right ?_ _)
    rw [norm_smul, Real.norm_of_nonneg hx]
    exact mul_le_of_le_one_right hx hv
  have h2 : PathForm.wedge (fun t y => θ.1 t y + x • v t y, fun t y => θ.2 t y + x • v t y) τ t y =
      θ.wedge τ t y + x * PathForm.wedge (v, v) τ t y := by
    simp only [PathForm.wedge, add_dotProduct, smul_dotProduct, smul_eq_mul]
    ring
  have h3 := (abs_le.1 (abs_wedge_le (v, v) τ t y)).2
  have h4 := mul_le_mul_of_nonneg_right hv
    (by positivity : 0 ≤ 6 * (‖τ.1 t y‖ + ‖τ.2 t y‖))
  have h5 : PathForm.wedge (v, v) τ t y ≤ 6 * (‖τ.1 t y‖ + ‖τ.2 t y‖) :=
    h3.trans (le_trans (by dsimp only; linarith) (h4.trans_eq (one_mul _)))
  have h6 := mul_le_mul_of_nonneg_left (add_le_add (h1 (θ.1 t y)) (h1 (θ.2 t y))) hA
  have h7 := mul_le_mul_of_nonneg_left h5 hx
  rw [h2] at h
  linarith

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

/-- A two-form that is positive for the field `w` is nearly positive for fields near it. -/
private theorem IsPositiveAt.of_near {w v η ζ : Fin 3 → ℝ} {l δ x : ℝ} (h : IsPositiveAt w η ζ)
    (hl : 0 < l) (hv : v ⬝ᵥ v = 1) (hδ : ‖imQ (l • v) - imQ w‖ ≤ δ)
    (hx : 2 * (‖η‖ + ‖ζ‖) * δ / l ≤ x) : IsPositiveAt v (η + x • v) (ζ + x • v) := by
  have hQ (a : Fin 3 → ℝ) : ‖imQ a‖ ≤ 2 * ‖a‖ := norm_imQ_le_of_abs_le fun k => norm_le_pi_norm a k
  have hi (a b : Fin 3 → ℝ) : a ⬝ᵥ b = ⟪imQ a, imQ b⟫ := (inner_imQ a b).symm
  have h1 : ‖imQ (l • v)‖ = l := by
    rw [← imQCLM_apply, map_smul, imQCLM_apply, norm_smul, norm_imQ hv, mul_one,
      Real.norm_of_nonneg hl.le]
  rw [IsPositiveAt, ← norm_imQ_eq, ← norm_imQ_eq] at h
  rw [IsPositiveAt, ← norm_imQ_eq, hv, Real.sqrt_one, mul_one, add_sub_add_right_eq_sub,
    add_add_add_comm, add_dotProduct, ← add_smul, smul_dotProduct, hv, smul_eq_mul, mul_one]
  have h2 : ‖η - ζ‖ ≤ ‖η‖ + ‖ζ‖ := norm_sub_le _ _
  have h3 : ‖η + ζ‖ ≤ ‖η‖ + ‖ζ‖ := norm_add_le _ _
  have h4 : |⟪imQ (η + ζ), imQ (l • v) - imQ w⟫| ≤ 2 * (‖η‖ + ‖ζ‖) * δ :=
    (abs_real_inner_le_norm _ _).trans (mul_le_mul ((hQ _).trans (by linarith)) hδ (norm_nonneg _)
      (by positivity))
  rw [inner_sub_right, ← hi, ← hi, dotProduct_smul, smul_eq_mul] at h4
  have h5 := (abs_norm_sub_norm_le _ _).trans hδ
  rw [h1] at h5
  have h6 : ‖imQ (η - ζ)‖ * l ≤ ‖imQ (η - ζ)‖ * ‖imQ w‖ + 2 * (‖η‖ + ‖ζ‖) * δ := by
    have h7 : ‖imQ (η - ζ)‖ * (l - ‖imQ w‖) ≤ 2 * (‖η‖ + ‖ζ‖) * δ :=
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans h5) (norm_nonneg _)).trans
        (mul_le_mul_of_nonneg_right ((hQ _).trans (by linarith)) ((norm_nonneg _).trans hδ))
    linarith
  rw [div_le_iff₀ hl] at hx
  refine le_of_mul_le_mul_right ?_ hl
  linarith [(abs_le.1 h4).1]

/-- Elementary inequalities for `exists_mul_norm_ofForm_le`. -/
private theorem mul_le_of_energy {C N c r L S G φ X T p Q : ℝ} (hC : 0 ≤ C) (hN : 0 ≤ N)
    (hc : 0 < c) (hr : 0 < r) (hL : c ≤ L) (hS : r * L ≤ 4 * S) (hφ : φ ≤ 5 * S) (hG : 0 ≤ G)
    (hp : 0 ≤ p) (hpN : p ≤ N) (hT : T ≤ C * ((G + φ * p) / (r * L) + X + p))
    (hX : X ^ 2 ≤ 6 * Q) :
    L * T ≤ (12 * C / r + (36 * C * N / c + 16 / c ^ 2) / r ^ 2) * (G + Q + S ^ 2) ∧
      1 ≤ (36 * C * N / c + 16 / c ^ 2) / r ^ 2 * (G + Q + S ^ 2) := by
  have hL0 : 0 < L := hc.trans_le hL
  have hQ : 0 ≤ Q := by nlinarith [sq_nonneg X]
  have h1 : c * r ≤ 4 * S := by nlinarith
  have hS0 : 0 < S := by nlinarith [mul_pos hc hr]
  have h2 : S ≤ 4 * S ^ 2 / (c * r) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith
  have h3 : L ≤ 4 * S / r := by
    rw [le_div_iff₀ hr]
    linarith
  have h4 : 1 ≤ 16 / c ^ 2 / r ^ 2 * S ^ 2 := by
    have h5 : 1 ≤ (4 * S / (c * r)) ^ 2 := one_le_pow₀ ((one_le_div (by positivity)).2 h1)
    refine h5.trans_eq ?_
    field_simp
    norm_num
  have h5 : 0 ≤ 36 * C * N / c / r ^ 2 := by positivity
  have h6 : 0 ≤ 16 / c ^ 2 / r ^ 2 := by positivity
  have h7 : 1 ≤ (36 * C * N / c + 16 / c ^ 2) / r ^ 2 * (G + Q + S ^ 2) := by
    rw [add_div]
    nlinarith [mul_nonneg h5 (by positivity : 0 ≤ G + Q + S ^ 2),
      mul_nonneg h6 (by positivity : 0 ≤ G + Q)]
  refine ⟨?_, h7⟩
  have h8 : L * X ≤ 12 / r * (Q + S ^ 2) := by
    have h9 : L * X ≤ 4 * S / r * |X| := (mul_le_mul_of_nonneg_left (le_abs_self X) hL0.le).trans
      (mul_le_mul_of_nonneg_right h3 (abs_nonneg X))
    refine h9.trans ?_
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hr]
    nlinarith [sq_nonneg (S - |X|), sq_abs X]
  have h9 : S * N / r ≤ 4 * (N / c / r ^ 2 * S ^ 2) := by
    have h10 := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ N / r)
    calc S * N / r = S * (N / r) := by ring
      _ ≤ _ := h10
      _ = _ := by field_simp
  have h10 : φ * p ≤ 5 * (S * N) := by nlinarith [mul_nonneg hS0.le hp]
  have h11 : L * p ≤ 4 * (S * N / r) := (mul_le_mul h3 hpN hp (by positivity)).trans_eq (by ring)
  have h12 : L * ((G + φ * p) / (r * L) + X + p) ≤
      G / r + 12 / r * (Q + S ^ 2) + 36 * (N / c / r ^ 2 * S ^ 2) := by
    have h13 : L * ((G + φ * p) / (r * L)) = G / r + φ * p / r := by field_simp
    have h14 : φ * p / r ≤ 5 * (S * N / r) := by
      rw [mul_div_assoc', div_le_div_iff_of_pos_right hr]
      exact h10
    rw [mul_add, mul_add, h13]
    linarith
  have h13 := mul_le_mul_of_nonneg_left hT hL0.le
  have h14 := mul_le_mul_of_nonneg_left h12 hC
  have h15 : 0 ≤ C / r := by positivity
  have h16 := mul_nonneg h15 hG
  have h17 := mul_nonneg h5 (add_nonneg hG hQ)
  have h18 := mul_nonneg h6 (by positivity : 0 ≤ G + Q + S ^ 2)
  have h19 : (12 * C / r + (36 * C * N / c + 16 / c ^ 2) / r ^ 2) * (G + Q + S ^ 2) =
      12 * (C / r * G) + C * (12 / r * (Q + S ^ 2)) + 36 * C * N / c / r ^ 2 * (G + Q) +
        C * (36 * (N / c / r ^ 2 * S ^ 2)) + 16 / c ^ 2 / r ^ 2 * (G + Q + S ^ 2) := by ring
  have h20 : C * (G / r) = C / r * G := by ring
  rw [h19]
  linarith

/-- Where the part of a spinor along the vacuum is small, the spinor is far from the vacuum. -/
private theorem sqrt_le_of_norm_sq_alphaPart_lt {w n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) {φ : ℍ[ℝ]}
    (hw : w ≠ 0)
    (h : ‖alphaPart ((√(w ⬝ᵥ w))⁻¹ • w) n φ‖ ^ 2 < 3 / 4 * √(w ⬝ᵥ w)) :
    √(w ⬝ᵥ w) ≤ 4 * √(∑ k, (spinorVector n φ k - w k) ^ 2) ∧
      ‖φ‖ ^ 2 ≤ 5 * √(∑ k, (spinorVector n φ k - w k) ^ 2) := by
  have h0 : 0 < w ⬝ᵥ w := by simpa using Matrix.dotProduct_self_star_pos_iff.2 hw
  have him (x : Fin 3 → ℝ) : ‖imQ x‖ = √(∑ k, x k ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg (imQ x)), norm_imQ_sq]
    exact congrArg _ (Finset.sum_congr rfl fun k _ => (sq _).symm)
  obtain ⟨L, hL⟩ : ∃ L, L = √(w ⬝ᵥ w) := ⟨_, rfl⟩
  have hL0 : 0 < L := hL ▸ Real.sqrt_pos.2 h0
  have hL2 : ∑ k, w k ^ 2 = L ^ 2 := by
    rw [hL, Real.sq_sqrt h0.le]
    exact Finset.sum_congr rfl fun k _ => sq _
  rw [← hL] at h ⊢
  have h1 := sum_spinorVector_mul n (L⁻¹ • w) φ
  have h2 : L / 4 < ∑ k, (w k - spinorVector n φ k) * (L⁻¹ • w) k := by
    have h3 : ∑ k, w k * (L⁻¹ • w) k = L := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ L⁻¹, ← Finset.mul_sum, ← sq, hL2]
      field_simp
    simp only [sub_mul, Finset.sum_sub_distrib, h1, h3]
    linarith [sq_nonneg ‖betaPart (L⁻¹ • w) n φ‖]
  have h3 : L / 4 ≤ √(∑ k, (spinorVector n φ k - w k) ^ 2) := by
    refine Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (by positivity) h2.le 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_))
    have h4 : ∑ k, (L⁻¹ • w) k ^ 2 = 1 := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum, hL2]
      field_simp
    rw [h4, mul_one]
    exact Finset.sum_congr rfl fun k _ => by ring
  refine ⟨by linarith, ?_⟩
  have h4 : ‖φ‖ ^ 2 ≤ √(∑ k, (spinorVector n φ k - w k) ^ 2) + L := by
    have h5 := norm_add_le (imQ (spinorVector n φ - w)) (imQ w)
    rw [← imQ_add, sub_add_cancel, norm_imQ_spinorVector hn, him, him w, hL2, Real.sqrt_sq hL0.le]
      at h5
    exact h5
  linarith

include hdir hn in
/-- The two-form of the zeros is small where the energy is small. -/
private theorem exists_mul_norm_ofForm_le [CompactSpace Y] [T2Space Y] : ∃ C, 0 ≤ C ∧
    ∀ c D : ℝ, 0 < c → ∃ K, 0 ≤ K ∧ ∀ F r z τ t y, IsSmoothFunctionFamily F → IsSmoothFamily z →
      IsZeroForm he u (fun t => r • F t) z τ → 0 < r → c ≤ √(F t y ⬝ᵥ F t y) →
      derivSize e 1 F t y ≤ D → τ (t, y) ≠ 0 →
        √(F t y ⬝ᵥ F t y) * (‖(PathForm.ofForm e τ).1 t y‖ + ‖(PathForm.ofForm e τ).2 t y‖) ≤
          (C / r + K / r ^ 2) * energyDensity he u (fun t => r • F t) z t y ∧
        1 ≤ K / r ^ 2 * energyDensity he u (fun t => r • F t) z t y := by
  obtain ⟨C, hC, h1⟩ := exists_norm_ofForm_le (he := he) (u := u) hdir hn
  refine ⟨12 * C, by positivity, fun c D hc => ?_⟩
  obtain ⟨N, hN⟩ : ∃ N, N = (1 + |D| / c) ^ 2 := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := hN ▸ by positivity
  refine ⟨36 * C * N / c + 16 / c ^ 2, by positivity, fun F r z τ t y hF hz hτ hr hc1 hD h0 => ?_⟩
  obtain ⟨L, hL⟩ : ∃ L, L = √(F t y ⬝ᵥ F t y) := ⟨_, rfl⟩
  rw [← hL] at hc1 ⊢
  have hL0 : 0 < L := hc.trans_le hc1
  have hw : √((r • F t y) ⬝ᵥ (r • F t y)) = r * L := by
    rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self hr.le, hL]
  have hw0 : r • F t y ≠ 0 := fun h2 => by
    rw [h2] at hw
    simp [hr.ne', hL0.ne'] at hw
  obtain ⟨S, hS⟩ : ∃ S, S = √(∑ k, (spinorVector (direction he u y) ((z t).2 y) k -
    (r • F t) y k) ^ 2) := ⟨_, rfl⟩
  have hS2 : S ^ 2 = ∑ k, (spinorVector (direction he u y) ((z t).2 y) k - (r • F t) y k) ^ 2 := by
    rw [hS, Real.sq_sqrt (Finset.sum_nonneg fun k _ => sq_nonneg _)]
  have h2 : r * L ≤ 4 * S ∧ ‖(z t).2 y‖ ^ 2 ≤ 5 * S := by
    rw [hS, ← hw]
    exact sqrt_le_of_norm_sq_alphaPart_lt (hn y) hw0 (not_le.1 fun h3 => h0
      (hτ.eq_zero hdir hn (hF.const_smul r) hz hw0 h3))
  have h3 := h1 (fun t => r • F t) z τ t y (hF.const_smul r) hz hτ hw0
  have hq : derivSize e 1 (fun t => r • F t) t y / (r * L) ≤ |D| / c := by
    have h4 := derivSize_clm_le he (r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) 1 hF t y
    have h5 : ‖r • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)‖ ≤ r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le]
      exact mul_le_of_le_one_right hr.le ContinuousLinearMap.norm_id_le
    have h6 : derivSize e 1 (fun t => r • F t) t y ≤ r * |D| :=
      h4.trans (mul_le_mul h5 (hD.trans (le_abs_self D)) (derivSize_nonneg _ _ _ _) hr.le)
    rw [div_le_div_iff₀ (by positivity) hc]
    nlinarith [mul_le_mul_of_nonneg_left hc1 (mul_nonneg hr.le (abs_nonneg D))]
  have hq0 : 0 ≤ derivSize e 1 (fun t => r • F t) t y / (r * L) :=
    div_nonneg (derivSize_nonneg _ _ _ _) (by positivity)
  change _ ≤ C * ((_ + _ * (1 + _ / √((r • F t y) ⬝ᵥ (r • F t y))) ^ 2) /
    √((r • F t y) ⬝ᵥ (r • F t y)) + _ + (1 + _ / √((r • F t y) ⬝ᵥ (r • F t y))) ^ 2) at h3
  rw [hw] at h3
  have h4 : (∑ k, (|deriv (fun s => (z s).1 y k) t| +
      |MonopoleFloer.starCurvature he u (z t).1 y k|)) ^ 2 ≤
        6 * ∑ k, (deriv (fun s => (z s).1 y k) t ^ 2 +
          MonopoleFloer.starCurvature he u (z t).1 y k ^ 2) := by
    refine (sq_sum_le_card_mul_sum_sq (s := Finset.univ)).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => ?_
    rw [← sq_abs (deriv _ _), ← sq_abs (MonopoleFloer.starCurvature _ _ _ _ _)]
    push_cast
    nlinarith [sq_nonneg (|deriv (fun s => (z s).1 y k) t| -
      |MonopoleFloer.starCurvature he u (z t).1 y k|)]
  have h5 := mul_le_of_energy hC hN0 hc hr hc1 h2.1 h2.2 (sq_nonneg _) (sq_nonneg _)
    (by rw [hN]; gcongr) h3 h4
  rwa [energyDensity, Finset.sum_add_distrib, ← hS2, ← add_assoc]

variable [CompactSpace Y] [T2Space Y] [MeasurableSpace Y] [BorelSpace Y]
  {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
  {z : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z)
  {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
  (hτ : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z n) (τ n)) (U : Ultrafilter ℕ)
  (hU : (U : Filter ℕ) ≤ atTop)

include hdir h in
/-- The energy at bounded times. -/
private theorem IsLargeSequence.exists_setIntegral_le : ∃ E, 0 ≤ E ∧ ∀ (a : ℝ) (N : ℕ),
    ∀ᶠ n in atTop, ∫ p in Icc a (a + N) ×ˢ univ,
      energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤
        (N + 1) * (E * r n) := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨E, hE⟩ := h.exists_integral_le
  have hint (n : ℕ) (a b : ℝ) : IntegrableOn (fun p : ℝ × Y => energyDensity he u
      (fun t => r n • F n t) (z n) p.1 p.2) (Icc a b ×ˢ univ) (volume.prod (frameVolume e)) :=
    (continuous_energyDensity hdir ((h.smooth n).const_smul (r n)) (h.isFlowOn n).1).continuousOn
      |>.integrableOn_compact (isCompact_Icc.prod isCompact_univ)
  refine ⟨|E|, abs_nonneg E, fun a N => ?_⟩
  have hE' (s : ℝ) : ∀ᶠ n in atTop, ∫ p in Icc s (s + 1) ×ˢ univ, energyDensity he u
      (fun t => r n • F n t) (z n) p.1 p.2 ∂(volume.prod (frameVolume e)) ≤ |E| * r n := by
    filter_upwards [hE s, h.tendsto_strength.eventually_ge_atTop 0] with n h1 h2
    exact h1.trans (mul_le_mul_of_nonneg_right (le_abs_self E) h2)
  induction N with
  | zero =>
    filter_upwards [hE' a] with n h1
    refine (setIntegral_mono_set (hint n a (a + 1))
      (.of_forall fun p => energyDensity_nonneg _ _ _ _)
        (LE.le.eventuallyLE (prod_mono_left (Icc_subset_Icc_right (by simp))))).trans ?_
    simpa using h1
  | succ N ih =>
    filter_upwards [ih, hE' (a + N)] with n h1 h2
    have h3 : Icc a (a + (N + 1 : ℕ)) ×ˢ (univ : Set Y) =
        Icc a (a + N) ×ˢ univ ∪ Icc (a + N) (a + N + 1) ×ˢ univ := by
      rw [← union_prod, Icc_union_Icc_eq_Icc (by simp) (by simp)]
      push_cast
      rw [add_assoc]
    rw [h3]
    refine (integral_mono_measure (Measure.restrict_union_le _ _)
      (.of_forall fun p => energyDensity_nonneg _ _ _ _)
        (Integrable.add_measure (hint n _ _) (hint n _ _))).trans ?_
    rw [integral_add_measure (hint n _ _) (hint n _ _)]
    push_cast
    linarith

include h in
/-- The fields at bounded times. -/
private theorem IsLargeSequence.exists_near : ∃ D, ∀ a b ε : ℝ, 0 < ε → ∀ᶠ n in atTop,
    ∀ t ∈ Icc a b, ∀ y, derivSize e 3 (F n) t y ≤ D ∧ ‖imQ (F n t y) - imQ (F₀ t y)‖ ≤ ε := by
  obtain ⟨D, -, hD⟩ := h.exists_derivSize_le
  refine ⟨D, fun a b ε hε => ?_⟩
  have h1 := eventually_Icc hD a b
  filter_upwards [h1, h.eventually_norm_sub_le (isCompact_Icc.prod isCompact_univ) (half_pos hε)]
    with n h2 h3 t ht y
  refine ⟨h2 t ht y, ?_⟩
  rw [← imQCLM_apply, ← imQCLM_apply, ← map_sub, imQCLM_apply]
  exact (norm_imQ_le_of_abs_le fun k =>
    (norm_le_pi_norm _ k).trans (h3 (t, y) ⟨ht, trivial⟩)).trans_eq (by ring)

include h in
/-- The fields where the limit is not small. -/
private theorem IsLargeSequence.eventually_le (a b : ℝ) {c : ℝ} (hc : 0 < c) : ∀ᶠ n in atTop,
    ∀ t ∈ Icc a b, ∀ y, c ≤ F₀ t y ⬝ᵥ F₀ t y → √c / 2 ≤ √(F n t y ⬝ᵥ F n t y) ∧
      √(F₀ t y ⬝ᵥ F₀ t y) ≤ 2 * √(F n t y ⬝ᵥ F n t y) := by
  obtain ⟨D, hD⟩ := h.exists_near
  filter_upwards [hD a b (√c / 2) (by positivity)] with n h1 t ht y hy
  have h2 := (abs_le.1 ((abs_norm_sub_norm_le _ _).trans (h1 t ht y).2)).1
  have h3 := Real.sqrt_le_sqrt hy
  rw [← norm_imQ_eq] at h3 ⊢
  rw [← norm_imQ_eq]
  constructor <;> linarith

include hdir hn h hτ in
/-- The integrals with the two-forms of the zeros are bounded. -/
private theorem IsLargeSequence.exists_abs_integral_le : ∃ C, 0 ≤ C ∧
    ∀ (a M c : ℝ) (N : ℕ) (θ : PathForm Y), 0 ≤ M → 0 < c → θ.IsBoundedBy F₀ M →
      (∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) →
      (∀ t ∉ Icc a (a + N), θ.1 t = 0 ∧ θ.2 t = 0) → ∀ᶠ n in atTop,
        |∫ p : ℝ × Y, θ.wedge (.ofForm e (τ n)) p.1 p.2 ∂(volume.prod (frameVolume e))| ≤
          C * (N + 1) * M := by
  have := isFiniteMeasure_frameVolume he
  obtain ⟨E, hE, h1⟩ := h.exists_setIntegral_le hdir
  obtain ⟨C, hC, h2⟩ := exists_mul_norm_ofForm_le (he := he) (u := u) hdir hn
  obtain ⟨D, hD⟩ := h.exists_near
  refine ⟨6 * (C + 1) * E, by positivity, fun a M c N θ hM hc hθ h0 hθN => ?_⟩
  obtain ⟨K, hK, h2⟩ := h2 (√c / 2) D (by positivity)
  filter_upwards [h1 a N, hD a (a + N) 1 one_pos, h.eventually_le a (a + N) hc,
    h.tendsto_strength.eventually_ge_atTop (max 1 K)] with n h3 h4 h5 h6
  have hr : 1 ≤ r n := (le_max_left _ _).trans h6
  have hKr : K ≤ r n := (le_max_right _ _).trans h6
  set S : Set (ℝ × Y) := Icc a (a + N) ×ˢ univ with hS
  have hSm : MeasurableSet S := measurableSet_Icc.prod .univ
  obtain ⟨G, hG⟩ : ∃ G : ℝ × Y → ℝ, G = fun p =>
    energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2 := ⟨_, rfl⟩
  have hG0 (p : ℝ × Y) : 0 ≤ G p := hG ▸ energyDensity_nonneg _ _ _ _
  have h7 (p : ℝ × Y) : ‖θ.wedge (.ofForm e (τ n)) p.1 p.2‖ ≤
      S.indicator (fun p => 6 * M * ((C + 1) / r n) * G p) p := by
    have h8 (h9 : θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0) : ‖θ.wedge (.ofForm e (τ n)) p.1 p.2‖ = 0 := by
      simp [PathForm.wedge, h9.1, h9.2]
    by_cases hp : p ∈ S
    swap
    · have h9 := hθN p.1 fun h9 => hp ⟨h9, trivial⟩
      rw [h8 ⟨by rw [h9.1]; rfl, by rw [h9.2]; rfl⟩, indicator_of_notMem hp]
    have h9 : 0 ≤ 6 * M * ((C + 1) / r n) * G p :=
      mul_nonneg (by positivity) (hG0 p)
    rw [indicator_of_mem hp]
    by_cases h10 : F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 < c
    · exact (h8 (h0 _ _ h10)).trans_le h9
    by_cases h11 : τ n p = 0
    · have h12 : θ.wedge (.ofForm e (τ n)) p.1 p.2 = 0 := by
        simp [PathForm.wedge, PathForm.ofForm, h11, dotProduct]
      rw [h12, norm_zero]
      exact h9
    obtain ⟨h12, h13⟩ := h5 p.1 hp.1 p.2 (not_lt.1 h10)
    have h14 := (h2 (F n) (r n) (z n) (τ n) p.1 p.2 (h.smooth n) (h.isFlowOn n).1 (hτ n)
      (by linarith) h12 ((derivSize_mono (by norm_num) _ _ _).trans (h4 p.1 hp.1 p.2).1) h11).1
    refine (abs_wedge_le _ _ _ _).trans ?_
    have h15 : C / r n + K / r n ^ 2 ≤ (C + 1) / r n := by
      rw [add_div, add_le_add_iff_left, div_le_div_iff₀ (by positivity) (by linarith)]
      nlinarith
    have h16 := h14.trans (mul_le_mul_of_nonneg_right h15 (energyDensity_nonneg _ _ _ _))
    have h17 := (hθ p.1 p.2).trans (mul_le_mul_of_nonneg_left h13 hM)
    have h18 := mul_le_mul_of_nonneg_left h16 hM
    have h19 := mul_le_mul_of_nonneg_right h17
      (by positivity : 0 ≤ ‖(PathForm.ofForm e (τ n)).1 p.1 p.2‖ +
        ‖(PathForm.ofForm e (τ n)).2 p.1 p.2‖)
    rw [hG]
    linarith
  have h8 : Integrable (S.indicator fun p => 6 * M * ((C + 1) / r n) * G p)
      (volume.prod (frameVolume e)) := by
    have h9 : Continuous G := hG ▸
      continuous_energyDensity hdir ((h.smooth n).const_smul (r n)) (h.isFlowOn n).1
    exact ((continuous_const.mul h9).continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_univ)).integrable_indicator hSm
  refine (norm_integral_le_of_norm_le h8 (.of_forall h7)).trans ?_
  rw [integral_indicator hSm, integral_const_mul]
  simp only [hG]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  field_simp

include hdir hn h hτ in
/-- The products with the two-forms of the zeros are integrable. -/
theorem IsLargeSequence.eventually_integrable {θ : PathForm Y} (hθ : θ.IsTest)
    (h0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) :
    ∀ᶠ n in atTop, Integrable (fun p : ℝ × Y => θ.wedge (.ofForm e (τ n)) p.1 p.2)
      (volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) Y
  obtain ⟨c, hc, h0⟩ := h0
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  filter_upwards [h.eventually_le (-R) R hc, h.tendsto_strength.eventually_gt_atTop 0] with n h1 hr
  have hz {p : ℝ × Y} (hp : θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0) :
      θ.wedge (.ofForm e (τ n)) p.1 p.2 = 0 := by simp [PathForm.wedge, hp.1, hp.2]
  have hR' {p : ℝ × Y} (hp : R ≤ |p.1|) : θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0 := by
    rw [(hR _ hp).1, (hR _ hp).2]
    exact ⟨rfl, rfl⟩
  have h2 : Continuous fun p : ℝ × Y => θ.wedge (.ofForm e (τ n)) p.1 p.2 := by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases hp : R < |p.1|
    · have h3 : ∀ᶠ q : ℝ × Y in 𝓝 p, R < |q.1| :=
        (continuous_fst.abs.continuousAt (x := p)).eventually_const_lt hp
      exact continuousAt_const.congr (h3.mono fun q hq => (hz (hR' hq.le)).symm)
    by_cases hp' : F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 < c
    · have h3 : ∀ᶠ q : ℝ × Y in 𝓝 p, F₀ q.1 q.2 ⬝ᵥ F₀ q.1 q.2 < c := by
        have h4 := h.smooth_limit.continuous
        exact (h4.dotProduct h4).continuousAt.eventually_lt_const hp'
      exact continuousAt_const.congr (h3.mono fun q hq => (hz (h0 _ _ hq)).symm)
    have h3 : r n • F n p.1 p.2 ≠ 0 := fun h4 => by
      have h5 := (h1 p.1 (abs_le.1 (not_lt.1 hp)) p.2 (not_lt.1 hp')).1
      rw [(smul_eq_zero.1 h4).resolve_left hr.ne', dotProduct_zero, Real.sqrt_zero] at h5
      linarith [Real.sqrt_pos.2 hc]
    have h4 := ((hτ n).contMDiffAt hdir hn ((h.smooth n).const_smul (r n)) (h.isFlowOn n).1
      h3).continuousAt
    have h5 : Continuous fun q : (Fin 3 → ℝ) × (Fin 3 → ℝ) => q.1 ⬝ᵥ q.2 :=
      continuous_fst.dotProduct continuous_snd
    exact (h5.continuousAt.comp (hθ.smooth_fst.continuous.continuousAt.prodMk h4.snd)).add
      (h5.continuousAt.comp (hθ.smooth_snd.continuous.continuousAt.prodMk h4.fst))
  refine h2.integrable_of_hasCompactSupport (HasCompactSupport.intro
    ((isCompact_Icc (a := -R) (b := R)).prod isCompact_univ) fun p hp => hz (hR' (not_lt.1 fun h3 =>
      hp ⟨abs_le.1 h3.le, trivial⟩)))

include hdir hn h hτ hU in
/-- The integrals with the two-forms of the zeros converge. -/
private theorem IsLargeSequence.exists_tendsToCurrent : ∃ T, TendsToCurrent e F₀ U τ T := by
  let S : Submodule ℝ (PathForm Y) :=
    { carrier := {θ | θ.IsTest ∧ ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0}
      add_mem' := by
        rintro θ θ' ⟨h1, c, hc, h2⟩ ⟨h3, c', hc', h4⟩
        refine ⟨h1.add h3, min c c', lt_min hc hc', fun t y h5 => ?_⟩
        obtain ⟨h6, h7⟩ := lt_min_iff.1 h5
        simp [h2 t y h6, h4 t y h7]
      zero_mem' := ⟨⟨contMDiff_const, contMDiff_const, 0, fun _ _ => ⟨rfl, rfl⟩⟩, 1, one_pos,
        fun _ _ _ => ⟨rfl, rfl⟩⟩
      smul_mem' := by
        rintro a θ ⟨⟨h1, h2, R, hR⟩, c, hc, h3⟩
        exact ⟨⟨h1.const_smul a, h2.const_smul a, R, fun t ht => by simp [hR t ht]⟩, c, hc,
          fun t y ht => by simp [h3 t y ht]⟩ }
  let I (n : ℕ) (θ : PathForm Y) : ℝ :=
    ∫ p : ℝ × Y, θ.wedge (.ofForm e (τ n)) p.1 p.2 ∂(volume.prod (frameVolume e))
  have h1 (θ : S) : ∃ x, Tendsto (fun n => I n θ) U (𝓝 x) := by
    obtain ⟨θ, hθ, c, hc, h0⟩ := θ
    obtain ⟨M, hM⟩ := hθ.exists_isBoundedBy hc h0
    obtain ⟨R, hR⟩ := hθ.exists_eq_zero
    obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
    obtain ⟨C, -, h1⟩ := h.exists_abs_integral_le hdir hn hτ
    have h2 := h1 (-R) |M| c N θ (abs_nonneg M) hc (fun t y => (hM t y).trans
      (mul_le_mul_of_nonneg_right (le_abs_self M) (Real.sqrt_nonneg _))) h0 fun t ht => hR t (by
        by_contra h3
        have h4 := abs_lt.1 (not_le.1 h3)
        exact ht ⟨h4.1.le, by linarith⟩)
    obtain ⟨x, -, hx⟩ := isCompact_Icc.ultrafilter_le_nhds' (U.map fun n => I n θ)
      (hU (h2.mono fun n h3 => abs_le.1 h3))
    exact ⟨x, hx⟩
  let T₁ : S →ₗ[ℝ] ℝ :=
    { toFun := fun θ => (h1 θ).choose
      map_add' := fun θ θ' => by
        refine tendsto_nhds_unique (h1 (θ + θ')).choose_spec
          (((h1 θ).choose_spec.add (h1 θ').choose_spec).congr' ?_)
        filter_upwards [hU (h.eventually_integrable hdir hn hτ θ.2.1 θ.2.2),
          hU (h.eventually_integrable hdir hn hτ θ'.2.1 θ'.2.2)] with n h2 h3
        refine (integral_add h2 h3).symm.trans (integral_congr_ae (.of_forall fun p => ?_))
        simp only [PathForm.wedge, Submodule.coe_add, Prod.fst_add, Prod.snd_add, Pi.add_apply,
          add_dotProduct]
        ring
      map_smul' := fun c θ => by
        refine tendsto_nhds_unique (h1 (c • θ)).choose_spec
          (((h1 θ).choose_spec.const_smul c).congr fun n => ?_)
        refine (integral_const_mul c _).symm.trans (integral_congr_ae (.of_forall fun p => ?_))
        simp only [PathForm.wedge, Submodule.coe_smul, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply,
          smul_dotProduct, smul_eq_mul]
        ring }
  obtain ⟨T, hT⟩ := T₁.exists_extend
  refine ⟨T, fun θ hθ h0 => ?_⟩
  have h2 := (h1 ⟨θ, hθ, h0⟩).choose_spec
  have h3 : T θ = (h1 ⟨θ, hθ, h0⟩).choose := LinearMap.congr_fun hT ⟨θ, hθ, h0⟩
  rwa [h3]

include hdir hn h hτ in
/-- The product of a positive two-form with the two-form of the zeros is nearly positive. -/
private theorem IsLargeSequence.exists_neg_le_wedge {θ : PathForm Y} {c Q : ℝ} (hc : 0 < c) (R : ℝ)
    (hQ : ∀ t y, |t| ≤ R → ‖θ.1 t y‖ + ‖θ.2 t y‖ ≤ Q)
    (h1 : ∀ t y, IsPositiveAt (F₀ t y) (θ.1 t y) (θ.2 t y)) : ∃ C, 0 ≤ C ∧ ∀ δ > 0, ∀ᶠ n in atTop,
      ∀ t y, |t| ≤ R → c ≤ F₀ t y ⬝ᵥ F₀ t y → τ n (t, y) ≠ 0 →
        -(C * (δ / r n) * energyDensity he u (fun t => r n • F n t) (z n) t y) ≤
          θ.wedge (.ofForm e (τ n)) t y := by
  have hF₀ : Continuous fun p : ℝ × Y => F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 :=
    h.smooth_limit.continuous.dotProduct h.smooth_limit.continuous
  obtain ⟨D, κ, -, hb⟩ := h.exists_isBoundedAt hdir hn
    (A := {p | |p.1| ≤ R ∧ c ≤ F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2})
    ((isCompact_Icc.prod isCompact_univ).of_isClosed_subset ((isClosed_le continuous_fst.abs
      continuous_const).inter (isClosed_le continuous_const hF₀))
        fun p hp => ⟨abs_le.1 hp.1, trivial⟩)
    fun p hp h1 => by
      have h2 := hp.2
      rw [h1, dotProduct_zero] at h2
      exact hc.not_ge h2
  obtain ⟨B, hB, h5⟩ := MovingPath.exists_neg_le_wedge (he := he) (u := u) hdir hn D κ
  obtain ⟨C, hC, h2⟩ := exists_mul_norm_ofForm_le (he := he) (u := u) hdir hn
  obtain ⟨D', hD'⟩ := h.exists_near
  obtain ⟨b, hb0, hbc⟩ : ∃ b, 0 < b ∧ b = √c / 2 := ⟨_, by positivity, rfl⟩
  obtain ⟨K, hK, h2⟩ := h2 b D' hb0
  obtain ⟨X, hX0, hX⟩ : ∃ X, 0 ≤ X ∧ X = 2 * |Q| / b := ⟨_, by positivity, rfl⟩
  refine ⟨6 * X * (C + 1) / b + 1, by positivity, fun δ hδ => ?_⟩
  filter_upwards [hb, hD' (-R) R δ hδ, h.eventually_le (-R) R hc,
    h.tendsto_strength.eventually_ge_atTop (B + K + (B * (|Q| + 2 * (X * δ)) * K / δ) ^ 2)]
    with n ⟨l, v, hlv, a1, _⟩ a4 a5 a6 t y ht hy h10
  have h6 := sq_nonneg (B * (|Q| + 2 * (X * δ)) * K / δ)
  have hr0 : 0 < r n := by linarith
  have h7 : B * (|Q| + 2 * (X * δ)) * K ≤ √(r n) * δ :=
    (div_le_iff₀ hδ).1 (Real.le_sqrt_of_sq_le (by linarith))
  obtain ⟨G, hG⟩ : ∃ G, G = energyDensity he u (fun t => r n • F n t) (z n) t y := ⟨_, rfl⟩
  have hG0 : 0 ≤ G := hG ▸ energyDensity_nonneg _ _ _ _
  obtain ⟨hL, b2, b3⟩ := a1 (t, y) ⟨ht, hy⟩
  have hl : (fun t y => l t y • v t y) = F n := funext₂ fun t y => (hlv t y).2
  have hv := b2.eventually_dotProduct_self.self_of_nhds
  have hv1 : ‖v t y‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).2 fun k =>
    (sq_le_one_iff_abs_le_one _).1 ((sq (v t y k) ▸ Finset.single_le_sum
      (f := fun k => v t y k * v t y k) (fun k _ => mul_self_nonneg _)
        (Finset.mem_univ k)).trans_eq hv)
  have hbl : b ≤ √(F n t y ⬝ᵥ F n t y) := hbc ▸ (a5 t (abs_le.1 ht) y hy).1
  obtain ⟨a7, a8⟩ := a4 t (abs_le.1 ht) y
  have b4 := (h1 t y).of_near (hlv t y).1 hv ((hlv t y).2 ▸ a8) (x := X * δ) (by
    rw [hX, div_mul_eq_mul_div, hL]
    have := (hQ t y ht).trans (le_abs_self Q)
    gcongr)
  have b5 := h5 l v (r n) _ (τ n) t y (by linarith) b2 b3 (hl ▸ (hτ n).scaledPath hr0)
    (fun t y => θ.1 t y + (X * δ) • v t y, fun t y => θ.2 t y + (X * δ) • v t y) b4
  obtain ⟨b6, b7⟩ := h2 (F n) (r n) (z n) (τ n) t y (h.smooth n) (h.isFlowOn n).1 (hτ n) hr0
    hbl ((derivSize_mono (by norm_num) _ _ _).trans a7) h10
  refine le_trans (neg_le_neg ?_) (neg_le_wedge_of_add (by positivity) (by positivity) hv1 b5)
  rw [← hG] at b6 b7 ⊢
  obtain ⟨P, hP⟩ : ∃ P, P = ‖(PathForm.ofForm e (τ n)).1 t y‖ +
    ‖(PathForm.ofForm e (τ n)).2 t y‖ := ⟨_, rfl⟩
  rw [← hP] at b6 ⊢
  have c2 : P ≤ (C + 1) * (G / r n) / b := by
    rw [le_div_iff₀' hb0]
    refine (mul_le_mul_of_nonneg_right hbl (hP ▸ by positivity)).trans (b6.trans ?_)
    have c3 : C / r n + K / r n ^ 2 ≤ (C + 1) / r n := by
      rw [add_div, add_le_add_iff_left, div_le_div_iff₀ (by positivity) hr0]
      nlinarith
    exact (mul_le_mul_of_nonneg_right c3 hG0).trans_eq (by ring)
  have c3 : B * √(r n) * (|Q| + 2 * (X * δ)) ≤ δ * (G / r n) := by
    refine (le_mul_of_one_le_right (by positivity) b7).trans (le_trans (le_of_eq (by ring))
      ((mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ √(r n) / r n ^ 2 * G)).trans_eq ?_))
    have c4 := Real.mul_self_sqrt hr0.le
    field_simp
    linear_combination G * c4
  have c4 := mul_le_mul_of_nonneg_left c2 (by positivity : 0 ≤ 6 * (X * δ))
  have c5 := mul_le_mul_of_nonneg_left ((hQ t y ht).trans (le_abs_self Q))
    (by positivity : 0 ≤ B * √(r n))
  have c6 : (6 * X * (C + 1) / b + 1) * (δ / r n) * G =
    6 * (X * δ) * ((C + 1) * (G / r n) / b) + δ * (G / r n) := by ring
  rw [c6]
  linarith

include hdir hn h hτ in
/-- The integrals with positive two-forms are nearly positive. -/
private theorem IsLargeSequence.exists_neg_le_integral {θ : PathForm Y} (hθ : θ.IsTest)
    (h0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0)
    (h1 : ∀ t y, IsPositiveAt (F₀ t y) (θ.1 t y) (θ.2 t y)) : ∃ C, ∀ δ > 0, ∀ᶠ n in atTop,
      -(C * δ) ≤ ∫ p : ℝ × Y, θ.wedge (.ofForm e (τ n)) p.1 p.2 ∂(volume.prod (frameVolume e)) := by
  have := isFiniteMeasure_frameVolume he
  have hint := h.eventually_integrable hdir hn hτ hθ h0
  obtain ⟨c, hc, h0⟩ := h0
  obtain ⟨R, hR⟩ := hθ.exists_eq_zero
  obtain ⟨Q, hQ⟩ := ((isCompact_Icc (a := -R) (b := R)).prod (isCompact_univ (X := Y))
    ).exists_bound_of_continuousOn (f := fun p : ℝ × Y => ‖θ.1 p.1 p.2‖ + ‖θ.2 p.1 p.2‖)
      (hθ.smooth_fst.continuous.norm.add hθ.smooth_snd.continuous.norm).continuousOn
  obtain ⟨E, hE, hEn⟩ := h.exists_setIntegral_le hdir
  obtain ⟨N, hN⟩ := exists_nat_ge (2 * R)
  obtain ⟨C, hC, h2⟩ := h.exists_neg_le_wedge hdir hn hτ hc R
    (fun t y ht => (le_abs_self _).trans (hQ (t, y) ⟨abs_le.1 ht, trivial⟩)) h1
  refine ⟨C * ((N + 1) * E), fun δ hδ => ?_⟩
  filter_upwards [hint, hEn (-R) N, h2 δ hδ, h.tendsto_strength.eventually_gt_atTop 0]
    with n a2 a3 a4 hr0
  obtain ⟨G, hG⟩ : ∃ G : ℝ × Y → ℝ, G = fun p =>
    energyDensity he u (fun t => r n • F n t) (z n) p.1 p.2 := ⟨_, rfl⟩
  have hG0 (p : ℝ × Y) : 0 ≤ G p := hG ▸ energyDensity_nonneg _ _ _ _
  have hGc : Continuous G := hG ▸
    continuous_energyDensity hdir ((h.smooth n).const_smul (r n)) (h.isFlowOn n).1
  have hz {p : ℝ × Y} (hp : θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0) :
      θ.wedge (.ofForm e (τ n)) p.1 p.2 = 0 := by simp [PathForm.wedge, hp.1, hp.2]
  have hR' {p : ℝ × Y} (hp : R ≤ |p.1|) : θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0 := by
    rw [(hR _ hp).1, (hR _ hp).2]
    exact ⟨rfl, rfl⟩
  have h8 (p : ℝ × Y) : -(C * (δ / r n) * G p) ≤ θ.wedge (.ofForm e (τ n)) p.1 p.2 := by
    have h9 : -(C * (δ / r n) * G p) ≤ 0 := neg_nonpos.2 (mul_nonneg (by positivity) (hG0 p))
    by_cases hp : R ≤ |p.1|
    · rwa [hz (hR' hp)]
    by_cases hp' : F₀ p.1 p.2 ⬝ᵥ F₀ p.1 p.2 < c
    · rwa [hz (h0 _ _ hp')]
    by_cases h10 : τ n p = 0
    · have h12 : θ.wedge (.ofForm e (τ n)) p.1 p.2 = 0 := by
        simp [PathForm.wedge, PathForm.ofForm, h10, dotProduct]
      rwa [h12]
    · rw [hG]
      exact a4 p.1 p.2 (not_le.1 hp).le (not_lt.1 hp') h10
  have h9 (p : ℝ × Y) (hp : p ∉ Icc (-R) (-R + N) ×ˢ (univ : Set Y)) :
      θ.wedge (.ofForm e (τ n)) p.1 p.2 = 0 := hz (hR' (not_lt.1 fun h10 => hp
    ⟨⟨(abs_lt.1 h10).1.le, by linarith [(abs_lt.1 h10).2]⟩, trivial⟩))
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero h9]
  have h10 : Continuous fun p => -(C * (δ / r n) * G p) := (continuous_const.mul hGc).neg
  refine le_trans ?_ (setIntegral_mono (h10.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_univ)) a2.integrableOn h8)
  rw [integral_neg, integral_const_mul, neg_le_neg_iff, hG]
  refine (mul_le_mul_of_nonneg_left a3 (by positivity)).trans_eq ?_
  field_simp

include hdir hn h hτ hU in
/-- The limit is positive. -/
private theorem IsLargeSequence.nonneg_of_tendsToCurrent {T : PathForm Y →ₗ[ℝ] ℝ}
    (hT : TendsToCurrent e F₀ U τ T) {θ : PathForm Y} (hθ : θ.IsTest)
    (h0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0)
    (h1 : ∀ t y, IsPositiveAt (F₀ t y) (θ.1 t y) (θ.2 t y)) : 0 ≤ T θ := by
  obtain ⟨C, hC⟩ := h.exists_neg_le_integral hdir hn hτ hθ h0 h1
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨δ, hδ, hCδ⟩ := exists_pos_mul_lt hε C
  linarith [ge_of_tendsto (hT θ hθ h0) (hU (hC δ hδ))]

include hdir hn h hτ hU in
/-- **The limit current** of solutions for large moving fields. -/
theorem IsLargeSequence.exists_isPositiveCurrent :
    ∃ T, TendsToCurrent e F₀ U τ T ∧ IsPositiveCurrent e F₀ T := by
  obtain ⟨T₀, hT₀⟩ := h.exists_tendsToCurrent hdir hn hτ U hU
  obtain ⟨D, hD, -⟩ := h.exists_derivSize_le
  obtain ⟨T, hT, h1⟩ := exists_isPositiveCurrent_of_forall he h.smooth_limit ⟨D, hD⟩ (T₀ := T₀)
    (fun f α hf hα ⟨R, hR⟩ ⟨c, hc, h1⟩ => by
      have h2 (t : ℝ) (y : Y) (h3 : F₀ t y ⬝ᵥ F₀ t y < c) :
          (PathForm.ofOneForm e f α).1 t y = 0 ∧ (PathForm.ofOneForm e f α).2 t y = 0 := by
        have h4 := h.smooth_limit.continuous
        exact ofOneForm_apply_eq_zero he hα
          ((((h4.dotProduct h4).continuousAt (x := (t, y))).eventually_lt_const h3).mono
            fun p hp => h1 _ _ hp)
      refine tendsto_nhds_unique (hT₀ _ (isTest_ofOneForm he hf hα ⟨R, hR⟩) ⟨c, hc, h2⟩)
        (tendsto_const_nhds.congr' ?_)
      filter_upwards [hU (h.eventually_le (-R) R hc), hU (h.tendsto_strength.eventually_gt_atTop 0)]
        with n h3 hr
      refine ((hτ n).integral_ofOneForm_wedge hdir hn ((h.smooth n).const_smul (r n))
        (h.isFlowOn n).1 hf hα ⟨R, hR⟩ ⟨r n ^ 2 * (c / 4), by positivity, fun t y h4 => ?_⟩).symm
      rcases le_or_gt R |t| with ht | ht
      · rw [(hR t ht).1, (hR t ht).2]
        exact ⟨rfl, rfl⟩
      refine h1 t y (not_le.1 fun h5 => h4.not_ge ?_)
      have h6 := pow_le_pow_left₀ (by positivity) (h3 t (abs_le.1 ht.le) y h5).1 2
      rw [div_pow, Real.sq_sqrt hc.le, ← norm_imQ_eq, norm_imQ_sq] at h6
      change _ ≤ (r n • F n t y) ⬝ᵥ (r n • F n t y)
      rw [smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← sq]
      exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _))
    (fun θ hθ h0 h1 => h.nonneg_of_tendsToCurrent hdir hn hτ U hU hT₀ hθ h0 h1) (by
      by_cases h2 : ∀ t y, F₀ t y = 0
      · refine ⟨0, fun s M θ hθ hM _ _ => ?_⟩
        have h3 (t : ℝ) (y : Y) := hM t y
        simp only [h2, dotProduct_zero, Real.sqrt_zero, mul_zero] at h3
        have h4 : θ = 0 := Prod.ext (funext₂ fun t y => norm_le_zero_iff.1 (by
          linarith [h3 t y, norm_nonneg (θ.2 t y)])) (funext₂ fun t y => norm_le_zero_iff.1 (by
            linarith [h3 t y, norm_nonneg (θ.1 t y)]))
        rw [h4, map_zero, abs_zero, zero_mul]
      · obtain ⟨C, hC, h3⟩ := h.exists_abs_integral_le hdir hn hτ
        refine ⟨C * 2, fun s M θ hθ hM ⟨c, hc, h0⟩ hs => ?_⟩
        have hM0 : 0 ≤ M := by
          simp only [not_forall] at h2
          obtain ⟨t, y, h2⟩ := h2
          have h4 : 0 < √(F₀ t y ⬝ᵥ F₀ t y) :=
            Real.sqrt_pos.2 (by simpa using Matrix.dotProduct_self_star_pos_iff.2 h2)
          exact nonneg_of_mul_nonneg_left ((by positivity : (0 : ℝ) ≤ _).trans (hM t y)) h4
        have h4 := h3 s M c 1 θ hM0 hc hM h0 (by simpa using hs)
        refine le_of_tendsto (hT₀ θ hθ ⟨c, hc, h0⟩).abs
          (Eventually.mono (hU h4) fun n h5 => h5.trans_eq ?_)
        norm_num)
  refine ⟨T, fun θ hθ h0 => ?_, hT⟩
  rw [h1 θ hθ h0]
  exact hT₀ θ hθ h0

end SeibergWitten.MovingPath
