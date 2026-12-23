/-
The zeros of solutions for large perturbations lie near the support of the limit current.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.Monotone
import Canon.Lemmas.SeibergWitten.LargeField.ZerosCurvature
import Canon.Lemmas.SeibergWitten.MovingPath.ChartIntegral
import Canon.Lemmas.SeibergWitten.MovingPath.LargeSequence
import Canon.Lemmas.SeibergWitten.MovingPath.NearZero
import Canon.Lemmas.SeibergWitten.MovingPath.StaticVacuum
import Canon.Lemmas.SeibergWitten.MovingPath.WedgeIntegral
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroForm
import Canon.Lemmas.SeibergWitten.MovingPath.ZeroFormPositive
import Canon.Lemmas.SeibergWitten.VortexPosition.BoxChange

/-!
# The support of the limit current

Solutions for large moving fields have vortices, and the two-forms of their zeros tend to a positive
current. Off the support of this current the solutions are near the vacuum. For near a point where a
solution is short the two-form of its zeros has a definite mass, since the zeros are a thick curve.
And off the zeros of the limit field the mass is bounded by the product with a positive form.

## Main results

* `SeibergWitten.MovingPath.exists_le_setIntegral_norm_ofForm`: the mass near short points.
* `SeibergWitten.MovingPath.exists_norm_ofForm_le_wedge`: the mass from a positive form.
* `SeibergWitten.MovingPath.IsLargeSequence.eventually_le_norm_sq`: no zeros off the support.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric MonopoleFloer Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexPosition
open scoped ContDiff Manifold Matrix Topology

noncomputable section

namespace SeibergWitten.MovingPath

/-- Each vector has a unit vector in its direction. -/
private theorem exists_norm_le_dotProduct (x : Fin 3 → ℝ) :
    ∃ a : Fin 3 → ℝ, a ⬝ᵥ a ≤ 1 ∧ ‖a‖ ≤ 1 ∧ ‖x‖ ≤ a ⬝ᵥ x := by
  have h1 (a : Fin 3 → ℝ) : ‖a‖ ≤ √(a ⬝ᵥ a) := by
    refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun k => Real.abs_le_sqrt ?_
    rw [sq]
    exact Finset.single_le_sum (f := fun k => a k * a k) (fun k _ => mul_self_nonneg _)
      (Finset.mem_univ k)
  have h0 : 0 ≤ x ⬝ᵥ x := Finset.sum_nonneg fun k _ => mul_self_nonneg _
  have h2 : ((√(x ⬝ᵥ x))⁻¹ • x) ⬝ᵥ ((√(x ⬝ᵥ x))⁻¹ • x) ≤ 1 := by
    rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt h0]
    exact inv_mul_le_one
  refine ⟨_, h2, (h1 _).trans (Real.sqrt_le_one.2 h2), (h1 x).trans ?_⟩
  rw [smul_dotProduct, smul_eq_mul, ← div_eq_inv_mul, Real.div_sqrt]

/-- The two-forms near a multiple of the field are positive. -/
private theorem isPositiveAt_sub {v x a b : Fin 3 → ℝ} {s : ℝ} (hv : v ⬝ᵥ v = 1) (hs : 0 ≤ s)
    (ha : a ⬝ᵥ a ≤ 1) (hb : b ⬝ᵥ b ≤ 1) (hx : 2 * s ≤ x ⬝ᵥ v) :
    IsPositiveAt v (x - s • a) (x - s • b) := by
  have h1 {a : Fin 3 → ℝ} (ha : a ⬝ᵥ a ≤ 1) : a ⬝ᵥ v ≤ 1 := by
    simp only [dotProduct, Fin.sum_univ_three] at *
    linarith [sq_nonneg (a 0 - v 0), sq_nonneg (a 1 - v 1), sq_nonneg (a 2 - v 2)]
  have h2 : (x - s • a - (x - s • b)) ⬝ᵥ (x - s • a - (x - s • b)) ≤ (2 * s) ^ 2 := by
    have h3 : (b - a) ⬝ᵥ (b - a) ≤ 4 := by
      simp only [dotProduct, Fin.sum_univ_three, Pi.sub_apply] at *
      linarith [sq_nonneg (a 0 + b 0), sq_nonneg (a 1 + b 1), sq_nonneg (a 2 + b 2)]
    have h4 : x - s • a - (x - s • b) = s • (b - a) := by
      rw [smul_sub]
      abel
    rw [h4, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    nlinarith [sq_nonneg s]
  have h3 := mul_le_mul_of_nonneg_left (h1 ha) hs
  have h4 := mul_le_mul_of_nonneg_left (h1 hb) hs
  rw [IsPositiveAt, hv, Real.sqrt_one, mul_one]
  refine (Real.sqrt_le_iff.2 ⟨by positivity, h2⟩).trans ?_
  simp only [add_dotProduct, sub_dotProduct, smul_dotProduct, smul_eq_mul]
  linarith

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The length of a field. -/
theorem IsFieldAt.sqrt_dotProduct_self {D : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {t : ℝ}
    {y : Y} (h : IsFieldAt e D l v t y) : √((l t y • v t y) ⬝ᵥ (l t y • v t y)) = l t y := by
  rw [smul_dotProduct, dotProduct_smul, h.eventually_dotProduct_self.self_of_nhds, smul_eq_mul,
    smul_eq_mul, mul_one, Real.sqrt_mul_self h.length_bounds.2.1.le]

/-- The field is not zero. -/
theorem IsFieldAt.smul_ne_zero {D : ℝ} {l : ℝ → Y → ℝ} {v : ℝ → Y → Fin 3 → ℝ} {t : ℝ} {y : Y}
    (h : IsFieldAt e D l v t y) : l t y • v t y ≠ 0 := fun h1 => by
  have h2 := h.sqrt_dotProduct_self
  rw [h1, zero_dotProduct, Real.sqrt_zero] at h2
  exact h.length_bounds.2.1.ne h2

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Points near a compact set lie in an open neighbourhood of it. -/
private theorem exists_forall_isWithin_mem [CompactSpace Y] [T2Space Y]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {A O : Set (ℝ × Y)}
    (hO : IsOpen O) (hA : IsCompact A) (hAO : A ⊆ O) :
    ∃ ρ, 0 < ρ ∧ ∀ p ∈ A, ∀ q, IsWithin e ρ p q → q ∈ O := by
  obtain ⟨c, hc, h, hs, h1, -, h2, h3⟩ := exists_barrier_of_isCompact he hO hA hAO
  refine ⟨c / 2, by positivity, fun p hp q hq => h3 _ _ ?_⟩
  have h4 := hq h hs fun t y => abs_pathDeriv_le_of_sum_le (h1 t y)
  rw [h2 p hp] at h4
  linarith [(abs_le.1 h4).1]

/-- The components of a two-form bound its values in coordinates. -/
theorem norm_boxForm_le {Φ : ℂ × ℂ → ℝ × Y} {p : ℂ × ℂ} {K : ℝ}
    (hK : ∀ x, ‖boxQuaternion he Φ p x‖ ≤ K * ‖x‖)
    (τ : ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ) :
    ‖boxForm Φ τ p‖ ≤ 6 * K ^ 2 * (‖(PathForm.ofForm e τ).1 (Φ p).1 (Φ p).2‖ +
      ‖(PathForm.ofForm e τ).2 (Φ p).1 (Φ p).2‖) := by
  set η := (PathForm.ofForm e τ).1 (Φ p).1 (Φ p).2
  set ζ := (PathForm.ofForm e τ).2 (Φ p).1 (Φ p).2
  let c (a : ℂ × ℂ) (k : Fin 3) : ℝ := boxComponent he Φ p (some k) a
  have h0 (x : ℂ × ℂ) : 0 ≤ K * ‖x‖ := (norm_nonneg _).trans (hK x)
  have h1 (i : Option (Fin 3)) (x : ℂ × ℂ) : |boxComponent he Φ p i x| ≤ K * ‖x‖ :=
    (abs_boxComponent_le i x).trans (hK x)
  have h2 (a : ℂ × ℂ) : ‖c a‖ ≤ K * ‖a‖ := (pi_norm_le_iff_of_nonneg (h0 a)).2 fun k => h1 _ a
  have h3 (a b : ℂ × ℂ) : boxForm Φ τ p ![a, b] = boxComponent he Φ p none a * (η ⬝ᵥ c b) -
      boxComponent he Φ p none b * (η ⬝ᵥ c a) + ζ ⬝ᵥ (c a ⨯₃ c b) := by
    refine Eq.trans ?_ (PathForm.apply_ofForm he τ (Φ p) (boxDeriv Φ p a) (boxDeriv Φ p b)).symm
    refine congrArg (τ (Φ p)) (funext fun i => ?_)
    fin_cases i <;> rfl
  have h4 (a b : ℂ × ℂ) : |boxComponent he Φ p none a * (η ⬝ᵥ c b)| ≤
      3 * K ^ 2 * ‖η‖ * (‖a‖ * ‖b‖) := by
    rw [abs_mul]
    refine (mul_le_mul (h1 none a) ((abs_dotProduct_le η (c b)).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (h2 b) (norm_nonneg η)) (by norm_num))) (abs_nonneg _)
        (h0 a)).trans_eq (by ring)
  have h5 (a b : ℂ × ℂ) : ‖c a ⨯₃ c b‖ ≤ 2 * (K * ‖a‖ * (K * ‖b‖)) := by
    have h6 (i j : Fin 3) : |c a i * c b j| ≤ K * ‖a‖ * (K * ‖b‖) := by
      rw [abs_mul]
      exact mul_le_mul (h1 _ a) (h1 _ b) (abs_nonneg _) (h0 a)
    refine (pi_norm_le_iff_of_nonneg (by have := h0 a; have := h0 b; positivity)).2 fun k => ?_
    rw [two_mul, cross_apply]
    fin_cases k <;> exact (abs_sub _ _).trans (add_le_add (h6 _ _) (h6 _ _))
  refine ContinuousAlternatingMap.opNorm_le_bound _ (by positivity) fun m => ?_
  have h6 : m = ![m 0, m 1] := by
    funext i
    fin_cases i <;> rfl
  rw [h6, h3, Fin.prod_univ_two, Real.norm_eq_abs]
  have h7 := h4 (m 0) (m 1)
  have h8 := h4 (m 1) (m 0)
  have h9 := (abs_dotProduct_le ζ (c (m 0) ⨯₃ c (m 1))).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (h5 (m 0) (m 1)) (norm_nonneg ζ)) (by norm_num))
  refine (abs_add_le _ _).trans ((add_le_add_left (abs_sub _ _) _).trans ?_)
  change _ ≤ 6 * K ^ 2 * (‖η‖ + ‖ζ‖) * (‖m 0‖ * ‖m 1‖)
  linarith

variable [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- Near a point where a solution is short its part along the vacuum is short. -/
theorem exists_norm_sq_fieldCoordinate_lt (D κ K : ℝ) {δ : ℝ} (hδ : 0 < δ) : ∃ C, 1 ≤ C ∧
    ∀ r, C ≤ r → ∀ l v z Φ J q, IsFieldChart he v K (ball 0 2) Φ J →
      (∀ p ∈ ball 0 2, ‖q p‖ = 1 ∧
        imQ (v (Φ p).1 (Φ p).2) * q p = q p * imQ (direction he u (Φ p).2)) →
      (∀ p ∈ ball 0 2, IsFieldAt e D l v (Φ p).1 (Φ p).2 ∧
        IsBoundedAt he u l v κ r z (Φ p).1 (Φ p).2) → δ ≤ defect l z (Φ 0).1 (Φ 0).2 →
      ∃ x ∈ closedBall (0 : ℂ × ℂ) (1 / 2), ‖fieldCoordinate he u l z Φ q x‖ ^ 2 < 3 / 4 := by
  obtain ⟨C, hC, h⟩ := exists_decay (he := he) hdir hn D κ K
  obtain ⟨N, hN⟩ : ∃ N, N = 2 + (|D| + 1) * (C * (2 * C + 1)) / δ := ⟨_, rfl⟩
  have hN0 : 0 ≤ (|D| + 1) * (C * (2 * C + 1)) / δ := by positivity
  refine ⟨C + N ^ 2, by nlinarith, fun r hr l v z Φ J q hΦ hq hz hp => ?_⟩
  have hN1 := sq_nonneg N
  have hr1 : 1 ≤ r := by linarith
  have hrN : N ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  have hr2 : 0 < √r := by linarith
  have hsr : √r ≤ r := by nlinarith [Real.mul_self_sqrt (by linarith : 0 ≤ r)]
  by_contra! h1
  obtain ⟨hf, -⟩ := hz 0 (mem_ball_self two_pos)
  obtain ⟨hD, hl, hlD⟩ := hf.length_bounds
  have h2 := (h r (by linarith) l v z (ball 0 2) Φ J isOpen_ball hΦ hz 0 (1 / 2)
    (by linarith) (by norm_num) (closedBall_subset_ball (by norm_num)) fun x hx => ?_).1
  · have h3 := norm_sq_eq (φ := (z (Φ 0).1).2 (Φ 0).2) hf.eventually_dotProduct_self.self_of_nhds
      (hn (Φ 0).2)
    have h4 : δ / (|D| + 1) ≤
        1 - ‖alphaField he u v z (Φ 0).1 (Φ 0).2‖ ^ 2 / l (Φ 0).1 (Φ 0).2 := by
      have h5 : l (Φ 0).1 (Φ 0).2 ≤ |D| + 1 := by linarith [le_abs_self D]
      rw [one_sub_div hl.ne']
      refine (div_le_div_of_nonneg_left hδ.le hl h5).trans ?_
      gcongr
      rw [defect, h3] at hp
      change _ ≤ _ - ‖alphaPart _ _ _‖ ^ 2
      linarith [sq_nonneg ‖betaPart (v (Φ 0).1 (Φ 0).2) (direction he u (Φ 0).2)
        ((z (Φ 0).1).2 (Φ 0).2)‖]
    have h5 : Real.exp (-(√r * (1 / 2) / C)) ≤ 2 * C / √r := by
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
      have h6 := Real.add_one_le_exp (√r * (1 / 2) / C)
      have h7 : √r / (2 * C) = √r * (1 / 2) / C := by field_simp
      linarith
    have h6 : 1 / r ≤ 1 / √r := one_div_le_one_div_of_le hr2 hsr
    have h7 : C * (Real.exp (-(√r * (1 / 2) / C)) + 1 / r) ≤ C * (2 * C + 1) / √r :=
      calc _ ≤ C * (2 * C / √r + 1 / √r) := by gcongr
        _ = _ := by ring
    have h8 := (h4.trans h2).trans h7
    rw [div_le_div_iff₀ (by positivity) hr2] at h8
    have h9 : (|D| + 1) * (C * (2 * C + 1)) / δ < √r := by linarith
    rw [div_lt_iff₀ hδ] at h9
    linarith
  · have hx2 := closedBall_subset_ball (by norm_num : (1 / 2 : ℝ) < 2) hx
    obtain ⟨hf, -⟩ := hz x hx2
    have hl := hf.length_bounds.2.1
    have h3 := h1 x hx
    rw [norm_fieldCoordinate hn hf.eventually_dotProduct_self.self_of_nhds (hq x hx2).1
      (hq x hx2).2, div_pow, Real.sq_sqrt hl.le, le_div_iff₀ hl] at h3
    linarith

/-- **The zeros of a solution** are bounded by the product with a positive form. -/
theorem exists_norm_ofForm_le_wedge (D κ M : ℝ) {c : ℝ} (hc : 0 < c) : ∃ C, 1 ≤ C ∧
    ∀ l v r z τ t y (x : Fin 3 → ℝ), C ≤ r → IsFieldAt e D l v t y →
      IsBoundedAt he u l v κ r z t y → IsZeroForm he u (fun t y => l t y • v t y) z τ →
      ‖x‖ ≤ M → c ≤ x ⬝ᵥ v t y →
      ‖(PathForm.ofForm e τ).1 t y‖ + ‖(PathForm.ofForm e τ).2 t y‖ ≤
        C * (x ⬝ᵥ (PathForm.ofForm e τ).2 t y + x ⬝ᵥ (PathForm.ofForm e τ).1 t y +
          C * (√r * |defect l z t y|)) := by
  obtain ⟨C, hC, h⟩ := exists_neg_le_wedge (he := he) hdir hn D κ
  obtain ⟨N, hN⟩ : ∃ N, N = C * (2 * (|M| + c)) * (16 * (|D| + 1)) := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hN]; positivity
  have hκ := abs_nonneg κ
  have hD := abs_nonneg D
  have hc2 : 0 ≤ 2 / c := by positivity
  have hE : 0 ≤ 8 * (|D| + 1) * κ ^ 2 := by positivity
  refine ⟨C + N + 2 / c + |κ| + 8 * (|D| + 1) * κ ^ 2, by linarith,
    fun l v r z τ t y x hr hf hb hτ hx hxv => ?_⟩
  set C' := C + N + 2 / c + |κ| + 8 * (|D| + 1) * κ ^ 2
  have hr1 : 1 ≤ r := by linarith
  have hC' : 0 ≤ C' := by linarith
  obtain ⟨hD1, hl, hlD⟩ := hf.length_bounds
  have hv := hf.eventually_dotProduct_self.self_of_nhds
  set η := (PathForm.ofForm e τ).1 t y with hη
  set ζ := (PathForm.ofForm e τ).2 t y with hζ
  rcases le_or_gt (3 / 4 * l t y) (‖alphaField he u v z t y‖ ^ 2) with h1 | h1
  · have h2 := hτ.eq_zero hdir hn (hf.smooth_length.smul hf.smooth_direction) hb.smooth
      (t := t) (y := y) hf.smul_ne_zero (by
        rw [hf.sqrt_dotProduct_self, smul_smul, inv_mul_cancel₀ hl.ne', one_smul]
        exact h1)
    have h3 : η = 0 := funext fun k => by simp [hη, PathForm.ofForm, h2]
    have h4 : ζ = 0 := funext fun k => by simp [hζ, PathForm.ofForm, h2]
    rw [h3, h4, norm_zero, dotProduct_zero, add_zero, zero_add]
    positivity
  · have h2 : 1 ≤ 16 * (|D| + 1) * |defect l z t y| := by
      have h2 := norm_sq_eq (φ := (z t).2 y) hv (hn y)
      have h3 := hb.norm_sq_betaField_le
      have hκ0 := hb.nonneg
      have h4 : defect l z t y =
          l t y - ‖alphaField he u v z t y‖ ^ 2 - ‖betaField he u v z t y‖ ^ 2 := by
        rw [defect, h2]
        exact (sub_sub _ _ _).symm
      have h5 := hf.one_le
      obtain ⟨k, hk⟩ : ∃ k, k = κ / r := ⟨_, rfl⟩
      have hk0 : 0 ≤ k := by rw [hk]; positivity
      have hkr : k * r = κ := by rw [hk]; field_simp
      have hk1 : k ≤ 1 := by
        rw [hk, div_le_one (by linarith)]
        linarith [le_abs_self κ]
      have hk2 : 8 * (|D| + 1) * k ^ 2 ≤ 1 := by
        have h6 : 8 * (|D| + 1) * k ^ 2 * r ^ 2 ≤ 1 * r ^ 2 := by
          calc _ = 8 * (|D| + 1) * (k * r) ^ 2 := by ring
            _ ≤ r := by rw [hkr]; linarith
            _ ≤ 1 * r ^ 2 := by nlinarith
        exact le_of_mul_le_mul_right h6 (by positivity)
      have h6 : ‖betaField he u v z t y‖ ^ 2 ≤ k * (defect l z t y + k) := by
        rw [← hk, ← hkr] at h3
        refine le_of_mul_le_mul_left (h3.trans_eq ?_) (by linarith : 0 < r)
        ring
      have h7 : 1 ≤ (|D| + 1) * l t y := h5.trans (by gcongr; linarith [le_abs_self D])
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity))
      set d := defect l z t y
      obtain ⟨E, hE1⟩ : ∃ E, E = |D| + 1 := ⟨_, rfl⟩
      rw [← hE1] at h7 hk2 ⊢
      have hE0 : 0 < E := by rw [hE1]; positivity
      have h8 : l t y / 4 - k * d - k ^ 2 ≤ d := by linarith
      have h9 := mul_le_mul_of_nonneg_left h8 hE0.le
      rcases le_or_gt 0 d with h10 | h10
      · have h11 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left h10 hk1) hE0.le
        linarith
      · have h11 := mul_nonneg hE0.le (mul_nonneg hk0 (neg_nonneg.2 h10.le))
        have h12 := mul_pos hE0 (neg_pos.2 h10)
        linarith
    obtain ⟨a, ha, ha1, haζ⟩ := exists_norm_le_dotProduct ζ
    obtain ⟨b, hb1, hb2, hbη⟩ := exists_norm_le_dotProduct η
    have h3 := h l v r z τ t y (by linarith) hf hb hτ
      (fun _ _ => x - (c / 2) • a, fun _ _ => x - (c / 2) • b)
      (isPositiveAt_sub hv (by positivity) ha hb1 (by linarith))
    have h4 {a : Fin 3 → ℝ} (ha : ‖a‖ ≤ 1) : ‖x - (c / 2) • a‖ ≤ |M| + c := by
      refine (norm_sub_le _ _).trans (add_le_add (hx.trans (le_abs_self M)) ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      nlinarith
    have h5 : C * √r * (‖x - (c / 2) • a‖ + ‖x - (c / 2) • b‖) ≤ N * (√r * |defect l z t y|) :=
      calc _ ≤ C * √r * (2 * (|M| + c)) * 1 := by
            rw [two_mul, mul_one]
            gcongr
            exacts [h4 ha1, h4 hb2]
        _ ≤ C * √r * (2 * (|M| + c)) * (16 * (|D| + 1) * |defect l z t y|) := by gcongr
        _ = _ := by rw [hN]; ring
    have h6 : c / 2 * (‖η‖ + ‖ζ‖) ≤ x ⬝ᵥ ζ + x ⬝ᵥ η + N * (√r * |defect l z t y|) := by
      change _ ≤ (x - (c / 2) • a) ⬝ᵥ ζ + (x - (c / 2) • b) ⬝ᵥ η at h3
      simp only [sub_dotProduct, smul_dotProduct, smul_eq_mul] at h3
      linarith [mul_le_mul_of_nonneg_left haζ hc.le, mul_le_mul_of_nonneg_left hbη hc.le]
    have h7 : N * (√r * |defect l z t y|) ≤ C' * (√r * |defect l z t y|) := by
      gcongr
      linarith
    have h8 : 0 ≤ c / 2 * (‖η‖ + ‖ζ‖) := by positivity
    calc ‖η‖ + ‖ζ‖ = 2 / c * (c / 2 * (‖η‖ + ‖ζ‖)) := by field_simp
      _ ≤ C' * (x ⬝ᵥ ζ + x ⬝ᵥ η + C' * (√r * |defect l z t y|)) := by
        gcongr
        · linarith
        · linarith

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} [CompactSpace Y] [T2Space Y]
  (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)

include hdir hn

/-- **The zeros near short points** have a definite mass. -/
theorem exists_le_setIntegral_norm_ofForm [MeasurableSpace Y] [BorelSpace Y] (D κ : ℝ) {δ ρ : ℝ}
    (hδ : 0 < δ) (hρ : 0 < ρ) : ∃ C, 1 ≤ C ∧ ∀ l v r z τ (p : ℝ × Y) (B : Set (ℝ × Y)), C ≤ r →
      IsCompact B → (∀ q, IsWithin e ρ p q → q ∈ B) →
      (∀ q ∈ B, IsFieldAt e D l v q.1 q.2 ∧ IsBoundedAt he u l v κ r z q.1 q.2) →
      IsZeroForm he u (fun t y => l t y • v t y) z τ → δ ≤ defect l z p.1 p.2 →
      1 ≤ C * ∫ x in B, (‖(PathForm.ofForm e τ).1 x.1 x.2‖ + ‖(PathForm.ofForm e τ).2 x.1 x.2‖)
        ∂(volume.prod (frameVolume e)) := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨K, hK⟩ := exists_isFieldChart he D hρ
  obtain ⟨c₀, hc₀, h0⟩ := exists_unit_section_of_le (he := he) hdir hn D
  have hKa := abs_nonneg K
  obtain ⟨s, hs, hs1, hsc⟩ : ∃ s, 0 < s ∧ s ≤ 1 ∧ s * |K| ≤ c₀ := by
    refine ⟨min 1 (c₀ / (|K| + 1)), by positivity, min_le_left _ _, ?_⟩
    have h1 : min 1 (c₀ / (|K| + 1)) ≤ c₀ / (|K| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    have h2 : 0 < min 1 (c₀ / (|K| + 1)) := by positivity
    linarith
  obtain ⟨K₁, h1⟩ := exists_isVortexSection (he := he) hdir hn D κ (K / s)
  obtain ⟨K₂, hK₂⟩ : ∃ K₂, K₂ = 2 * |K₁| + |K| / s := ⟨_, rfl⟩
  obtain ⟨K₃, h3⟩ := exists_isThickCurve_of_isVortexSection K₂
  obtain ⟨C₄, hC₄, h4⟩ := exists_sq_le_integral_norm (|K₃| + K₂)
  obtain ⟨C₅, hC₅, h5⟩ := exists_norm_sq_fieldCoordinate_lt (he := he) hdir hn D κ (K / s) hδ
  obtain ⟨C₆, hC₆, h6⟩ := exists_setIntegral_chart_le he (K / s)
  have hKs : 0 ≤ |K| / s := by positivity
  have hK₁ := abs_nonneg K₁
  have hK₃ := abs_nonneg K₃
  obtain ⟨t, ht, ht1, htC⟩ : ∃ t, 0 < t ∧ t ≤ 1 ∧ t ≤ C₄⁻¹ :=
    ⟨min 1 C₄⁻¹, by positivity, min_le_left _ _, min_le_right _ _⟩
  obtain ⟨M, hM⟩ : ∃ M, M = C₄ * (6 * (K / s) ^ 2 * C₆) / t ^ 2 := ⟨_, rfl⟩
  have hM0 : 0 ≤ M := by rw [hM]; positivity
  have hN := sq_nonneg (C₄ / t)
  refine ⟨1 + (C₄ / t) ^ 2 + |K₁| + |K₃| + C₅ + M, by linarith,
    fun l v r z τ p B hr hB hpB hz hτ hp => ?_⟩
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have hr2 : 0 < √r := Real.sqrt_pos.2 hr0
  have hrt : C₄ / t ≤ √r := Real.le_sqrt_of_sq_le (by linarith)
  -- coordinates
  obtain ⟨Φ, J, rfl, hΦ, hΦB⟩ := hK l v p fun q hq => (hz q (hpB q hq)).1
  have hU : MapsTo (fun p => (0 : ℂ × ℂ) + s • p) (ball 0 2) (ball 0 2) := fun p hp => by
    rw [mem_ball_zero_iff] at hp ⊢
    change ‖(0 : ℂ × ℂ) + s • p‖ < 2
    rw [zero_add, norm_smul, Real.norm_of_nonneg hs.le]
    nlinarith [norm_nonneg p]
  have hΦ' := hΦ.comp_smul isOpen_ball isOpen_ball hs hs1 hU
  set Ψ := fun p => Φ ((0 : ℂ × ℂ) + s • p) with hΨ
  have hΨ0 : Ψ 0 = Φ 0 := by simp [hΨ]
  have hΨB (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : Ψ p ∈ B := hpB _ (hΦB _ (hU hp))
  have hz' (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) := hz _ (hΨB p hp)
  obtain ⟨q, hq, hq1⟩ := h0 l v Ψ hΦ'.contMDiffOn fun p hp => ⟨(hz' p hp).1, fun x => by
    rw [hΦ.boxQuaternion_comp_smul isOpen_ball (hU hp), smul_apply, norm_smul,
      Real.norm_of_nonneg hs.le]
    refine (mul_le_mul_of_nonneg_left (hΦ.norm_boxQuaternion_apply_le (hU hp) x) hs.le).trans ?_
    rw [← mul_assoc]
    gcongr
    exact (mul_le_mul_of_nonneg_left (le_abs_self K) hs.le).trans hsc⟩
  -- the thick curve
  have h7 := (h1 r (by linarith [le_abs_self K₁]) l v z (ball 0 2) Ψ _ q isOpen_ball
    (convex_ball 0 2) subset_rfl hΦ' hq hq1 hz').1.of_le hr0 (K' := K₂) (by linarith)
  set w := fieldCoordinate he u l z Ψ q
  set A := lineConnection he u (fun t => (z t).1) Ψ q
  have h8 : IsNearlyStandard (fun p => J ((0 : ℂ × ℂ) + s • p)) K₂ (ball 0 2) :=
    hΦ'.isNearlyStandard.of_le (by
      linarith [div_le_div_of_nonneg_right (le_abs_self K) hs.le])
  have h9 := (h3 _ r (ball 0 2) w A (by linarith [le_abs_self K₃]) isOpen_ball h8 h7).of_le
    (one_div_pos.2 hr2) (K' := |K₃| + K₂) (by linarith [le_abs_self K₃])
  obtain ⟨x, hx, hxw⟩ := h5 r (by linarith) l v z Ψ _ q hΦ' hq1 hz' (by rwa [hΨ0])
  have hxb : closedBall x t ⊆ ball 0 2 := fun y hy => by
    have h10 := norm_sub_norm_le y x
    rw [mem_closedBall_zero_iff] at hx
    rw [mem_closedBall_iff_norm] at hy
    rw [mem_ball_zero_iff]
    linarith
  have h10 := h4 _ _ _ _ _ (one_div_pos.2 hr2) (h8.of_le (by linarith)) h9 x hxw t (by
    rw [mul_one_div, div_le_iff₀ hr2, ← div_le_iff₀' ht]
    linarith) htC hxb
  have hxb' : ball x t ⊆ ball 0 2 := ball_subset_closedBall.trans hxb
  -- the form in coordinates
  set g : ℝ × Y → ℝ := fun x =>
    ‖(PathForm.ofForm e τ).1 x.1 x.2‖ + ‖(PathForm.ofForm e τ).2 x.1 x.2‖
  have hg (x) : 0 ≤ g x := by positivity
  have h11 (p) (hp : p ∈ ball (0 : ℂ × ℂ) 2) : windingForm w A p = boxForm Ψ τ p := by
    refine Eq.trans (windingForm_congr ?_ .rfl) (hτ Ψ q (ball 0 2) isOpen_ball hΦ'.contMDiffOn hq
      (fun p hp => ⟨(hz' p hp).1.smul_ne_zero, (hq1 p hp).1, ?_⟩) p hp).symm
    · filter_upwards [isOpen_ball.mem_nhds hp] with p hp
      rw [fieldCoordinate, (hz' p hp).1.sqrt_dotProduct_self]
      rfl
    · rw [(hz' p hp).1.sqrt_dotProduct_self, ← (hq1 p hp).2, ← imQCLM_apply, map_smul,
        smul_mul_assoc, imQCLM_apply]
  have hgB : ContinuousOn g B := fun x hx => by
    obtain ⟨hf, hb⟩ := hz x hx
    have h12 := (hτ.contMDiffAt hdir hn (hf.smooth_length.smul hf.smooth_direction) hb.smooth
      (t := x.1) (y := x.2) hf.smul_ne_zero).continuousAt
    exact (h12.fst.norm.add h12.snd.norm).continuousWithinAt
  have hgi := hgB.integrableOn_compact (μ := volume.prod (frameVolume e)) hB
  have h12 : ∫ p in ball x t, ‖windingForm w A p‖ ≤ ∫ p in ball x t, 6 * (K / s) ^ 2 * g (Ψ p) :=
    setIntegral_mono_on ((h9.contDiffOn.continuousOn.norm.mono hxb).integrableOn_compact
      (isCompact_closedBall x t) |>.mono_set ball_subset_closedBall)
        (((hgB.comp (hΦ'.contMDiffOn.continuousOn.mono hxb) fun p hp =>
          hΨB p (hxb hp)).integrableOn_compact (isCompact_closedBall x t) |>.mono_set
            ball_subset_closedBall).const_mul _) measurableSet_ball fun p hp => by
      rw [h11 p (hxb' hp)]
      exact norm_boxForm_le (hΦ'.norm_boxQuaternion_apply_le (hxb' hp)) τ
  have h13 : Ψ '' ball x t ⊆ B := image_subset_iff.2 fun p hp => hΨB p (hxb' hp)
  have h14 := h6 v (ball x t) Ψ _ isOpen_ball (hΦ'.mono hxb') g hg (hgi.mono_set h13)
  have h15 := setIntegral_mono_set hgi (.of_forall hg) h13.eventuallyLE
  rw [integral_const_mul] at h12
  have h16 : t ^ 2 ≤ C₄ * (6 * (K / s) ^ 2 * (C₆ * ∫ x in B, g x ∂(volume.prod (frameVolume e)))) :=
    h10.trans (mul_le_mul_of_nonneg_left (h12.trans (mul_le_mul_of_nonneg_left
      (h14.trans (mul_le_mul_of_nonneg_left h15 hC₆.le)) (by positivity))) hC₄.le)
  have h17 : 0 ≤ ∫ x in B, g x ∂(volume.prod (frameVolume e)) := integral_nonneg hg
  calc 1 ≤ M * ∫ x in B, g x ∂(volume.prod (frameVolume e)) := by
        rw [hM, div_mul_eq_mul_div, one_le_div (by positivity)]
        linarith
    _ ≤ _ := by gcongr; linarith

/-- **Off the support of the limit current** the solutions are near the vacuum. -/
theorem IsLargeSequence.eventually_le_norm_sq [MeasurableSpace Y] [BorelSpace Y]
    {F : ℕ → ℝ → Y → Fin 3 → ℝ} {F₀ : ℝ → Y → Fin 3 → ℝ} {r : ℕ → ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} (h : IsLargeSequence he u F F₀ r z)
    {τ : ℕ → ℝ × Y → (ℝ × EuclideanSpace ℝ (Fin 3)) [⋀^Fin 2]→L[ℝ] ℝ}
    (hτ : ∀ n, IsZeroForm he u (fun t => r n • F n t) (z n) (τ n)) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) {T : PathForm Y →ₗ[ℝ] ℝ}
    (hT : TendsToCurrent e F₀ U τ T) {O A : Set (ℝ × Y)} (hO : IsOpen O)
    (h0 : ∀ θ : PathForm Y, θ.IsTest → (∀ p ∉ O, θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0) →
      (∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0) → T θ = 0)
    (hA : IsCompact A) (hAO : A ⊆ O) (hA0 : ∀ p ∈ A, F₀ p.1 p.2 ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in U, ∀ p ∈ A, r n * √(F n p.1 p.2 ⬝ᵥ F n p.1 p.2) ≤
      ‖(z n p.1).2 p.2‖ ^ 2 + δ * r n := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : LocallyCompactSpace Y := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) Y
  have hF := h.smooth_limit.continuous
  have hO' : IsOpen (O ∩ {p : ℝ × Y | F₀ p.1 p.2 ≠ 0}) :=
    hO.inter (isOpen_ne_fun hF continuous_const)
  obtain ⟨B, hB, hAB, hBO⟩ := exists_compact_between hA hO' fun p hp => ⟨hAO hp, hA0 p hp⟩
  obtain ⟨ρ, hρ, hρB⟩ := exists_forall_isWithin_mem he isOpen_interior hA hAB
  obtain ⟨χ, hχ, hχ01, hχB, L, hL, hLO, hχL⟩ := exists_cutoff hO' hB hBO
  have hBL : B ⊆ L := fun p hp => by_contra fun h1 => by
    have h2 := hχB p hp
    rw [hχL p h1] at h2
    exact zero_ne_one h2
  obtain ⟨D, κ, hκ, hb⟩ := h.exists_isBoundedAt hdir hn hL fun p hp => (hLO hp).2
  -- the limit field on `L`
  obtain ⟨c, hc, hcL⟩ := hL.exists_forall_le' (hF.dotProduct hF).continuousOn (a := 0) fun p hp =>
    (Finset.sum_nonneg fun i _ => mul_self_nonneg _).lt_of_ne fun h1 =>
      (hLO hp).2 (dotProduct_self_eq_zero.1 h1.symm)
  obtain ⟨M, hM⟩ := hL.exists_bound_of_continuousOn hF.continuousOn
  obtain ⟨R, hR⟩ := hL.exists_bound_of_continuousOn continuous_fst.continuousOn
  obtain ⟨C₁, hC₁, h1⟩ := exists_le_setIntegral_norm_ofForm (he := he) hdir hn D κ hδ hρ
  obtain ⟨C₂, hC₂, h2⟩ := exists_norm_ofForm_le_wedge (he := he) hdir hn D κ M
    (c := c / (2 * (|D| + 1))) (by positivity)
  -- the test form
  set θ : PathForm Y := (fun t y => χ t y • F₀ t y, fun t y => χ t y • F₀ t y)
  have hθL (p : ℝ × Y) (hp : p ∉ L) : θ.1 p.1 p.2 = 0 ∧ θ.2 p.1 p.2 = 0 := by
    have h3 : χ p.1 p.2 • F₀ p.1 p.2 = 0 := by rw [hχL p hp, zero_smul]
    exact ⟨h3, h3⟩
  have hθ : θ.IsTest := ⟨hχ.smul h.smooth_limit, hχ.smul h.smooth_limit, R + 1, fun t ht => by
    have h3 (y : Y) : (t, y) ∉ L := fun h4 => by
      have := hR _ h4
      rw [Real.norm_eq_abs] at this
      linarith
    exact ⟨funext fun y => (hθL _ (h3 y)).1, funext fun y => (hθL _ (h3 y)).2⟩⟩
  have hθ0 : ∃ c > 0, ∀ t y, F₀ t y ⬝ᵥ F₀ t y < c → θ.1 t y = 0 ∧ θ.2 t y = 0 :=
    ⟨c, hc, fun t y h3 => hθL (t, y) fun h4 => (hcL _ h4).not_gt h3⟩
  have h3 := hT θ hθ hθ0
  rw [h0 θ hθ (fun p hp => hθL p fun h4 => hp (hLO h4).1) hθ0] at h3
  have hC₁₂ : 0 < C₁ * C₂ := by positivity
  filter_upwards [h3.eventually (gt_mem_nhds (by positivity : 0 < 1 / (4 * (C₁ * C₂)))), hU hb,
    hU (h.eventually_norm_sub_le hL (ε := c / (6 * (|M| + 1))) (by positivity)),
    hU (h.tendsto_strength.eventually_ge_atTop (C₁ + C₂ + (4 * (C₁ * C₂ ^ 2 * κ)) ^ 2))]
    with n hn1 hn2 hn3 hn4 p hp
  by_contra! hlt
  obtain ⟨l, v, hlv, hz, hm⟩ := hn2
  have hc₁ : 0 ≤ (4 * (C₁ * C₂ ^ 2 * κ)) ^ 2 := sq_nonneg _
  have hr : 1 ≤ r n := by linarith
  have hr0 : 0 < r n := by linarith
  have hs : √(r n) ^ 2 = r n := Real.sq_sqrt hr0.le
  have hFn : F n = fun t y => l t y • v t y := funext₂ fun t y => (hlv t y).2.symm
  have hτn := (hτ n).scaledPath hr0
  rw [hFn] at hτn
  have hpL := hBL (interior_subset (hAB hp))
  -- the mass near the point
  have h4 : δ ≤ defect l (scaledPath (r n) (z n)) p.1 p.2 := by
    rw [← (hz p hpL).1] at hlt
    change δ ≤ l p.1 p.2 - ‖(√(r n))⁻¹ • (z n p.1).2 p.2‖ ^ 2
    rw [norm_smul, mul_pow, norm_inv, inv_pow, Real.norm_eq_abs, sq_abs, hs]
    have h5 : (r n)⁻¹ * ‖(z n p.1).2 p.2‖ ^ 2 ≤ l p.1 p.2 - δ := by
      rw [inv_mul_le_iff₀ hr0, mul_sub]
      linarith
    linarith
  have h5 := h1 l v (r n) (scaledPath (r n) (z n)) (τ n) p B (by linarith) hB
    (fun q hq => interior_subset (hρB p hp q hq)) (fun q hq => (hz q (hBL hq)).2) hτn h4
  set g : ℝ × Y → ℝ := fun x =>
    ‖(PathForm.ofForm e (τ n)).1 x.1 x.2‖ + ‖(PathForm.ofForm e (τ n)).2 x.1 x.2‖
  have hv (q) (hq : q ∈ L) : c / (2 * (|D| + 1)) ≤ F₀ q.1 q.2 ⬝ᵥ v q.1 q.2 := by
    obtain ⟨-, hl, hlD⟩ := (hz q hq).2.1.length_bounds
    have h6 : F₀ q.1 q.2 ⬝ᵥ (F n q.1 q.2 - F₀ q.1 q.2) =
        l q.1 q.2 * (F₀ q.1 q.2 ⬝ᵥ v q.1 q.2) - F₀ q.1 q.2 ⬝ᵥ F₀ q.1 q.2 := by
      rw [dotProduct_sub, ← (hlv q.1 q.2).2, dotProduct_smul, smul_eq_mul]
    have h7 : 3 * (‖F₀ q.1 q.2‖ * ‖F n q.1 q.2 - F₀ q.1 q.2‖) ≤ c / 2 :=
      calc _ ≤ 3 * ((|M| + 1) * (c / (6 * (|M| + 1)))) := by
            gcongr
            · linarith [hM q hq, le_abs_self M]
            · exact hn3 q hq
        _ = c / 2 := by field_simp; norm_num
    have h8 := (abs_le.1 ((abs_dotProduct_le _ _).trans h7)).1
    have h9 : 0 < F₀ q.1 q.2 ⬝ᵥ v q.1 q.2 := by
      refine pos_of_mul_pos_right (a := l q.1 q.2) ?_ hl.le
      linarith [hcL q hq]
    rw [div_le_iff₀ (by positivity)]
    have h10 : l q.1 q.2 * (F₀ q.1 q.2 ⬝ᵥ v q.1 q.2) ≤ (|D| + 1) * (F₀ q.1 q.2 ⬝ᵥ v q.1 q.2) := by
      gcongr
      linarith [le_abs_self D]
    linarith [hcL q hq]
  set d : ℝ × Y → ℝ := fun q => |defect l (scaledPath (r n) (z n)) q.1 q.2|
  set G : ℝ × Y → ℝ := fun q => C₂ * (θ.wedge (.ofForm e (τ n)) q.1 q.2 + C₂ * (√(r n) * d q))
  have h6 (q) (hq : q ∈ L) : χ q.1 q.2 * g q ≤ G q := by
    have h7 := mul_le_mul_of_nonneg_left (h2 l v (r n) (scaledPath (r n) (z n)) (τ n) q.1 q.2
      (F₀ q.1 q.2) (by linarith) (hz q hq).2.1 (hz q hq).2.2 hτn (hM q hq) (hv q hq))
        (hχ01 q.1 q.2).1
    have h8 : χ q.1 q.2 * (C₂ * (C₂ * (√(r n) * d q))) ≤ C₂ * (C₂ * (√(r n) * d q)) :=
      mul_le_of_le_one_left (by positivity) (hχ01 q.1 q.2).2
    refine h7.trans ?_
    change _ ≤ C₂ * ((χ q.1 q.2 • F₀ q.1 q.2) ⬝ᵥ (PathForm.ofForm e (τ n)).2 q.1 q.2 +
      (χ q.1 q.2 • F₀ q.1 q.2) ⬝ᵥ (PathForm.ofForm e (τ n)).1 q.1 q.2 + C₂ * (√(r n) * d q))
    rw [smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
    linarith
  -- integrals
  have hτL : ContinuousOn (fun p : ℝ × Y => ((PathForm.ofForm e (τ n)).1 p.1 p.2,
      (PathForm.ofForm e (τ n)).2 p.1 p.2)) L := fun q hq => by
    obtain ⟨hf, hb⟩ := (hz q hq).2
    exact (hτn.contMDiffAt hdir hn (hf.smooth_length.smul hf.smooth_direction) hb.smooth
      (t := q.1) (y := q.2) hf.smul_ne_zero).continuousAt.continuousWithinAt
  have hθc : Continuous fun p : ℝ × Y => χ p.1 p.2 • F₀ p.1 p.2 := hχ.continuous.smul hF
  have hdot : Continuous fun p : (Fin 3 → ℝ) × (Fin 3 → ℝ) => p.1 ⬝ᵥ p.2 :=
    continuous_fst.dotProduct continuous_snd
  have hwc : ContinuousOn (fun q : ℝ × Y => θ.wedge (.ofForm e (τ n)) q.1 q.2) L :=
    (hdot.comp_continuousOn (hθc.continuousOn.prodMk hτL.snd)).add
      (hdot.comp_continuousOn (hθc.continuousOn.prodMk hτL.fst))
  have hwi := hwc.integrableOn_compact (μ := volume.prod (frameVolume e)) hL
  have hdi : IntegrableOn d L (volume.prod (frameVolume e)) := by
    obtain ⟨hf, hb⟩ := (hz p hpL).2
    exact (isSmoothFunctionFamily_defect hf.smooth_length hb.smooth).continuous.abs.continuousOn
      |>.integrableOn_compact hL
  have hgi : IntegrableOn g L (volume.prod (frameVolume e)) :=
    (hτL.fst.norm.add hτL.snd.norm).integrableOn_compact hL
  have hGi : IntegrableOn G L (volume.prod (frameVolume e)) :=
    (hwi.add ((hdi.const_mul (√(r n))).const_mul C₂)).const_mul C₂
  have h7 : ∫ q in L, θ.wedge (.ofForm e (τ n)) q.1 q.2 ∂(volume.prod (frameVolume e)) =
      ∫ q : ℝ × Y, θ.wedge (.ofForm e (τ n)) q.1 q.2 ∂(volume.prod (frameVolume e)) :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun q hq => by
      rw [PathForm.wedge, (hθL q hq).1, (hθL q hq).2, zero_dotProduct, zero_dotProduct, add_zero]
  have h8 : ∫ q in B, g q ∂(volume.prod (frameVolume e)) ≤
      ∫ q in L, G q ∂(volume.prod (frameVolume e)) := by
    refine (setIntegral_mono_on (hgi.mono_set hBL) (hGi.mono_set hBL) hB.measurableSet
      fun q hq => ?_).trans (setIntegral_mono_set hGi (ae_restrict_of_forall_mem hL.measurableSet
        fun q hq => ?_) hBL.eventuallyLE)
    · simpa [hχB q hq] using h6 q (hBL hq)
    · exact (mul_nonneg (hχ01 q.1 q.2).1 (by positivity)).trans (h6 q hq)
  have h9 : ∫ q in L, G q ∂(volume.prod (frameVolume e)) = C₂ *
      (∫ q : ℝ × Y, θ.wedge (.ofForm e (τ n)) q.1 q.2 ∂(volume.prod (frameVolume e)) +
        C₂ * (√(r n) * ∫ q in L, d q ∂(volume.prod (frameVolume e)))) := by
    rw [integral_const_mul, integral_add hwi ((hdi.const_mul _).const_mul _), integral_const_mul,
      integral_const_mul, h7]
  rw [integral_const_mul] at hm
  have h10 : 4 * (C₁ * C₂ ^ 2 * κ) ≤ √(r n) := Real.le_sqrt_of_sq_le (by linarith)
  have hs0 : 0 < √(r n) := Real.sqrt_pos.2 hr0
  set W := ∫ q : ℝ × Y, θ.wedge (.ofForm e (τ n)) q.1 q.2 ∂(volume.prod (frameVolume e))
  set I := ∫ q in L, d q ∂(volume.prod (frameVolume e))
  have h11 : C₁ * C₂ ^ 2 * (√(r n) * I) ≤ 1 / 4 := by
    refine le_of_mul_le_mul_left ?_ hs0
    calc √(r n) * (C₁ * C₂ ^ 2 * (√(r n) * I)) = C₁ * C₂ ^ 2 * (√(r n) ^ 2 * I) := by ring
      _ ≤ C₁ * C₂ ^ 2 * κ := by rw [hs]; gcongr
      _ ≤ _ := by linarith
  have h12 := (lt_div_iff₀' (by positivity)).1 hn1
  have h13 := h5.trans (mul_le_mul_of_nonneg_left (h8.trans_eq h9) (by linarith : 0 ≤ C₁))
  linarith

end SeibergWitten.MovingPath
