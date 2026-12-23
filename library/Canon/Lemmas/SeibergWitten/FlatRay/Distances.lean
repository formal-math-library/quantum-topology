/-
Bounds for solutions near a flat ray at all distances from the ray.
-/
import Canon.Lemmas.SeibergWitten.FlatRay.OffRay
import Canon.Lemmas.SeibergWitten.FlatRay.Zoom

/-!
# Bounds at all distances from a flat ray

In coordinates in which the distance from the ray is one, the field divided by its length has
bounded derivatives. So the bounds for a solution near the ray do not depend on the distance, in
these coordinates.

## Main results

* `SeibergWitten.ZeroLine.IsSolutionOn.div_field`: the equations for multiples of the field.
* `SeibergWitten.FlatRay.exists_isVacuumOn_of_deriv_le`: the vacuum at the distance one.
* `SeibergWitten.FlatRay.exists_norm_sq_mul_le`: **the bounds**.
-/

open Complex Metric SeibergWitten.MovingField SeibergWitten.ZeroLine
open scoped ComplexConjugate ContDiff

namespace SeibergWitten

/-- **The equations for multiples of the field.** -/
theorem ZeroLine.IsSolutionOn.div_field {κ a : ℝ} {c c' : ℂ × ℂ → ℝ} {w w' α β : ℂ × ℂ → ℂ}
    {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {U : Set (ℂ × ℂ)} (h : IsSolutionOn κ c w U A α β) (ha : 0 < a)
    (hc : ∀ p ∈ U, a * c' p = c p) (hw : ∀ p ∈ U, a * w' p = w p) :
    IsSolutionOn (a * κ) c' w' U A (fun p => ((√a)⁻¹ : ℝ) * α p) fun p => ((√a)⁻¹ : ℝ) * β p := by
  have h1 (η : ℂ × ℂ → ℂ) (p x : ℂ × ℂ) :
      EmbeddedContact.covariantDeriv A (fun p => ((√a)⁻¹ : ℝ) * η p) p x =
        ((√a)⁻¹ : ℝ) * EmbeddedContact.covariantDeriv A η p x := by
    have h2 := congrFun (fderiv_const_smul_field (𝕜 := ℝ) (f := η) (√a)⁻¹) p
    simp only [EmbeddedContact.covariantDeriv]
    have h3 : fderiv ℝ (fun p => ((√a)⁻¹ : ℝ) * η p) p x = ((√a)⁻¹ : ℝ) * fderiv ℝ η p x :=
      congrArg (fun l => l x) h2
    rw [h3]
    ring
  have h2 : √a ^ 2 = a := Real.sq_sqrt ha.le
  have h3 : √a ≠ 0 := (Real.sqrt_pos.2 ha).ne'
  have h4 : ((√a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 h3
  have h5 : ((√a : ℝ) : ℂ) ^ 2 = a := by rw [← ofReal_pow, h2]
  refine ⟨h.contDiffOn_form, contDiffOn_const.mul h.contDiffOn_first,
    contDiffOn_const.mul h.contDiffOn_second, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_,
    fun p hp => ?_⟩
  · have h6 := h.dbarAlong_fst p hp
    simp only [dbarAlong, delAlong, h1] at h6 ⊢
    linear_combination ((√a)⁻¹ : ℝ) * h6
  · have h6 := h.dbarAlong_snd p hp
    simp only [dbarAlong, delAlong, h1] at h6 ⊢
    linear_combination ((√a)⁻¹ : ℝ) * h6
  · rw [h.curvature_eq p hp, ← hw p hp]
    simp only [map_mul, conj_ofReal]
    push_cast
    rw [← h5]
    field_simp
  · rw [h.trace_eq p hp, ← hc p hp]
    simp only [norm_mul, norm_real, norm_inv, mul_pow, inv_pow, Real.norm_eq_abs, sq_abs, h2]
    field_simp

namespace FlatRay

/-- **The vacuum at the distance one** from a ray, for the field divided by its length at a point.
Only the derivatives of the length of the field along the ray have to be small. -/
theorem exists_isVacuumOn_of_deriv_le : ∃ D' : ℝ, ∀ {k : ℝ → ℝ} {z : ℂ}, ContDiff ℝ ∞ k →
    (∀ t, |t| < 1 → ∀ n ≤ 3, |iteratedDeriv n (deriv k) t| ≤ 1 / 100) → ‖z‖ = 1 →
      ∃ s t : ℂ × ℂ → ℂ, IsVacuumOn D' (ball (0, z) (1 / 8)) s t ∧ ∀ p ∈ ball (0, z) (1 / 8),
        rayLength k (0, z) * (‖s p‖ ^ 2 - ‖t p‖ ^ 2) = rayFst k p ∧
          rayLength k (0, z) * (conj (s p) * t p) = raySnd k p := by
  obtain ⟨D', hD'⟩ := exists_isVacuumOn_of_bounds 20
  refine ⟨D', fun {k z} hk hk' hz => ?_⟩
  let k₀ (t : ℝ) : ℝ := k t - k 0
  have h1 : deriv k₀ = deriv k := funext fun t => deriv_sub_const (k 0)
  have h2 : raySnd k₀ = raySnd k := funext fun p => by simp only [raySnd, h1]
  have h3 : IsFlatProfile (1 / 100) 1 k₀ := by
    refine ⟨hk.sub contDiff_const, fun t ht n hn => ?_⟩
    match n with
    | 0 =>
      have h4 := (convex_ball (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le (f := k)
        (C := 1 / 100) (x := 0) (y := t) (fun x _ => (hk.differentiable (by simp)) x)
        (fun x hx => by simpa using hk' x (by simpa using hx) 0 (by norm_num))
        (mem_ball_self one_pos) (by simpa using ht)
      rw [iteratedDeriv_zero]
      rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h4
      linarith
    | n + 1 =>
      rw [iteratedDeriv_succ', h1]
      exact hk' t ht n (by lia)
  set a := rayLength k (0, z) with ha
  have h4 : a ^ 2 = k 0 ^ 2 + 4 * ‖raySnd k (0, z)‖ ^ 2 := by
    rw [ha, rayLength, Real.sq_sqrt (by positivity)]
    simp [rayFst]
  have h5 := h3.norm_raySnd_bounds (p := (0, z)) (by simp)
  rw [h2, hz] at h5
  have ha0 : 0 ≤ a := Real.sqrt_nonneg _
  have h6 : 99 / 100 ≤ a := by nlinarith [sq_nonneg (k 0)]
  have h7 : |k 0| ≤ a := abs_le_of_sq_le_sq (by nlinarith) ha0
  have hai : a⁻¹ ≤ 100 / 99 := inv_le_of_inv_le₀ (by norm_num) (by norm_num; linarith)
  have hai0 : 0 < a⁻¹ := inv_pos.2 (by linarith)
  have h8 : rayFst k = (fun _ => k 0) + rayFst k₀ := funext fun p => by simp [rayFst, k₀]
  have hb {p : ℂ × ℂ} (hp : p ∈ ball (0, z) (1 / 8)) :
      ‖p.1‖ < 1 ∧ 7 / 8 < ‖p.2‖ ∧ ‖p.2‖ < 9 / 8 := by
    have k1 : ‖p - (0, z)‖ < 1 / 8 := mem_ball_iff_norm.1 hp
    have k2 := (norm_fst_le (p - (0, z))).trans_lt k1
    have k3 := (norm_snd_le (p - (0, z))).trans_lt k1
    rw [Prod.fst_sub, sub_zero] at k2
    rw [Prod.snd_sub] at k3
    have k4 := abs_lt.1 ((abs_norm_sub_norm_le p.2 z).trans_lt k3)
    rw [hz] at k4
    exact ⟨by linarith, by linarith, by linarith⟩
  have h9 {p : ℂ × ℂ} (hp : p ∈ ball (0, z) (1 / 8)) :
      1 ≤ 20 * ((a⁻¹ * rayFst k p) ^ 2 + 4 * ‖a⁻¹ • raySnd k p‖ ^ 2) ∧
        |a⁻¹ * rayFst k p - a⁻¹ * k 0| ≤ 1 / 99 := by
    obtain ⟨k1, k2, k3⟩ := hb hp
    have k4 := h3.abs_rayFst_le k1
    have k5 := (h3.norm_raySnd_bounds k1).1
    rw [h2] at k5
    have k6 : rayFst k p = k 0 + rayFst k₀ p := congrFun h8 p
    refine ⟨?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg hai0.le, mul_pow, mul_pow, mul_left_comm 4, ← mul_add, k6,
        inv_pow, ← div_eq_inv_mul, mul_div_assoc', one_le_div (by positivity), h4]
      have k7 := abs_le.1 k4
      nlinarith [sq_nonneg (k 0 + 2 * rayFst k₀ p)]
    · rw [← mul_sub, k6, add_sub_cancel_left, abs_mul, abs_of_pos hai0]
      nlinarith [abs_nonneg (rayFst k₀ p)]
  have h10 {p : ℂ × ℂ} (hp : p ∈ ball (0, z) (1 / 8)) {n : ℕ} (hn : n ≤ 3) :
      ‖iteratedFDeriv ℝ n (fun p => a⁻¹ * rayFst k p) p‖ ≤ 20 ∧
        ‖iteratedFDeriv ℝ n (fun p => a⁻¹ • raySnd k p) p‖ ≤ 20 := by
    obtain ⟨k1, k2, k3⟩ := hb hp
    have k4 := h3.norm_iteratedFDeriv_le k1 (by linarith) hn
    rw [h2] at k4
    have k5 : ‖iteratedFDeriv ℝ n (rayFst k) p‖ ≤ |k 0| + 10 := by
      rw [h8, iteratedFDeriv_add_apply contDiffAt_const
        ((contDiff_rayFst h3.contDiff).of_le (by exact_mod_cast le_top)).contDiffAt]
      refine norm_add_le_of_le ?_ k4.1
      match n with
      | 0 => simp
      | n + 1 => simp [iteratedFDeriv_succ_const]
    have k6 {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : ℂ × ℂ → E}
        (hf : ContDiff ℝ ∞ f) :
        ‖iteratedFDeriv ℝ n (fun p => a⁻¹ • f p) p‖ = a⁻¹ * ‖iteratedFDeriv ℝ n f p‖ :=
      (congrArg norm (iteratedFDeriv_const_smul_apply
        (hf.of_le (by exact_mod_cast le_top)).contDiffAt)).trans
          (by rw [norm_smul, Real.norm_of_nonneg hai0.le])
    have k8 : a⁻¹ * |k 0| ≤ 1 := by
      rw [← div_eq_inv_mul]
      exact div_le_one_of_le₀ h7 ha0
    refine ⟨(k6 (contDiff_rayFst hk)).trans_le ?_, (k6 (contDiff_raySnd hk)).trans_le ?_⟩ <;>
    nlinarith
  obtain ⟨s, t, hv, hst⟩ := hD' (U := ball (0, z) (1 / 8)) (c := fun p => a⁻¹ * rayFst k p)
    (w := fun p => a⁻¹ • raySnd k p) isOpen_ball
    (contDiff_const.mul (contDiff_rayFst hk)).contDiffOn
    ((contDiff_raySnd hk).const_smul a⁻¹).contDiffOn
    (fun p hp => ⟨(h9 hp).1, fun n hn => h10 hp hn⟩) (by
      have k3 {p : ℂ × ℂ} (hp : p ∈ ball (0, z) (1 / 8)) :
          1 / 5 ≤ √((a⁻¹ * rayFst k p) ^ 2 + 4 * ‖a⁻¹ • raySnd k p‖ ^ 2) :=
        Real.le_sqrt_of_sq_le (by linarith [(h9 hp).1])
      refine (le_total 0 (k 0)).imp (fun h11 p hp => ?_) fun h11 p hp => ?_
      · linarith [abs_le.1 (h9 hp).2, k3 hp, mul_nonneg hai0.le h11]
      · linarith [abs_le.1 (h9 hp).2, k3 hp, mul_nonpos_of_nonneg_of_nonpos hai0.le h11])
  refine ⟨s, t, hv, fun p hp => ⟨?_, ?_⟩⟩
  · rw [(hst p hp).1, mul_inv_cancel_left₀ (by linarith)]
  · rw [(hst p hp).2, real_smul, ofReal_inv, mul_inv_cancel_left₀ (ofReal_ne_zero.2 (by linarith))]

/-- **Bounds at all distances from the ray**, with one constant. -/
theorem exists_norm_sq_mul_le : ∃ B : ℝ, 0 < B ∧ ∀ D η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧
    ∀ {L κ : ℝ} {k : ℝ → ℝ} {α β : ℂ × ℂ → ℂ} {A : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℝ} {p : ℂ × ℂ}, K ≤ κ →
      IsFlatProfile (1 / 100) L k → IsNearRay D η L κ k A α β → ‖p.1‖ ≤ L - 2 → 2 * η ≤ ‖p.2‖ →
      ‖p.2‖ ≤ 1 → κ * ‖p.2‖ ^ 2 * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| ≤ B ∧
        ∀ i j, ‖p.2‖ ^ 2 * |MovingField.curvature A i j p| ≤ B := by
  obtain ⟨D₁, h1⟩ := exists_isVacuumOn_of_deriv_le
  obtain ⟨B, hB, h2⟩ := exists_le_of_half_le (max D₁ 1) (r := 1 / 16) (by norm_num)
  refine ⟨B, hB, fun D η hη => ?_⟩
  obtain ⟨C, hC, h3⟩ := exists_curvature_le_of_isNearRay D hη
  refine ⟨C + 4 * C / η + B / η ^ 3, by positivity, fun {L κ k α β A p} hκ hk h hp1 hp2 hp3 => ?_⟩
  set l := ‖p.2‖ with hl
  have hl0 : 0 < l := by linarith
  have hκC : C ≤ κ := by
    have : 0 ≤ 4 * C / η + B / η ^ 3 := by positivity
    linarith
  have hκC' : 4 * C ≤ η * κ := by
    have : 0 ≤ C + B / η ^ 3 := by positivity
    exact (div_le_iff₀' hη).1 (by linarith)
  have hκB : B ≤ η ^ 3 * κ := by
    have : 0 ≤ C + 4 * C / η := by positivity
    exact (div_le_iff₀' (by positivity)).1 (by linarith)
  have hκ0 : 0 < κ := by linarith
  let b := p.1
  let z : ℂ := (l⁻¹ : ℝ) * p.2
  have hz : ‖z‖ = 1 := by
    rw [norm_mul, norm_real, norm_inv, Real.norm_of_nonneg hl0.le, ← hl, inv_mul_cancel₀ hl0.ne']
  let k' := zoomProfile b.im l k
  let a := rayLength k' (0, z)
  have hq : (b, (0 : ℂ)) + l • ((0 : ℂ), z) = p := by
    refine Prod.ext ?_ ?_
    · simp [b]
    · simp [z, hl0.ne']
  have ha : l * a = rayLength k p := by
    rw [← hq]
    exact (eq_inv_mul_iff_mul_eq₀ hl0.ne').1 (rayLength_zoomProfile b _ hl0)
  have ha1 : 99 / 100 * l ≤ l * a := ha ▸ hk.le_rayLength (by linarith)
  have ha0 : 0 < a := pos_of_mul_pos_right (by linarith) hl0.le
  have hb {x : ℂ × ℂ} (hx : x ∈ ball (0, z) (1 / 8)) : ‖((b, (0 : ℂ)) + l • x).1‖ ≤ L - 1 ∧
      3 / 2 * η ≤ ‖((b, (0 : ℂ)) + l • x).2‖ ∧ ‖((b, (0 : ℂ)) + l • x).2‖ ≤ 3 / 2 := by
    have k1 : ‖x - (0, z)‖ < 1 / 8 := mem_ball_iff_norm.1 hx
    have k2 := (norm_fst_le (x - (0, z))).trans_lt k1
    have k3 := (norm_snd_le (x - (0, z))).trans_lt k1
    rw [Prod.fst_sub, sub_zero] at k2
    rw [Prod.snd_sub] at k3
    have k4 := abs_lt.1 ((abs_norm_sub_norm_le x.2 z).trans_lt k3)
    rw [hz] at k4
    have k5 : ‖((b, (0 : ℂ)) + l • x).2‖ = l * ‖x.2‖ := by simp [abs_of_pos hl0]
    have k6 : ‖((b, (0 : ℂ)) + l • x).1‖ ≤ ‖p.1‖ + l * ‖x.1‖ := by
      refine (norm_add_le _ _).trans_eq ?_
      simp [b, abs_of_pos hl0]
    rw [k5]
    refine ⟨k6.trans (by nlinarith [norm_nonneg x.1]), by nlinarith, by nlinarith⟩
  have hb' {x : ℂ × ℂ} (hx : x ∈ ball (0, z) (1 / 8)) :
      (b, (0 : ℂ)) + l • x ∈ ball (0 : ℂ) L ×ˢ ball (0 : ℂ) 2 :=
    ⟨mem_ball_zero_iff.2 (by linarith [(hb hx).1]), mem_ball_zero_iff.2 (by linarith [(hb hx).2.2])⟩
  have hk' : ContDiff ℝ ∞ (deriv k) := (contDiff_infty_iff_deriv.1 hk.contDiff).2
  obtain ⟨s, t, h4, h5⟩ := h1 (k := k') (z := z)
    ((hk.contDiff.comp (contDiff_const.add (contDiff_const.mul contDiff_id))).div_const l)
    (fun x hx n hn => by
      have k1 : deriv k' = fun x => deriv k (b.im + l * x) :=
        funext fun x => deriv_zoomProfile hl0.ne' b.im x
      have k2 := congrFun (iteratedDeriv_comp_const_mul (n := n) (f := fun x => deriv k (b.im + x))
        ((hk'.comp (contDiff_const.add contDiff_id)).of_le (by exact_mod_cast le_top)) l) x
      rw [k1, k2, iteratedDeriv_comp_const_add, ← iteratedDeriv_succ', abs_mul, abs_pow,
        abs_of_pos hl0]
      have k3 : |b.im + l * x| < L := by
        have k4 := abs_im_le_norm p.1
        have k5 : l * |x| ≤ 1 := by nlinarith [abs_nonneg x]
        refine (abs_add_le _ _).trans_lt ?_
        rw [abs_mul, abs_of_pos hl0]
        linarith
      exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ hl0.le hp3)).trans
        (hk.abs_iteratedDeriv_le _ k3 _ (by lia))) hz
  have h6 := ((isSolutionOn_zoom h.isSolutionOn hl0 b).mono (V := ball (0, z) (1 / 8))
    fun x hx => hb' hx).div_field ha0 (fun q hq => (h5 q hq).1) (fun q hq => (h5 q hq).2)
  have h7 (x : ℂ × ℂ) (hx : x ∈ ball (0, z) (1 / 8)) :
      ∑ i, antiSelfDual (zoomForm b l A) x i ^ 2 ≤ (max D₁ 1 * (a * (l ^ 3 * κ))) ^ 2 := by
    have k1 := (h3 hκC hk h (hb hx).1 (hb hx).2.1 (hb hx).2.2).2
    have k2 (i : Fin 3) : |antiSelfDual A ((b, 0) + l • x) i| ≤ 2 * C := by
      fin_cases i
      · exact (abs_sub _ _).trans (by linarith [k1 0 1, k1 2 3])
      · exact (abs_add_le _ _).trans (by linarith [k1 0 2, k1 1 3])
      · exact (abs_sub _ _).trans (by linarith [k1 0 3, k1 1 2])
    have k3 (i : Fin 3) : antiSelfDual (zoomForm b l A) x i ^ 2 ≤ (l ^ 2 * (2 * C)) ^ 2 := by
      rw [antiSelfDual_zoomForm, ← sq_abs, abs_mul, abs_of_pos (pow_pos hl0 2)]
      gcongr
      exact k2 i
    refine (Finset.sum_le_sum fun i _ => k3 i).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have k4 : l ^ 2 * (4 * C) ≤ a * (l ^ 3 * κ) := by
      have k5 : η ≤ l * a := by linarith
      have k6 := mul_le_mul_of_nonneg_right k5 (by positivity : 0 ≤ κ * l ^ 2)
      nlinarith [mul_le_mul_of_nonneg_right hκC' (sq_nonneg l)]
    have k5 : l ^ 2 * (4 * C) ≤ max D₁ 1 * (a * (l ^ 3 * κ)) :=
      k4.trans (le_mul_of_one_le_left (by positivity) (le_max_right _ _))
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) k5 2)
    push_cast
    nlinarith [sq_nonneg (l ^ 2 * C)]
  have h8 (x : ℂ × ℂ) (hx : x ∈ closedBall (0, z) (1 / 16)) : 1 / 2 ≤ ‖firstPart s t
      (fun p => ((√a)⁻¹ : ℝ) * zoomSection b l α p)
        (fun p => ((√a)⁻¹ : ℝ) * zoomSection b l β p) x‖ ^ 2 := by
    have hx' : x ∈ ball (0, z) (1 / 8) := closedBall_subset_ball (by norm_num) hx
    obtain ⟨k1, k2⟩ := h5 x hx'
    have k3 : √l ≠ 0 := (Real.sqrt_pos.2 hl0).ne'
    have k4 : √a ≠ 0 := (Real.sqrt_pos.2 ha0).ne'
    have k5 : √l ^ 2 = l := Real.sq_sqrt hl0.le
    have k6 : √a ^ 2 = a := Real.sq_sqrt ha0.le
    have k9 : (√l : ℂ) ^ 2 = l := by rw [← ofReal_pow, k5]
    have k10 : (√a : ℂ) ^ 2 = a := by rw [← ofReal_pow, k6]
    have k7 := IsNearRay.le_norm_firstPart_sq hk h (hb' hx')
      (norm_pos_iff.1 (by linarith [(hb hx').2.1])) (by linarith [(hb hx').2.1])
      (s := fun _ => (√l * √a : ℝ) * s x) (t := fun _ => (√l * √a : ℝ) * t x) (by
        rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, mul_pow, k5,
          k6, ← mul_sub, mul_assoc, k1]
        exact (eq_inv_mul_iff_mul_eq₀ hl0.ne').1 (rayFst_zoomProfile b x)) (by
        have k8 := raySnd_zoomProfile (k := k) b x hl0.ne'
        rw [← k2, eq_inv_smul_iff₀ hl0.ne', real_smul] at k8
        rw [← k8, map_mul, conj_ofReal, ofReal_mul]
        linear_combination ((√a : ℂ) ^ 2 * (conj (s x) * t x)) * k9 +
          (l * (conj (s x) * t x)) * k10)
    have k8 : firstPart s t (fun p => ((√a)⁻¹ : ℝ) * zoomSection b l α p)
        (fun p => ((√a)⁻¹ : ℝ) * zoomSection b l β p) x =
          firstPart (fun _ => (√l * √a : ℝ) * s x) (fun _ => (√l * √a : ℝ) * t x) α β
            ((b, 0) + l • x) := by
      have k11 : ((‖s x‖ ^ 2 + ‖t x‖ ^ 2 : ℝ) : ℂ) ≠ 0 :=
        ofReal_ne_zero.2 (h4.norm_sq_pos hx').ne'
      have k12 : ((√l : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 k3
      have k13 : ((√a : ℝ) : ℂ) ≠ 0 := ofReal_ne_zero.2 k4
      have k14 : ‖((√l * √a : ℝ) : ℂ) * s x‖ ^ 2 + ‖((√l * √a : ℝ) : ℂ) * t x‖ ^ 2 =
          √l ^ 2 * √a ^ 2 * (‖s x‖ ^ 2 + ‖t x‖ ^ 2) := by
        simp only [norm_mul, norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
        ring
      rw [firstPart, firstPart, k14]
      simp only [zoomSection, map_mul, conj_ofReal, ofReal_mul, ofReal_pow, ofReal_inv]
      field_simp
    rw [k8]
    linarith
  obtain ⟨h9, -, -, h10⟩ := h2 (a * (l ^ 3 * κ)) (by
    have k1 : η ≤ l * a := by linarith
    have k2 : η ^ 2 ≤ l ^ 2 := pow_le_pow_left₀ hη.le (by linarith) 2
    have k3 := mul_le_mul k1 k2 (by positivity) (by positivity)
    nlinarith [mul_le_mul_of_nonneg_right k3 hκ0.le]) (h4.mono (le_max_left _ _)) h6 h7
    (p := (0, z)) (closedBall_subset_ball (by norm_num)) h8
  refine ⟨?_, fun i j => ?_⟩
  · obtain ⟨k4, k5⟩ := h5 (0, z) (mem_ball_self (by norm_num))
    have k6 : √a ^ 2 = a := Real.sq_sqrt ha0.le
    have k1 : a * (‖s (0, z)‖ ^ 2 + ‖t (0, z)‖ ^ 2) = a := by
      have k7 := norm_sq_add_norm_sq_eq_rayLength (k := k') (p := (0, z))
        (s := fun p => (√a : ℝ) * s p) (t := fun p => (√a : ℝ) * t p) (by
          rw [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, k6,
            ← mul_sub, k4]) (by
          rw [← k5, map_mul, conj_ofReal, mul_mul_mul_comm, ← ofReal_mul, ← sq, k6])
      rwa [norm_mul, norm_mul, norm_real, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, k6,
        ← mul_add] at k7
    have k2 (η : ℂ × ℂ → ℂ) : a * (l * ‖((√a)⁻¹ : ℝ) * zoomSection b l η (0, z)‖ ^ 2) =
        ‖η p‖ ^ 2 := by
      rw [norm_mul, mul_pow, norm_zoomSection_sq b _ hl0, hq, norm_real, norm_inv,
        Real.norm_eq_abs, inv_pow, sq_abs, k6]
      field_simp
    have k3 : a * (l ^ 3 * κ) * |defect s t (fun p => ((√a)⁻¹ : ℝ) * zoomSection b l α p)
        (fun p => ((√a)⁻¹ : ℝ) * zoomSection b l β p) (0, z)| =
          κ * l ^ 2 * |rayLength k p - (‖α p‖ ^ 2 + ‖β p‖ ^ 2)| := by
      rw [← k2 α, ← k2 β, ← ha, defect]
      generalize ‖((√a)⁻¹ : ℝ) * zoomSection b l α (0, z)‖ ^ 2 = x
      generalize ‖((√a)⁻¹ : ℝ) * zoomSection b l β (0, z)‖ ^ 2 = y
      have k7 : l * a - (a * (l * x) + a * (l * y)) =
          l * a * (‖s (0, z)‖ ^ 2 + ‖t (0, z)‖ ^ 2 - (x + y)) := by
        linear_combination -l * k1
      rw [k7, abs_mul, abs_of_pos (mul_pos hl0 ha0)]
      ring
    exact k3.symm.trans_le h9
  · refine Eq.trans_le ?_ (h10 i j)
    rw [← abs_of_pos (pow_pos hl0 2), ← abs_mul, ← hq]
    exact congrArg abs (connectionCurvature_comp_scale (b, 0) (0, z) _ _).symm

end FlatRay

end SeibergWitten
