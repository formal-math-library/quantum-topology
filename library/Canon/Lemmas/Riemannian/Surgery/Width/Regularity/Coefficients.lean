/-
Coefficients of quasilinear systems of growth `2 + m` in the plane and their weak solutions.
-/
import Canon.Lemmas.Riemannian.Surgery.Width.Regularity.Approximable

/-!
# Quasilinear systems of growth `2 + m`

A system is given by a principal part `A z x P`, a form on derivatives `ℂ →L[ℝ] E`, and a lower
part `B z x P`, a form on values.  For `0 ≤ m ≤ 1` the principal part is monotone in `P` with
weight `(1 + |P| + |Q|) ^ m`, and both parts are Lipschitz with the matching growth; the
Euler-Lagrange equations of the perturbed energies `∫ (1 + |du|²) ^ (1 + m / 2)` are of this kind.

## Main definitions

* `Riemannian.Width.IsQuasilinear`: the conditions on the coefficients.
* `Riemannian.Width.IsCriticalOn`: the equation against smooth test maps.

## Main results

* `Riemannian.Width.IsCriticalOn.integral_eq_zero`: the equation against approximable test maps.
-/

open Complex MeasureTheory Filter Set Metric
open scoped ContDiff Topology

noncomputable section

namespace Riemannian.Width

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The structure conditions on the coefficients over `S` and `K`. -/
structure IsQuasilinear (S : Set ℂ) (K : Set E) (m c C : ℝ)
    (A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ)
    (B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ) : Prop where
  /-- The extra growth is not negative. -/
  growth_nonneg : 0 ≤ m
  /-- The extra growth is at most one. -/
  growth_le_one : m ≤ 1
  /-- The constant of monotonicity is positive. -/
  pos : 0 < c
  /-- The Lipschitz constant is not negative. -/
  nonneg : 0 ≤ C
  /-- The principal part is continuous. -/
  continuous_principal : Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) => A q.1 q.2.1 q.2.2
  /-- The lower part is continuous. -/
  continuous_lower : Continuous fun q : ℂ × E × (ℂ →L[ℝ] E) => B q.1 q.2.1 q.2.2
  /-- The principal part is monotone. -/
  monotone : ∀ z ∈ S, ∀ x ∈ K, ∀ P Q,
    c * (1 + ‖P‖ + ‖Q‖) ^ m * ‖P - Q‖ ^ 2 ≤ (A z x P - A z x Q) (P - Q)
  /-- The principal part is Lipschitz. -/
  principal_le : ∀ z ∈ S, ∀ w ∈ S, ∀ x ∈ K, ∀ y ∈ K, ∀ P Q, ‖A z x P - A w y Q‖ ≤
    C * (1 + ‖P‖ + ‖Q‖) ^ m * (‖P - Q‖ + (1 + ‖P‖ + ‖Q‖) * (‖z - w‖ + ‖x - y‖))
  /-- The lower part is Lipschitz. -/
  lower_le : ∀ z ∈ S, ∀ w ∈ S, ∀ x ∈ K, ∀ y ∈ K, ∀ P Q, ‖B z x P - B w y Q‖ ≤
    C * (1 + ‖P‖ + ‖Q‖) ^ m * (1 + ‖P‖ + ‖Q‖) *
      (‖P - Q‖ + (1 + ‖P‖ + ‖Q‖) * (‖z - w‖ + ‖x - y‖))
  /-- The principal part vanishes at zero. -/
  principal_zero : ∀ z ∈ S, ∀ x ∈ K, A z x 0 = 0
  /-- The lower part vanishes at zero. -/
  lower_zero : ∀ z ∈ S, ∀ x ∈ K, B z x 0 = 0

/-- The pair `(u, P)` satisfies the system against the smooth test maps supported in `S`. -/
def IsCriticalOn (S : Set ℂ) (A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ)
    (B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ) (u : ℂ → E) (P : ℂ → ℂ →L[ℝ] E) : Prop :=
  ∀ ξ : ℂ → E, ContDiff ℝ ∞ ξ → HasCompactSupport ξ → tsupport ξ ⊆ S →
    ∫ z, (A z (u z) (P z) (fderiv ℝ ξ z) + B z (u z) (P z) (ξ z)) = 0

variable {S : Set ℂ} {K : Set E} {m c C : ℝ}
  {A : ℂ → E → (ℂ →L[ℝ] E) → (ℂ →L[ℝ] E) →L[ℝ] ℝ}
  {B : ℂ → E → (ℂ →L[ℝ] E) → E →L[ℝ] ℝ}

/-- The power `2 + m` splits. -/
theorem rpow_two_add {a : ℝ} (ha : 0 < a) (m : ℝ) : a ^ (2 + m) = a ^ m * a ^ 2 := by
  rw [Real.rpow_add ha, mul_comm, Real.rpow_two]

/-- Young's inequality for the exponents `(2 + m) / (1 + m)` and `2 + m`. -/
theorem rpow_mul_mul_le {a t s m : ℝ} (ha : 1 ≤ a) (ht : 0 ≤ t) (hs : 0 < s) (hm : 0 ≤ m) :
    a ^ m * a * t ≤ s * a ^ (2 + m) + s ^ (-(1 + m)) * t ^ (2 + m) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have h1 : a ^ m * a = a ^ (1 + m) := by rw [Real.rpow_add ha0, Real.rpow_one, mul_comm]
  rw [h1]
  rcases le_total t (s * a) with h | h
  · refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc a ^ (1 + m) * t ≤ a ^ (1 + m) * (s * a) := by gcongr
      _ = s * a ^ (2 + m) := by
        rw [show (2 : ℝ) + m = (1 + m) + 1 by ring, Real.rpow_add_one ha0.ne']; ring
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    have ht0 : 0 < t := lt_of_lt_of_le (by positivity) h
    calc a ^ (1 + m) * t ≤ (t / s) ^ (1 + m) * t := by
          gcongr
          rwa [le_div_iff₀ hs, mul_comm]
      _ = s ^ (-(1 + m)) * t ^ (2 + m) := by
        rw [show (2 : ℝ) + m = (1 + m) + 1 by ring, Real.rpow_add_one ht0.ne',
          Real.div_rpow ht hs.le, Real.rpow_neg hs.le]
        ring

namespace IsQuasilinear

/-- Smaller domains. -/
theorem mono (h : IsQuasilinear S K m c C A B) {S' : Set ℂ} {K' : Set E} (hS : S' ⊆ S)
    (hK : K' ⊆ K) : IsQuasilinear S' K' m c C A B :=
  { h with
    monotone := fun z hz x hx => h.monotone z (hS hz) x (hK hx)
    principal_le := fun z hz w hw x hx y hy =>
      h.principal_le z (hS hz) w (hS hw) x (hK hx) y (hK hy)
    lower_le := fun z hz w hw x hx y hy => h.lower_le z (hS hz) w (hS hw) x (hK hx) y (hK hy)
    principal_zero := fun z hz x hx => h.principal_zero z (hS hz) x (hK hx)
    lower_zero := fun z hz x hx => h.lower_zero z (hS hz) x (hK hx) }

/-- Translated coefficients. -/
theorem translate (h : IsQuasilinear S K m c C A B) (a : ℂ) :
    IsQuasilinear ((fun z => z + a) ⁻¹' S) K m c C (fun z => A (z + a)) (fun z => B (z + a)) :=
  { h with
    continuous_principal := h.continuous_principal.comp
      (f := fun q : ℂ × E × (ℂ →L[ℝ] E) => (q.1 + a, q.2)) (by fun_prop)
    continuous_lower := h.continuous_lower.comp
      (f := fun q : ℂ × E × (ℂ →L[ℝ] E) => (q.1 + a, q.2)) (by fun_prop)
    monotone := fun z hz => h.monotone (z + a) hz
    principal_le := fun z hz w hw x hx y hy P Q => by
      simpa using h.principal_le (z + a) hz (w + a) hw x hx y hy P Q
    lower_le := fun z hz w hw x hx y hy P Q => by
      simpa using h.lower_le (z + a) hz (w + a) hw x hx y hy P Q
    principal_zero := fun z hz => h.principal_zero (z + a) hz
    lower_zero := fun z hz => h.lower_zero (z + a) hz }

/-- The size of the principal part. -/
theorem norm_principal_le (h : IsQuasilinear S K m c C A B) {z : ℂ} (hz : z ∈ S) {x : E}
    (hx : x ∈ K) (P : ℂ →L[ℝ] E) : ‖A z x P‖ ≤ C * (1 + ‖P‖) ^ m * ‖P‖ := by
  simpa [h.principal_zero z hz x hx] using h.principal_le z hz z hz x hx x hx P 0

/-- The size of the lower part. -/
theorem norm_lower_le (h : IsQuasilinear S K m c C A B) {z : ℂ} (hz : z ∈ S) {x : E}
    (hx : x ∈ K) (P : ℂ →L[ℝ] E) : ‖B z x P‖ ≤ C * (1 + ‖P‖) ^ m * (1 + ‖P‖) * ‖P‖ := by
  simpa [h.lower_zero z hz x hx] using h.lower_le z hz z hz x hx x hx P 0

/-- The principal part of a measurable pair is measurable. -/
theorem aestronglyMeasurable_principal (h : IsQuasilinear S K m c C A B) {u : ℂ → E}
    (hu : Continuous u) {P Q : ℂ → ℂ →L[ℝ] E} (hP : AEStronglyMeasurable P volume)
    (hQ : AEStronglyMeasurable Q volume) :
    AEStronglyMeasurable (fun z => A z (u z) (P z) (Q z)) volume :=
  (h.continuous_principal.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (hu.aestronglyMeasurable.prodMk hP))
    |>.prodMk hQ |> isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable)

/-- The lower part of a measurable pair is measurable. -/
theorem aestronglyMeasurable_lower (h : IsQuasilinear S K m c C A B) {u : ℂ → E}
    (hu : Continuous u) {P : ℂ → ℂ →L[ℝ] E} (hP : AEStronglyMeasurable P volume) {ξ : ℂ → E}
    (hξ : Continuous ξ) : AEStronglyMeasurable (fun z => B z (u z) (P z) (ξ z)) volume :=
  (h.continuous_lower.comp_aestronglyMeasurable
    (continuous_id.aestronglyMeasurable.prodMk (hu.aestronglyMeasurable.prodMk hP))
    |>.prodMk hξ.aestronglyMeasurable |> isBoundedBilinearMap_apply.continuous.comp_aestronglyMeasurable)

end IsQuasilinear

variable {u : ℂ → E} {P : ℂ → ℂ →L[ℝ] E} {Lu : Set ℂ}

/-- Translated solutions. -/
theorem IsCriticalOn.translate (h : IsCriticalOn S A B u P) (a : ℂ) :
    IsCriticalOn ((fun z => z + a) ⁻¹' S) (fun z => A (z + a)) (fun z => B (z + a))
      (fun z => u (z + a)) (fun z => P (z + a)) := by
  intro ξ hξ hc hs
  have h1 := h (fun z => ξ (z - a)) (hξ.comp (contDiff_id.sub contDiff_const))
    (hc.comp_homeomorph (Homeomorph.subRight a))
    ((tsupport_comp_subset_preimage (g := ξ) (Homeomorph.subRight a).continuous).trans fun z hz => by
      simpa using hs hz)
  rw [← integral_add_right_eq_self _ a] at h1
  simpa [fderiv_comp_sub] using h1

/-- The weight of growth is integrable on compact sets. -/
theorem integrable_indicator_weight (hu : IsApproximable (2 + m) u P Lu) (hm : 0 ≤ m) {L : Set ℂ}
    (hL : IsCompact L) : Integrable (L.indicator fun z => (1 + ‖P z‖) ^ (2 + m)) := by
  refine (integrable_indicator_iff hL.measurableSet).2 ?_
  refine (((integrableOn_const (C := (1 : ℝ) ^ (2 + m)) hL.measure_lt_top.ne).add
    hu.integrable.integrableOn).const_mul (2 ^ (2 + m))).mono'
    ((Real.continuous_rpow_const (by positivity)).comp_aestronglyMeasurable
      (hu.measurable.norm.const_add 1).restrict) (.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  exact add_rpow_le_two_rpow zero_le_one (norm_nonneg _) (by positivity)

/-- The equation extends to approximable test maps, and its terms are integrable. -/
theorem IsCriticalOn.integral_eq_zero (h : IsCriticalOn S A B u P)
    (hq : IsQuasilinear S K m c C A B) (hu : IsApproximable (2 + m) u P Lu)
    (huK : ∀ z ∈ S, u z ∈ K) {ξ : ℂ → E} {ξ' : ℂ → ℂ →L[ℝ] E} {L : Set ℂ}
    (hξ : IsApproximable (2 + m) ξ ξ' L) (hLS : L ⊆ S) :
    Integrable (fun z => A z (u z) (P z) (ξ' z) + B z (u z) (P z) (ξ z)) ∧
      ∫ z, (A z (u z) (P z) (ξ' z) + B z (u z) (P z) (ξ z)) = 0 := by
  have hm := hq.growth_nonneg
  have hp : 0 < 2 + m := by linarith
  have hC := hq.nonneg
  set W := L.indicator fun z => (1 + ‖P z‖) ^ (2 + m)
  have hW : Integrable W := integrable_indicator_weight hu hm hξ.isCompact
  have hW0 : ∀ z, 0 ≤ W z := fun z => indicator_nonneg (fun _ _ => by positivity) z
  set T : (ℂ → E) → (ℂ → ℂ →L[ℝ] E) → ℂ → ℝ :=
    fun η η' z => A z (u z) (P z) (η' z) + B z (u z) (P z) (η z)
  -- the integrand is controlled by the test map
  have bound : ∀ {η : ℂ → E} {η' : ℂ → ℂ →L[ℝ] E}, (∀ z, z ∉ L → η z = 0) →
      (∀ᵐ z, z ∉ L → η' z = 0) → ∀ {s e : ℝ}, 0 < s → (∀ z, ‖η z‖ ≤ e) →
      ∀ᵐ z, ‖T η η' z‖ ≤ C * (s + e) * W z + C * s ^ (-(1 + m)) * ‖η' z‖ ^ (2 + m) := by
    intro η η' h0 h0' s e hs he
    filter_upwards [h0'] with z hz
    by_cases hzL : z ∈ L
    · set N := 1 + ‖P z‖
      have hN : 1 ≤ N := le_add_of_nonneg_right (norm_nonneg _)
      have hN0 : 0 ≤ N := zero_le_one.trans hN
      have hWz : W z = N ^ (2 + m) := indicator_of_mem hzL _
      have h1 : |A z (u z) (P z) (η' z)| ≤ C * (N ^ m * N * ‖η' z‖) := by
        refine ((A z (u z) (P z)).le_opNorm _).trans ?_
        refine (mul_le_mul_of_nonneg_right (hq.norm_principal_le (hLS hzL) (huK z (hLS hzL)) _)
          (norm_nonneg _)).trans ?_
        rw [mul_assoc, mul_assoc, mul_assoc]
        gcongr
        linarith [norm_nonneg (P z)]
      have h2 : |B z (u z) (P z) (η z)| ≤ C * (e * N ^ (2 + m)) := by
        refine ((B z (u z) (P z)).le_opNorm _).trans ?_
        refine (mul_le_mul (hq.norm_lower_le (hLS hzL) (huK z (hLS hzL)) _) (he z)
          (norm_nonneg _) (by positivity)).trans ?_
        rw [rpow_two_add (by linarith)]
        calc C * N ^ m * N * ‖P z‖ * e ≤ C * N ^ m * N * N * e := by
              gcongr
              · exact (norm_nonneg _).trans (he z)
              · linarith [norm_nonneg (P z)]
          _ = _ := by ring
      have h3 := rpow_mul_mul_le hN (norm_nonneg (η' z)) hs hm
      calc ‖T η η' z‖ ≤ C * (N ^ m * N * ‖η' z‖) + C * (e * N ^ (2 + m)) :=
            (norm_add_le _ _).trans (add_le_add h1 h2)
        _ ≤ C * (s * N ^ (2 + m) + s ^ (-(1 + m)) * ‖η' z‖ ^ (2 + m)) + C * (e * N ^ (2 + m)) := by
            gcongr
        _ = _ := by rw [hWz]; ring
    · have he0 : 0 ≤ e := (norm_nonneg _).trans (he z)
      have hWz : W z = 0 := indicator_of_notMem hzL _
      simp [T, h0 z hzL, hz hzL, hWz, Real.zero_rpow hp.ne']
  have int : ∀ {η : ℂ → E} {η' : ℂ → ℂ →L[ℝ] E}, IsApproximable (2 + m) η η' L →
      Integrable (T η η') := by
    intro η η' hη
    obtain ⟨e, he⟩ := hη.hasCompactSupport.exists_bound_of_continuous hη.continuous
    exact ((hW.const_mul _).add (hη.integrable.const_mul _)).mono'
      ((hq.aestronglyMeasurable_principal hu.continuous hu.measurable hη.measurable).add
        (hq.aestronglyMeasurable_lower hu.continuous hu.measurable hη.continuous))
      (bound (fun z => hη.eq_zero) (hη.ae_eq_zero hp) one_pos he)
  refine ⟨int hξ, ?_⟩
  obtain ⟨s, hs, hsL, hunif, hd⟩ := hξ.exists_seq
  have hsc := fun n => hξ.isCompact.of_isClosed_subset (isClosed_tsupport _) (hsL n)
  have happ : ∀ n, IsApproximable (2 + m) (s n) (fderiv ℝ (s n)) L := fun n =>
    (isApproximable_of_contDiff hp (hs n) (hsc n)).mono hξ.isCompact (hsL n)
  have hzero : ∀ n, ∫ z, T (s n) (fderiv ℝ (s n)) z = 0 := fun n =>
    h (s n) (hs n) (hsc n) ((hsL n).trans hLS)
  refine norm_le_zero_iff.1 (le_of_forall_pos_le_add fun e he => ?_)
  rw [zero_add]
  set I := ∫ z, W z
  have hI : 0 ≤ I := integral_nonneg hW0
  obtain ⟨t, ht, htI⟩ : ∃ t > 0, C * (t + t) * I ≤ e / 2 := by
    refine ⟨e / (4 * (C * I + 1)), by positivity, ?_⟩
    rw [← sub_nonneg]
    have : e / (4 * (C * I + 1)) * (4 * (C * I + 1)) = e := div_mul_cancel₀ _ (by positivity)
    nlinarith [div_pos he (show 0 < 4 * (C * I + 1) by positivity)]
  obtain ⟨n, hn1, hn2⟩ := ((Metric.tendstoUniformly_iff.1 hunif t ht).and
    ((hd.const_mul (C * t ^ (-(1 + m)))).eventually_le_const
      (show C * t ^ (-(1 + m)) * 0 < e / 2 by linarith))).exists
  have hb := bound (η := fun z => ξ z - s n z) (η' := fun z => ξ' z - fderiv ℝ (s n) z)
    (fun z hz => by simp [hξ.eq_zero hz, (happ n).eq_zero hz])
    (by filter_upwards [hξ.ae_eq_zero hp, (happ n).ae_eq_zero hp] with z a b hz
        simp [a hz, b hz])
    ht (fun z => by rw [← dist_eq_norm]; exact (hn1 z).le)
  have hdiff : (∫ z, T ξ ξ' z) =
      ∫ z, T (fun z => ξ z - s n z) (fun z => ξ' z - fderiv ℝ (s n) z) z := by
    rw [← sub_zero (∫ z, T ξ ξ' z), ← hzero n, ← integral_sub (int hξ) (int (happ n))]
    exact integral_congr_ae (.of_forall fun z => by simp [T]; ring)
  have hi := hξ.integrable_sub hp (hs n) (hsc n)
  have hi' : Integrable fun z => ‖ξ' z - fderiv ℝ (s n) z‖ ^ (2 + m) := by
    simpa only [norm_sub_rev] using hi
  show ‖∫ z, T ξ ξ' z‖ ≤ e
  rw [hdiff]
  refine (norm_integral_le_of_norm_le ((hW.const_mul _).add (hi'.const_mul _)) hb).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (hW.const_mul _) (hi'.const_mul _), integral_const_mul, integral_const_mul]
  simp only [norm_sub_rev (ξ' _)]
  linarith

end Riemannian.Width
