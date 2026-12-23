/-
The energy inequality of a quasilinear system along fields.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.RhsJet
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Synth
import Mathlib.Algebra.Order.Chebyshev

/-!
# The energy inequality

For a smooth periodic tuple `U` whose low derivatives are bounded by `R`, the right hand side of
the system satisfies `2 ⟨U, F(t, U)⟩_k ≤ C (1 + |U|_k²)` with `C` depending on `k`, `R` and the
bound of `t` alone. The top order terms contain a derivative along one of the fields, so the
dissipation absorbs them although the principal part may be degenerate.

* `Parabolic.QuasilinearSystem.integral_principal_eq`: integration by parts in the principal part.
* `Parabolic.QuasilinearSystem.IsAdmissible.exists_cross_le`: the first-order terms that it produces.
* `Parabolic.QuasilinearSystem.IsAdmissible.energy_le`: the inequality.
-/

open scoped ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- The divergence of a field. -/
def divergence (X : (Fin d → ℝ) → Fin d → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ p, pd p (fun y => X y p) x

/-- The divergence of a smooth field is continuous. -/
theorem continuous_divergence {X : (Fin d → ℝ) → Fin d → ℝ} (hX : ContDiff ℝ ∞ X) :
    Continuous (divergence X) :=
  continuous_finsetSum _ fun p _ =>
    (contDiff_pd ((contDiff_apply ℝ ℝ p).comp hX) p).continuous

namespace QuasilinearSystem

variable {S : QuasilinearSystem d m L}

/-- The principal part at the time `t` and the tuple `U` applied to a function. -/
def principal (S : QuasilinearSystem d m L) (t : ℝ) (U : Fin m → (Fin d → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  ∑ a, ∑ b, S.coeff t U a b x * alongFields (S.X a) (S.X b) w x

/-- The coefficient that integration by parts puts in front of `w X_b w`. -/
def crossCoeff (S : QuasilinearSystem d m L) (t : ℝ) (U : Fin m → (Fin d → ℝ) → ℝ) (a b : Fin L)
    (x : Fin d → ℝ) : ℝ :=
  alongField (S.X a) (S.coeff t U a b) x + divergence (S.X a) x * S.coeff t U a b x

/-- The integrand that replaces `-w · A X X w` after integration by parts. -/
def parts (S : QuasilinearSystem d m L) (t : ℝ) (U : Fin m → (Fin d → ℝ) → ℝ) (w : (Fin d → ℝ) → ℝ)
    (x : Fin d → ℝ) : ℝ :=
  (∑ a, ∑ b, S.coeff t U a b x * alongField (S.X a) w x * alongField (S.X b) w x) +
    ∑ a, ∑ b, S.crossCoeff t U a b x * (w x * alongField (S.X b) w x)

/-- The coefficients at a smooth tuple are smooth. -/
theorem IsAdmissible.contDiff_coeff (hS : S.IsAdmissible) (t : ℝ)
    {U : Fin m → (Fin d → ℝ) → ℝ} (hU : ∀ i, ContDiff ℝ ∞ (U i)) (a b : Fin L) :
    ContDiff ℝ ∞ (S.coeff t U a b) :=
  (hS.contDiff_A a b).comp (f := fun y : Fin d → ℝ => (t, y, fun q => U q y))
    (contDiff_const.prodMk (contDiff_id.prodMk (contDiff_pi.2 fun q => hU q)))

/-- The coefficients at a periodic tuple are periodic. -/
theorem IsAdmissible.periodic_coeff (hS : S.IsAdmissible) (t : ℝ)
    {U : Fin m → (Fin d → ℝ) → ℝ} (hUp : ∀ i, IsPeriodic (U i)) (a b : Fin L) :
    IsPeriodic (S.coeff t U a b) := fun x p => by
  simp only [coeff, hS.periodic_A]
  rw [show (fun j => U j (x + Pi.single p 1)) = fun j => U j x from funext fun j => hUp j x p]

/-- Continuity of the integrand of `parts`. -/
theorem IsAdmissible.continuous_parts (hS : S.IsAdmissible) (t : ℝ)
    {U : Fin m → (Fin d → ℝ) → ℝ} (hU : ∀ i, ContDiff ℝ ∞ (U i)) {w : (Fin d → ℝ) → ℝ}
    (hw : ContDiff ℝ ∞ w) : Continuous (S.parts t U w) := by
  have hX : ∀ a, Continuous (alongField (S.X a) w) := fun a =>
    (contDiff_alongField (hS.contDiff_X a) hw).continuous
  have hc : ∀ a b, Continuous (S.crossCoeff t U a b) := fun a b =>
    (contDiff_alongField (hS.contDiff_X a) (hS.contDiff_coeff t hU a b)).continuous.add
      ((continuous_divergence (hS.contDiff_X a)).mul (hS.contDiff_coeff t hU a b).continuous)
  exact (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      ((hS.contDiff_coeff t hU a b).continuous.mul (hX a)).mul (hX b)).add
    (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
      (hc a b).mul (hw.continuous.mul (hX b)))

/-- Continuity of the principal part. -/
theorem IsAdmissible.continuous_principal (hS : S.IsAdmissible) (t : ℝ)
    {U : Fin m → (Fin d → ℝ) → ℝ} (hU : ∀ i, ContDiff ℝ ∞ (U i)) {w : (Fin d → ℝ) → ℝ}
    (hw : ContDiff ℝ ∞ w) : Continuous (S.principal t U w) :=
  continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
    (hS.contDiff_coeff t hU a b).continuous.mul
      (contDiff_alongField (hS.contDiff_X a)
        (contDiff_alongField (hS.contDiff_X b) hw)).continuous

/-- Integration by parts in the principal part. -/
theorem IsAdmissible.integral_principal_eq (hS : S.IsAdmissible) (t : ℝ)
    {U : Fin m → (Fin d → ℝ) → ℝ} (hU : ∀ i, ContDiff ℝ ∞ (U i)) (hUp : ∀ i, IsPeriodic (U i))
    {w : (Fin d → ℝ) → ℝ} (hw : ContDiff ℝ ∞ w) (hwp : IsPeriodic w) :
    ∫ x in cube d, w x * S.principal t U w x = -∫ x in cube d, S.parts t U w x := by
  have hXw : ∀ a, ContDiff ℝ ∞ (alongField (S.X a) w) := fun a =>
    contDiff_alongField (hS.contDiff_X a) hw
  have hc : ∀ a b, ContDiff ℝ ∞ (w * S.coeff t U a b) := fun a b =>
    hw.mul (hS.contDiff_coeff t hU a b)
  have e1 : ∀ x, w x * S.principal t U w x = ∑ a, ∑ b,
      (w * S.coeff t U a b) x * alongFields (S.X a) (S.X b) w x := fun x => by
    simp only [principal, Finset.mul_sum, Pi.mul_apply, mul_assoc]
  have e2 : ∀ x, S.parts t U w x = ∑ a, ∑ b,
      (alongField (S.X a) (w * S.coeff t U a b) x +
        divergence (S.X a) x * (w * S.coeff t U a b) x) * alongField (S.X b) w x := fun x => by
    simp only [parts, crossCoeff, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    rw [alongField_mul _ hw (hS.contDiff_coeff t hU a b)]
    simp only [Pi.add_apply, Pi.mul_apply]
    ring
  have i1 : ∀ a b, Integrable (fun x => (w * S.coeff t U a b) x *
      alongFields (S.X a) (S.X b) w x) (volume.restrict (cube d)) := fun a b =>
    integrableOn_cube ((hc a b).continuous.mul
      (contDiff_alongField (hS.contDiff_X a) (hXw b)).continuous)
  have i2 : ∀ a b, Integrable (fun x => (alongField (S.X a) (w * S.coeff t U a b) x +
      divergence (S.X a) x * (w * S.coeff t U a b) x) * alongField (S.X b) w x)
        (volume.restrict (cube d)) := fun a b =>
    integrableOn_cube (((contDiff_alongField (hS.contDiff_X a) (hc a b)).continuous.add
      ((continuous_divergence (hS.contDiff_X a)).mul (hc a b).continuous)).mul
        (hXw b).continuous)
  simp only [e1, e2]
  rw [integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i1 a b,
    integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => i2 a b,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum _ fun b _ => i1 a b, integral_finsetSum _ fun b _ => i2 a b,
    ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => integral_mul_alongField (hS.contDiff_X a)
    (hS.periodic_X a) (hXw b) (hc a b) (hwp.alongField (hS.periodic_X b))
    (hwp.mul (hS.periodic_coeff t hUp a b))

/-- The terms `w X_b w` of integration by parts have bounded coefficients. -/
theorem IsAdmissible.exists_cross_le (hS : S.IsAdmissible) (R τ : ℝ) :
    ∃ Q, 0 ≤ Q ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (U i)) → ∀ x ∈ cube d, jetTuple 2 U x ≤ R →
        ∀ a b, |S.crossCoeff t U a b x| ≤ Q := by
  obtain ⟨CL, hCL, hL⟩ := exists_jet_coeff_lower_le hS (k := 1) (j := 1) (by norm_num) R τ
  have hc : Continuous fun x => fun a => |divergence (S.X a) x| + ∑ p, |S.X a x p| :=
    continuous_pi fun a => (continuous_divergence (hS.contDiff_X a)).abs.add
      (continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp (hS.contDiff_X a).continuous).abs)
  obtain ⟨CX, hCX⟩ := isCompact_cube.exists_bound_of_continuousOn (s := cube d) hc.continuousOn
  refine ⟨max CX 0 * CL, by positivity, fun t ht U hU x hx hR a b => ?_⟩
  obtain ⟨-, -, hlo⟩ := hL t ht U hU x hR
  have h1 : |divergence (S.X a) x| + ∑ p, |S.X a x p| ≤ max CX 0 :=
    ((le_abs_self _).trans ((norm_le_pi_norm _ a).trans (hCX x hx))).trans (le_max_left _ _)
  have hj : ∀ p, |pd p (S.coeff t U a b) x| ≤ CL := fun p =>
    (abs_pdl_le_jet (k := 1) (l := [p]) (by simp) (S.coeff t U a b) x).trans
      (hlo a b)
  have h0 : |S.coeff t U a b x| ≤ CL :=
    (abs_le_jet 1 (S.coeff t U a b) x).trans
      (hlo a b)
  have h2 : |alongField (S.X a) (S.coeff t U a b) x| ≤ (∑ p, |S.X a x p|) * CL := by
    rw [alongField_eq_sum, Finset.sum_apply, Finset.sum_mul]
    simp only [Pi.mul_apply]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun p _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hj p) (abs_nonneg _)
  calc |S.crossCoeff t U a b x| ≤ (∑ p, |S.X a x p|) * CL + |divergence (S.X a) x| * CL := by
        refine (abs_add_le _ _).trans (add_le_add h2 ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left h0 (abs_nonneg _)
    _ ≤ max CX 0 * CL := by
        rw [← add_mul, add_comm]
        exact mul_le_mul_of_nonneg_right h1 hCL

/-- The square of a finite sum is at most the number of terms times the sum of the squares. -/
theorem sq_sum_le_mul {N : ℕ} (f : Fin N → ℝ) : (∑ i, f i) ^ 2 ≤ N * ∑ i, f i ^ 2 := by
  simpa using sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := f)

/-- The pointwise inequality behind the energy estimate: the quadratic form absorbs the cross
terms and a multiple of the dissipation jet absorbs the remainder. -/
theorem cross_le {N : ℕ} {c CP Q δ : ℝ} (hc : 0 < c) (hCP : 0 ≤ CP) (hδ : 0 < δ)
    {quad cross w r D G : ℝ} {v : Fin N → ℝ} (hquad : c * ∑ a, v a ^ 2 ≤ quad)
    (hcross : |cross| ≤ N * Q * (|w| * ∑ a, |v a|)) (hw : |w| ≤ D)
    (hr : |r| ≤ CP * (1 + D + G)) :
    -(quad + cross) + w * r ≤ -(c / 2) * ∑ a, v a ^ 2 + (δ * G ^ 2 +
      (N ^ 3 * Q ^ 2 / (2 * c) + 2 * CP + CP ^ 2 / (4 * δ)) * (1 + D ^ 2)) := by
  set s := ∑ a, |v a| with hs
  have hD : 0 ≤ D := (abs_nonneg _).trans hw
  have hs2 : s ^ 2 ≤ N * ∑ a, v a ^ 2 := (sq_sum_le_mul _).trans (le_of_eq (by simp [sq_abs]))
  have hsn : 0 ≤ s := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have k1 : N * Q * (|w| * s) ≤ c / 2 * ∑ a, v a ^ 2 + N ^ 3 * Q ^ 2 / (2 * c) * D ^ 2 := by
    rcases Nat.eq_zero_or_pos N with h | h
    · subst h; simp
    have hN : (0 : ℝ) < N := Nat.cast_pos.2 h
    have key : N * Q * (|w| * s) ≤ c / 2 * (s ^ 2 / N) + N ^ 3 * Q ^ 2 / (2 * c) * |w| ^ 2 := by
      have e : c / 2 * (s ^ 2 / N) + N ^ 3 * Q ^ 2 / (2 * c) * |w| ^ 2 - N * Q * (|w| * s) =
          (c * s - N ^ 2 * Q * |w|) ^ 2 / (2 * c * N) := by
        field_simp
        ring
      rw [← sub_nonneg, e]
      positivity
    refine key.trans (add_le_add (mul_le_mul_of_nonneg_left ?_ (by positivity))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hw 2) (by positivity)))
    rw [div_le_iff₀ hN]
    linarith
  have k2 : w * r ≤ D * (CP * (1 + D + G)) := (le_abs_self _).trans (by
    rw [abs_mul]
    exact mul_le_mul hw hr (abs_nonneg _) hD)
  have k3 : CP * D * G ≤ δ * G ^ 2 + CP ^ 2 / (4 * δ) * D ^ 2 := by
    have e : δ * G ^ 2 + CP ^ 2 / (4 * δ) * D ^ 2 - CP * D * G =
        (2 * δ * G - CP * D) ^ 2 / (4 * δ) := by
      field_simp
      ring
    rw [← sub_nonneg, e]
    positivity
  have k4 : D * (CP * (1 + D)) ≤ 2 * CP * (1 + D ^ 2) := by
    nlinarith [mul_nonneg hCP (sq_nonneg (D - 1)), mul_nonneg hCP (sq_nonneg D)]
  have k5 := neg_abs_le cross
  have n1 : 0 ≤ N ^ 3 * Q ^ 2 / (2 * c) := by positivity
  have n2 : 0 ≤ CP ^ 2 / (4 * δ) := by positivity
  nlinarith

/-- The integral of the square of the dissipation jet of a tuple. -/
theorem exists_integral_fieldJetTuple_sq_le (hS : S.IsAdmissible) (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ U : Fin m → (Fin d → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (U i)) →
      ∫ x in cube d, fieldJetTuple S.X k U x ^ 2 ≤ C * ∑ q, fieldSob S.X k (U q) := by
  obtain ⟨CF, hCF, hF⟩ := exists_integral_sq_fieldJet_le hS.contDiff_X k
  refine ⟨m * CF, by positivity, fun U hU => ?_⟩
  have iq : ∀ q, Integrable (fun x => fieldJet S.X k (U q) x ^ 2)
      (volume.restrict (cube d)) := fun q =>
    integrableOn_cube ((continuous_fieldJet hS.contDiff_X k (hU q)).pow 2)
  calc ∫ x in cube d, fieldJetTuple S.X k U x ^ 2
      ≤ ∫ x in cube d, (m : ℝ) * ∑ q, fieldJet S.X k (U q) x ^ 2 :=
        integral_mono (integrableOn_cube ((continuous_finsetSum _ fun q _ =>
            continuous_fieldJet hS.contDiff_X k (hU q)).pow 2))
          ((integrable_finsetSum _ fun q _ => iq q).const_mul _) fun x => sq_sum_le_mul _
    _ = m * ∑ q, ∫ x in cube d, fieldJet S.X k (U q) x ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun q _ => iq q]
    _ ≤ m * ∑ q, CF * fieldSob S.X k (U q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hF _ (hU q)) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.mul_sum, mul_assoc]

/-- The integral of the square of the jet of a tuple. -/
theorem exists_integral_jetTuple_sq_le (k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ U : Fin m → (Fin d → ℝ) → ℝ, (∀ i, ContDiff ℝ ∞ (U i)) →
      ∫ x in cube d, jetTuple k U x ^ 2 ≤ C * sobTuple k U := by
  obtain ⟨CJ, hCJ, hJ⟩ := exists_integral_sq_jet_le d k
  refine ⟨m * CJ, by positivity, fun U hU => ?_⟩
  have iq : ∀ q, Integrable (fun x => jet k (U q) x ^ 2) (volume.restrict (cube d)) :=
    fun q => integrableOn_cube ((continuous_jet k (hU q)).pow 2)
  calc ∫ x in cube d, jetTuple k U x ^ 2
      ≤ ∫ x in cube d, (m : ℝ) * ∑ q, jet k (U q) x ^ 2 :=
        integral_mono (integrableOn_cube ((continuous_finsetSum _ fun q _ =>
            continuous_jet k (hU q)).pow 2))
          ((integrable_finsetSum _ fun q _ => iq q).const_mul _) fun x => sq_sum_le_mul _
    _ = m * ∑ q, ∫ x in cube d, jet k (U q) x ^ 2 := by
        rw [integral_const_mul, integral_finsetSum _ fun q _ => iq q]
    _ ≤ m * ∑ q, CJ * sob k (U q) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hJ _ (hU q)) (Nat.cast_nonneg _)
    _ = _ := by rw [sobTuple, ← Finset.mul_sum, mul_assoc]

/-- The estimate for one derivative of one component. -/
theorem IsAdmissible.exists_pdl_energy_le (hS : S.IsAdmissible) (k : ℕ) (R τ : ℝ) :
    ∃ c > 0, ∀ ε > 0, ∃ B, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (U i)) → (∀ i, IsPeriodic (U i)) →
      (∀ x ∈ cube d, jetTuple (k / 2 + 3) U x ≤ R) → ∀ i, ∀ l : List (Fin d), l.length ≤ k →
        ∫ x in cube d, pdl l (U i) x * pdl l (S.rhs t U i) x ≤
          -c * ∑ a, (∫ x in cube d, alongField (S.X a) (pdl l (U i)) x ^ 2) +
            (B * (1 + sobTuple k U) + ε * ∑ q, fieldSob S.X k (U q)) := by
  set j := k / 2 with hj
  have hkj : k ≤ 2 * j + 1 := by omega
  obtain ⟨c, hc, hco⟩ := hS.exists_coercive τ R
  obtain ⟨CP, hCP, hP⟩ := exists_abs_pdl_rhs_sub_le hS hkj R τ
  obtain ⟨Q, hQ, hQb⟩ := hS.exists_cross_le R τ
  obtain ⟨CJ, hCJ, hJ⟩ := exists_integral_jetTuple_sq_le (d := d) (m := m) k
  obtain ⟨CF, hCF, hF⟩ := exists_integral_fieldJetTuple_sq_le hS k
  refine ⟨c / 2, by positivity, fun ε hε => ?_⟩
  set δ := ε / (CF + 1) with hδdef
  have hδ : 0 < δ := by positivity
  set E := L ^ 3 * Q ^ 2 / (2 * c) + 2 * CP + CP ^ 2 / (4 * δ) with hE
  have hEnn : 0 ≤ E := by positivity
  set V := volume.real (cube d) with hV
  have hVnn : 0 ≤ V := measureReal_nonneg
  refine ⟨E * (V + CJ), by positivity, fun t ht U hU hUp hR i l hl => ?_⟩
  have hws : ContDiff ℝ ∞ (pdl l (U i)) := contDiff_pdl (hU i) l
  set w := pdl l (U i) with hw
  have hpt : ∀ x ∈ cube d,
      -S.parts t U w x + w x * (pdl l (S.rhs t U i) x - S.principal t U w x) ≤
        -(c / 2) * ∑ a, alongField (S.X a) w x ^ 2 +
          (δ * fieldJetTuple S.X k U x ^ 2 + E * (1 + jetTuple k U x ^ 2)) := by
    intro x hx
    have hlow : jetTuple 2 U x ≤ R := (jetTuple_mono (by omega) U x).trans (hR x hx)
    refine cross_le (cross := ∑ a, ∑ b, S.crossCoeff t U a b x * (w x * alongField (S.X b) w x))
      (v := fun a => alongField (S.X a) w x) hc hCP hδ
      (hco t ht x _ ((norm_le_jetTuple 2 U x).trans hlow) _) ?_
      ((abs_pdl_le_jet hl (U i) x).trans (jet_le_jetTuple k U i x))
      (hP t ht U hU x ((jetTuple_mono (by omega) U x).trans (hR x hx)) i l hl)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _
      (Q * (|w x| * ∑ b, |alongField (S.X b) w x|)) fun a _ => ?_).trans
        (le_of_eq (by simp; ring)))
    rw [Finset.mul_sum, Finset.mul_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hQb t ht U hU x hx hlow a b) (by positivity)
  have hparts := hS.integral_principal_eq t hU hUp hws ((hUp i).pdl l)
  have iP : Integrable (fun x => w x * S.principal t U w x) (volume.restrict (cube d)) :=
    integrableOn_cube (hws.continuous.mul (hS.continuous_principal t hU hws))
  have iR : Integrable (fun x => w x * (pdl l (S.rhs t U i) x - S.principal t U w x))
      (volume.restrict (cube d)) :=
    integrableOn_cube (hws.continuous.mul
      ((contDiff_pdl (contDiff_rhs hS t hU i) l).continuous.sub
        (hS.continuous_principal t hU hws)))
  have ig : Integrable (fun x => -S.parts t U w x) (volume.restrict (cube d)) :=
    integrableOn_cube (hS.continuous_parts t hU hws).neg
  have e0 : ∫ x in cube d, w x * pdl l (S.rhs t U i) x =
      ∫ x in cube d, (-S.parts t U w x +
        w x * (pdl l (S.rhs t U i) x - S.principal t U w x)) := by
    rw [integral_add ig iR, integral_neg, ← hparts, ← integral_add iP iR]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by ring)
  have iX : ∀ a, Integrable (fun x => alongField (S.X a) w x ^ 2)
      (volume.restrict (cube d)) := fun a =>
    integrableOn_cube ((contDiff_alongField (hS.contDiff_X a) hws).continuous.pow 2)
  have hjc : Continuous fun x => jetTuple k U x :=
    continuous_finsetSum _ fun q _ => continuous_jet k (hU q)
  have iJ : Integrable (fun x => jetTuple k U x ^ 2) (volume.restrict (cube d)) :=
    integrableOn_cube (hjc.pow 2)
  have iC : Integrable (fun _ : Fin d → ℝ => (1 : ℝ)) (volume.restrict (cube d)) :=
    integrableOn_cube continuous_const
  have iD : Integrable (fun x => E * (1 + jetTuple k U x ^ 2)) (volume.restrict (cube d)) :=
    (iC.add iJ).const_mul _
  have iG : Integrable (fun x => δ * fieldJetTuple S.X k U x ^ 2)
      (volume.restrict (cube d)) :=
    (integrableOn_cube ((continuous_finsetSum _ fun q _ =>
      continuous_fieldJet hS.contDiff_X k (hU q)).pow 2)).const_mul _
  rw [e0]
  refine (setIntegral_mono_on (ig.add iR)
    (((integrable_finsetSum _ fun a _ => iX a).const_mul _).add (iG.add iD))
    isCompact_cube.measurableSet hpt).trans ?_
  rw [integral_add' ((integrable_finsetSum _ fun a _ => iX a).const_mul _) (iG.add iD),
    integral_add' iG iD, integral_const_mul, integral_finsetSum _ fun a _ => iX a,
    integral_const_mul, integral_const_mul, integral_add iC iJ, setIntegral_const, smul_eq_mul,
    mul_one]
  refine add_le_add le_rfl ?_
  rw [add_comm]
  refine add_le_add ?_ ?_
  · have hs0 : 0 ≤ sobTuple k U := Finset.sum_nonneg fun q _ => sob_nonneg _ _
    calc E * (V + ∫ x in cube d, jetTuple k U x ^ 2) ≤ E * (V + CJ * sobTuple k U) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl (hJ U hU)) hEnn
      _ ≤ E * (V + CJ) * (1 + sobTuple k U) := by
          nlinarith [mul_nonneg hEnn (mul_nonneg hVnn hs0), mul_nonneg hEnn hCJ]
  · refine (mul_le_mul_of_nonneg_left (hF U hU) hδ.le).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_
      (Finset.sum_nonneg fun q _ => fieldSob_nonneg _ _ _)
    rw [hδdef, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith

/-- **The energy inequality.** With derivatives up to order `k / 2 + 3` bounded on the cube the
inner product of order `k` of a tuple with the right hand side grows at most linearly in the
energy. -/
theorem IsAdmissible.energy_le (hS : S.IsAdmissible) (k : ℕ) (R τ : ℝ) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) τ, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, ContDiff ℝ ∞ (U i)) → (∀ i, IsPeriodic (U i)) →
      (∀ x ∈ cube d, jetTuple (k / 2 + 3) U x ≤ R) →
        2 * ∑ i, ip k (U i) (S.rhs t U i) ≤ C * (1 + sobTuple k U) := by
  obtain ⟨c, hc, h⟩ := hS.exists_pdl_energy_le k R τ
  set W : ℝ := (wordCount d k : ℝ) with hW
  have hWnn : 0 ≤ W := Nat.cast_nonneg _
  obtain ⟨B, hB, h⟩ := h (c / (m * W + 1)) (by positivity)
  refine ⟨2 * (m * W * B), by positivity, fun t ht U hU hUp hR => ?_⟩
  set Fs := ∑ q, fieldSob S.X k (U q) with hFs
  have h1 : ∀ i, ip k (U i) (S.rhs t U i) ≤ -c * fieldSob S.X k (U i) +
      W * (B * (1 + sobTuple k U) + c / (m * W + 1) * Fs) := fun i =>
    ip_le_of_forall S.X k _ _ fun l hl => h t ht U hU hUp hR i l hl
  have hsum : ∑ i, ip k (U i) (S.rhs t U i) ≤
      -c * Fs + m * (W * (B * (1 + sobTuple k U) + c / (m * W + 1) * Fs)) := by
    refine (Finset.sum_le_sum fun i _ => h1 i).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hFs]
  have hF0 : 0 ≤ Fs := Finset.sum_nonneg fun q _ => fieldSob_nonneg _ _ _
  have hmW : m * W * (c / (m * W + 1)) ≤ c := by
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  nlinarith [mul_le_mul_of_nonneg_right hmW hF0]

end QuasilinearSystem

end Parabolic
