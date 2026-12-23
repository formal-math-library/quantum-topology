/-
The derivative of the gradient is bounded in every mean power.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial
import Canon.Lemmas.TopologicalTheories.InstantonClosed.SmallTrivial.Basic
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Trajectory.VelocityMeanValue
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Bounds in all mean powers

A linear map of forms bounded in square mean and for the supremum is bounded in every higher mean
power, with constant the power of one constant.  The form is cut at the heights `U 4⁻ⁱ`: the part
below a height has an image below a multiple of the height, and the image of the part above is
controlled in square mean.  The derivative of the gradient is such a map.

## Main results

* `FarTopology.InstantonClosed.integral_density_pow_le`: the interpolation.
* `FarTopology.InstantonClosed.exists_integral_gradientDeriv_pow_le`: the derivative of the
  gradient.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set MeasureTheory Manifold

noncomputable section

namespace FarTopology.InstantonClosed

open InstantonFloer.Closed

/-- A geometric sum of the powers below a height. -/
theorem sum_ite_geometric_le {p : ℕ} (hp : 1 ≤ p) {X : ℝ} (hX : 0 ≤ X) (n : ℕ) :
    ∀ U : ℝ, 0 ≤ U →
      ∑ i ∈ Finset.range n, (if U / 4 ^ i < X then (U / 4 ^ i) ^ p else 0) ≤ 2 * min U X ^ p := by
  induction n with
  | zero =>
    intro U hU
    have : 0 ≤ min U X := le_min hU hX
    simp only [Finset.range_zero, Finset.sum_empty]
    positivity
  | succ n ih =>
    intro U hU
    rw [Finset.sum_range_succ']
    have h := ih (U / 4) (by positivity)
    simp only [div_div, ← pow_succ'] at h
    simp only [pow_zero, div_one]
    have hmin : 0 ≤ min (U / 4) X := le_min (by positivity) hX
    split_ifs with hUX
    · rw [min_eq_left hUX.le]
      have h1 : min (U / 4) X ^ p ≤ (U / 4) ^ p := pow_le_pow_left₀ hmin (min_le_left _ _) p
      have h2 : (U / 4) ^ p ≤ U ^ p / 4 := by
        rw [div_pow]
        exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (le_self_pow₀ (by norm_num)
          (by omega))
      linarith [pow_nonneg hU p]
    · rw [min_eq_right (not_lt.1 hUX), add_zero]
      linarith [pow_le_pow_left₀ hmin (min_le_right (U / 4) X) p]

/-- A power is at most the sum of the heights below which it lies. -/
theorem pow_le_add_sum_ite {r : ℕ → ℝ} (hr : ∀ i, 0 ≤ r i) {y : ℝ} (hy : 0 ≤ y) (h0 : y ≤ r 0)
    (q n : ℕ) :
    y ^ q ≤ r n ^ q + ∑ i ∈ Finset.range n, (if r (i + 1) < y then r i ^ q else 0) := by
  induction n with
  | zero => simpa using pow_le_pow_left₀ hy h0 q
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rcases lt_or_ge (r (n + 1)) y with h | h
    · rw [if_pos h]
      linarith [pow_nonneg (hr (n + 1)) q]
    · refine (pow_le_pow_left₀ hy h q).trans (le_add_of_nonneg_right (add_nonneg
        (Finset.sum_nonneg fun i _ => ?_) ?_))
      all_goals split_ifs with h'
      all_goals first | exact pow_nonneg (hr _) q | exact le_rfl

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}
  [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M]

omit [IsManifold (𝓡 3) ∞ M] [MeasurableSpace M] [BorelSpace M] [T2Space M] [CompactSpace M] in
/-- The squared norm of a form is continuous. -/
theorem continuous_velocityDensity {b : Form M} (hb : IsConnection b) :
    Continuous (velocityDensity b) :=
  continuous_finsetSum _ fun a _ => (hb a).1.continuous.norm.pow 2

omit [T2Space M] in
/-- **Interpolation between the mean square and the supremum.** -/
theorem integral_density_pow_le {T : Form M → Form M} {L K : ℝ} (hL : 0 ≤ L)
    (hT : ∀ b, IsConnection b → IsConnection (T b))
    (hadd : ∀ b c, IsConnection b → IsConnection c → T (b + c) = T b + T c)
    (h2 : ∀ b, IsConnection b → ∫ x, velocityDensity (T b) x ∂frameVolume e.toFun ≤
      L * ∫ x, velocityDensity b x ∂frameVolume e.toFun)
    (hsup : ∀ b (R : ℝ), IsConnection b → 0 ≤ R → (∀ a x, ‖b a x‖ ≤ R) →
      ∀ a x, ‖T b a x‖ ≤ K * R)
    {b : Form M} (hb : IsConnection b) {q : ℕ} (hq : 1 ≤ q) :
    ∫ x, velocityDensity (T b) x ^ q ∂frameVolume e.toFun ≤
      (512 * (3 * K ^ 2 + L + 1)) ^ q * ∫ x, velocityDensity b x ^ q ∂frameVolume e.toFun := by
  have := isLocallyFiniteMeasure_frameVolume e.isFrame
  set ν := frameVolume e.toFun
  set G := 3 * K ^ 2 + L + 1 with hG
  have hG0 : 0 < G := by positivity
  have hu : ∀ (c : Form M) x, 0 ≤ velocityDensity c x := fun c x =>
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  rcases hq.eq_or_lt with rfl | hq2
  · simp only [pow_one]
    refine (h2 b hb).trans (mul_le_mul_of_nonneg_right ?_ (integral_nonneg (hu b)))
    nlinarith [sq_nonneg K]
  have hi : ∀ {g : M → ℝ}, Continuous g → Integrable g ν := fun hg =>
    integrable_of_continuous e.isFrame hg
  set u := velocityDensity b
  set W := velocityDensity (T b)
  have huc : Continuous u := continuous_velocityDensity hb
  have hWc : Continuous W := continuous_velocityDensity (hT b hb)
  obtain ⟨U, hU0, hUle⟩ : ∃ U, 0 < U ∧ ∀ x, u x ≤ U := by
    obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn huc.continuousOn
    exact ⟨|C| + 1, by positivity, fun x => by
      linarith [(Real.le_norm_self (u x)).trans (hC x trivial), le_abs_self C]⟩
  have hlow : ∀ (c : Form M) (R : ℝ), IsConnection c → 0 ≤ R → (∀ x, velocityDensity c x ≤ R) →
      ∀ x, velocityDensity (T c) x ≤ G * R := fun c R hc hR h x => by
    have hc' : ∀ a y, ‖c a y‖ ≤ √R := fun a y => Real.le_sqrt_of_sq_le
      ((Finset.single_le_sum (f := fun a => ‖c a y‖ ^ 2) (fun _ _ => sq_nonneg _)
        (Finset.mem_univ a)).trans (h y))
    have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
      pow_le_pow_left₀ (norm_nonneg _) (hsup c √R hc (Real.sqrt_nonneg R) hc' a x) 2
    simp only [mul_pow, Real.sq_sqrt hR, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat] at hs
    exact hs.trans (by nlinarith [mul_nonneg hL hR])
  -- the weak estimate at a height
  have hweak : ∀ r, 0 < r →
      r * ν.real {x | 4 * G * r < W x} ≤ ∫ x in {x | r / 4 < u x}, u x ∂ν := by
    intro r hr
    set ψ := fun x => Real.smoothTransition (2 - 4 * (u x / r))
    have hψ : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ ψ := by
      have hus : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ u := by
        simp only [u]
        unfold velocityDensity
        exact ContMDiff.sum fun a _ => (contDiff_norm_sq ℝ).comp_contMDiff (hb a).1
      have hg : ContDiff ℝ ∞ fun v : ℝ => Real.smoothTransition (2 - 4 * (v / r)) :=
        Real.smoothTransition.contDiff.comp
          (contDiff_const.sub (contDiff_const.mul (contDiff_id.div_const r)))
      exact hg.comp_contMDiff hus
    set c : Form M := fun a x => ψ x • b a x
    set d : Form M := fun a x => (1 - ψ x) • b a x
    have hψ0 : ∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1 := fun x =>
      ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
    have hc : IsConnection c := fun a => ⟨hψ.smul (hb a).1, fun x => by simp [c, (hb a).2 x]⟩
    have hd : IsConnection d := fun a =>
      ⟨(contMDiff_const.sub hψ).smul (hb a).1, fun x => by simp [d, (hb a).2 x]⟩
    have hcd : b = c + d := by
      funext a x
      simp [c, d, ← add_smul]
    have hdens : ∀ (f : M → ℝ) x,
        velocityDensity (fun a y => f y • b a y) x = f x ^ 2 * u x := fun f x => by
      simp [velocityDensity, u, norm_smul, mul_pow, Finset.mul_sum]
    have hcle : ∀ x, velocityDensity c x ≤ r := fun x => by
      rw [hdens ψ]
      rcases le_or_gt (r / 2) (u x) with h | h
      · have : ψ x = 0 := Real.smoothTransition.zero_of_nonpos (by
          have h' : 1 / 2 ≤ u x / r := (le_div_iff₀ hr).2 (by linarith)
          linarith)
        rw [this]
        linarith [hr.le]
      · exact (mul_le_of_le_one_left (hu b x) (pow_le_one₀ (hψ0 x).1 (hψ0 x).2)).trans
          (by linarith)
    have hdle : ∀ x, velocityDensity d x ≤ {x | r / 4 < u x}.indicator u x := fun x => by
      rw [hdens fun y => 1 - ψ y]
      by_cases hx : r / 4 < u x
      · rw [indicator_of_mem (show x ∈ {y | r / 4 < u y} from hx)]
        exact mul_le_of_le_one_left (hu b x)
          (pow_le_one₀ (by linarith [(hψ0 x).2]) (by linarith [(hψ0 x).1]))
      · rw [indicator_of_notMem (show x ∉ {y | r / 4 < u y} from hx),
          show ψ x = 1 from Real.smoothTransition.one_of_one_le (by
          have h' : u x / r ≤ 1 / 4 := (div_le_iff₀ hr).2 (by linarith [not_lt.1 hx])
          linarith)]
        simp
    have hsum : ∀ x, W x ≤ 2 * velocityDensity (T c) x + 2 * velocityDensity (T d) x := fun x => by
      simp only [W, velocityDensity, hcd, hadd c d hc hd, Pi.add_apply, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun a _ => by
        nlinarith [norm_add_le (T c a x) (T d a x), norm_nonneg (T c a x + T d a x),
          sq_nonneg (‖T c a x‖ - ‖T d a x‖)]
    have hsub : {x | 4 * G * r < W x} ⊆ {x | G * r ≤ velocityDensity (T d) x} := fun x hx => by
      have : 4 * G * r < W x := hx
      show G * r ≤ velocityDensity (T d) x
      linarith [hlow c r hc hr.le hcle x, hsum x]
    have hdc : Continuous (velocityDensity (T d)) := continuous_velocityDensity (hT d hd)
    have hmark := mul_meas_ge_le_integral_of_nonneg (μ := ν) (ae_of_all _ (hu (T d))) (hi hdc)
      (G * r)
    have hfin : ν {x | G * r ≤ velocityDensity (T d) x} ≠ ⊤ :=
      ((measure_mono (subset_univ _)).trans_lt (isCompact_univ (X := M)).measure_lt_top).ne
    have hm := mul_le_mul_of_nonneg_left (measureReal_mono (μ := ν) hsub hfin)
      (by positivity : 0 ≤ G * r)
    have hmeas : MeasurableSet {x | r / 4 < u x} := measurableSet_lt measurable_const huc.measurable
    have hint : ∫ x, velocityDensity d x ∂ν ≤ ∫ x in {x | r / 4 < u x}, u x ∂ν := by
      rw [← integral_indicator hmeas]
      exact integral_mono (hi (continuous_velocityDensity hd)) ((hi huc).indicator hmeas) hdle
    refine le_of_mul_le_mul_left ?_ hG0
    rw [← mul_assoc]
    refine hm.trans (hmark.trans ((h2 d hd).trans (mul_le_mul ?_ hint
      (integral_nonneg (hu d)) hG0.le)))
    nlinarith [sq_nonneg K]
  -- summation over the heights
  set s := fun i : ℕ => U / 4 ^ i
  have hs : ∀ i, 0 < s i := fun i => by positivity
  obtain ⟨k, rfl⟩ : ∃ k, q = k + 1 := ⟨q - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hWb : ∀ x, W x ≤ 4 * G * s 0 := fun x => by
    have := hlow b U hb hU0.le hUle x
    simp only [s, pow_zero, div_one]
    nlinarith
  have hn : ∀ n : ℕ, ∫ x, W x ^ (k + 1) ∂ν ≤ (4 * G * s n) ^ (k + 1) * ν.real univ +
      8 * (4 * G) ^ (k + 1) * 16 ^ k * ∫ x, u x ^ (k + 1) ∂ν := by
    intro n
    set J := fun i x => if 4 * G * s (i + 1) < W x then (4 * G * s i) ^ (k + 1) else 0
    have hJm : ∀ i, MeasurableSet {x | 4 * G * s (i + 1) < W x} := fun i =>
      measurableSet_lt measurable_const hWc.measurable
    have hJe : ∀ i, J i = {x | 4 * G * s (i + 1) < W x}.indicator
        fun _ => (4 * G * s i) ^ (k + 1) := fun i => funext fun x => by
      simp [J, indicator_apply]
    have hJi : ∀ i, Integrable (J i) ν := fun i => by
      rw [hJe i]
      exact (hi continuous_const).indicator (hJm i)
    have hI : ∀ i, ∫ x, J i x ∂ν ≤ (4 * G) ^ (k + 1) * 4 *
        ∫ x in {x | s i / 16 < u x}, s i ^ k * u x ∂ν := fun i => by
      rw [hJe i, integral_indicator (hJm i), setIntegral_const, smul_eq_mul, integral_const_mul]
      have h := hweak (s (i + 1)) (hs _)
      have e1 : s (i + 1) / 4 = s i / 16 := by simp only [s, pow_succ]; ring
      have e2 : s i = 4 * s (i + 1) := by simp only [s, pow_succ]; ring
      rw [e1] at h
      calc ν.real {x | 4 * G * s (i + 1) < W x} * (4 * G * s i) ^ (k + 1)
          = (4 * G) ^ (k + 1) * 4 * (s i ^ k *
              (s (i + 1) * ν.real {x | 4 * G * s (i + 1) < W x})) := by
            rw [mul_pow, pow_succ (s i)]
            nth_rewrite 2 [e2]
            ring
        _ ≤ _ := by
          have := (hs i).le
          gcongr
    have hmI : ∀ i, MeasurableSet {x | s i / 16 < u x} := fun i =>
      measurableSet_lt measurable_const huc.measurable
    have hYi : ∀ i, Integrable ({x | s i / 16 < u x}.indicator fun x => s i ^ k * u x) ν :=
      fun i => ((hi huc).const_mul _).indicator (hmI i)
    calc ∫ x, W x ^ (k + 1) ∂ν
        ≤ ∫ x, (4 * G * s n) ^ (k + 1) + ∑ i ∈ Finset.range n, J i x ∂ν :=
          integral_mono (hi (hWc.pow _))
            ((hi continuous_const).add (integrable_finsetSum _ fun i _ => hJi i)) fun x =>
            pow_le_add_sum_ite (r := fun i => 4 * G * s i) (fun i => (mul_pos (by positivity)
              (hs i)).le) (hu (T b) x) (hWb x) (k + 1) n
      _ = (4 * G * s n) ^ (k + 1) * ν.real univ + ∑ i ∈ Finset.range n, ∫ x, J i x ∂ν := by
          rw [integral_add (hi continuous_const) (integrable_finsetSum _ fun i _ => hJi i),
            integral_finsetSum _ fun i _ => hJi i, integral_const, smul_eq_mul, mul_comm]
      _ ≤ (4 * G * s n) ^ (k + 1) * ν.real univ + (4 * G) ^ (k + 1) * 4 *
            ∫ x, ∑ i ∈ Finset.range n, {x | s i / 16 < u x}.indicator (fun x => s i ^ k * u x) x
              ∂ν := by
          rw [integral_finsetSum _ fun i _ => hYi i, Finset.mul_sum]
          simp only [integral_indicator (hmI _)]
          gcongr with i _
          exact hI i
      _ ≤ (4 * G * s n) ^ (k + 1) * ν.real univ + (4 * G) ^ (k + 1) * 4 *
            ∫ x, 2 * 16 ^ k * u x ^ (k + 1) ∂ν := by
          refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (integral_mono
            (integrable_finsetSum _ fun i _ => hYi i)
            ((hi (huc.pow _)).const_mul _) fun x => ?_) (by positivity))
          have h16 : 0 ≤ 16 * u x := mul_nonneg (by norm_num) (hu b x)
          calc ∑ i ∈ Finset.range n, {x | s i / 16 < u x}.indicator (fun x => s i ^ k * u x) x
              = (∑ i ∈ Finset.range n, if U / 4 ^ i < 16 * u x then (U / 4 ^ i) ^ k else 0) *
                  u x := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun i _ => ?_
                simp only [indicator_apply, Set.mem_ofPred_eq, s, ite_mul, zero_mul,
                  div_lt_iff₀ (by norm_num : (0 : ℝ) < 16), mul_comm (u x) 16]
            _ ≤ 2 * min U (16 * u x) ^ k * u x :=
                mul_le_mul_of_nonneg_right (sum_ite_geometric_le hk h16 n U hU0.le) (hu b x)
            _ ≤ 2 * (16 * u x) ^ k * u x := by
                gcongr
                · exact hu b x
                · exact min_le_right _ _
            _ = _ := by ring
      _ = _ := by
          rw [integral_const_mul]
          ring
  have hlim : Filter.Tendsto (fun n => (4 * G * s n) ^ (k + 1) * ν.real univ +
      8 * (4 * G) ^ (k + 1) * 16 ^ k * ∫ x, u x ^ (k + 1) ∂ν) Filter.atTop
      (nhds (8 * (4 * G) ^ (k + 1) * 16 ^ k * ∫ x, u x ^ (k + 1) ∂ν)) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4)
      (by norm_num)).const_mul (4 * G * U)
    rw [mul_zero] at h
    have he : (fun n : ℕ => 4 * G * s n) = fun n => 4 * G * U * (1 / 4 : ℝ) ^ n :=
      funext fun n => by simp only [s, one_div, inv_pow]; ring
    have h' : Filter.Tendsto (fun n => 4 * G * s n) Filter.atTop (nhds 0) := by rw [he]; exact h
    simpa using ((h'.pow (k + 1)).mul_const (ν.real univ)).add_const
      (8 * (4 * G) ^ (k + 1) * 16 ^ k * ∫ x, u x ^ (k + 1) ∂ν)
  refine (ge_of_tendsto' hlim hn).trans (mul_le_mul_of_nonneg_right ?_
    (integral_nonneg fun x => pow_nonneg (hu b x) _))
  calc 8 * (4 * G) ^ (k + 1) * 16 ^ k ≤ 8 ^ (k + 1) * (4 * G) ^ (k + 1) * 16 ^ (k + 1) := by
        gcongr
        · exact le_self_pow₀ (by norm_num) (by omega)
        · norm_num
        · omega
    _ = (512 * G) ^ (k + 1) := by rw [← mul_pow, ← mul_pow]; ring

variable (P : PerturbationFamily e) (π : P.Element)

omit [T2Space M] in
/-- **The derivative of the gradient is bounded in every mean power**, uniformly in the
connection, with constant the power of one constant. -/
theorem exists_integral_gradientDeriv_pow_le : ∃ K : ℝ, 0 ≤ K ∧ ∀ A b,
    IsConnection A → IsConnection b → ∀ q : ℕ, 1 ≤ q →
      ∫ x, velocityDensity (P.gradientDeriv π A b) x ^ q ∂frameVolume e.toFun ≤
        K ^ q * ∫ x, velocityDensity b x ^ q ∂frameVolume e.toFun := by
  obtain ⟨K₁, hK₁, h1⟩ := norm_gradientDeriv_le P π
  obtain ⟨K₂, -, h2⟩ := exists_l2_gradientDeriv_le P
  refine ⟨512 * (3 * K₁ ^ 2 + (K₂ * P.norm π) ^ 2 + 1), by positivity, fun A b hA hb q hq =>
    integral_density_pow_le (T := P.gradientDeriv π A) (sq_nonneg _)
      (fun c hc => isConnection_gradientDeriv P π hA hc)
      (fun c d hc hd => gradientDeriv_add P π hA hc hd) (fun c hc => h2 π A c hA hc)
      (fun c R hc hR hcR => h1 A c R hA hc hR hcR) hb hq⟩

end FarTopology.InstantonClosed
