/-
Solutions that pass one whole page outside a plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelEnergy

/-!
# One page outside a plug

Let solutions for larger and larger multiples of the field of a plug be near the same generator at
early and at late times, with one point more of the short orbit at late times. If their limit has
a point outside the plug, then there it is one whole page, and it contains nothing else near the
short orbit but this orbit.

## Main results

* `SeibergWitten.HeegaardPlug.HasPolynomials.exists_early`: the limit far down.
* `SeibergWitten.HeegaardPlug.HasPolynomials.eq_X_pow_mul`: the polynomials of the limit.
* `SeibergWitten.HeegaardPlug.HasPolynomials.back_eq_top_or_zero`: the limit outside the plug.
* `SeibergWitten.HeegaardPlug.HasPolynomials.exists_forall_short_eq_page`: the limit close to the
  short orbit.
-/

open Complex Filter FloerAnalysis Metric Set SymmetricProductSpace Topology
open Manifold3 (circleSet)
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {o : Manifold.Orientation (𝓡 3) M} {ι : S → M}
  {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  {F : PlugField o ι a b c thin T L} {D ε R : ℝ} {P : PathSequence o} {B E : ℂ → ℂ → ℕ∞}
  {x y : SymmetricProductSpace S g} {k : ℕ} {δ : ℝ} {η : ℂ → ℂ} {k₀ σ₀ w₀ : ℂ}
  {f : ℂ → Polynomial ℂ} (hT : 6 < T) (hε : F.IsFine ε)
  (hx : ∀ p ∈ points x, p ∈ circleSet a ∩ circleSet b)
  (hB : ∀ q : ℂ × ℂ, (q.2, 2 - q.1.re) ∈ F.back.source → P.IsSteadyAt D (F.backMap q).2 ∧
    P.IsBoxAt F.backMap q ∧ P.TendstoAt F.backMap B q)
  (hE : ∀ q : ℂ × ℂ, ‖q.2‖ < F.short.radius → P.IsSteadyAt D (F.tubeMap q).2 ∧
    P.IsBoxAt F.tubeMap q ∧ P.TendstoAt F.tubeMap E q)
include hT hε hx hB hE

/-- Far down there is nothing near the short orbit but this orbit, which is contained as often as
the labels there say. -/
theorem HasPolynomials.exists_early {m : ℕ} (hf : HasPolynomials F B E m δ η k₀ f)
    (hn : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P F ε x m n s)
    (hR : ∀ s < R, ∀ᶠ n in atTop, IsNearLabel P F ε y k n s) :
    ∃ S₁ : ℝ, (∀ X ∈ ball 0 1, Polynomial.X ^ k ∣ f X) ∧ ∀ Z w : ℂ, Z.re < -S₁ →
      ‖w‖ ≤ F.short.radius / 2 → E (I * Z) w = if w = 0 then (k : ℕ∞) else 0 := by
  obtain ⟨S₁, hS⟩ := hf.exists_forall_short_eq_zero hE (by linarith) (t₁ := 3) (by
    filter_upwards [(hf.eventually_ne_top (by linarith) fun q hq =>
      (hB q hq).2.2).filter_mono atBot_le_cofinite] with r hr Z w hw he
    have h2 : (r + (3 : ℝ) * I : ℂ).im ∈ Ioo (5 / 2) (T + 1 / 2) := by
      simp only [add_im, ofReal_im, im_ofReal_mul, I_im, zero_add, mul_one]
      constructor <;> linarith
    exact hf.short_eq_zero_of_back hT hB hE h2 (fun w => (hf.eq_zero_or_eq_top hT hε hx hB hE hn
      (by simpa using h2) w).resolve_right (hr _ (by simp) (by simpa using h2) w)) hw he.symm)
  obtain ⟨l, hl, hS'⟩ := hf.exists_short_eq (fun q hq => (hE q hq).2.2) hS
  obtain rfl : l = k := by
    obtain ⟨s, hs⟩ := exists_lt (min R (-S₁))
    exact eq_of_integral_short hE (s := s)
      (fun w hw => hS' s w (by simpa using hs.trans_le (min_le_right _ _)) hw)
      ((hR s (hs.trans_le (min_le_left _ _))).mono fun n hn => hn.integral_short).frequently
  exact ⟨S₁, hl, hS'⟩

variable (hf : HasPolynomials F B E (k + 1) δ η k₀ f)
  (hn : ∀ s₁, ∀ᶠ n in atTop, ∀ s ∈ Ioo 0 s₁, IsNearLabel P F ε x (k + 1) n s)
  (hR : ∀ s < R, ∀ᶠ n in atTop, IsNearLabel P F ε y k n s)
  (hσ₀ : σ₀.im ∈ Ioo (5 / 2) (T + 1 / 2)) (h0 : B (2 + I * σ₀) w₀ ≠ 0)
include hf hn hR hσ₀ h0

/-- **The polynomials of one page**: the limit contains the short orbit `k` times, and the page. -/
theorem HasPolynomials.eq_X_pow_mul {X : ℂ} (hX : X ∈ ball 0 1) :
    f X = .X ^ k * (.X - .C (exp (2 * π * σ₀ / T))) := by
  obtain ⟨-, hl, -⟩ := hf.exists_early hT hε hx hB hE hn hR
  have hζ : 2 - (2 + I * σ₀).re ∈ Ioo (5 / 2) (T + 1 / 2) := by simpa using hσ₀
  have h2 := hf.eval_eq_zero (fun q hq => (hB q hq).2.2) hζ
    ((hf.eq_zero_or_eq_top hT hε hx hB hE hn hζ w₀).resolve_left h0) hX
  have h3 : I * (2 - (2 + I * σ₀)) = σ₀ := by linear_combination -σ₀ * I_mul_I
  rw [h3] at h2
  obtain ⟨h4, h5⟩ := hf.monic X hX
  refine Polynomial.eq_of_monic_of_dvd_of_natDegree_le ((Polynomial.monic_X_pow k).mul
    (Polynomial.monic_X_sub_C _)) h4 (IsCoprime.mul_dvd ?_ (hl X hX)
      (Polynomial.dvd_iff_isRoot.2 h2)) ?_
  · have h6 := Polynomial.isCoprime_X_sub_C_of_isUnit_sub (R := ℂ) (a := 0)
      (b := exp (2 * π * σ₀ / T)) (by simp)
    rw [Polynomial.C_0, sub_zero] at h6
    exact h6.pow_left
  · rw [h5, (Polynomial.monic_X_pow k).natDegree_mul (Polynomial.monic_X_sub_C _)]
    simp

/-- **Outside the plug** the limit is one whole page. -/
theorem HasPolynomials.back_eq_top_or_zero {σ : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) (w : ℂ) :
    B (2 + I * σ) w = if σ = σ₀ then ⊤ else 0 := by
  have hζ {σ : ℂ} (hσ : σ.im ∈ Ioo (5 / 2) (T + 1 / 2)) :
      2 - (2 + I * σ).re ∈ Ioo (5 / 2) (T + 1 / 2) := by simpa using hσ
  split_ifs with hs
  · subst hs
    refine eq_top_of_isPreconnected isPreconnected_univ (fun w _ => ?_) (mem_univ w₀) (mem_univ w)
      ((hf.eq_zero_or_eq_top hT hε hx hB hE hn (hζ hσ) w₀).resolve_left h0)
    refine (hB (2 + I * σ, w) ?_).2.2.isSheetCurveAt
    rw [F.back_source]
    exact ⟨⟨by linarith [(hζ hσ).1], (hζ hσ).2⟩, fun h => absurd (hζ hσ).1 (not_lt.2 h)⟩
  · refine (hf.eq_zero_or_eq_top hT hε hx hB hE hn (hζ hσ) w).resolve_right
      (hf.ne_top (fun q hq => (hB q hq).2.2) (hζ hσ) (fun h1 => hs ?_) w)
    have h2 : I * (2 - (2 + I * σ)) = σ := by linear_combination -σ * I_mul_I
    rw [hf.eq_X_pow_mul hT hε hx hB hE hn hR hσ₀ h0 (mem_ball_self one_pos), h2] at h1
    simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_sub,
      Polynomial.eval_C, mul_eq_zero, pow_eq_zero_iff', exp_ne_zero, false_and, false_or,
      sub_eq_zero] at h1
    have hT0 : (T : ℂ) ≠ 0 := ofReal_ne_zero.2 (by linarith)
    obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1 h1
    have h3 : σ = σ₀ + (n * T : ℝ) * I := by
      have hπ : (π : ℂ) ≠ 0 := ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp at hn
      push_cast
      linear_combination hn
    have h4 : |(n : ℝ)| * T < 1 * T := by
      rw [← abs_of_pos (by linarith : 0 < T), ← abs_mul, abs_of_pos (by linarith : 0 < T), abs_lt]
      have h5 : σ.im = σ₀.im + n * T := by simpa using congrArg im h3
      constructor <;> linarith [hσ.1, hσ.2, hσ₀.1, hσ₀.2]
    have h5 : n = 0 := Int.abs_lt_one_iff.1
      (by exact_mod_cast lt_of_mul_lt_mul_right h4 (by linarith))
    simpa [h5] using h3

open Classical in
/-- **Near the short orbit** the limit consists of `k` times this orbit, and of the page, at
positive times. -/
theorem HasPolynomials.short_eq_page {Z w : ℂ} (hZ : 0 < Z.re)
    (hw : ‖w‖ < F.short.radius / 2) : E (I * Z) w = if w = 0 then (k : ℕ∞) else
      if F.tubeMap (I * Z, w) ∈ F.plane σ₀ then 1 else 0 := by
  have h1 : exp (-(2 * π * Z)) ∈ ball 0 1 := by
    rw [mem_ball_zero_iff, norm_exp, Real.exp_lt_one_iff]
    have : (-(2 * π * Z) : ℂ).re = -(2 * π * Z.re) := by simp
    rw [this]
    nlinarith [Real.pi_pos]
  have h2 := hf.tubeMap_mem_plane_iff (σ := σ₀) (Z := Z)
    (hw.trans (half_lt_self F.short.radius_pos))
  rw [mul_div_right_comm] at h2
  have h3 : exp (2 * π * Z / T) / k₀ ≠ 0 := div_ne_zero (exp_ne_zero _) hf.ne_zero
  rw [hf.short_eq_rootMultiplicity hZ hw, hf.eq_X_pow_mul hT hε hx hB hE hn hR hσ₀ h0 h1,
    Polynomial.rootMultiplicity_mul (((Polynomial.monic_X_pow k).mul
      (Polynomial.monic_X_sub_C _)).ne_zero), Polynomial.rootMultiplicity_X_sub_C, h2]
  obtain rfl | hw0 := eq_or_ne w 0
  · have h4 : (Polynomial.X ^ k : Polynomial ℂ) = (Polynomial.X - Polynomial.C 0) ^ k := by simp
    rw [mul_zero, h4, Polynomial.rootMultiplicity_X_sub_C_pow, if_neg (exp_ne_zero _).symm,
      add_zero, if_pos rfl]
  · rw [Polynomial.rootMultiplicity_eq_zero (by simp [h3, hw0]), zero_add, if_neg hw0]
    split_ifs <;> rfl

open Classical in
/-- **Close to the short orbit**, and near it at early and at late times, the limit consists of `k`
times this orbit, and of the page. -/
theorem HasPolynomials.exists_forall_short_eq_page : ∃ r > 0, ∃ S₁ : ℝ, ∀ Z w : ℂ,
    ‖w‖ < F.short.radius / 2 → ‖w‖ < r ∨ S₁ < |Z.re| → E (I * Z) w = if w = 0 then (k : ℕ∞) else
      if F.tubeMap (I * Z, w) ∈ F.plane σ₀ then 1 else 0 := by
  obtain ⟨S₁, -, hS⟩ := hf.exists_early hT hε hx hB hE hn hR
  have hr := F.short.radius_pos
  have hI (ζ : ℂ) : I * (-I * ζ) = ζ := by linear_combination -ζ * I_mul_I
  -- at each time there is nothing else near the orbit
  have h1 (ζ : ℂ) : ∀ᶠ x in 𝓝 (ζ, (0 : ℂ)), x.2 ≠ 0 → E x.1 x.2 = 0 := by
    refine hf.eventually_short_eq_zero hT hB hE hσ₀.1 le_rfl hσ₀.2.le (fun σ hσ w => ?_) ζ
    rw [hf.back_eq_top_or_zero hT hε hx hB hE hn hR hσ₀ h0 ⟨hσ.1, hσ.2.trans hσ₀.2⟩, if_neg]
    exact fun h => hσ.2.ne (congrArg im h)
  have h2 (ζ : ℂ) : E ζ 0 = k := by
    have h2 := hf.short_eq_page hT hε hx hB hE hn hR hσ₀ h0 (Z := 1) (w := 0) (by simp)
      (by simpa using half_pos hr)
    rw [if_pos rfl] at h2
    rw [← h2]
    refine IsLocallyConstant.apply_eq_of_preconnectedSpace (f := fun ζ => E ζ 0)
      ((IsLocallyConstant.iff_eventually_eq _).2 fun ζ => ?_) _ _
    exact (hE (ζ, 0) (by simpa using hr)).2.2.isSheetCurveAt.eventually_eq (h1 ζ)
  -- times in a bounded interval
  have h3 : ∀ᶠ w : ℂ in 𝓝 0, ∀ Z ∈ Icc (-S₁ - 1) 0 ×ℂ Icc 0 1, w ≠ 0 → E (I * Z) w = 0 := by
    refine (isCompact_Icc.reProdIm isCompact_Icc).eventually_forall_of_forall_eventually
      (P := fun w Z => w ≠ 0 → E (I * Z) w = 0) fun Z _ => ?_
    have h3 : Tendsto (fun z : ℂ × ℂ => (I * z.2, z.1)) (𝓝 (0, Z)) (𝓝 (I * Z, 0)) :=
      Continuous.tendsto (by fun_prop) (0, Z)
    exact h3.eventually (h1 (I * Z))
  obtain ⟨r, hr0, h4⟩ := Metric.eventually_nhds_iff_ball.1 h3
  set C : ℝ := ‖k₀‖ * Real.exp (2 * π / T * σ₀.re)
  have hC : 0 < C := mul_pos (norm_pos_iff.2 hf.ne_zero) (Real.exp_pos _)
  have hT' : 0 < 2 * π / T := by positivity
  obtain ⟨S₂, h5⟩ := eventually_atBot.1 ((Real.tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atBot hT')).eventually_lt_const (div_pos hC (half_pos hr)))
  refine ⟨min r C, lt_min hr0 hC, max S₁ (-S₂), fun Z w hw2 hw => ?_⟩
  obtain hZ | hZ := lt_or_ge 0 Z.re
  · exact hf.short_eq_page hT hε hx hB hE hn hR hσ₀ h0 hZ hw2
  obtain rfl | hw0 := eq_or_ne w 0
  · rw [h2, if_pos rfl]
  rw [lt_min_iff, abs_of_nonpos hZ, max_lt_iff] at hw
  rw [if_neg hw0, if_neg]
  · obtain hZ' | hZ' := lt_or_ge Z.re (-S₁)
    · rw [hS Z w hZ' hw2.le, if_neg hw0]
    · obtain ⟨hwr, -⟩ := hw.resolve_right fun h => by linarith [h.1]
      obtain ⟨Z', w', h5, h6, h7, h8⟩ := F.exists_tubeMap_eq Z (hw2.trans (half_lt_self hr))
      obtain ⟨h9, h10, h11⟩ := hE (I * Z, w) (hw2.trans (half_lt_self hr))
      obtain ⟨h12, h13, h14⟩ := hE (I * Z', w') (h7.trans_lt (hw2.trans (half_lt_self hr)))
      refine (h11.eq_zero_iff h9 h10.map_nhds).2 (h8 ▸ (h14.eq_zero_iff h12 h13.map_nhds).1 ?_)
      exact h4 w' (mem_ball_zero_iff.2 (h7.trans_lt hwr)) Z' ⟨⟨by linarith, by linarith⟩, h6⟩
        (norm_pos_iff.1 (h7 ▸ norm_pos_iff.2 hw0))
  · intro h6
    have h7 := congrArg norm
      ((hf.tubeMap_mem_plane_iff (hw2.trans (half_lt_self hr))).1 h6)
    have h8 (Z : ℂ) : ‖exp (2 * π * Z / T)‖ = Real.exp (2 * π / T * Z.re) := by
      have h8 : (2 * π * Z / T : ℂ) = ((2 * π / T : ℝ) : ℂ) * Z := by
        push_cast
        ring
      rw [norm_exp, h8, re_ofReal_mul]
    rw [norm_div, norm_mul, h8, h8, div_eq_iff (norm_ne_zero_iff.2 hf.ne_zero), mul_comm _ ‖k₀‖]
      at h7
    refine h7.not_lt ?_
    obtain ⟨-, hwC⟩ | ⟨-, hZ'⟩ := hw
    · refine (mul_le_of_le_one_left (norm_nonneg w) ?_).trans_lt hwC
      exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hT'.le hZ)
    · exact (mul_lt_mul_of_pos_left hw2 (Real.exp_pos _)).trans
        ((lt_div_iff₀ (half_pos hr)).1 (h5 Z.re (by linarith)))

end SeibergWitten.HeegaardPlug
