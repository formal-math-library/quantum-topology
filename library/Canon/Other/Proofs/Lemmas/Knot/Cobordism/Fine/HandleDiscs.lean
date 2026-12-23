import Canon.Other.Proofs.Knot.Cobordism.Elementary
import Canon.Other.Proofs.Lemmas.Analysis.HomogeneousGauge
import Canon.Other.Proofs.Lemmas.Knot.Cobordism.Fine.MorseWindow
import Mathlib.Topology.Order.IntermediateValue

/-!
# The discs of frozen Morse windows

In a frozen window about a Morse event in normal form the surface over the disc is a cap at a
minimum or maximum and, at a saddle, a disc with two walls over the two arcs outside the middle.

## Main results

* `LinkCobordism.HasMorseForm.nonempty_homeomorph_of_frozen`.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff

namespace Canon

private abbrev R3 := EuclideanSpace ℝ (Fin 3)

private abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- The frozen piece of the model over the closed disc: heights from `h` and, with `a` the squared
distance from the origin, times mixed by the weight `w a`. -/
private def modelPiece (t σ σ' ε r : ℝ) (w : ℝ → ℝ) (h : ℝ × ℝ → ℝ) : Set SpaceTime :=
  {q | q.1 0 ^ 2 + q.1 1 ^ 2 ≤ r ^ 2 ∧ q.2 ∈ Icc (t - ε) (t + ε) ∧ q.1 2 = h (q.1 0, q.1 1) ∧
    w (q.1 0 ^ 2 + q.1 1 ^ 2) * (q.2 - t + ε) = σ * q.1 0 ^ 2 + σ' * q.1 1 ^ 2 + ε}

variable {t ε r : ℝ} {w : ℝ → ℝ} {h : ℝ × ℝ → ℝ}

/-- At a minimum or a maximum the piece is a cap. -/
private theorem nonempty_homeomorph_cap {s : ℝ} (hs : s = 1 ∨ s = -1) (hε : 0 < ε)
    (hεr : ε ≤ r ^ 2 / 4) (hw : ∀ a, w a ∈ Icc (0 : ℝ) 1)
    (hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1)
    (hP : IsCompact (modelPiece t s s ε r w h)) :
    Nonempty (modelPiece t s s ε r w h ≃ₜ Metric.closedBall (0 : R2) 1) := by
  have := isCompact_iff_compactSpace.1 hP
  have hsq : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
  have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.2 hε).ne'
  have key : ∀ q ∈ modelPiece t s s ε r w h,
      q.1 0 ^ 2 + q.1 1 ^ 2 ≤ ε ∧ q.2 = t + s * (q.1 0 ^ 2 + q.1 1 ^ 2) := by
    rintro ⟨x, τ⟩ ⟨-, ⟨h1, h2⟩, -, heq⟩
    set a := x 0 ^ 2 + x 1 ^ 2 with ha
    have hle : a ≤ ε := by
      by_contra hlt
      push Not at hlt
      obtain ⟨w0, w1⟩ := hw a
      rcases hs with rfl | rfl
      · nlinarith
      · nlinarith [mul_nonneg w0 (by linarith : 0 ≤ τ - t + ε)]
    refine ⟨hle, ?_⟩
    rw [hw1 a (by positivity) (hle.trans hεr)] at heq
    show τ = t + s * a
    rw [ha, mul_add]
    linarith
  let G : modelPiece t s s ε r w h → Metric.closedBall (0 : R2) 1 := fun q =>
    ⟨(Real.sqrt ε)⁻¹ • !₂[q.1.1 0, q.1.1 1], by
      rw [mem_closedBall_zero_iff, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs, abs_inv,
        abs_of_nonneg (Real.sqrt_nonneg ε)]
      rw [inv_mul_le_iff₀ (Real.sqrt_pos.2 hε), mul_one]
      exact Real.sqrt_le_sqrt (key _ q.2).1⟩
  have hG : Continuous G := Continuous.subtype_mk (by fun_prop) _
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨x, τ⟩, hq⟩ ⟨⟨x', τ'⟩, hq'⟩ he
      have he' := smul_right_injective R2 (inv_ne_zero hne) (congrArg Subtype.val he)
      have e₀ : x 0 = x' 0 := congrArg (fun v : R2 => v 0) he'
      have e₁ : x 1 = x' 1 := congrArg (fun v : R2 => v 1) he'
      refine Subtype.ext (Prod.ext (PiLp.ext fun i => ?_) ?_)
      · fin_cases i
        · exact e₀
        · exact e₁
        · show x 2 = x' 2
          rw [hq.2.2.1, hq'.2.2.1, e₀, e₁]
      · show τ = τ'
        exact ((key _ hq).2.trans (by rw [e₀, e₁])).trans (key _ hq').2.symm
    · rintro ⟨b, hb⟩
      set a := ε * (b 0 ^ 2 + b 1 ^ 2) with ha
      have hb1 : b 0 ^ 2 + b 1 ^ 2 ≤ 1 := by
        rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Real.sqrt_le_one,
          Fin.sum_univ_two] at hb
        simpa using hb
      have ha1 : a ≤ ε := mul_le_of_le_one_right hε.le hb1
      have ha0 : 0 ≤ a := by positivity
      have hsum : (Real.sqrt ε * b 0) ^ 2 + (Real.sqrt ε * b 1) ^ 2 = a := by
        rw [ha, mul_pow, mul_pow, hsq]
        ring
      refine ⟨⟨((!₂[Real.sqrt ε * b 0, Real.sqrt ε * b 1,
        h (Real.sqrt ε * b 0, Real.sqrt ε * b 1)] : R3), t + s * a), ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hsum]
        nlinarith
      · rcases hs with rfl | rfl <;> constructor <;> simp <;> linarith
      · simp
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hsum, hw1 a ha0 (ha1.trans hεr), one_mul]
        linear_combination (-s) * hsum
      · refine Subtype.ext (PiLp.ext fun i => ?_)
        fin_cases i <;> simp [G, hne]
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG⟩

/-- At a saddle the piece is a disc. -/
private theorem nonempty_homeomorph_saddle {L : ℝ} (hε : 0 < ε) (hεr : 12 * ε ≤ r ^ 2)
    (hL : 2 * ε * L < 1) (hwc : Continuous w) (hw : ∀ a, w a ∈ Icc (0 : ℝ) 1)
    (hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1) (hw0 : ∀ a, r ^ 2 / 2 ≤ a → w a = 0)
    (hwL : ∀ a b, |w a - w b| ≤ L * |a - b|)
    (hP : IsCompact (modelPiece t 1 (-1) ε r w h)) :
    Nonempty (modelPiece t 1 (-1) ε r w h ≃ₜ Metric.closedBall (0 : R2) 1) := by
  have := isCompact_iff_compactSpace.1 hP
  set c := (r ^ 2 - ε) / 2 with hc
  have hc0 : 0 < c := by rw [hc]; linarith
  -- near the axis the piece is the graph of the time
  have facts : ∀ q ∈ modelPiece t 1 (-1) ε r w h, q.1 0 ^ 2 ≤ c ∧ |q.2 - t| ≤ ε ∧
      0 ≤ q.1 0 ^ 2 - (q.2 - t) ∧ (q.1 1 = 0 ↔ q.1 0 ^ 2 - (q.2 - t) = 0) := by
    rintro ⟨x, τ⟩ ⟨hdisc, ⟨h1, h2⟩, -, heq⟩
    obtain ⟨w0, w1⟩ := hw (x 0 ^ 2 + x 1 ^ 2)
    simp only at hdisc heq ⊢
    have hY : x 1 ^ 2 ≤ x 0 ^ 2 + ε := by
      nlinarith [mul_nonneg w0 (by linarith : 0 ≤ τ - t + ε)]
    have hY' : x 0 ^ 2 - ε ≤ x 1 ^ 2 := by
      nlinarith [mul_le_of_le_one_left (by linarith : 0 ≤ τ - t + ε) w1]
    refine ⟨?_, abs_le.2 ⟨by linarith, by linarith⟩, ?_, ?_⟩
    · rcases le_or_gt (r ^ 2 / 2) (x 0 ^ 2 + x 1 ^ 2) with e | e
      · rw [hw0 _ e] at heq
        rw [hc]; linarith
      · rw [hc]; linarith
    · by_contra hlt
      push Not at hlt
      rw [hw1 _ (by positivity) (by linarith)] at heq
      nlinarith [sq_nonneg (x 1)]
    · constructor
      · intro hy
        rw [hy] at heq hY'
        rw [hw1 _ (by positivity) (by nlinarith)] at heq
        linarith
      · intro h0
        rw [hw1 _ (by positivity) (by linarith)] at heq
        exact pow_eq_zero_iff two_ne_zero |>.1 (by linarith)
  have huniq : ∀ {x Y Y' τ : ℝ}, τ ∈ Icc (t - ε) (t + ε) →
      w (x + Y) * (τ - t + ε) = x - Y + ε → w (x + Y') * (τ - t + ε) = x - Y' + ε → Y = Y' := by
    intro x Y Y' τ hτ e e'
    have hd : Y - Y' = -((w (x + Y) - w (x + Y')) * (τ - t + ε)) := by linear_combination e - e'
    have hb : |Y - Y'| ≤ L * |Y - Y'| * (2 * ε) := by
      conv_lhs => rw [hd, abs_neg, abs_mul]
      have h1 : |w (x + Y) - w (x + Y')| ≤ L * |Y - Y'| := by simpa using hwL (x + Y) (x + Y')
      refine mul_le_mul h1 ?_ (abs_nonneg _) ((abs_nonneg _).trans h1)
      rw [abs_le]; constructor <;> linarith [hτ.1, hτ.2]
    by_contra hne
    nlinarith [abs_pos.2 (sub_ne_zero.2 hne)]
  let g : R2 → ℝ := fun v =>
    max (|v 0| / Real.sqrt c) (Real.sqrt (|v 0 ^ 2 - v 1 ^ 2| / ε))
  have hg : Continuous g := by fun_prop
  have hgle : ∀ v : R2, g v ≤ 1 ↔ v 0 ^ 2 ≤ c ∧ |v 0 ^ 2 - v 1 ^ 2| ≤ ε := fun v => by
    simp only [g, max_le_iff, Real.sqrt_le_one, div_le_one hε,
      div_le_one (Real.sqrt_pos.2 hc0)]
    rw [Real.le_sqrt (abs_nonneg _) hc0.le, sq_abs]
  have hgsmul : ∀ (k : ℝ) (v : R2), g (k • v) = |k| * g v := fun k v => by
    simp only [g, PiLp.smul_apply, smul_eq_mul, abs_mul]
    rw [mul_max_of_nonneg _ _ (abs_nonneg k), mul_div_assoc]
    congr 1
    rw [mul_pow, mul_pow, ← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg k), mul_div_assoc,
      Real.sqrt_mul (sq_nonneg k), Real.sqrt_sq_eq_abs]
  have hgpos : ∀ v, v ≠ 0 → 0 < g v := fun v hv => by
    by_contra hle
    push Not at hle
    have e0 : |v 0| / Real.sqrt c ≤ 0 := (le_max_left _ _).trans hle
    have e1 : Real.sqrt (|v 0 ^ 2 - v 1 ^ 2| / ε) ≤ 0 := (le_max_right _ _).trans hle
    rw [div_le_iff₀ (Real.sqrt_pos.2 hc0), zero_mul, abs_nonpos_iff] at e0
    rw [Real.sqrt_le_left le_rfl, zero_pow two_ne_zero, div_le_iff₀ hε, zero_mul,
      abs_nonpos_iff, e0] at e1
    refine hv (PiLp.ext fun i => ?_)
    fin_cases i
    · exact e0
    · simpa using e1
  let sheet : SpaceTime → ℝ := fun q =>
    if 0 ≤ q.1 1 then Real.sqrt (q.1 0 ^ 2 - (q.2 - t)) else -Real.sqrt (q.1 0 ^ 2 - (q.2 - t))
  have hsheet : ∀ q ∈ modelPiece t 1 (-1) ε r w h,
      sheet q ^ 2 = q.1 0 ^ 2 - (q.2 - t) := fun q hq => by
    simp only [sheet]
    split_ifs <;> simp [Real.sq_sqrt (facts q hq).2.2.1]
  let G : modelPiece t 1 (-1) ε r w h → {v // g v ≤ 1} := fun q =>
    ⟨!₂[q.1.1 0, sheet q.1], (hgle _).2 (by
      obtain ⟨f1, f2, -, -⟩ := facts _ q.2
      simpa [hsheet _ q.2] using And.intro f1 f2)⟩
  have hG : Continuous G := by
    have hy : Continuous fun q : modelPiece t 1 (-1) ε r w h => sheet q.1 :=
      continuous_if_le continuous_const (by fun_prop) (Continuous.continuousOn (by fun_prop))
        (Continuous.continuousOn (by fun_prop)) fun q e => by
          rw [(facts _ q.2).2.2.2.1 e.symm, Real.sqrt_zero, neg_zero]
    have h0 : Continuous fun q : modelPiece t 1 (-1) ε r w h => q.1.1 0 := by fun_prop
    have hp : Continuous fun p : ℝ × ℝ => (!₂[p.1, p.2] : R2) := by fun_prop
    exact Continuous.subtype_mk (hp.comp (h0.prodMk hy)) _
  have hbij : Function.Bijective G := by
    constructor
    · rintro ⟨⟨x, τ⟩, hq⟩ ⟨⟨x', τ'⟩, hq'⟩ he
      have he' := congrArg Subtype.val he
      have e₀ : x 0 = x' 0 := congrArg (fun v : R2 => v 0) he'
      have e₁ : sheet (x, τ) = sheet (x', τ') := congrArg (fun v : R2 => v 1) he'
      have eτ : τ = τ' := by
        have := hsheet _ hq
        rw [e₁, hsheet _ hq'] at this
        simp only [e₀] at this
        linarith
      subst eτ
      have eY : x 1 ^ 2 = x' 1 ^ 2 :=
        huniq (x := x 0 ^ 2) hq.2.1 (by linear_combination hq.2.2.2)
          (by rw [e₀]; linear_combination hq'.2.2.2)
      obtain ⟨-, -, hn, hz⟩ := facts _ hq
      simp only at hn hz
      have ey : x 1 = x' 1 := by
        rcases eq_or_eq_neg_of_sq_eq_sq _ _ eY with e | e
        · exact e
        · by_cases h0 : x 1 = 0
          · rw [h0] at e ⊢; linarith
          · have hp : 0 < Real.sqrt (x 0 ^ 2 - (τ - t)) :=
              Real.sqrt_pos.2 (lt_of_le_of_ne hn fun e' => h0 (hz.2 e'.symm))
            simp only [sheet, ← e₀] at e₁
            split_ifs at e₁ <;> linarith
      refine Subtype.ext (Prod.ext (PiLp.ext fun i => ?_) rfl)
      fin_cases i
      · exact e₀
      · exact ey
      · show x 2 = x' 2
        rw [hq.2.2.1, hq'.2.2.1, e₀, ey]
    · rintro ⟨v, hv⟩
      obtain ⟨hvc, hve⟩ := (hgle v).1 hv
      rw [abs_le] at hve
      set u := v 0 ^ 2 - v 1 ^ 2 + ε with hu
      obtain ⟨Y, ⟨hY0, hY1⟩, hYe⟩ : ∃ Y ∈ Icc 0 (v 0 ^ 2 + ε),
          v 0 ^ 2 + ε - Y - w (v 0 ^ 2 + Y) * u = 0 := by
        refine intermediate_value_Icc' (by positivity)
          (Continuous.continuousOn (by fun_prop)) ⟨?_, ?_⟩
        · simp only
          nlinarith [mul_nonneg (hw (v 0 ^ 2 + (v 0 ^ 2 + ε))).1 (by linarith : 0 ≤ u)]
        · simp only
          nlinarith [mul_le_of_le_one_left (by linarith : 0 ≤ u) (hw (v 0 ^ 2 + 0)).2,
            sq_nonneg (v 1)]
      set y := if 0 ≤ v 1 then Real.sqrt Y else -Real.sqrt Y with hy
      have hy2 : y ^ 2 = Y := by rw [hy]; split_ifs <;> simp [Real.sq_sqrt hY0]
      have hmem : ((!₂[v 0, y, h (v 0, y)] : R3), t + (v 0 ^ 2 - v 1 ^ 2)) ∈
          modelPiece t 1 (-1) ε r w h := by
        refine ⟨?_, ⟨by linarith, by linarith⟩, by simp, ?_⟩
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy2]
          rw [hc] at hvc
          linarith
        · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, hy2]
          rw [hu] at hYe
          linear_combination -hYe
      refine ⟨⟨_, hmem⟩, Subtype.ext (PiLp.ext fun i => ?_)⟩
      obtain ⟨-, -, -, hz⟩ := facts _ hmem
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hz
      fin_cases i
      · simp [G]
      · have hs : v 0 ^ 2 - (t + (v 0 ^ 2 - v 1 ^ 2) - t) = v 1 ^ 2 := by ring
        simp [G, sheet, Real.sqrt_sq_eq_abs]
        by_cases h0 : 0 ≤ v 1
        · simp [hy, h0, Real.sqrt_nonneg, abs_of_nonneg h0]
        · have hYp : 0 < Real.sqrt Y := Real.sqrt_pos.2 (lt_of_le_of_ne hY0 fun e => by
            have h1 : y = 0 := by rw [hy, if_neg h0, ← e, Real.sqrt_zero, neg_zero]
            have h2 := hz.1 h1
            rw [hs] at h2
            exact h0 (pow_eq_zero_iff two_ne_zero |>.1 h2).ge)
          simp [hy, h0, hYp, abs_of_neg (not_le.1 h0)]
  exact ⟨(Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG).trans
    (homeomorphClosedBallOfGauge hg hgsmul hgpos)⟩

namespace LinkCobordism.HasMorseForm

variable {L₀ L₁ : Link} {T T' : LinkCobordism L₀ L₁} {σ σ' δ L : ℝ}

/-- Where the times of a surface in normal form are mixed by a weight that falls from one to nought
within the disc, a short window has a disc over the disc. -/
theorem nonempty_homeomorph_of_frozen (hf : T.HasMorseForm t σ σ' r δ h)
    (hsig : σ = 1 ∧ σ' = 1 ∨ σ = -1 ∧ σ' = -1 ∨ σ = 1 ∧ σ' = -1) (hr : 0 < r) (hε : 0 < ε)
    (hεδ : ε ≤ δ) (hεr : 12 * ε ≤ r ^ 2) (hL : 2 * ε * L < 1) (hwc : Continuous w)
    (hw : ∀ a, w a ∈ Icc (0 : ℝ) 1) (hw1 : ∀ a, 0 ≤ a → a ≤ r ^ 2 / 4 → w a = 1)
    (hw0 : ∀ a, r ^ 2 / 2 ≤ a → w a = 0) (hwL : ∀ a b, |w a - w b| ≤ L * |a - b|)
    (hfrozen : ∀ (y : EuclideanSpace ℝ (Fin 3)) (τ : ℝ), |τ - t| ≤ ε → ((y, τ) ∈ T'.carrier ↔
      (y, w (y 0 ^ 2 + y 1 ^ 2) * τ + (1 - w (y 0 ^ 2 + y 1 ^ 2)) * (t - ε)) ∈ T.carrier)) :
    Nonempty ({q ∈ T'.carrier | q.1 ∈ cylinderOver (roundDisc (0, 0) r) ∧
      q.2 ∈ Icc (t - ε) (t + ε)} ≃ₜ Metric.closedBall (0 : R2) 1) := by
  have habs : ∀ τ, τ ∈ Icc (t - ε) (t + ε) ↔ |τ - t| ≤ ε := fun τ => by
    rw [abs_le, mem_Icc]
    constructor <;> intro e <;> constructor <;> linarith [e.1, e.2]
  have hpiece : {q ∈ T'.carrier | q.1 ∈ cylinderOver (roundDisc (0, 0) r) ∧
      q.2 ∈ Icc (t - ε) (t + ε)} = modelPiece t σ σ' ε r w h := by
    ext ⟨y, τ⟩
    have hd : (y ∈ cylinderOver (roundDisc (0, 0) r)) ↔ y 0 ^ 2 + y 1 ^ 2 ≤ r ^ 2 := by
      simp [cylinderOver, roundDisc]
    simp only [mem_ofPred_eq, modelPiece, hd]
    have hmix : τ ∈ Icc (t - ε) (t + ε) →
        |w (y 0 ^ 2 + y 1 ^ 2) * τ + (1 - w (y 0 ^ 2 + y 1 ^ 2)) * (t - ε) - t| ≤ δ := fun hτ => by
      obtain ⟨w0, w1⟩ := hw (y 0 ^ 2 + y 1 ^ 2)
      rw [abs_le]
      constructor <;> nlinarith [hτ.1, hτ.2]
    constructor
    · rintro ⟨hq, hy, hτ⟩
      obtain ⟨e1, e2⟩ := (hf y _ (hmix hτ) hy).1 ((hfrozen y τ ((habs τ).1 hτ)).1 hq)
      exact ⟨hy, hτ, e1, by linear_combination e2⟩
    · rintro ⟨hy, hτ, e1, e2⟩
      exact ⟨(hfrozen y τ ((habs τ).1 hτ)).2 ((hf y _ (hmix hτ) hy).2
        ⟨e1, by linear_combination e2⟩), hy, hτ⟩
  have hcpt : IsCompact (modelPiece t σ σ' ε r w h) := by
    rw [← hpiece]
    refine T'.isCompact.inter_right ?_
    exact IsClosed.inter ((isClosed_le (f := fun x : ℝ × ℝ => (x.1 - 0) ^ 2 + (x.2 - 0) ^ 2)
      (by fun_prop) continuous_const).preimage (by fun_prop :
        Continuous fun q : SpaceTime => (q.1 0, q.1 1))) (isClosed_Icc.preimage continuous_snd)
  rw [hpiece]
  rcases hsig with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact nonempty_homeomorph_cap (Or.inl rfl) hε (by linarith) hw hw1 hcpt
  · exact nonempty_homeomorph_cap (Or.inr rfl) hε (by linarith) hw hw1 hcpt
  · exact nonempty_homeomorph_saddle hε hεr hL hwc hw hw1 hw0 hwL hcpt

end LinkCobordism.HasMorseForm

end Canon
