import Canon.Other.Proofs.Lemmas.Knot.Framing
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Framings read in a frame along a curve

Two fields along a closed curve that are independent modulo the velocity turn an angle into a
framing. Angles with the same increment over a period give homotopic framings, and so do two
frames whose change of frame is triangular with positive diagonal modulo the velocity.

## Main results

* `isFraming_twoFieldFrame`, `areFramingsHomotopic_twoFieldFrame_of_lift`,
  `areFramingsHomotopic_twoFieldFrame_of_triangular`;
* `contDiff_insertArc`: a periodic curve with an arc replaced;
* `contDiff_turnStaircase`: a smooth function rising by a step in every period.
-/

noncomputable section

open Function Set Filter Real
open scoped ContDiff Topology

namespace Canon

private abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The field at angle `θ` in the frame `P`, `Q`. -/
def twoFieldFrame (P Q : ℝ → E3) (θ : ℝ → ℝ) (t : ℝ) : E3 := cos (θ t) • P t + sin (θ t) • Q t

/-- The fields `P`, `Q` along `γ` are independent modulo the velocity. -/
def IsFrameAlong (γ P Q : ℝ → E3) : Prop :=
  ∀ t a b r : ℝ, a • P t + b • Q t = r • deriv γ t → a = 0 ∧ b = 0

variable {γ P Q : ℝ → E3} {θ θ' : ℝ → ℝ} {k : ℤ}

/-- A field at an angle in a frame is smooth. -/
theorem contDiff_cos_smul_add_sin_smul {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {A B : X → E3} {f : X → ℝ} (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B)
    (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ fun x => cos (f x) • A x + sin (f x) • B x :=
  (hf.cos.smul hA).add (hf.sin.smul hB)

/-- An angle in a frame gives a framing. -/
theorem isFraming_twoFieldFrame (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q) (hθ : ContDiff ℝ ∞ θ)
    (hPp : Periodic P 1) (hQp : Periodic Q 1) (hθp : ∀ t, θ (t + 1) = θ t + k * (2 * π))
    (h : IsFrameAlong γ P Q) : IsFraming γ (twoFieldFrame P Q θ) where
  smooth := contDiff_cos_smul_add_sin_smul hP hQ hθ
  periodic t := by
    simp only [twoFieldFrame, hPp t, hQp t, hθp t, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  ne_smul_deriv t r e := by
    obtain ⟨h1, h2⟩ := h t _ _ r e
    have := sin_sq_add_cos_sq (θ t)
    rw [h1, h2] at this
    norm_num at this

/-- Angles with the same increment over a period give homotopic framings. -/
theorem areFramingsHomotopic_twoFieldFrame_of_lift (hP : ContDiff ℝ ∞ P) (hQ : ContDiff ℝ ∞ Q)
    (hθ : ContDiff ℝ ∞ θ) (hθ' : ContDiff ℝ ∞ θ') (hPp : Periodic P 1) (hQp : Periodic Q 1)
    (hθp : ∀ t, θ (t + 1) = θ t + k * (2 * π)) (hθ'p : ∀ t, θ' (t + 1) = θ' t + k * (2 * π))
    (h : IsFrameAlong γ P Q) :
    AreFramingsHomotopic γ (twoFieldFrame P Q θ) (twoFieldFrame P Q θ') := by
  refine ⟨fun l => twoFieldFrame P Q fun t => θ t + l * (θ' t - θ t),
    contDiff_cos_smul_add_sin_smul (hP.comp contDiff_snd) (hQ.comp contDiff_snd)
      ((hθ.comp contDiff_snd).add
        (contDiff_fst.mul ((hθ'.comp contDiff_snd).sub (hθ.comp contDiff_snd)))),
    fun l => isFraming_twoFieldFrame hP hQ (hθ.add (contDiff_const.mul (hθ'.sub hθ))) hPp hQp
      (fun t => by rw [hθp, hθ'p]; ring) h, by simp, ?_⟩
  funext t
  simp [twoFieldFrame]

/-- A frame changed triangularly with positive diagonal modulo the velocity gives homotopic
framings. -/
theorem areFramingsHomotopic_twoFieldFrame_of_triangular {A B : ℝ → E3} (hP : ContDiff ℝ ∞ P)
    (hQ : ContDiff ℝ ∞ Q) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (hθ : ContDiff ℝ ∞ θ)
    (hPp : Periodic P 1) (hQp : Periodic Q 1) (hAp : Periodic A 1) (hBp : Periodic B 1)
    (hθp : ∀ t, θ (t + 1) = θ t + k * (2 * π)) (h : IsFrameAlong γ P Q)
    (hchange : ∀ t, ∃ a r m p r' : ℝ, 0 < a ∧ 0 < m ∧ A t = a • P t + r • deriv γ t ∧
      B t = m • Q t + p • P t + r' • deriv γ t) :
    AreFramingsHomotopic γ (twoFieldFrame P Q θ) (twoFieldFrame A B θ) := by
  refine ⟨fun l => twoFieldFrame (fun t => P t + smoothTransition l • (A t - P t))
      (fun t => Q t + smoothTransition l • (B t - Q t)) θ,
    contDiff_cos_smul_add_sin_smul
      ((hP.comp contDiff_snd).add ((smoothTransition.contDiff.comp contDiff_fst).smul
        ((hA.comp contDiff_snd).sub (hP.comp contDiff_snd))))
      ((hQ.comp contDiff_snd).add ((smoothTransition.contDiff.comp contDiff_fst).smul
        ((hB.comp contDiff_snd).sub (hQ.comp contDiff_snd))))
      (hθ.comp contDiff_snd),
    fun l => isFraming_twoFieldFrame (hP.add ((hA.sub hP).const_smul _))
      (hQ.add ((hB.sub hQ).const_smul _)) hθ (fun t => by simp only [hAp t, hPp t])
      (fun t => by simp only [hBp t, hQp t]) hθp fun t x y s e => ?_, ?_, ?_⟩
  · obtain ⟨a, r, m, p, r', ha, hm, hAt, hBt⟩ := hchange t
    set l' := smoothTransition l
    have h0 : 0 ≤ l' := smoothTransition.nonneg l
    have h1 : l' ≤ 1 := smoothTransition.le_one l
    have e' : (x * (1 - l' + l' * a) + y * (l' * p)) • P t + (y * (1 - l' + l' * m)) • Q t =
        (s - x * (l' * r) - y * (l' * r')) • deriv γ t := by
      simp only [hAt, hBt] at e
      rw [← sub_eq_zero] at e ⊢
      rw [← e]
      module
    obtain ⟨hx, hy⟩ := h t _ _ _ e'
    have pos : ∀ c : ℝ, 0 < c → 0 < 1 - l' + l' * c := fun c hc => by
      rcases h0.eq_or_lt with h2 | h2
      · rw [← h2]; simp
      · linarith [mul_pos h2 hc]
    obtain rfl : y = 0 := (mul_eq_zero.1 hy).resolve_right (pos m hm).ne'
    refine ⟨(mul_eq_zero.1 (by simpa using hx)).resolve_right (pos a ha).ne', rfl⟩
  · funext t; simp [twoFieldFrame]
  · funext t; simp [twoFieldFrame]

/-- The periodic curve `g` with the piece of radius `r` about `1/8` replaced by `f`. -/
def insertArc {X : Type*} (r : ℝ) (f g : ℝ → X) (t : ℝ) : X :=
  if |Int.fract t - 1 / 8| ≤ r then f (Int.fract t) else g t

/-- A curve with an arc inserted is periodic. -/
theorem periodic_insertArc {X : Type*} {r : ℝ} {f g : ℝ → X} (hg : Periodic g 1) :
    Periodic (insertArc r f g) 1 := fun t => by
  rw [insertArc, insertArc, Int.fract_add_one, hg]

/-- Near a point outside the inserted arc the curve is unchanged. -/
theorem insertArc_eventuallyEq_of_lt {X : Type*} {P : Type*} [TopologicalSpace P] {r : ℝ}
    (hr : r < 1 / 8) {f g : P → ℝ → X} (p₀ : P) {t₀ : ℝ} (h : r < |Int.fract t₀ - 1 / 8|) :
    (fun q : P × ℝ => insertArc r (f q.1) (g q.1) q.2) =ᶠ[𝓝 (p₀, t₀)] fun q => g q.1 q.2 := by
  have hev : ∀ᶠ t in 𝓝 t₀, r < |Int.fract t - 1 / 8| := by
    rcases eq_or_ne (Int.fract t₀) 0 with h0 | h0
    · have hn : (⌊t₀⌋ : ℝ) = t₀ := by rw [Int.fract] at h0; linarith
      filter_upwards [Ioo_mem_nhds (show t₀ - 1 / 2 < t₀ by linarith)
        (show t₀ < t₀ + min (1 / 8 - r) (1 / 2) by
          linarith [lt_min (show (0 : ℝ) < 1 / 8 - r by linarith)
            (show (0 : ℝ) < 1 / 2 by norm_num)])] with t ht
      have hm₁ : min (1 / 8 - r) (1 / 2 : ℝ) ≤ 1 / 8 - r := min_le_left _ _
      have hm₂ : min (1 / 8 - r) (1 / 2 : ℝ) ≤ 1 / 2 := min_le_right _ _
      rcases le_or_gt t₀ t with hle | hlt
      · have hfl : ⌊t⌋ = ⌊t₀⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith [ht.2]⟩
        rw [Int.fract, hfl, hn, abs_sub_comm]
        exact lt_of_lt_of_le (by linarith [ht.2]) (le_abs_self _)
      · have hfl : ⌊t⌋ = ⌊t₀⌋ - 1 := Int.floor_eq_iff.2
          ⟨by push_cast; linarith [ht.1], by push_cast; linarith⟩
        rw [Int.fract, hfl]
        push_cast
        rw [hn]
        exact lt_of_lt_of_le (by linarith [ht.1]) (le_abs_self _)
    · exact (((continuousAt_fract (fun e => h0 (by rw [Int.fract]; linarith))).sub
        continuousAt_const).abs).eventually (lt_mem_nhds h)
  filter_upwards [continuous_snd.continuousAt.eventually hev] with q hq
  exact if_neg (not_le.2 hq)

/-- Near a point inside the region of agreement the curve is the inserted one. -/
theorem insertArc_eventuallyEq_of_mem {X : Type*} {P : Type*} [TopologicalSpace P] {r η : ℝ}
    (hη : η ≤ 1 / 8) {f g : P → ℝ → X} (hg : ∀ p, Periodic (g p) 1)
    (hfg : ∀ p t, r ≤ |t - 1 / 8| → |t - 1 / 8| < η → f p t = g p t) (p₀ : P) {t₀ : ℝ}
    (h : |Int.fract t₀ - 1 / 8| < η) :
    (fun q : P × ℝ => insertArc r (f q.1) (g q.1) q.2) =ᶠ[𝓝 (p₀, t₀)]
      fun q => f q.1 (q.2 - ⌊t₀⌋) := by
  obtain ⟨h1, h2⟩ := abs_lt.1 h
  rw [Int.fract] at h1 h2
  filter_upwards [continuous_snd.continuousAt.eventually
    (Ioo_mem_nhds (show (⌊t₀⌋ : ℝ) + (1 / 8 - η) < t₀ by linarith)
      (show t₀ < (⌊t₀⌋ : ℝ) + (1 / 8 + η) by linarith))] with q hq
  have hfl : ⌊q.2⌋ = ⌊t₀⌋ := Int.floor_eq_iff.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hfr : Int.fract q.2 = q.2 - ⌊t₀⌋ := by rw [Int.fract, hfl]
  rw [insertArc, hfr]
  split_ifs with hle
  · rfl
  · rw [hfg q.1 _ (not_le.1 hle).le (abs_lt.2 ⟨by linarith [hq.1], by linarith [hq.2]⟩),
      (hg q.1).sub_int_mul_eq (n := ⌊t₀⌋) |> fun e => show g q.1 (q.2 - ⌊t₀⌋) = g q.1 q.2 by
        simpa using e]

/-- A curve with an arc inserted that agrees with it near the ends of the arc is smooth. -/
theorem contDiff_insertArc {E P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup P] [NormedSpace ℝ P] {r η : ℝ} (hrη : r < η) (hη : η ≤ 1 / 8)
    {f g : P → ℝ → E} (hf : ContDiff ℝ ∞ fun q : P × ℝ => f q.1 q.2)
    (hg : ContDiff ℝ ∞ fun q : P × ℝ => g q.1 q.2) (hgp : ∀ p, Periodic (g p) 1)
    (hfg : ∀ p t, r ≤ |t - 1 / 8| → |t - 1 / 8| < η → f p t = g p t) :
    ContDiff ℝ ∞ fun q : P × ℝ => insertArc r (f q.1) (g q.1) q.2 := by
  refine contDiff_iff_contDiffAt.2 fun ⟨p₀, t₀⟩ => ?_
  by_cases h : |Int.fract t₀ - 1 / 8| < η
  · exact ((hf.comp
      (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))).contDiffAt).congr_of_eventuallyEq
      (insertArc_eventuallyEq_of_mem hη hgp hfg p₀ h)
  · exact hg.contDiffAt.congr_of_eventuallyEq
      (insertArc_eventuallyEq_of_lt (hrη.trans_le hη) p₀ (lt_of_lt_of_le hrη (not_lt.1 h)))

/-- The function rising as `f` in every period. -/
def turnStaircase (n : ℤ) (f : ℝ → ℝ) (t : ℝ) : ℝ := n * ⌊t⌋ + f (Int.fract t)

/-- The turnStaircase rises by `n` over a period. -/
theorem turnStaircase_add_one (n : ℤ) (f : ℝ → ℝ) (t : ℝ) :
    turnStaircase n f (t + 1) = turnStaircase n f t + n := by
  simp only [turnStaircase, Int.floor_add_one, Int.fract_add_one]
  push_cast
  ring

/-- A function that is `0` near zero and `n` near one gives a smooth turnStaircase. -/
theorem contDiff_turnStaircase {n : ℤ} {f : ℝ → ℝ} {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1)
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ t ≤ κ, f t = 0) (h1 : ∀ t, 1 - κ ≤ t → f t = n) :
    ContDiff ℝ ∞ (turnStaircase n f) := by
  refine contDiff_iff_contDiffAt.2 fun t => ?_
  rcases eq_or_ne (Int.fract t) 0 with ht | ht
  · refine (contDiffAt_const (c := (n : ℝ) * ⌊t⌋)).congr_of_eventuallyEq ?_
    have hn : (⌊t⌋ : ℝ) = t := by rw [Int.fract] at ht; linarith
    filter_upwards [Ioo_mem_nhds (show t - κ < t by linarith) (show t < t + κ by linarith)]
      with x hx
    rcases le_or_gt t x with h | h
    · have hfl : ⌊x⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨by linarith, by linarith [hx.2]⟩
      rw [turnStaircase, hfl, h0 _ (by rw [Int.fract, hfl]; linarith [hx.2]), add_zero]
    · have hfl : ⌊x⌋ = ⌊t⌋ - 1 :=
        Int.floor_eq_iff.2 ⟨by push_cast; linarith [hx.1], by push_cast; linarith⟩
      rw [turnStaircase, hfl, h1 _ (by rw [Int.fract, hfl]; push_cast; linarith [hx.1])]
      push_cast
      ring
  · have hpos : 0 < Int.fract t := lt_of_le_of_ne (Int.fract_nonneg t) (Ne.symm ht)
    refine ((contDiffAt_const (c := (n : ℝ) * ⌊t⌋)).add
      (hf.contDiffAt.comp t (contDiffAt_id.sub (contDiffAt_const (c := (⌊t⌋ : ℝ))))))
          |>.congr_of_eventuallyEq ?_
    filter_upwards [Ioo_mem_nhds (show (⌊t⌋ : ℝ) < t by rw [Int.fract] at hpos; linarith)
      (Int.lt_floor_add_one t)] with x hx
    have hfl : ⌊x⌋ = ⌊t⌋ := Int.floor_eq_iff.2 ⟨hx.1.le, hx.2⟩
    simp [turnStaircase, Int.fract, hfl, sub_eq_add_neg]

end Canon
