import Mathlib.Analysis.Complex.CoveringMap
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# An injective map of a square keeps the direction of its bottom edge

Let `h` be an injective continuous map of the square `[-1,1]²` to the plane that sends the bottom
side, and nothing else, to the lowest line of the image, and that has positive Jacobian at the
centre. Then `h` is increasing along the bottom side. The proof turns a chord with its lower end
on the bottom side through a half turn and shrinks it to the centre.
-/

noncomputable section

open Set Filter Topology Complex

namespace BoundaryEdgeOrder

/-- A continuous family of non-zero paths from `1` to `-1`, indexed by `[0,1]`, cannot start in the
lower half plane and end in the upper one. -/
theorem not_lower_and_upper (Q : C(ℝ × ℝ, ℂ)) (hne : ∀ x, Q x ≠ 0)
    (h0 : ∀ s, Q (s, 0) = 1) (h1 : ∀ s, Q (s, 1) = -1)
    (hlo : ∀ θ ∈ Ioo (0 : ℝ) 1, (Q (0, θ)).im < 0)
    (hup : ∀ θ ∈ Ioo (0 : ℝ) 1, 0 < (Q (1, θ)).im) : False := by
  obtain ⟨f, ⟨-, hf⟩, -⟩ := isCoveringMapOn_exp.existsUnique_continuousMap_lifts Q
    (a₀ := ((0 : ℝ), (0 : ℝ))) (e₀ := (0 : ℂ)) (by rw [exp_zero, h0]) hne
  let A : ℝ → ℝ → ℝ := fun s θ => (f (s, θ) - f (s, 0)).im
  have hexp (s θ : ℝ) : exp (f (s, θ) - f (s, 0)) = Q (s, θ) := by
    have e1 := congrFun hf (s, θ)
    have e2 := congrFun hf (s, 0)
    simp only [Function.comp_apply] at e1 e2
    rw [exp_sub, e1, e2, h0, div_one]
  have him (s θ : ℝ) : (Q (s, θ)).im =
      Real.exp (f (s, θ) - f (s, 0)).re * Real.sin (A s θ) := by
    rw [← hexp, exp_im]
  have hcos (s : ℝ) : Real.cos (A s 1) < 0 := by
    have := congrArg Complex.re ((hexp s 1).trans (h1 s))
    rw [exp_re] at this
    by_contra hc
    have : 0 ≤ (-1 : ℂ).re := this ▸ mul_nonneg (Real.exp_pos _).le (not_lt.1 hc)
    norm_num at this
  have hA (s : ℝ) : Continuous (A s) :=
    continuous_im.comp (((map_continuous f).comp (by fun_prop)).sub continuous_const)
  have hA' : Continuous fun s => A s 1 :=
    continuous_im.comp (((map_continuous f).comp (by fun_prop)).sub
      ((map_continuous f).comp (by fun_prop)))
  have hA0 (s : ℝ) : A s 0 = 0 := by simp [A]
  have hneg : A 0 1 < 0 := by
    by_contra hc
    have h2 : Real.pi / 2 < A 0 1 := by
      by_contra hd
      exact (hcos 0).not_ge (Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [not_lt.1 hc, Real.pi_pos], not_lt.1 hd⟩)
    obtain ⟨θ, hθ, hθ'⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 from zero_le_one)
      (hA 0).continuousOn ⟨show A 0 0 < Real.pi / 2 by rw [hA0]; positivity, h2⟩
    have := hlo θ hθ
    rw [him, hθ', Real.sin_pi_div_two, mul_one] at this
    exact (Real.exp_pos _).not_ge this.le
  have hpos : 0 < A 1 1 := by
    by_contra hc
    have h2 : A 1 1 < -(Real.pi / 2) := by
      by_contra hd
      exact (hcos 1).not_ge (Real.cos_nonneg_of_mem_Icc
        ⟨not_lt.1 hd, by linarith [not_lt.1 hc, Real.pi_pos]⟩)
    obtain ⟨θ, hθ, hθ'⟩ := intermediate_value_Ioo' (show (0 : ℝ) ≤ 1 from zero_le_one)
      (hA 1).continuousOn ⟨h2, show -(Real.pi / 2) < A 1 0 by rw [hA0]; linarith [Real.pi_pos]⟩
    have := hup θ hθ
    rw [him, hθ', Real.sin_neg, Real.sin_pi_div_two] at this
    linarith [Real.exp_pos (f (1, θ) - f (1, 0)).re]
  obtain ⟨s, -, hs⟩ := intermediate_value_Ioo (show (0 : ℝ) ≤ 1 from zero_le_one)
    hA'.continuousOn ⟨hneg, hpos⟩
  have := hcos s
  rw [show A s 1 = 0 from hs, Real.cos_zero] at this
  linarith

/-- The square `[-1,1]²`. -/
def square : Set (ℝ × ℝ) := Icc (-1 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1

/-- Scaling the square towards its centre stays in the square. -/
theorem smul_mem_square {a : ℝ × ℝ} (ha : a ∈ square) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    t • a ∈ square :=
  Convex.smul_mem_of_zero_mem ((convex_Icc _ _).prod (convex_Icc _ _))
    (show (0 : ℝ × ℝ) ∈ square from ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩) ha ht

/-- The difference quotient of `h` at the centre along `a`, with the derivative `D` at `t = 0`. -/
def slope (h : ℝ × ℝ → ℂ) (D : ℝ × ℝ →L[ℝ] ℂ) (p : (ℝ × ℝ) × ℝ) : ℂ :=
  if p.2 = 0 then D p.1 else (p.2 : ℂ)⁻¹ * (h (p.2 • p.1) - h 0)

/-- The difference quotient is continuous on the square times `[0,1]`. -/
theorem continuousOn_slope {h : ℝ × ℝ → ℂ} {D : ℝ × ℝ →L[ℝ] ℂ} (hc : ContinuousOn h square)
    (hd : HasFDerivAt h D 0) : ContinuousOn (slope h D) (square ×ˢ Icc (0 : ℝ) 1) := by
  rintro ⟨a, t⟩ ⟨ha, ht⟩
  rcases ht.1.lt_or_eq with htp | rfl
  · have e : slope h D =ᶠ[𝓝[square ×ˢ Icc (0 : ℝ) 1] (a, t)]
        fun p => (p.2 : ℂ)⁻¹ * (h (p.2 • p.1) - h 0) := by
      filter_upwards [nhdsWithin_le_nhds ((continuous_snd.tendsto (a, t)).eventually_ne htp.ne')]
        with p hp using if_neg hp
    refine ContinuousWithinAt.congr_of_eventuallyEq ?_ e (if_neg htp.ne')
    have hin : MapsTo (fun p : (ℝ × ℝ) × ℝ => p.2 • p.1) (square ×ˢ Icc (0 : ℝ) 1) square :=
      fun p hp => smul_mem_square hp.1 hp.2
    exact ((Complex.continuous_ofReal.comp continuous_snd).continuousAt.inv₀
      (Complex.ofReal_ne_zero.2 htp.ne')).continuousWithinAt.mul
      ((ContinuousWithinAt.comp (f := fun p : (ℝ × ℝ) × ℝ => p.2 • p.1) (g := h)
        (hc _ (hin ⟨ha, ht⟩)) (continuous_snd.smul continuous_fst).continuousWithinAt
        hin).sub continuousWithinAt_const)
  · refine ContinuousAt.continuousWithinAt ?_
    rw [ContinuousAt, Metric.tendsto_nhds_nhds]
    intro ε hε
    have hl := (hasFDerivAt_iff_isLittleO_nhds_zero.1 hd).def
      (c := ε / (2 * (‖a‖ + 1))) (by positivity)
    obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hl
    obtain ⟨η, hη, hη'⟩ := Metric.continuousAt_iff.1 (D.continuous.continuousAt (x := a))
      (ε / 2) (show (0 : ℝ) < ε / 2 by positivity)
    refine ⟨min (min η 1) (δ / (‖a‖ + 1)), lt_min (lt_min hη one_pos) (by positivity), ?_⟩
    rintro ⟨b, t⟩ hbt
    rw [Prod.dist_eq, max_lt_iff, lt_min_iff, lt_min_iff, lt_min_iff, lt_min_iff] at hbt
    obtain ⟨⟨⟨hb, hb1⟩, -⟩, -, htd⟩ := hbt
    have hD : dist (D b) (D a) < ε / 2 := hη' hb
    simp only [slope, if_true]
    split_ifs with h0
    · linarith
    · have hbn : ‖b‖ ≤ ‖a‖ + 1 := by
        linarith [norm_le_norm_add_norm_sub' b a, dist_eq_norm b a]
      have hsmall : dist (t • b) (0 : ℝ × ℝ) < δ := by
        rw [dist_zero_right, norm_smul]
        rw [dist_zero_right] at htd
        calc ‖t‖ * ‖b‖ ≤ ‖t‖ * (‖a‖ + 1) := mul_le_mul_of_nonneg_left hbn (norm_nonneg _)
          _ < δ := (lt_div_iff₀ (by positivity)).1 htd
      have hr := hδ' hsmall
      rw [zero_add] at hr
      have ht0 : (0 : ℝ) < ‖t‖ := norm_pos_iff.2 h0
      have key : ‖(t : ℂ)⁻¹ * (h (t • b) - h 0) - D b‖ ≤ ε / 2 := by
        have e : (t : ℂ)⁻¹ * (h (t • b) - h 0) - D b =
            (t : ℂ)⁻¹ * (h (t • b) - h 0 - D (t • b)) := by
          rw [map_smul, Complex.real_smul]
          field_simp [Complex.ofReal_ne_zero.2 h0]
        rw [e, norm_mul, norm_inv, Complex.norm_real, inv_mul_le_iff₀ ht0]
        refine hr.trans ?_
        rw [norm_smul, mul_comm ‖t‖ (ε / 2), ← mul_assoc]
        refine le_trans ?_ (le_of_eq rfl)
        calc ε / (2 * (‖a‖ + 1)) * ‖t‖ * ‖b‖
            ≤ ε / (2 * (‖a‖ + 1)) * ‖t‖ * (‖a‖ + 1) :=
              mul_le_mul_of_nonneg_left hbn (by positivity)
          _ = ε / 2 * ‖t‖ := by field_simp
      calc dist ((t : ℂ)⁻¹ * (h (t • b) - h 0)) (D a)
          ≤ dist ((t : ℂ)⁻¹ * (h (t • b) - h 0)) (D b) + dist (D b) (D a) := dist_triangle _ _ _
        _ < ε := by rw [dist_eq_norm]; linarith

/-- **The bottom side keeps its direction.** A continuous injective `h` of `[-1,1]²` to the plane
with positive Jacobian at `0`, which sends the bottom side to the line `Im = -1` and every other
point above it, is increasing along the bottom side. -/
theorem re_lt_re (h : ℝ × ℝ → ℂ) (D : ℝ × ℝ →L[ℝ] ℂ) (hc : ContinuousOn h square)
    (hinj : InjOn h square) (hd : HasFDerivAt h D 0)
    (hdet : 0 < (D (1, 0)).re * (D (0, 1)).im - (D (1, 0)).im * (D (0, 1)).re)
    (hbot : ∀ x ∈ Icc (-1 : ℝ) 1, (h (x, -1)).im = -1)
    (habove : ∀ p ∈ square, -1 < p.2 → -1 < (h p).im)
    {x x' : ℝ} (hx : x ∈ Icc (-1 : ℝ) 1) (hx' : x' ∈ Icc (-1 : ℝ) 1) (hxx : x < x') :
    (h (x, -1)).re < (h (x', -1)).re := by
  by_contra hcon
  have hm : ∀ y ∈ Icc (-1 : ℝ) 1, (y, (-1 : ℝ)) ∈ square :=
    fun y hy => ⟨hy, le_rfl, by norm_num⟩
  have hlt : (h (x', -1)).re < (h (x, -1)).re := by
    refine (not_lt.1 hcon).lt_of_ne fun he => hxx.ne' ?_
    exact congrArg Prod.fst (hinj (hm x' hx') (hm x hx)
      (Complex.ext he (by rw [hbot x hx, hbot x' hx'])))
  obtain ⟨m, hm'⟩ : ∃ m, m = (x + x') / 2 := ⟨_, rfl⟩
  obtain ⟨r, hr'⟩ : ∃ r, r = (x' - x) / 2 := ⟨_, rfl⟩
  have hr : 0 < r := by linarith
  have hxm : m - r = x := by linarith
  have hxm' : m + r = x' := by linarith
  have hr1 : r ≤ 1 := by linarith [hx.1, hx'.2]
  let ct : ℝ → ℝ := fun a => Real.pi * (max 0 (min a 1))
  let A : ℝ → ℝ × ℝ := fun a => (m + r * Real.cos (ct a), -1 + 2 * r * Real.sin (ct a))
  let B : ℝ → ℝ × ℝ := fun a => (m - r * Real.cos (ct a), -1)
  have hct (a : ℝ) : ct a ∈ Icc 0 Real.pi :=
    ⟨mul_nonneg Real.pi_pos.le (le_max_left _ _),
      mul_le_of_le_one_right Real.pi_pos.le (max_le zero_le_one (min_le_right _ _))⟩
  have hsin (a : ℝ) : 0 ≤ Real.sin (ct a) := Real.sin_nonneg_of_mem_Icc (hct a)
  have hcoord (a : ℝ) : |r * Real.cos (ct a)| ≤ r := by
    rw [abs_mul, abs_of_pos hr]
    exact mul_le_of_le_one_right hr.le (Real.abs_cos_le_one _)
  have hA (a : ℝ) : A a ∈ square := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hcoord a)
    refine ⟨⟨by dsimp [A]; linarith [hx.1], by dsimp [A]; linarith [hx'.2]⟩, ?_, ?_⟩ <;>
      dsimp [A] <;> nlinarith [hsin a, Real.sin_le_one (ct a)]
  have hB (a : ℝ) : B a ∈ square := by
    obtain ⟨h1, h2⟩ := abs_le.1 (hcoord a)
    exact ⟨⟨by dsimp [B]; linarith [hx.1], by dsimp [B]; linarith [hx'.2]⟩, le_rfl, by norm_num⟩
  have hAB (a : ℝ) : A a ≠ B a := fun e => by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    dsimp [A, B] at e1 e2
    have c0 : Real.cos (ct a) = 0 := by nlinarith
    have s0 : Real.sin (ct a) = 0 := by nlinarith
    nlinarith [Real.sin_sq_add_cos_sq (ct a)]
  let u : ℝ → ℝ := fun s => 1 - max 0 (min s 1)
  have hu (s : ℝ) : u s ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [max_le zero_le_one (min_le_right s 1)],
      by linarith [le_max_left (0 : ℝ) (min s 1)]⟩
  let G : ℝ × ℝ → ℂ := fun p => slope h D (A p.2, u p.1) - slope h D (B p.2, u p.1)
  have hDinj (v : ℝ × ℝ) (hv : D v = 0) : v = 0 := by
    have e : D v = v.1 • D (1, 0) + v.2 • D (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      exact Prod.ext (by simp) (by simp)
    rw [e] at hv
    have e1 := congrArg Complex.re hv
    have e2 := congrArg Complex.im hv
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul, Complex.zero_re, Complex.zero_im] at e1 e2
    have a1 : v.1 * ((D (1, 0)).re * (D (0, 1)).im - (D (1, 0)).im * (D (0, 1)).re) = 0 := by
      linear_combination (D (0, 1)).im * e1 - (D (0, 1)).re * e2
    have a2 : v.2 * ((D (1, 0)).re * (D (0, 1)).im - (D (1, 0)).im * (D (0, 1)).re) = 0 := by
      linear_combination (D (1, 0)).re * e2 - (D (1, 0)).im * e1
    exact Prod.ext ((mul_eq_zero.1 a1).resolve_right hdet.ne')
      ((mul_eq_zero.1 a2).resolve_right hdet.ne')
  have hG (p : ℝ × ℝ) : G p ≠ 0 := by
    intro h0
    by_cases ht : u p.1 = 0
    · simp only [G, slope, ht, if_true, ← map_sub] at h0
      exact hAB p.2 (sub_eq_zero.1 (hDinj _ h0))
    · change slope h D (A p.2, u p.1) - slope h D (B p.2, u p.1) = 0 at h0
      rw [slope, slope, if_neg ht, if_neg ht, ← mul_sub, sub_sub_sub_cancel_right] at h0
      have h2 := (mul_eq_zero.1 h0).resolve_left (inv_ne_zero (Complex.ofReal_ne_zero.2 ht))
      have := hinj (smul_mem_square (hA _) (hu _)) (smul_mem_square (hB _) (hu _))
        (sub_eq_zero.1 h2)
      exact hAB p.2 (smul_right_injective _ ht this)
  have hGc : Continuous G := by
    have hk := continuousOn_slope hc hd
    have hu' : Continuous u := by fun_prop
    exact (hk.comp_continuous ((show Continuous A by fun_prop).comp continuous_snd |>.prodMk
      (hu'.comp continuous_fst)) fun p => ⟨hA _, hu _⟩).sub
      (hk.comp_continuous ((show Continuous B by fun_prop).comp continuous_snd |>.prodMk
      (hu'.comp continuous_fst)) fun p => ⟨hB _, hu _⟩)
  have ct0 : ct 0 = 0 := by simp [ct]
  have ct1 : ct 1 = Real.pi := by simp [ct]
  have hA1 : A 1 = B 0 := by
    simp only [A, B, ct0, ct1, Real.cos_pi, Real.sin_pi, Real.cos_zero]
    exact Prod.ext (by ring) (by ring)
  have hB1 : B 1 = A 0 := by
    simp only [A, B, ct0, ct1, Real.cos_pi, Real.cos_zero, Real.sin_zero]
    exact Prod.ext (by ring) (by ring)
  let Q : C(ℝ × ℝ, ℂ) := ⟨fun p => G p / G (p.1, 0),
    hGc.div (hGc.comp (by fun_prop)) fun p => hG _⟩
  refine not_lower_and_upper Q (fun p => div_ne_zero (hG _) (hG _)) (fun s => div_self (hG _))
    (fun s => ?_) (fun θ hθ => ?_) (fun θ hθ => ?_)
  · show G (s, 1) / G (s, 0) = -1
    have : G (s, 1) = -G (s, 0) := by simp only [G, hA1, hB1, neg_sub]
    rw [this, neg_div, div_self (hG _)]
  · have u0 : u 0 = 1 := by simp [u]
    have hθc : ct θ = Real.pi * θ := by simp [ct, hθ.1.le, hθ.2.le]
    have hG0 (a : ℝ) : G (0, a) = h (A a) - h (B a) := by
      simp [G, slope, u0]
    have eA : A 0 = (x', -1) := by simp [A, ct0, hxm']
    have eB : B 0 = (x, -1) := by simp [B, ct0, hxm]
    show (G (0, θ) / G (0, 0)).im < 0
    rw [hG0 θ, hG0 0, eA, eB]
    have hz : h (x', -1) - h (x, -1) = (((h (x', -1)).re - (h (x, -1)).re : ℝ) : ℂ) :=
      Complex.ext (by simp) (by simp [hbot x hx, hbot x' hx'])
    rw [hz, Complex.div_ofReal_im]
    refine div_neg_of_pos_of_neg ?_ (sub_neg.2 hlt)
    have hpos : -1 < (A θ).2 := by
      have := Real.sin_pos_of_pos_of_lt_pi (show 0 < ct θ by rw [hθc]; exact mul_pos Real.pi_pos hθ.1)
        (by rw [hθc]; exact mul_lt_of_lt_one_right Real.pi_pos hθ.2)
      dsimp [A]
      nlinarith
    rw [Complex.sub_im, hbot _ (hB θ).1]
    linarith [habove _ (hA θ) hpos]
  · have u1 : u 1 = 0 := by simp [u]
    have hθc : ct θ = Real.pi * θ := by simp [ct, hθ.1.le, hθ.2.le]
    have hG1 (a : ℝ) : G (1, a) = ((2 * r : ℝ) : ℂ) *
        (Real.cos (ct a) • D (1, 0) + Real.sin (ct a) • D (0, 1)) := by
      simp only [G, slope, u1, if_true, ← map_sub]
      rw [← map_smul, ← map_smul, ← map_add, ← Complex.real_smul, ← map_smul]
      congr 1
      simp only [A, B]
      exact Prod.ext (by simp; ring) (by simp [mul_assoc])
    show 0 < (G (1, θ) / G (1, 0)).im
    rw [hG1 θ, hG1 0, ct0, Real.cos_zero, Real.sin_zero, one_smul, zero_smul, add_zero,
      mul_div_mul_left _ _ (Complex.ofReal_ne_zero.2 (by positivity))]
    have hs := Real.sin_pos_of_pos_of_lt_pi
      (show 0 < ct θ by rw [hθc]; exact mul_pos Real.pi_pos hθ.1)
      (by rw [hθc]; exact mul_lt_of_lt_one_right Real.pi_pos hθ.2)
    have hn : 0 < Complex.normSq (D (1, 0)) := Complex.normSq_pos.2 fun h0 => by
      simpa using congrArg Prod.fst (hDinj _ h0)
    rw [Complex.div_im, ← sub_div]
    refine div_pos ?_ hn
    simp only [Complex.add_re, Complex.add_im, Complex.real_smul, Complex.re_ofReal_mul,
      Complex.im_ofReal_mul]
    nlinarith [mul_pos hs hdet]

end BoundaryEdgeOrder
