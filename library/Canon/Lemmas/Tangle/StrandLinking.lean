/-
The linking integral of two strands of a box: the Gauss linking integral of the two closed-up
strands.  It is constant along families of disjoint strands, jumps by `8π` times the sign of
the crossing when one strand passes through the other, and is an invariant of string links up to
isotopy with fixed end points.  Along an unfolding of a singular string link it satisfies the
skein relation of the linking number: resolving a double point that joins the two strings
positively instead of negatively raises it by `8π`, and the other double points do not matter.
On a complete resolution the linking integral is its value on the all-negative resolution plus
`8π` for every positively resolved double point joining the two strings, so the alternating sum
of a function of it is a forward difference: it vanishes for powers below the number of double
points, and does not vanish for the power equal to that number or for the exponential.
-/
import Canon.Lemmas.Analysis.GaussLinking.ArcClosure
import Canon.Lemmas.Analysis.GaussLinking.JumpFormula
import Canon.Lemmas.Tangle.Reparam
import Canon.Tangle.Isotopy
import Canon.Tangle.StringLink
import Canon.Tangle.SingularStringLink
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Nat.Choose.Sum

open Set Filter Topology
open scoped ContDiff

namespace TangleB.Curve

open GaussLinking

/-! ### Strands and their closed-up curves -/

/-- The curve `γ` is a strand over the point `x` in the box of height `h`: it runs from
`(x, 0, h)` to `(x, 0, 0)` and stays, between the parameters `0` and `1`, strictly between the
planes `y = -1` and `y = 1` and strictly between the planes `z = 0` and `z = h`. -/
def IsStrandOver (h x : ℝ) (γ : ℝ → ℝ × ℝ × ℝ) : Prop :=
  γ 0 = (x, 0, h) ∧ γ 1 = (x, 0, 0) ∧
    ∀ t ∈ Ioo (0 : ℝ) 1, -1 < (γ t).2.1 ∧ (γ t).2.1 < 1 ∧ 0 < (γ t).2.2 ∧ (γ t).2.2 < h

/-- The linking integral of two strands: the Gauss linking integral of the two curves closed up
by their translates by `(0, 3, 0)`.  For strands of a box over distinct points it is constant
as long as the strands stay disjoint and changes by `8π` when one strand passes through the
other, each crossing of the strands being seen once between the strands and once between the
translates. -/
noncomputable def strandLinking (γ₀ γ₁ : ℝ → ℝ × ℝ × ℝ) : ℝ :=
  gaussLinking 1 (closeUp 3 γ₀) (closeUp 3 γ₁)

/-- A point of a strand that lies over a point of a strand over another point, at the same
height, is not an end point. -/
theorem IsStrandOver.mem_Ioo_of_eq {h x x' : ℝ} (hx : x ≠ x') {γ γ' : ℝ → ℝ × ℝ × ℝ}
    (hγ : IsStrandOver h x γ) (hγ' : IsStrandOver h x' γ') {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (hs' : s' ∈ Icc (0 : ℝ) 1) (e1 : (γ s).1 = (γ' s').1) (e3 : (γ s).2.2 = (γ' s').2.2) :
    s ∈ Ioo (0 : ℝ) 1 := by
  by_contra hcon
  have hs01 : s = 0 ∨ s = 1 := by
    rcases hs.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    rcases hs.2.eq_or_lt with h1 | h1
    · exact Or.inr h1
    · exact absurd ⟨h0, h1⟩ hcon
  have hz : (γ s).2.2 = h ∨ (γ s).2.2 = 0 := by
    rcases hs01 with rfl | rfl
    · left; rw [hγ.1]
    · right; rw [hγ.2.1]
  have hxs : (γ s).1 = x := by
    rcases hs01 with rfl | rfl
    · rw [hγ.1]
    · rw [hγ.2.1]
  have hs'01 : s' = 0 ∨ s' = 1 := by
    by_contra hc
    push Not at hc
    have hm : s' ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne hs'.1 (Ne.symm hc.1), lt_of_le_of_ne hs'.2 hc.2⟩
    have hb := hγ'.2.2 s' hm
    rcases hz with hz | hz
    · linarith [hb.2.2.2]
    · linarith [hb.2.2.1]
  have hxs' : (γ' s').1 = x' := by
    rcases hs'01 with rfl | rfl
    · rw [hγ'.1]
    · rw [hγ'.2.1]
  exact hx (by rw [← hxs, e1, hxs'])

/-- The closed-up curves of two strands over distinct points meet only where the strands meet:
at a common point the two curves are both on the strands or both on the translates, at
parameters of the strands that are not end points and have the same image. -/
theorem IsStrandOver.closeUp_eq {h x₀ x₁ : ℝ} (hx : x₀ ≠ x₁) {γ₀ γ₁ : ℝ → ℝ × ℝ × ℝ}
    (h₀ : IsStrandOver h x₀ γ₀) (h₁ : IsStrandOver h x₁ γ₁) {t t' : ℝ}
    (he : closeUp 3 γ₀ t = closeUp 3 γ₁ t') :
    γ₀ (closeParam t) = γ₁ (closeParam t') ∧ closeParam t ∈ Ioo (0 : ℝ) 1 ∧
      closeParam t' ∈ Ioo (0 : ℝ) 1 ∧
      ((closeOffset t = 0 ∧ closeOffset t' = 0) ∨ (closeOffset t = 1 ∧ closeOffset t' = 1)) := by
  have e1 : (γ₀ (closeParam t)).1 = (γ₁ (closeParam t')).1 := by
    have := congrArg Prod.fst he
    rwa [closeUp_fst, closeUp_fst] at this
  have e2 : (γ₀ (closeParam t)).2.1 + 3 * closeOffset t =
      (γ₁ (closeParam t')).2.1 + 3 * closeOffset t' := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.1) he
    simpa only [closeUp_snd_fst] using this
  have e3 : (γ₀ (closeParam t)).2.2 = (γ₁ (closeParam t')).2.2 := by
    have := congrArg (fun q : ℝ × ℝ × ℝ => q.2.2) he
    simpa only [closeUp_snd_snd] using this
  have hP : closeParam t ∈ Ioo (0 : ℝ) 1 :=
    h₀.mem_Ioo_of_eq hx h₁ (closeParam_mem_Icc t) (closeParam_mem_Icc t') e1 e3
  have hP' : closeParam t' ∈ Ioo (0 : ℝ) 1 :=
    h₁.mem_Ioo_of_eq hx.symm h₀ (closeParam_mem_Icc t') (closeParam_mem_Icc t) e1.symm e3.symm
  have hy := h₀.2.2 _ hP
  have hy' := h₁.2.2 _ hP'
  have hO : closeOffset t = 0 ∨ closeOffset t = 1 := by
    rcases closeOffset_or_closeParam t with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hP.1.ne'
    · exact absurd h hP.2.ne
  have hO' : closeOffset t' = 0 ∨ closeOffset t' = 1 := by
    rcases closeOffset_or_closeParam t' with h | h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd h hP'.1.ne'
    · exact absurd h hP'.2.ne
  have hOO : closeOffset t = closeOffset t' := by
    rcases hO with h | h <;> rcases hO' with h' | h' <;> rw [h, h'] at e2 ⊢ <;>
      linarith [hy.1, hy.2.1, hy'.1, hy'.2.1]
  refine ⟨?_, hP, hP', ?_⟩
  · refine Prod.ext e1 (Prod.ext ?_ e3)
    rw [hOO] at e2
    linarith
  · rcases hO with h | h
    · exact Or.inl ⟨h, hOO ▸ h⟩
    · exact Or.inr ⟨h, hOO ▸ h⟩

/-- **Invariance of the linking integral of two strands.** Along a twice continuously
differentiable family of pairs of strands over two distinct points, the linking integral takes
the same value at two parameters if the two strands are disjoint for all parameters in
between. -/
theorem strandLinking_eq_of_disjoint {g₀ g₁ : ℝ → ℝ → ℝ × ℝ × ℝ} {h x₀ x₁ a b : ℝ}
    (hx : x₀ ≠ x₁) (hg₀ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₀ p.1 p.2)
    (hg₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2)
    (hs₀ : ∀ u ∈ uIcc a b, IsStrandOver h x₀ (g₀ u))
    (hs₁ : ∀ u ∈ uIcc a b, IsStrandOver h x₁ (g₁ u))
    (hne : ∀ u ∈ uIcc a b, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, g₀ u s ≠ g₁ u t) :
    strandLinking (g₀ a) (g₁ a) = strandLinking (g₀ b) (g₁ b) := by
  have k₀ : ContDiff ℝ 2 fun p : ℝ × ℝ => closeUp 3 (g₀ p.1) p.2 := by
    exact_mod_cast contDiff_closeUp_family (n := 2) 3 (by exact_mod_cast hg₀)
  have k₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => closeUp 3 (g₁ p.1) p.2 := by
    exact_mod_cast contDiff_closeUp_family (n := 2) 3 (by exact_mod_cast hg₁)
  exact gaussLinking_eq_of_disjoint_on_uIcc (c₁ := fun u => closeUp 3 (g₀ u))
    (c₂ := fun u => closeUp 3 (g₁ u)) k₀ k₁ (fun u s => closeUp_periodic 3 (g₀ u) s)
    (fun u s => closeUp_periodic 3 (g₁ u) s) (fun v hv s t he => by
      obtain ⟨e, hP, hP', -⟩ := IsStrandOver.closeUp_eq hx (hs₀ v hv) (hs₁ v hv) he
      exact hne v hv _ hP _ hP' e)

/-! ### The parameters of the closed-up curve over a point of the strand -/

/-- Between `0` and `1` the smooth transition has positive derivative. -/
theorem exists_pos_hasDerivAt_smoothTransition {x : ℝ} (h0 : 0 < x) (h1 : x < 1) :
    ∃ d : ℝ, 0 < d ∧ HasDerivAt Real.smoothTransition d x := by
  have hf := expNegInvGlue_hasDerivAt_of_pos h0
  have hg : HasDerivAt (fun y : ℝ => expNegInvGlue (1 - y))
      (-(expNegInvGlue (1 - x) * ((1 - x) ^ 2)⁻¹)) x := by
    have h := expNegInvGlue_hasDerivAt_of_pos (x := 1 - x) (by linarith)
    have h' := h.comp x ((hasDerivAt_id x).const_sub 1)
    simpa [Function.comp_def] using h'
  have hden : expNegInvGlue x + expNegInvGlue (1 - x) ≠ 0 :=
    (Real.smoothTransition.pos_denom x).ne'
  have h : HasDerivAt (fun y : ℝ => expNegInvGlue y / (expNegInvGlue y + expNegInvGlue (1 - y)))
      _ x := hf.div (hf.add hg) hden
  refine ⟨_, ?_, h⟩
  have p1 : 0 < expNegInvGlue x := expNegInvGlue.pos_of_pos h0
  have p2 : 0 < expNegInvGlue (1 - x) := expNegInvGlue.pos_of_pos (by linarith)
  have q1 : 0 < (x ^ 2)⁻¹ := by positivity
  have q2 : 0 < ((1 - x) ^ 2)⁻¹ := inv_pos.mpr (pow_pos (by linarith) 2)
  refine div_pos ?_ (by positivity)
  have e : expNegInvGlue x * (x ^ 2)⁻¹ * (expNegInvGlue x + expNegInvGlue (1 - x)) -
      expNegInvGlue x * (expNegInvGlue x * (x ^ 2)⁻¹ +
        -(expNegInvGlue (1 - x) * ((1 - x) ^ 2)⁻¹)) =
      expNegInvGlue x * (x ^ 2)⁻¹ * expNegInvGlue (1 - x) +
        expNegInvGlue x * expNegInvGlue (1 - x) * ((1 - x) ^ 2)⁻¹ := by ring
  rw [e]
  positivity

/-- The parameter along the arc of the closed-up curve is symmetric about the time `1/4`. -/
theorem closeParam_half_sub (t : ℝ) : closeParam (1 / 2 - t) = closeParam t := by
  rw [closeParam, closeParam]
  congr 2
  rw [show 2 * Real.pi * (1 / 2 - t) = Real.pi - 2 * Real.pi * t by ring, Real.sin_pi_sub]

/-- The times at which the closed-up curve of an arc is over the interior point `s₀` of the arc:
a time `τ` near `0`, at which the curve runs along the arc itself with positive speed, the time
`1/2 - τ`, at which it runs back along the translate with the opposite speed, and their
translates by integers. -/
theorem exists_closeParam_eq {s₀ : ℝ} (hs : s₀ ∈ Ioo (0 : ℝ) 1) :
    ∃ τ ∈ Ioo (-(1 / 12) : ℝ) (1 / 12), closeParam τ = s₀ ∧
      (∃ d : ℝ, 0 < d ∧ HasDerivAt closeParam d τ ∧ HasDerivAt closeParam (-d) (1 / 2 - τ)) ∧
      (∀ᶠ t in 𝓝 τ, closeOffset t = 0) ∧ (∀ᶠ t in 𝓝 (1 / 2 - τ), closeOffset t = 1) ∧
      ∀ t, closeParam t = s₀ → ∃ m : ℤ,
        (t = τ + m ∧ closeOffset t = 0) ∨ (t = 1 / 2 - τ + m ∧ closeOffset t = 1) := by
  have hpi := Real.pi_pos
  -- the value `s₀` is taken between the times `-1/12` and `1/12`
  have hPa : closeParam (-(1 / 12)) = 0 := by
    rw [closeParam, show 2 * Real.pi * (-(1 / 12)) = -(Real.pi / 6) by ring, Real.sin_neg,
      Real.sin_pi_div_six]
    exact Real.smoothTransition.zero_of_nonpos (by norm_num)
  have hPb : closeParam (1 / 12) = 1 := by
    rw [closeParam, show 2 * Real.pi * (1 / 12) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  have hivt := intermediate_value_Ioo (show (-(1 / 12) : ℝ) ≤ 1 / 12 by norm_num)
    contDiff_closeParam.continuous.continuousOn
  rw [hPa, hPb] at hivt
  obtain ⟨τ, hτ, hPτ⟩ := hivt hs
  refine ⟨τ, hτ, hPτ, ?_⟩
  -- the argument of the smooth transition lies strictly between `0` and `1`
  set r := 1 / 2 + Real.sin (2 * Real.pi * τ) with hr
  have hσr : Real.smoothTransition r = s₀ := hPτ
  have hr0 : 0 < r := by
    by_contra hc
    rw [Real.smoothTransition.zero_of_nonpos (not_lt.mp hc)] at hσr
    exact hs.1.ne hσr
  have hr1 : r < 1 := by
    by_contra hc
    rw [Real.smoothTransition.one_of_one_le (not_lt.mp hc)] at hσr
    exact hs.2.ne hσr.symm
  -- the cosine at the time `τ`
  have hcos : 1 / 2 < Real.cos (2 * Real.pi * τ) := by
    rw [← Real.cos_abs, ← Real.cos_pi_div_three]
    refine Real.cos_lt_cos_of_nonneg_of_le_pi_div_two (abs_nonneg _) (by linarith) ?_
    rw [abs_lt]
    constructor <;> nlinarith [hτ.1, hτ.2]
  have hcos' : Real.cos (2 * Real.pi * (1 / 2 - τ)) = -Real.cos (2 * Real.pi * τ) := by
    rw [show 2 * Real.pi * (1 / 2 - τ) = Real.pi - 2 * Real.pi * τ by ring, Real.cos_pi_sub]
  have hsin' : Real.sin (2 * Real.pi * (1 / 2 - τ)) = Real.sin (2 * Real.pi * τ) := by
    rw [show 2 * Real.pi * (1 / 2 - τ) = Real.pi - 2 * Real.pi * τ by ring, Real.sin_pi_sub]
  have hcont : Continuous fun t : ℝ => Real.cos (2 * Real.pi * t) := by fun_prop
  obtain ⟨d, hd, hσd⟩ := exists_pos_hasDerivAt_smoothTransition hr0 hr1
  have hin : ∀ t : ℝ, HasDerivAt (fun t : ℝ => 1 / 2 + Real.sin (2 * Real.pi * t))
      (Real.cos (2 * Real.pi * t) * (2 * Real.pi)) t := by
    intro t
    have h := (((hasDerivAt_id t).const_mul (2 * Real.pi)).sin).const_add (1 / 2)
    simpa using h
  refine ⟨⟨d * (Real.cos (2 * Real.pi * τ) * (2 * Real.pi)), by positivity, ?_, ?_⟩, ?_, ?_, ?_⟩
  · exact HasDerivAt.comp τ hσd (hin τ)
  · have hσd' : HasDerivAt Real.smoothTransition d
        (1 / 2 + Real.sin (2 * Real.pi * (1 / 2 - τ))) := by
      rw [hsin']
      exact hσd
    have h := HasDerivAt.comp (1 / 2 - τ) hσd' (hin (1 / 2 - τ))
    rw [hcos', show d * (-Real.cos (2 * Real.pi * τ) * (2 * Real.pi)) =
      -(d * (Real.cos (2 * Real.pi * τ) * (2 * Real.pi))) by ring] at h
    exact h
  · have hmem : ∀ᶠ t in 𝓝 τ, 1 / 2 < Real.cos (2 * Real.pi * t) :=
      hcont.continuousAt.preimage_mem_nhds (lt_mem_nhds hcos)
    filter_upwards [hmem] with t ht
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · have hmem : ∀ᶠ t in 𝓝 (1 / 2 - τ), Real.cos (2 * Real.pi * t) < -(1 / 2) :=
      hcont.continuousAt.preimage_mem_nhds (gt_mem_nhds (by rw [hcos']; linarith))
    filter_upwards [hmem] with t ht
    exact Real.smoothTransition.one_of_one_le (by linarith)
  · intro t ht
    set r' := 1 / 2 + Real.sin (2 * Real.pi * t) with hr'
    have hσr' : Real.smoothTransition r' = s₀ := ht
    have hr'0 : 0 < r' := by
      by_contra hc
      rw [Real.smoothTransition.zero_of_nonpos (not_lt.mp hc)] at hσr'
      exact hs.1.ne hσr'
    have hr'1 : r' < 1 := by
      by_contra hc
      rw [Real.smoothTransition.one_of_one_le (not_lt.mp hc)] at hσr'
      exact hs.2.ne hσr'.symm
    have hrr : r' = r := by
      rcases lt_trichotomy r' r with h | h | h
      · have := Real.smoothTransition_lt_of_lt hr'0.le hr1.le h
        rw [hσr, hσr'] at this
        exact absurd this (lt_irrefl _)
      · exact h
      · have := Real.smoothTransition_lt_of_lt hr0.le hr'1.le h
        rw [hσr, hσr'] at this
        exact absurd this (lt_irrefl _)
    have hsin : Real.sin (2 * Real.pi * τ) = Real.sin (2 * Real.pi * t) := by
      rw [hr, hr'] at hrr
      linarith
    obtain ⟨k, hk | hk⟩ := Real.sin_eq_sin_iff.mp hsin
    · refine ⟨k, Or.inl ⟨?_, ?_⟩⟩
      · have h2 : 2 * Real.pi * t = 2 * Real.pi * (τ + k) := by rw [hk]; ring
        exact mul_left_cancel₀ (by positivity) h2
      · have hc : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * τ) := by
          rw [hk, show 2 * (k : ℝ) * Real.pi + 2 * Real.pi * τ =
            2 * Real.pi * τ + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi]
        exact Real.smoothTransition.zero_of_nonpos (by rw [hc]; linarith)
    · refine ⟨k, Or.inr ⟨?_, ?_⟩⟩
      · have h2 : 2 * Real.pi * t = 2 * Real.pi * (1 / 2 - τ + k) := by rw [hk]; ring
        exact mul_left_cancel₀ (by positivity) h2
      · have hc : Real.cos (2 * Real.pi * t) = -Real.cos (2 * Real.pi * τ) := by
          rw [hk, show (2 * (k : ℝ) + 1) * Real.pi - 2 * Real.pi * τ =
            Real.pi - 2 * Real.pi * τ + k * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
            Real.cos_pi_sub]
        exact Real.smoothTransition.one_of_one_le (by rw [hc]; linarith)

/-! ### The jump when one strand passes through the other -/

/-- Multiplying by a positive number does not change the sign. -/
theorem sign_mul_of_pos {c : ℝ} (hc : 0 < c) (x : ℝ) : Real.sign (c * x) = Real.sign x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · rw [Real.sign_of_neg h, Real.sign_of_neg (mul_neg_of_pos_of_neg hc h)]
  · simp
  · rw [Real.sign_of_pos h, Real.sign_of_pos (mul_pos hc h)]

/-- The determinant is linear in each of its first two vectors. -/
theorem det3_smul_smul (d e : ℝ) (A B w : ℝ × ℝ × ℝ) :
    det3 (d • A) (e • B) w = d * e * det3 A B w := by
  simp only [det3, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The velocity of the closed-up curve of an arc at a time around which the sideways offset is
constant: the velocity of the arc, multiplied by the speed of the parameter along the arc. -/
theorem deriv_closeUp_of_eventually {γ : ℝ → ℝ × ℝ × ℝ} {D c τ d : ℝ}
    (hγ : DifferentiableAt ℝ γ (closeParam τ)) (hd : HasDerivAt closeParam d τ)
    (hO : ∀ᶠ t in 𝓝 τ, closeOffset t = c) :
    deriv (closeUp D γ) τ = d • deriv γ (closeParam τ) := by
  have he : closeUp D γ =ᶠ[𝓝 τ] fun t => γ (closeParam t) + (0, D * c, 0) := by
    filter_upwards [hO] with t ht
    rw [closeUp, ht]
  rw [he.deriv_eq, deriv_add_const]
  exact (hγ.hasDerivAt.scomp τ hd).deriv

/-- **The jump of the linking integral of two strands.** Let `(g₀ u, g₁ u)` be a twice
continuously differentiable family of pairs of strands over two distinct points which, for `u`
in an interval `[a, b]` around `0`, meet only for `u = 0`, and then only in the point
`g₀ 0 s₀ = g₁ 0 t₀`, not an end point. If there the velocities of the two strands and the
velocity at which the first strand moves away from the second one are linearly independent,
then the linking integral at `u = b` exceeds that at `u = a` by `8π` times the sign of their
determinant. -/
theorem strandLinking_jump {g₀ g₁ : ℝ → ℝ → ℝ × ℝ × ℝ} {h x₀ x₁ a b s₀ t₀ : ℝ} (hx : x₀ ≠ x₁)
    (ha : a < 0) (hb : 0 < b) (hg₀ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₀ p.1 p.2)
    (hg₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => g₁ p.1 p.2)
    (hs₀ : ∀ u ∈ Icc a b, IsStrandOver h x₀ (g₀ u))
    (hs₁ : ∀ u ∈ Icc a b, IsStrandOver h x₁ (g₁ u))
    (hs : s₀ ∈ Ioo (0 : ℝ) 1) (ht : t₀ ∈ Ioo (0 : ℝ) 1) (h0 : g₀ 0 s₀ = g₁ 0 t₀)
    (honly : ∀ u ∈ Icc a b, ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, g₀ u s = g₁ u t →
      u = 0 ∧ s = s₀ ∧ t = t₀)
    (hD : det3 (deriv (g₀ 0) s₀) (deriv (g₁ 0) t₀)
      (deriv (fun v => g₀ v s₀) 0 - deriv (fun v => g₁ v t₀) 0) ≠ 0) :
    strandLinking (g₀ b) (g₁ b) - strandLinking (g₀ a) (g₁ a) =
      8 * Real.pi * Real.sign (det3 (deriv (g₀ 0) s₀) (deriv (g₁ 0) t₀)
        (deriv (fun v => g₀ v s₀) 0 - deriv (fun v => g₁ v t₀) 0)) := by
  obtain ⟨τ, hτ, hPτ, ⟨d, hd, hdτ, hdτ'⟩, hOτ, hOτ', huniq⟩ := exists_closeParam_eq hs
  obtain ⟨ρ, hρ, hPρ, ⟨e, he, heρ, heρ'⟩, hOρ, hOρ', huniq'⟩ := exists_closeParam_eq ht
  have k₀ : ContDiff ℝ 2 fun p : ℝ × ℝ => closeUp 3 (g₀ p.1) p.2 := by
    exact_mod_cast contDiff_closeUp_family (n := 2) 3 (by exact_mod_cast hg₀)
  have k₁ : ContDiff ℝ 2 fun p : ℝ × ℝ => closeUp 3 (g₁ p.1) p.2 := by
    exact_mod_cast contDiff_closeUp_family (n := 2) 3 (by exact_mod_cast hg₁)
  have hdiff₀ : Differentiable ℝ (g₀ 0) :=
    (hg₀.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  have hdiff₁ : Differentiable ℝ (g₁ 0) :=
    (hg₁.comp (contDiff_const.prodMk contDiff_id)).differentiable (by norm_num)
  set W := deriv (fun v => g₀ v s₀) 0 - deriv (fun v => g₁ v t₀) 0 with hW
  set D := det3 (deriv (g₀ 0) s₀) (deriv (g₁ 0) t₀) W with hDdef
  -- the two double points of the closed-up curves
  set S : Finset (ℝ × ℝ) := {(τ, ρ), (1 / 2 - τ, 1 / 2 - ρ)} with hSdef
  have hne : (τ, ρ) ≠ (1 / 2 - τ, 1 / 2 - ρ) := by
    intro hc
    have := congrArg Prod.fst hc
    simp only at this
    linarith [hτ.2]
  have hmemS : ∀ p ∈ S, p = (τ, ρ) ∨ p = (1 / 2 - τ, 1 / 2 - ρ) := by
    intro p hp
    rw [hSdef, Finset.mem_insert, Finset.mem_singleton] at hp
    exact hp
  have hSq : ∀ p ∈ S, p.1 ∈ Ioo (-(1 / 4) : ℝ) (-(1 / 4) + 1) ∧
      p.2 ∈ Ioo (-(1 / 4) : ℝ) (-(1 / 4) + 1) := by
    intro p hp
    rcases hmemS p hp with rfl | rfl
    · exact ⟨⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ⟨by linarith [hρ.1], by linarith [hρ.2]⟩⟩
    · exact ⟨⟨by linarith [hτ.2], by linarith [hτ.1]⟩, ⟨by linarith [hρ.2], by linarith [hρ.1]⟩⟩
  have hS : ∀ p ∈ S, closeUp 3 (g₀ 0) p.1 = closeUp 3 (g₁ 0) p.2 := by
    intro p hp
    rcases hmemS p hp with rfl | rfl
    · show closeUp 3 (g₀ 0) τ = closeUp 3 (g₁ 0) ρ
      rw [closeUp, closeUp, hPτ, hPρ, hOτ.self_of_nhds, hOρ.self_of_nhds, h0]
    · show closeUp 3 (g₀ 0) (1 / 2 - τ) = closeUp 3 (g₁ 0) (1 / 2 - ρ)
      rw [closeUp, closeUp, closeParam_half_sub, closeParam_half_sub, hPτ, hPρ,
        hOτ'.self_of_nhds, hOρ'.self_of_nhds, h0]
  have honly' : ∀ u ∈ Icc a b, ∀ s t, closeUp 3 (g₀ u) s = closeUp 3 (g₁ u) t →
      u = 0 ∧ ∃ p ∈ S, (∃ m : ℤ, s = p.1 + m * 1) ∧ (∃ n : ℤ, t = p.2 + n * 1) := by
    intro u hu s t hst
    obtain ⟨e', hP, hP', hOO⟩ := IsStrandOver.closeUp_eq hx (hs₀ u hu) (hs₁ u hu) hst
    obtain ⟨hu0, hPs, hPt⟩ := honly u hu _ hP _ hP' e'
    obtain ⟨m, hm⟩ := huniq s hPs
    obtain ⟨n, hn⟩ := huniq' t hPt
    refine ⟨hu0, ?_⟩
    rcases hOO with ⟨o1, o2⟩ | ⟨o1, o2⟩
    · rcases hm with ⟨hm, -⟩ | ⟨-, hm⟩
      · rcases hn with ⟨hn, -⟩ | ⟨-, hn⟩
        · exact ⟨(τ, ρ), by simp [hSdef], ⟨m, by rw [hm, mul_one]⟩, ⟨n, by rw [hn, mul_one]⟩⟩
        · rw [o2] at hn
          exact absurd hn (by norm_num)
      · rw [o1] at hm
        exact absurd hm (by norm_num)
    · rcases hm with ⟨-, hm⟩ | ⟨hm, -⟩
      · rw [o1] at hm
        exact absurd hm (by norm_num)
      · rcases hn with ⟨-, hn⟩ | ⟨hn, -⟩
        · rw [o2] at hn
          exact absurd hn (by norm_num)
        · exact ⟨(1 / 2 - τ, 1 / 2 - ρ), by simp [hSdef], ⟨m, by rw [hm, mul_one]⟩,
            ⟨n, by rw [hn, mul_one]⟩⟩
  -- velocities and the velocity of separation at the two double points
  have hsep : ∀ t t' : ℝ, closeParam t = s₀ → closeParam t' = t₀ →
      deriv (fun v => closeUp 3 (g₀ v) t) 0 - deriv (fun v => closeUp 3 (g₁ v) t') 0 = W := by
    intro t t' e1 e2
    simp only [closeUp]
    rw [deriv_add_const, deriv_add_const, e1, e2]
  have hval : ∀ p ∈ S, det3 (deriv (closeUp 3 (g₀ 0)) p.1) (deriv (closeUp 3 (g₁ 0)) p.2)
      (deriv (fun v => closeUp 3 (g₀ v) p.1) 0 - deriv (fun v => closeUp 3 (g₁ v) p.2) 0) =
      d * e * D := by
    intro p hp
    rcases hmemS p hp with rfl | rfl
    · show det3 (deriv (closeUp 3 (g₀ 0)) τ) (deriv (closeUp 3 (g₁ 0)) ρ)
        (deriv (fun v => closeUp 3 (g₀ v) τ) 0 - deriv (fun v => closeUp 3 (g₁ v) ρ) 0) = _
      rw [hsep τ ρ hPτ hPρ, deriv_closeUp_of_eventually (hdiff₀ _) hdτ hOτ,
        deriv_closeUp_of_eventually (hdiff₁ _) heρ hOρ, hPτ, hPρ, det3_smul_smul]
    · show det3 (deriv (closeUp 3 (g₀ 0)) (1 / 2 - τ)) (deriv (closeUp 3 (g₁ 0)) (1 / 2 - ρ))
        (deriv (fun v => closeUp 3 (g₀ v) (1 / 2 - τ)) 0 -
          deriv (fun v => closeUp 3 (g₁ v) (1 / 2 - ρ)) 0) = _
      rw [hsep (1 / 2 - τ) (1 / 2 - ρ) (by rw [closeParam_half_sub, hPτ])
        (by rw [closeParam_half_sub, hPρ]), deriv_closeUp_of_eventually (hdiff₀ _) hdτ' hOτ',
        deriv_closeUp_of_eventually (hdiff₁ _) heρ' hOρ', closeParam_half_sub,
        closeParam_half_sub, hPτ, hPρ, det3_smul_smul]
      ring
  have hde : 0 < d * e := mul_pos hd he
  have key := gaussLinking_jump_finset (T := 1) (x₀ := -(1 / 4)) (y₀ := -(1 / 4))
    (c₁ := fun u => closeUp 3 (g₀ u)) (c₂ := fun u => closeUp 3 (g₁ u)) one_pos ha hb k₀ k₁
    (fun u s => closeUp_periodic 3 (g₀ u) s) (fun u s => closeUp_periodic 3 (g₁ u) s) S hSq hS
    honly' (fun p hp => by
      rw [hval p hp]
      exact mul_ne_zero hde.ne' hD)
  rw [Finset.sum_congr rfl (fun p hp => by rw [hval p hp, sign_mul_of_pos hde]),
    Finset.sum_const, hSdef, Finset.card_pair hne] at key
  rw [strandLinking, strandLinking, key]
  simp only [nsmul_eq_mul, Nat.cast_ofNat]
  ring

/-! ### Changes of parametrisation -/

/-- The linking integral of two strands only depends on the strands between the parameters `0`
and `1`. -/
theorem strandLinking_congr {γ₀ γ₁ δ₀ δ₁ : ℝ → ℝ × ℝ × ℝ} (h₀ : ∀ t ∈ Icc (0 : ℝ) 1, γ₀ t = δ₀ t)
    (h₁ : ∀ t ∈ Icc (0 : ℝ) 1, γ₁ t = δ₁ t) : strandLinking γ₀ γ₁ = strandLinking δ₀ δ₁ := by
  have e₀ : closeUp 3 γ₀ = closeUp 3 δ₀ := funext fun t => by
    rw [closeUp, closeUp, h₀ _ (closeParam_mem_Icc t)]
  have e₁ : closeUp 3 γ₁ = closeUp 3 δ₁ := funext fun t => by
    rw [closeUp, closeUp, h₁ _ (closeParam_mem_Icc t)]
  rw [strandLinking, strandLinking, e₀, e₁]

/-- A convex combination of two points strictly between `0` and `1`. -/
theorem combo_mem_Ioo {u t t' : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (ht : t ∈ Ioo (0 : ℝ) 1)
    (ht' : t' ∈ Ioo (0 : ℝ) 1) : (1 - u) * t + u * t' ∈ Ioo (0 : ℝ) 1 := by
  have h1 : 0 ≤ 1 - u := by linarith [hu.2]
  constructor
  · rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using ht.1
    · have := mul_pos hu0 ht'.1
      have := mul_nonneg h1 ht.1.le
      linarith
  · rcases hu.1.eq_or_lt with rfl | hu0
    · simpa using ht.2
    · have := mul_pos hu0 (sub_pos.2 ht'.2)
      have := mul_nonneg h1 (sub_nonneg.2 ht.2.le)
      nlinarith

/-- The linking integral of two disjoint strands over distinct points does not change when the
strands are run through with other parameters: twice continuously differentiable maps that fix
`0` and `1` and map the open unit interval into itself. -/
theorem strandLinking_comp {γ₀ γ₁ : ℝ → ℝ × ℝ × ℝ} {h x₀ x₁ : ℝ} (hx : x₀ ≠ x₁)
    (hγ₀ : ContDiff ℝ 2 γ₀) (hγ₁ : ContDiff ℝ 2 γ₁) (h₀ : IsStrandOver h x₀ γ₀)
    (h₁ : IsStrandOver h x₁ γ₁)
    (hne : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) 1, γ₀ s ≠ γ₁ t) {φ ψ : ℝ → ℝ}
    (hφ : ContDiff ℝ 2 φ) (hψ : ContDiff ℝ 2 ψ) (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 1)
    (hφm : ∀ t ∈ Ioo (0 : ℝ) 1, φ t ∈ Ioo (0 : ℝ) 1) (hψ0 : ψ 0 = 0) (hψ1 : ψ 1 = 1)
    (hψm : ∀ t ∈ Ioo (0 : ℝ) 1, ψ t ∈ Ioo (0 : ℝ) 1) :
    strandLinking (fun t => γ₀ (φ t)) (fun t => γ₁ (ψ t)) = strandLinking γ₀ γ₁ := by
  have hcomb : ∀ {χ : ℝ → ℝ}, ContDiff ℝ 2 χ →
      ContDiff ℝ 2 fun p : ℝ × ℝ => (1 - p.1) * p.2 + p.1 * χ p.2 := by
    intro χ hχ
    exact ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hχ.comp contDiff_snd))
  have hstr : ∀ {x : ℝ} {γ : ℝ → ℝ × ℝ × ℝ} {χ : ℝ → ℝ}, IsStrandOver h x γ → χ 0 = 0 →
      χ 1 = 1 → (∀ t ∈ Ioo (0 : ℝ) 1, χ t ∈ Ioo (0 : ℝ) 1) → ∀ u ∈ uIcc (0 : ℝ) 1,
      IsStrandOver h x fun t => γ ((1 - u) * t + u * χ t) := by
    intro x γ χ hγ hχ0 hχ1 hχm u hu
    rw [uIcc_of_le zero_le_one] at hu
    refine ⟨?_, ?_, fun t ht => hγ.2.2 _ (combo_mem_Ioo hu ht (hχm t ht))⟩
    · show γ ((1 - u) * 0 + u * χ 0) = _
      rw [hχ0, mul_zero, mul_zero, add_zero]
      exact hγ.1
    · show γ ((1 - u) * 1 + u * χ 1) = _
      rw [hχ1, mul_one, mul_one, sub_add_cancel]
      exact hγ.2.1
  have key := strandLinking_eq_of_disjoint (g₀ := fun u t => γ₀ ((1 - u) * t + u * φ t))
    (g₁ := fun u t => γ₁ ((1 - u) * t + u * ψ t)) (a := 0) (b := 1) hx (hγ₀.comp (hcomb hφ))
    (hγ₁.comp (hcomb hψ)) (hstr h₀ hφ0 hφ1 hφm) (hstr h₁ hψ0 hψ1 hψm)
    (fun u hu s hs t ht => by
      rw [uIcc_of_le zero_le_one] at hu
      exact hne _ (combo_mem_Ioo hu hs (hφm s hs)) _ (combo_mem_Ioo hu ht (hψm t ht)))
  simp only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] at key
  exact key.symm

end TangleB.Curve

namespace TangleB

/-! ### The linking integral of two strands of a tangle -/

/-- The linking integral of the arcs `i` and `j` of a tangle without closed components: the Gauss
linking integral of the two arcs closed up by their translates by `(0, 3, 0)`. -/
noncomputable def strandLinking {n : ℕ} (T : TangleB n 0) (i j : Fin n) : ℝ :=
  Curve.strandLinking (T.arc i) (T.arc j)

/-- An arc of a tangle that runs from the point `(x, 0, height)` of the top face to the point
`(x, 0, 0)` of the bottom face is a strand over `x`. -/
theorem isStrandOver_arc {n : ℕ} {T : TangleB n 0} {i : Fin n} {x : ℝ}
    (h0 : T.arc i 0 = (x, 0, T.height)) (h1 : T.arc i 1 = (x, 0, 0)) :
    Curve.IsStrandOver T.height x (T.arc i) :=
  ⟨h0, h1, fun t ht =>
    ⟨(T.arc_mem_openBox i t ht).2.2.1, (T.arc_mem_openBox i t ht).2.2.2.1,
      (T.arc_mem_openBox i t ht).2.2.2.2.1, (T.arc_mem_openBox i t ht).2.2.2.2.2⟩⟩

/-- The arcs of a string link are strands over its points. -/
theorem IsStringLink.isStrandOver {n : ℕ} {p : Fin n → ℝ} {T : TangleB n 0}
    (hT : T.IsStringLink p) (i : Fin n) : Curve.IsStrandOver T.height (p i) (T.arc i) :=
  isStrandOver_arc (hT.2 i).1 (hT.2 i).2

/-- **The linking integral of two strands is invariant under isotopy with fixed end points.** Let
two tangles without closed components, in boxes of any width, be such that the `k`-th arc of each
runs from the point `(p k, 0, height)` of the top face to the point `(p k, 0, 0)` of the bottom
face. If they are isotopic with fixed end points, they have the same linking integral of any two
distinct arcs. -/
theorem strandLinking_eq_of_fixedEndIsotopic {n : ℕ} {p : Fin n → ℝ} {T T' : TangleB n 0}
    (hT : ∀ k, T.arc k 0 = (p k, 0, T.height) ∧ T.arc k 1 = (p k, 0, 0))
    (hT' : ∀ k, T'.arc k 0 = (p k, 0, T'.height) ∧ T'.arc k 1 = (p k, 0, 0))
    (h : T.FixedEndIsotopic T') {i j : Fin n} (hij : i ≠ j) :
    T.strandLinking i j = T'.strandLinking i j := by
  obtain ⟨F, hF, hends, ⟨σ, τ, φ, ψ, h0⟩, ⟨σ', τ', φ', ψ', h1⟩⟩ := h
  have hp : Function.Injective p := by
    intro k l hkl
    refine (T.arc_injective k l 0 (left_mem_Icc.2 zero_le_one) 0 (left_mem_Icc.2 zero_le_one)
      ?_).1
    rw [(hT k).1, (hT l).1, hkl]
  have hpij : p i ≠ p j := fun e => hij (hp e)
  have h2 : ∀ {f : ℝ → ℝ × ℝ × ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun hf =>
    contDiff_infty.1 hf 2
  have h2' : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ 2 f := fun hf =>
    contDiff_infty.1 hf 2
  -- the members of the family are string links over the same points, renumbered
  have hFh : ∀ s, (F s).height = T.height := fun s => (hF.2.1 s).trans h0.height_eq.symm
  have hFstrand : ∀ s k, Curve.IsStrandOver T.height (p k) ((F s).arc (σ k)) := by
    intro s k
    have e0 : (F 0).arc (σ k) 0 = T.arc k 0 := by
      rw [h0.arc_eq k (left_mem_Icc.2 zero_le_one), h0.arc_zero]
    have e1 : (F 0).arc (σ k) 1 = T.arc k 1 := by
      rw [h0.arc_eq k (right_mem_Icc.2 zero_le_one), h0.arc_one]
    refine ⟨by rw [(hends s (σ k)).1, e0, (hT k).1], by rw [(hends s (σ k)).2, e1, (hT k).2],
      fun t ht => ?_⟩
    have hm := (F s).arc_mem_openBox (σ k) t ht
    rw [hFh s] at hm
    exact ⟨hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1, hm.2.2.2.2.2⟩
  have hFne : ∀ s, ∀ t ∈ Ioo (0 : ℝ) 1, ∀ t' ∈ Ioo (0 : ℝ) 1,
      (F s).arc (σ i) t ≠ (F s).arc (σ j) t' := fun s t ht t' ht' he =>
    hij (σ.injective ((F s).arc_injective (σ i) (σ j) t (Ioo_subset_Icc_self ht) t'
      (Ioo_subset_Icc_self ht') he).1)
  -- the first tangle and the member at the parameter `0`
  have hA : T.strandLinking i j =
      Curve.strandLinking ((F 0).arc (σ i)) ((F 0).arc (σ j)) := by
    rw [strandLinking, ← Curve.strandLinking_comp hpij (h2 (T.arc_contDiff i))
      (h2 (T.arc_contDiff j)) (isStrandOver_arc (hT i).1 (hT i).2)
      (isStrandOver_arc (hT j).1 (hT j).2)
      (fun s hs t ht he => hij (T.arc_injective i j s (Ioo_subset_Icc_self hs) t
        (Ioo_subset_Icc_self ht) he).1)
      (h2' (h0.arc_diffeo i).contDiff) (h2' (h0.arc_diffeo j).contDiff) (h0.arc_zero i)
      (h0.arc_one i) (fun t ht => (h0.arc_diffeo i).mem_Ioo (h0.arc_zero i) (h0.arc_one i) ht)
      (h0.arc_zero j) (h0.arc_one j)
      (fun t ht => (h0.arc_diffeo j).mem_Ioo (h0.arc_zero j) (h0.arc_one j) ht)]
    exact Curve.strandLinking_congr (fun t ht => (h0.arc_eq i ht).symm)
      (fun t ht => (h0.arc_eq j ht).symm)
  -- along the family
  have hB : Curve.strandLinking ((F 0).arc (σ i)) ((F 0).arc (σ j)) =
      Curve.strandLinking ((F 1).arc (σ i)) ((F 1).arc (σ j)) :=
    Curve.strandLinking_eq_of_disjoint (g₀ := fun u => (F u).arc (σ i))
      (g₁ := fun u => (F u).arc (σ j)) hpij
      (contDiff_infty.1 (hF.2.2.1 (σ i)) 2) (contDiff_infty.1 (hF.2.2.1 (σ j)) 2)
      (fun u _ => hFstrand u i) (fun u _ => hFstrand u j) (fun u _ => hFne u)
  -- the member at the parameter `1` and the second tangle
  have hσ' : ∀ k, σ' (σ k) = k := by
    intro k
    apply hp
    have e : T'.arc (σ' (σ k)) 0 = (F 1).arc (σ k) 0 := by
      rw [h1.arc_eq (σ k) (left_mem_Icc.2 zero_le_one), h1.arc_zero]
    have e3 := (hT' (σ' (σ k))).1
    rw [e, (hFstrand 1 k).1] at e3
    exact (congrArg Prod.fst e3).symm
  have hC : T'.strandLinking i j =
      Curve.strandLinking ((F 1).arc (σ i)) ((F 1).arc (σ j)) := by
    rw [strandLinking, ← Curve.strandLinking_comp hpij (h2 ((F 1).arc_contDiff (σ i)))
      (h2 ((F 1).arc_contDiff (σ j))) (hFstrand 1 i) (hFstrand 1 j) (hFne 1)
      (h2' (h1.arc_diffeo (σ i)).contDiff) (h2' (h1.arc_diffeo (σ j)).contDiff)
      (h1.arc_zero (σ i)) (h1.arc_one (σ i))
      (fun t ht => (h1.arc_diffeo (σ i)).mem_Ioo (h1.arc_zero (σ i)) (h1.arc_one (σ i)) ht)
      (h1.arc_zero (σ j)) (h1.arc_one (σ j))
      (fun t ht => (h1.arc_diffeo (σ j)).mem_Ioo (h1.arc_zero (σ j)) (h1.arc_one (σ j)) ht)]
    refine Curve.strandLinking_congr (fun t ht => ?_) (fun t ht => ?_)
    · have := h1.arc_eq (σ i) ht
      rwa [hσ' i] at this
    · have := h1.arc_eq (σ j) ht
      rwa [hσ' j] at this
  rw [hA, hB, hC]

/-- **The linking integral of two strands is an isotopy invariant of string links.** Two string
links over the same points that are isotopic with fixed end points have the same linking
integral of any two distinct strands. -/
theorem IsStringLink.strandLinking_eq_of_fixedEndIsotopic {n : ℕ} {p : Fin n → ℝ}
    {T T' : TangleB n 0} (hT : T.IsStringLink p) (hT' : T'.IsStringLink p)
    (h : T.FixedEndIsotopic T') {i j : Fin n} (hij : i ≠ j) :
    T.strandLinking i j = T'.strandLinking i j :=
  TangleB.strandLinking_eq_of_fixedEndIsotopic hT.2 hT'.2 h hij

/-! ### The linking integral along an unfolding of a singular string link -/

namespace SingularStringLink

open GaussLinking

variable {n k : ℕ} {p : Fin n → ℝ}

/-- The triple product is the determinant of `GaussLinking.det3`. -/
theorem tripleProduct_eq_det3 (a b c : ℝ × ℝ × ℝ) : tripleProduct a b c = det3 a b c := by
  rw [tripleProduct, Matrix.det_fin_three]
  simp [det3]
  ring

/-- Exchanging the first two vectors and reversing the difference does not change the
determinant. -/
theorem det3_swap_sub (a b x y : ℝ × ℝ × ℝ) : det3 b a (x - y) = det3 a b (y - x) := by
  simp only [det3, Prod.fst_sub, Prod.snd_sub]
  ring

/-- The points under a singular string link are distinct. -/
theorem point_injective (K : SingularStringLink p k) : Function.Injective p := by
  intro i j hij
  have he : K.strand i 0 = K.strand j 0 := by rw [K.strand_zero, K.strand_zero, hij]
  rcases (K.strand_eq_iff (i, 0) (j, 0) (left_mem_Icc.2 zero_le_one)
    (left_mem_Icc.2 zero_le_one)).mp he with h | ⟨m, b, h, -⟩
  · exact congrArg Prod.fst h
  · have hm := K.branch_mem m b
    rw [← h] at hm
    exact absurd hm.1 (lt_irrefl _)

/-- The strings of the members of an unfolding are strands over the points of the singular
string link. -/
theorem IsUnfolding.isStrandOver {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) (u : Fin k → ℝ) (i : Fin n) :
    Curve.IsStrandOver K.height (p i) (F u i) :=
  ⟨(hF.2.2.2.1 u i).1, (hF.2.2.2.1 u i).2, fun t ht =>
    ⟨(hF.2.2.2.2.1 u i t ht).2.2.1, (hF.2.2.2.2.1 u i t ht).2.2.2.1,
      (hF.2.2.2.2.1 u i t ht).2.2.2.2.1, (hF.2.2.2.2.1 u i t ht).2.2.2.2.2⟩⟩

/-- Along a coordinate line of the parameters, the strings of an unfolding depend smoothly on
the coordinate and the parameter of the string. -/
theorem IsUnfolding.contDiff_update {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) (u : Fin k → ℝ) (m : Fin k)
    (i : Fin n) : ContDiff ℝ 2 fun x : ℝ × ℝ => F (Function.update u m x.1) i x.2 := by
  have h1 : ContDiff ℝ ∞ fun x : ℝ × ℝ => (Function.update u m x.1, x.2) :=
    ((_root_.contDiff_update ∞ u m).comp contDiff_fst).prodMk contDiff_snd
  exact contDiff_infty.1 ((hF.1 i).comp h1) 2

/-- **The skein relation of the linking integral.** In an unfolding of a singular string link,
let all parameters but the `m`-th be non-zero. Replacing the `m`-th double point by a positive
crossing instead of a negative one (the `m`-th parameter `1` instead of `-1`) raises the linking
integral of the strings `i ≠ j` by `8π` if the double point joins these two strings, and does
not change it otherwise. -/
theorem IsUnfolding.strandLinking_update_sub {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) {i j : Fin n} (hij : i ≠ j)
    (m : Fin k) (u : Fin k → ℝ) (hu : ∀ m', m' ≠ m → u m' ≠ 0) :
    Curve.strandLinking (F (Function.update u m 1) i) (F (Function.update u m 1) j) -
        Curve.strandLinking (F (Function.update u m (-1)) i) (F (Function.update u m (-1)) j) =
      if ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
          ((K.branch m true).1 = j ∧ (K.branch m false).1 = i) then 8 * Real.pi else 0 := by
  have hp : p i ≠ p j := fun e => hij (K.point_injective e)
  -- the two strings meet only at the `m`-th double point, when its parameter vanishes
  have hcoin : ∀ v s t : ℝ, s ∈ Ioo (0 : ℝ) 1 → t ∈ Ioo (0 : ℝ) 1 →
      F (Function.update u m v) i s = F (Function.update u m v) j t →
      v = 0 ∧ ∃ b, (i, s) = K.branch m b ∧ (j, t) = K.branch m !b := by
    intro v s t hs ht he
    rcases (hF.2.2.2.2.2.1 (Function.update u m v) (i, s) (j, t) (Ioo_subset_Icc_self hs)
      (Ioo_subset_Icc_self ht)).mp he with h | ⟨m', b, hm', h1, h2⟩
    · exact absurd (congrArg Prod.fst h) hij
    · by_cases hmm : m' = m
      · subst hmm
        rw [Function.update_self] at hm'
        exact ⟨hm', b, h1, h2⟩
      · rw [Function.update_of_ne hmm] at hm'
        exact absurd hm' (hu m' hmm)
  -- the two branches have the same image when the parameter vanishes
  have hmeet : F (Function.update u m 0) (K.branch m true).1 (K.branch m true).2 =
      F (Function.update u m 0) (K.branch m false).1 (K.branch m false).2 :=
    (hF.2.2.2.2.2.1 (Function.update u m 0) (K.branch m true) (K.branch m false)
      (Ioo_subset_Icc_self (K.branch_mem m true))
      (Ioo_subset_Icc_self (K.branch_mem m false))).mpr
      (Or.inr ⟨m, true, Function.update_self m 0 u, rfl, rfl⟩)
  have hwall := hF.2.2.2.2.2.2 (Function.update u m 0) m (Function.update_self m 0 u)
  simp only [Function.update_idem, tripleProduct_eq_det3] at hwall
  split_ifs with hmix
  · rcases hmix with ⟨hti, hfj⟩ | ⟨htj, hfi⟩
    · rw [hti, hfj] at hmeet hwall
      have key := Curve.strandLinking_jump (g₀ := fun v => F (Function.update u m v) i)
        (g₁ := fun v => F (Function.update u m v) j) (a := -1) (b := 1)
        (s₀ := (K.branch m true).2) (t₀ := (K.branch m false).2) hp (by norm_num) one_pos
        (hF.contDiff_update u m i) (hF.contDiff_update u m j)
        (fun v _ => hF.isStrandOver _ i) (fun v _ => hF.isStrandOver _ j)
        (K.branch_mem m true) (K.branch_mem m false) hmeet
        (fun v _ s hs t ht he => by
          obtain ⟨hv, b, h1, h2⟩ := hcoin v s t hs ht he
          cases b
          · have e1 := congrArg Prod.fst h1
            simp only [hfj] at e1
            exact absurd e1 hij
          · exact ⟨hv, congrArg Prod.snd h1, congrArg Prod.snd h2⟩)
        hwall.ne'
      rw [key, Real.sign_of_pos hwall, mul_one]
    · rw [htj, hfi] at hmeet hwall
      rw [← det3_swap_sub] at hwall
      have key := Curve.strandLinking_jump (g₀ := fun v => F (Function.update u m v) i)
        (g₁ := fun v => F (Function.update u m v) j) (a := -1) (b := 1)
        (s₀ := (K.branch m false).2) (t₀ := (K.branch m true).2) hp (by norm_num) one_pos
        (hF.contDiff_update u m i) (hF.contDiff_update u m j)
        (fun v _ => hF.isStrandOver _ i) (fun v _ => hF.isStrandOver _ j)
        (K.branch_mem m false) (K.branch_mem m true) hmeet.symm
        (fun v _ s hs t ht he => by
          obtain ⟨hv, b, h1, h2⟩ := hcoin v s t hs ht he
          cases b
          · exact ⟨hv, congrArg Prod.snd h1, congrArg Prod.snd h2⟩
          · have e1 := congrArg Prod.fst h1
            simp only [htj] at e1
            exact absurd e1 hij)
        hwall.ne'
      rw [key, Real.sign_of_pos hwall, mul_one]
  · refine sub_eq_zero.mpr (Curve.strandLinking_eq_of_disjoint
      (g₀ := fun v => F (Function.update u m v) i) (g₁ := fun v => F (Function.update u m v) j)
      (a := 1) (b := -1) hp (hF.contDiff_update u m i) (hF.contDiff_update u m j)
      (fun v _ => hF.isStrandOver _ i) (fun v _ => hF.isStrandOver _ j)
      (fun v _ s hs t ht he => ?_))
    obtain ⟨-, b, h1, h2⟩ := hcoin v s t hs ht he
    apply hmix
    cases b
    · exact Or.inr ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.fst h1).symm⟩
    · exact Or.inl ⟨(congrArg Prod.fst h1).symm, (congrArg Prod.fst h2).symm⟩

/-- **The linking integral on the corners of an unfolding.** On the member of an unfolding of a
singular string link whose parameters are `1` at the double points in `S` and `-1` at the others,
the linking integral of the strings `i ≠ j` exceeds its value on the member with all parameters
`-1` by `8π` times the number of the double points in `S` that join these two strings. -/
theorem IsUnfolding.strandLinking_corner {K : SingularStringLink p k}
    {F : (Fin k → ℝ) → Fin n → ℝ → ℝ × ℝ × ℝ} (hF : K.IsUnfolding F) {i j : Fin n} (hij : i ≠ j)
    (S : Finset (Fin k)) :
    Curve.strandLinking (F (fun m => if m ∈ S then 1 else -1) i)
        (F (fun m => if m ∈ S then 1 else -1) j) =
      Curve.strandLinking (F (fun _ => -1) i) (F (fun _ => -1) j) +
        8 * Real.pi * ((S.filter fun m => ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
          ((K.branch m true).1 = j ∧ (K.branch m false).1 = i)).card : ℝ) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert m S hm ih =>
    have h1 : (fun m' => if m' ∈ insert m S then (1 : ℝ) else -1) =
        Function.update (fun m' => if m' ∈ S then (1 : ℝ) else -1) m 1 := by
      funext m'
      by_cases hmm : m' = m
      · subst hmm
        simp
      · simp [Finset.mem_insert, hmm]
    have h2 : (fun m' => if m' ∈ S then (1 : ℝ) else -1) =
        Function.update (fun m' => if m' ∈ S then (1 : ℝ) else -1) m (-1) := by
      funext m'
      by_cases hmm : m' = m
      · subst hmm
        simp [hm]
      · simp [Function.update_of_ne hmm]
    have key := hF.strandLinking_update_sub hij m (fun m' => if m' ∈ S then (1 : ℝ) else -1)
      (fun m' _ => by split_ifs <;> norm_num)
    rw [← h1, ← h2] at key
    rw [Finset.filter_insert]
    split_ifs with hmix
    · rw [if_pos hmix] at key
      rw [Finset.card_insert_of_notMem (fun h => hm (Finset.mem_filter.1 h).1)]
      push_cast
      linarith
    · rw [if_neg hmix] at key
      linarith

/-- **The linking integral on a complete resolution.** On the member `T ε` of a complete
resolution of a singular string link, the linking integral of the strings `i ≠ j` exceeds its
value on the all-negative resolution by `8π` times the number of the positively resolved double
points that join these two strings. -/
theorem IsResolution.strandLinking_eq {K : SingularStringLink p k}
    {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T) {i j : Fin n} (hij : i ≠ j)
    (ε : Fin k → Bool) :
    (T ε).strandLinking i j = (T fun _ => false).strandLinking i j +
      8 * Real.pi * ((Finset.univ.filter fun m => ε m = true ∧
        (((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
          ((K.branch m true).1 = j ∧ (K.branch m false).1 = i))).card : ℝ) := by
  classical
  obtain ⟨F, hF, hTF⟩ := hT
  have hval : ∀ ε, (T ε).strandLinking i j =
      Curve.strandLinking (F (fun m => if ε m then 1 else -1) i)
        (F (fun m => if ε m then 1 else -1) j) :=
    fun ε => Curve.strandLinking_congr ((hTF ε).2.2 i) ((hTF ε).2.2 j)
  have key := hF.strandLinking_corner hij (Finset.univ.filter fun m => ε m = true)
  have h1 : (fun m => if m ∈ Finset.univ.filter (fun m => ε m = true) then (1 : ℝ) else -1) =
      fun m => if ε m then 1 else -1 := by
    funext m
    simp
  rw [h1] at key
  rw [hval, hval, key, Finset.filter_filter]
  simp

variable {A : Type*} [AddCommGroup A]

/-- **The alternating sum of a function of the linking integral over a complete resolution.**
For a complete resolution `T` of a singular string link with `k` double points and any function
`g`, the alternating sum of the values of `g` at the linking integrals of the strings `i ≠ j` of
the `T ε` is the `k`-th forward difference of `g` with step `8π` at the linking integral of the
all-negative resolution if every double point joins the strings `i` and `j`, and vanishes
otherwise. -/
theorem IsResolution.sum_comp_strandLinking {K : SingularStringLink p k}
    {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T) {i j : Fin n} (hij : i ≠ j)
    (g : ℝ → A) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        g ((T ε).strandLinking i j) =
      if ∀ m, ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
          ((K.branch m true).1 = j ∧ (K.branch m false).1 = i) then
        (fwdDiff (8 * Real.pi))^[k] g ((T fun _ => false).strandLinking i j)
      else 0 := by
  classical
  have hlk := hT.strandLinking_eq hij
  split_ifs with hmix
  · -- all double points join the two strings: the sum is a forward difference
    have hlk' : ∀ ε, (T ε).strandLinking i j = (T fun _ => false).strandLinking i j +
        (Finset.univ.filter fun m => ε m = true).card • (8 * Real.pi) := by
      intro ε
      rw [hlk ε]
      have : (Finset.univ.filter fun m => ε m = true ∧
          (((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
            ((K.branch m true).1 = j ∧ (K.branch m false).1 = i))) =
          Finset.univ.filter fun m => ε m = true := by
        ext m
        simp [hmix m]
      rw [this, nsmul_eq_mul]
      ring
    rw [fwdDiff_iter_eq_sum_shift]
    have hcard : ∀ ε : Fin k → Bool, (Finset.univ.filter fun m => ε m = false).card =
        k - (Finset.univ.filter fun m => ε m = true).card := by
      intro ε
      have h1 : (Finset.univ.filter fun m => ε m = false) =
          (Finset.univ.filter fun m => ε m = true)ᶜ := by
        ext m
        simp
      rw [h1, Finset.card_compl, Fintype.card_fin]
    -- reindex by the set of positively resolved double points
    have hre : ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        g ((T ε).strandLinking i j) =
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset, (-1 : ℤ) ^ (k - S.card) •
          g ((T fun _ => false).strandLinking i j + S.card • (8 * Real.pi)) := by
      refine Finset.sum_nbij' (fun ε => Finset.univ.filter fun m => ε m = true)
        (fun S m => decide (m ∈ S)) (fun ε _ => by simp) (fun S _ => by simp)
        (fun ε _ => by funext m; simp) (fun S _ => by ext m; simp) (fun ε _ => ?_)
      rw [hcard, hlk']
    rw [hre, Finset.sum_powerset_apply_card
      (fun a => (-1 : ℤ) ^ (k - a) • g ((T fun _ => false).strandLinking i j + a • (8 * Real.pi)))]
    rw [Finset.card_univ, Fintype.card_fin]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [mul_smul, natCast_zsmul]
    exact smul_comm _ _ _
  · -- a double point that does not join the two strings: the terms cancel in pairs
    obtain ⟨m₀, hm₀⟩ := not_forall.1 hmix
    have hflip : ∀ ε : Fin k → Bool, (T (Function.update ε m₀ (!ε m₀))).strandLinking i j =
        (T ε).strandLinking i j := by
      intro ε
      have hset : (Finset.univ.filter fun m => Function.update ε m₀ (!ε m₀) m = true ∧
          (((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
            ((K.branch m true).1 = j ∧ (K.branch m false).1 = i))) =
          Finset.univ.filter fun m => ε m = true ∧
            (((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
              ((K.branch m true).1 = j ∧ (K.branch m false).1 = i)) := by
        ext m
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hmm : m = m₀
        · subst hmm
          exact ⟨fun h => absurd h.2 hm₀, fun h => absurd h.2 hm₀⟩
        · rw [Function.update_of_ne hmm]
      rw [hlk ε, hlk (Function.update ε m₀ (!ε m₀)), hset]
    have hsign : ∀ ε : Fin k → Bool,
        (-1 : ℤ) ^ (Finset.univ.filter fun m => Function.update ε m₀ (!ε m₀) m = false).card =
          -(-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card := by
      intro ε
      cases hε : ε m₀
      · -- `m₀` leaves the set of negatively resolved double points
        have h1 : (Finset.univ.filter fun m => ε m = false) =
            insert m₀ (Finset.univ.filter fun m => Function.update ε m₀ (!false) m = false) := by
          ext m
          by_cases hmm : m = m₀
          · subst hmm
            simp [hε]
          · simp [hmm]
        rw [h1, Finset.card_insert_of_notMem (by simp), pow_succ]
        ring
      · have h1 : (Finset.univ.filter fun m => Function.update ε m₀ (!true) m = false) =
            insert m₀ (Finset.univ.filter fun m => ε m = false) := by
          ext m
          by_cases hmm : m = m₀
          · subst hmm
            simp
          · simp [hmm]
        rw [h1, Finset.card_insert_of_notMem (by simp [hε]), pow_succ]
        ring
    refine Finset.sum_involution (fun ε _ => Function.update ε m₀ (!ε m₀)) (fun ε _ => ?_)
      (fun ε _ _ h => ?_) (fun ε _ => Finset.mem_univ _) (fun ε _ => ?_)
    · rw [hflip, hsign, neg_smul, add_neg_cancel]
    · have := congrFun h m₀
      simp at this
    · funext m
      by_cases hmm : m = m₀
      · subst hmm
        simp
      · simp [Function.update_of_ne hmm]

/-- A forward difference with step `c` is a forward difference with step `1` of the function
rescaled by `c`. -/
theorem fwdDiff_iter_eq_fwdDiff_one {A : Type*} [AddCommGroup A] (g : ℝ → A) (c y : ℝ) (k : ℕ) :
    (fwdDiff c)^[k] g y = (fwdDiff (1 : ℝ))^[k] (fun x => g (y + x * c)) 0 := by
  rw [fwdDiff_iter_eq_sum_shift, fwdDiff_iter_eq_sum_shift]
  simp [nsmul_eq_mul]

/-- The `k`-th forward difference with step `c` of the `d`-th power vanishes for `d < k`. -/
theorem fwdDiff_iter_pow_eq_zero (c y : ℝ) {d k : ℕ} (hdk : d < k) :
    (fwdDiff c)^[k] (fun x : ℝ => x ^ d) y = 0 := by
  rw [fwdDiff_iter_eq_fwdDiff_one]
  have hP : ((Polynomial.C c * Polynomial.X + Polynomial.C y) ^ d).natDegree < k := by
    refine lt_of_le_of_lt (Polynomial.natDegree_pow_le.trans ?_) hdk
    calc d * (Polynomial.C c * Polynomial.X + Polynomial.C y).natDegree ≤ d * 1 :=
          Nat.mul_le_mul_left d Polynomial.natDegree_linear_le
      _ = d := mul_one d
  have key := congrFun (Polynomial.fwdDiff_iter_eq_zero_of_degree_lt hP) 0
  simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Pi.zero_apply] at key
  have hfun : (fun x : ℝ => (y + x * c) ^ d) = fun x : ℝ => (c * x + y) ^ d := by
    funext x
    ring
  rw [hfun]
  exact key

/-- The `k`-th forward difference with step `c ≠ 0` of the `k`-th power is `k! c ^ k`. -/
theorem fwdDiff_iter_pow_self {c : ℝ} (hc : c ≠ 0) (y : ℝ) (k : ℕ) :
    (fwdDiff c)^[k] (fun x : ℝ => x ^ k) y = k.factorial * c ^ k := by
  rw [fwdDiff_iter_eq_fwdDiff_one]
  have hfun : (fun x : ℝ => (y + x * c) ^ k) =
      ((Polynomial.C c * Polynomial.X + Polynomial.C y) ^ k).eval := by
    funext x
    simp only [Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    ring
  have hdeg : ((Polynomial.C c * Polynomial.X + Polynomial.C y) ^ k).natDegree = k := by
    rw [Polynomial.natDegree_pow, Polynomial.natDegree_linear hc, mul_one]
  have key := congrFun (Polynomial.fwdDiff_iter_degree_eq_factorial
    ((Polynomial.C c * Polynomial.X + Polynomial.C y) ^ k)) 0
  rw [hdeg, Polynomial.leadingCoeff_pow, Polynomial.leadingCoeff_linear hc] at key
  rw [hfun, key]
  simp [mul_comm]

/-- The iterated forward differences of the exponential function. -/
theorem fwdDiff_iter_exp (c : ℝ) (k : ℕ) (y : ℝ) :
    (fwdDiff c)^[k] Real.exp y = (Real.exp c - 1) ^ k * Real.exp y := by
  induction k generalizing y with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    show (fwdDiff c)^[k] Real.exp (y + c) - (fwdDiff c)^[k] Real.exp y = _
    rw [ih, ih, Real.exp_add]
    ring

/-- On a complete resolution of a singular string link with `k` double points, the alternating
sum of the `d`-th powers of the linking integrals of two distinct strings vanishes for
`d < k`. -/
theorem IsResolution.sum_strandLinking_pow_eq_zero {K : SingularStringLink p k}
    {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T) {i j : Fin n} (hij : i ≠ j)
    {d : ℕ} (hdk : d < k) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        (T ε).strandLinking i j ^ d = 0 := by
  rw [hT.sum_comp_strandLinking hij fun x : ℝ => x ^ d]
  split_ifs
  · exact fwdDiff_iter_pow_eq_zero _ _ hdk
  · rfl

/-- On a complete resolution of a singular string link all of whose `k` double points join the
strings `i` and `j`, the alternating sum of the `k`-th powers of the linking integrals of these
strings is `k! (8π) ^ k`. -/
theorem IsResolution.sum_strandLinking_pow_self {K : SingularStringLink p k}
    {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T) {i j : Fin n} (hij : i ≠ j)
    (hmix : ∀ m, ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
      ((K.branch m true).1 = j ∧ (K.branch m false).1 = i)) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        (T ε).strandLinking i j ^ k = k.factorial * (8 * Real.pi) ^ k := by
  rw [hT.sum_comp_strandLinking hij fun x : ℝ => x ^ k, if_pos hmix]
  exact fwdDiff_iter_pow_self (by positivity) _ k

/-- On a complete resolution of a singular string link all of whose `k` double points join the
strings `i` and `j`, the alternating sum of the exponentials of the linking integrals of these
strings is `(exp (8π) - 1) ^ k` times the exponential of the linking integral of the
all-negative resolution. -/
theorem IsResolution.sum_exp_strandLinking {K : SingularStringLink p k}
    {T : (Fin k → Bool) → TangleB n 0} (hT : K.IsResolution T) {i j : Fin n} (hij : i ≠ j)
    (hmix : ∀ m, ((K.branch m true).1 = i ∧ (K.branch m false).1 = j) ∨
      ((K.branch m true).1 = j ∧ (K.branch m false).1 = i)) :
    ∑ ε : Fin k → Bool, (-1 : ℤ) ^ (Finset.univ.filter fun m => ε m = false).card •
        Real.exp ((T ε).strandLinking i j) =
      (Real.exp (8 * Real.pi) - 1) ^ k * Real.exp ((T fun _ => false).strandLinking i j) := by
  rw [hT.sum_comp_strandLinking hij Real.exp, if_pos hmix]
  exact fwdDiff_iter_exp _ k _

end SingularStringLink

end TangleB
