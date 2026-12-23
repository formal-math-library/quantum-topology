import Canon.Other.Proofs.Lemmas.Analysis.RectangleTurning
import Canon.Other.Proofs.Knot.Diagram.PlaneMoves
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Crossings of two arcs in a disc

Two arcs in a round disc with their four ends on the boundary circle cross with signs that add up
to a number depending on the four ends only. It is the difference of a function of the ends of
the first arc which takes two values on the circle, a step of one apart.
-/

noncomputable section

open Complex Set Filter Topology
open scoped ComplexConjugate

namespace Canon

/-- A point of the plane as a complex number. -/
def toComplex : ℝ × ℝ →L[ℝ] ℂ := Complex.equivRealProdCLM.symm.toContinuousLinearMap

@[simp] lemma toComplex_re (v : ℝ × ℝ) : (toComplex v).re = v.1 := by simp [toComplex]

@[simp] lemma toComplex_im (v : ℝ × ℝ) : (toComplex v).im = v.2 := by simp [toComplex]

lemma toComplex_injective : Function.Injective toComplex := fun v w h => by
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  simp at h₁ h₂
  exact Prod.ext h₁ h₂

/-- The direction of a point seen from another, measured from a given direction. -/
def viewAngle (d : ℂ) (b z : ℝ × ℝ) : ℝ := arg ((toComplex z - toComplex b) / d)

/-- For an arc in a disc with ends `b₀` and `b₁`, the value of a point of the boundary circle,
which steps by one at the ends of the arc. -/
def arcSide (c b₀ b₁ X : ℝ × ℝ) : ℝ :=
  (viewAngle (toComplex c - toComplex b₀) b₀ X +
    arg ((toComplex X - toComplex b₁) / (toComplex X - toComplex b₀)) -
    viewAngle (toComplex c - toComplex b₁) b₁ X) / (2 * Real.pi)

variable {c b : ℝ × ℝ} {r : ℝ}

/-- The disc lies on the inward side of the tangent at a point of its circle. -/
lemma re_div_pos {z : ℝ × ℝ} (hb : b ∈ roundDisc c r) (hb' : b ∉ openRoundDisc c r)
    (hz : z ∈ roundDisc c r) (hne : z ≠ b) :
    0 < ((toComplex z - toComplex b) / (toComplex c - toComplex b)).re := by
  simp only [roundDisc, openRoundDisc, mem_ofPred_eq, not_lt] at hb hb' hz
  have hpos : 0 < (z.1 - b.1) ^ 2 + (z.2 - b.2) ^ 2 := by
    by_contra h
    exact hne (Prod.ext (by nlinarith [sq_nonneg (z.1 - b.1), sq_nonneg (z.2 - b.2)])
      (by nlinarith [sq_nonneg (z.1 - b.1), sq_nonneg (z.2 - b.2)]))
  have hd : toComplex c - toComplex b ≠ 0 := sub_ne_zero.2 fun e => by
    obtain rfl := toComplex_injective e
    nlinarith
  rw [Complex.div_re, ← add_div]
  refine div_pos ?_ (normSq_pos.2 hd)
  simp only [sub_re, sub_im, toComplex_re, toComplex_im]
  nlinarith

/-- Angles in one half plane subtract without wrapping. -/
lemma arg_div_of_re_pos {z w d : ℂ} (hz : 0 < (z / d).re) (hw : 0 < (w / d).re) :
    arg (w / z) = arg (w / d) - arg (z / d) ∧ w / z ∈ slitPlane := by
  have hz0 : z / d ≠ 0 := fun e => by simp [e] at hz
  have hw0 : w / d ≠ 0 := fun e => by simp [e] at hw
  have a₁ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hz))
  have a₂ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl hw))
  have hexp : w / z = exp (log (w / d) - log (z / d)) := by
    rw [exp_sub, exp_log hw0, exp_log hz0]
    have hd : d ≠ 0 := fun e => by simp [e] at hz
    field_simp
  have him : (log (w / d) - log (z / d)).im = arg (w / d) - arg (z / d) := by simp [log_im]
  have harg : arg (w / z) = arg (w / d) - arg (z / d) := by
    rw [← log_im (w / z), hexp, log_exp (by rw [him]; linarith) (by rw [him]; linarith), him]
  refine ⟨harg, mem_slitPlane_iff_arg.2 ⟨fun e => ?_, ?_⟩⟩
  · rw [harg] at e; linarith
  · rw [hexp]; exact exp_ne_zero _

section

variable {c b₀ b₁ : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
  (h₀ : b₀ ∈ roundDisc c r \ openRoundDisc c r) (h₁ : b₁ ∈ roundDisc c r \ openRoundDisc c r)

include hr h₀ h₁

omit hr in
/-- The value lies strictly between `-1` and `1`. -/
lemma abs_arcSide_lt {X : ℝ × ℝ} (hX : X ∈ roundDisc c r \ openRoundDisc c r) (n₀ : X ≠ b₀)
    (n₁ : X ≠ b₁) : |arcSide c b₀ b₁ X| < 1 := by
  have a₁ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos h₀.1 h₀.2 hX.1 n₀)))
  have a₂ := abs_lt.1 (abs_arg_lt_pi_div_two_iff.2 (Or.inl (re_div_pos h₁.1 h₁.2 hX.1 n₁)))
  have hmid := (arg_div_of_re_pos (re_div_pos hX.1 hX.2 h₀.1 n₀.symm)
    (re_div_pos hX.1 hX.2 h₁.1 n₁.symm)).2
  rw [← neg_div_neg_eq, neg_sub, neg_sub] at hmid
  have a₃ := (mem_slitPlane_iff_arg.1 hmid).1
  have a₄ := neg_pi_lt_arg ((toComplex X - toComplex b₁) / (toComplex X - toComplex b₀))
  have a₅ := lt_of_le_of_ne (arg_le_pi _) a₃
  have hπ := Real.pi_pos
  rw [arcSide, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi), div_lt_one (by positivity),
    abs_lt, viewAngle, viewAngle]
  constructor <;> linarith

/-- Two values differ by an integer. -/
lemma exists_arcSide_sub {X Y : ℝ × ℝ} (hX₀ : X ≠ b₀) (hX₁ : X ≠ b₁) (hY₀ : Y ≠ b₀) (hY₁ : Y ≠ b₁) :
    ∃ k : ℤ, arcSide c b₀ b₁ Y - arcSide c b₀ b₁ X = k := by
  set d₀ := toComplex c - toComplex b₀
  set d₁ := toComplex c - toComplex b₁
  have hd : ∀ {b}, b ∉ openRoundDisc c r → toComplex c - toComplex b ≠ 0 := fun {b} hb =>
    sub_ne_zero.2 fun e => hb (by
      obtain rfl := toComplex_injective e
      simp only [openRoundDisc, mem_ofPred_eq, sub_self, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, add_zero]
      positivity)
  let Φ : ℝ × ℝ → ℂ := fun Z => log ((toComplex Z - toComplex b₀) / d₀) +
    log ((toComplex Z - toComplex b₁) / (toComplex Z - toComplex b₀)) -
    log ((toComplex Z - toComplex b₁) / d₁)
  have hΦ : ∀ Z, Z ≠ b₀ → Z ≠ b₁ → exp (Φ Z) = d₁ / d₀ := fun Z n₀ n₁ => by
    have m₀ : toComplex Z - toComplex b₀ ≠ 0 := sub_ne_zero.2 (toComplex_injective.ne n₀)
    have m₁ : toComplex Z - toComplex b₁ ≠ 0 := sub_ne_zero.2 (toComplex_injective.ne n₁)
    have e₀ : d₀ ≠ 0 := hd h₀.2
    have e₁ : d₁ ≠ 0 := hd h₁.2
    simp only [Φ, exp_sub, exp_add, exp_log (div_ne_zero m₀ e₀), exp_log (div_ne_zero m₁ m₀),
      exp_log (div_ne_zero m₁ e₁)]
    field_simp
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 ((hΦ Y hY₀ hY₁).trans (hΦ X hX₀ hX₁).symm)
  refine ⟨k, ?_⟩
  have := congrArg Complex.im hk
  simp [Φ, log_im] at this
  have hπ := Real.pi_pos
  rw [arcSide, arcSide, viewAngle, viewAngle, viewAngle, viewAngle, ← sub_div, div_eq_iff (by positivity)]
  linarith

end

/-- The crossings of two arcs in a disc, counted with sign, depend on their ends only. -/
theorem sum_sign_crossings {α β : ℝ → ℝ × ℝ} {a₀ a₁ u₀ u₁ : ℝ} (ha : a₀ ≤ a₁) (hu : u₀ ≤ u₁)
    (hαc : ContinuousOn α (Icc a₀ a₁)) (hβc : ContinuousOn β (Icc u₀ u₁))
    (hα : ∀ t ∈ Icc a₀ a₁, α t ∈ roundDisc c r) (hβ : ∀ u ∈ Icc u₀ u₁, β u ∈ roundDisc c r)
    (hαe : ∀ t ∈ ({a₀, a₁} : Set ℝ), α t ∉ openRoundDisc c r)
    (hβe : ∀ u ∈ ({u₀, u₁} : Set ℝ), β u ∉ openRoundDisc c r) {S : Finset (ℝ × ℝ)}
    (hS : ∀ s ∈ S, s ∈ Ioo a₀ a₁ ×ˢ Ioo u₀ u₁ ∧ DifferentiableAt ℝ α s.1 ∧
      DifferentiableAt ℝ β s.2 ∧ Link.planeCross (deriv α s.1) (deriv β s.2) ≠ 0)
    (hz : ∀ t ∈ Icc a₀ a₁, ∀ u ∈ Icc u₀ u₁, α t = β u ↔ (t, u) ∈ S) :
    ∑ s ∈ S, Real.sign (Link.planeCross (deriv α s.1) (deriv β s.2)) =
      arcSide c (β u₀) (β u₁) (α a₀) - arcSide c (β u₀) (β u₁) (α a₁) := by
  classical
  let H : ℝ × ℝ → ℂ := fun v => toComplex (α v.1) - toComplex (β v.2)
  let L : ℝ × ℝ → ℝ × ℝ →L[ℝ] ℂ := fun s =>
    ((toComplex.comp (ContinuousLinearMap.toSpanSingleton ℝ (deriv α s.1))).comp
      (ContinuousLinearMap.fst ℝ ℝ ℝ)) -
    ((toComplex.comp (ContinuousLinearMap.toSpanSingleton ℝ (deriv β s.2))).comp
      (ContinuousLinearMap.snd ℝ ℝ ℝ))
  have hdet : ∀ s, planeDet (L s) = -Link.planeCross (deriv α s.1) (deriv β s.2) := fun s => by
    simp [planeDet, L, Link.planeCross]
    ring
  have hderiv : ∀ s ∈ S, HasFDerivAt H (L s) s ∧ planeDet (L s) ≠ 0 := fun s hs => by
    obtain ⟨-, d₁, d₂, hne⟩ := hS s hs
    refine ⟨HasFDerivAt.sub ?_ ?_, by rw [hdet, neg_ne_zero]; exact hne⟩
    · exact (toComplex.hasFDerivAt.comp s.1 d₁.hasDerivAt.hasFDerivAt).comp s hasFDerivAt_fst
    · exact (toComplex.hasFDerivAt.comp s.2 d₂.hasDerivAt.hasFDerivAt).comp s hasFDerivAt_snd
  obtain ⟨ma₀, ma₁⟩ : a₀ ∈ Icc a₀ a₁ ∧ a₁ ∈ Icc a₀ a₁ := ⟨left_mem_Icc.2 ha, right_mem_Icc.2 ha⟩
  obtain ⟨mu₀, mu₁⟩ : u₀ ∈ Icc u₀ u₁ ∧ u₁ ∈ Icc u₀ u₁ := ⟨left_mem_Icc.2 hu, right_mem_Icc.2 hu⟩
  have hend : ∀ t ∈ Icc a₀ a₁, ∀ u ∈ Icc u₀ u₁,
      (t ∈ ({a₀, a₁} : Set ℝ) ∨ u ∈ ({u₀, u₁} : Set ℝ)) → α t ≠ β u := fun t ht u hu' hor e => by
    obtain ⟨⟨p₁, p₂⟩, p₃, p₄⟩ := (hS _ ((hz t ht u hu').1 e)).1
    simp only [mem_insert_iff, mem_singleton_iff] at hor p₁ p₂ p₃ p₄
    rcases hor with (h | h) | (h | h) <;> linarith
  have htop : ∀ u ∈ ({u₀, u₁} : Set ℝ), u ∈ Icc u₀ u₁ := by
    rintro u (rfl | rfl) <;> assumption
  have hleft : ∀ t ∈ ({a₀, a₁} : Set ℝ), t ∈ Icc a₀ a₁ := by
    rintro t (rfl | rfl) <;> assumption
  have viewB : ∀ u ∈ ({u₀, u₁} : Set ℝ), ∀ t ∈ Icc a₀ a₁, ∀ t' ∈ Icc a₀ a₁,
      arg (H (t, u) / H (t', u)) = viewAngle (toComplex c - toComplex (β u)) (β u) (α t) -
        viewAngle (toComplex c - toComplex (β u)) (β u) (α t') ∧
      H (t, u) / H (t', u) ∈ slitPlane := fun u hu' t ht t' ht' =>
    arg_div_of_re_pos (re_div_pos (hβ u (htop u hu')) (hβe u hu') (hα t' ht')
      (hend t' ht' u (htop u hu') (Or.inr hu')))
      (re_div_pos (hβ u (htop u hu')) (hβe u hu') (hα t ht)
        (hend t ht u (htop u hu') (Or.inr hu')))
  have viewA : ∀ t ∈ ({a₀, a₁} : Set ℝ), ∀ u ∈ Icc u₀ u₁, ∀ u' ∈ Icc u₀ u₁,
      H (t, u) / H (t, u') ∈ slitPlane := fun t ht u hu' u' hu'' => by
    have := (arg_div_of_re_pos (re_div_pos (hα t (hleft t ht)) (hαe t ht) (hβ u' hu'')
      (hend t (hleft t ht) u' hu'' (Or.inl ht)).symm)
      (re_div_pos (hα t (hleft t ht)) (hαe t ht) (hβ u hu')
      (hend t (hleft t ht) u hu' (Or.inl ht)).symm)).2
    rwa [← neg_div_neg_eq, neg_sub, neg_sub] at this
  have hmain := rectTurning_eq_sum (H := H) ha hu
    ((toComplex.continuous.comp_continuousOn
      (hαc.comp continuous_fst.continuousOn fun v hv => hv.1)).sub
      (toComplex.continuous.comp_continuousOn
        (hβc.comp continuous_snd.continuousOn fun v hv => hv.2)))
    (fun s hs => (hS s hs).1) hderiv
    (fun v hv => by
      rw [show H v = toComplex (α v.1) - toComplex (β v.2) from rfl, sub_eq_zero,
        toComplex_injective.eq_iff]
      exact hz v.1 hv.1 v.2 hv.2)
    (fun u hu' t ht t' ht' => (viewB u hu' t ht t' ht').2) viewA
  have hswap : ∀ t ∈ ({a₀, a₁} : Set ℝ), arg (H (t, u₀) / H (t, u₁)) = -arg (H (t, u₁) / H (t, u₀)) :=
    fun t ht => by
      rw [← inv_div, arg_inv, if_neg (mem_slitPlane_iff_arg.1 (viewA t ht u₁ mu₁ u₀ mu₀)).1]
  simp only [rectTurning, add_im, log_im] at hmain
  rw [(viewB u₀ (Or.inl rfl) a₁ ma₁ a₀ ma₀).1, (viewB u₁ (Or.inr rfl) a₀ ma₀ a₁ ma₁).1,
    hswap a₀ (Or.inl rfl)] at hmain
  simp only [hdet, Real.sign_neg, Finset.sum_neg_distrib] at hmain
  rw [arcSide, arcSide, ← sub_div, eq_div_iff (by positivity)]
  linarith

end Canon
