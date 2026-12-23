import Canon.Other.Proofs.Knot.Diagram.Projection
import Canon.Other.Proofs.Lemmas.Knot.DiagramExamples
import Canon.Other.Proofs.Lemmas.Knot.ExampleCurves
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# A figure eight knot and its diagram

The curve `t ↦ ((2 + cos 4πt) cos 6πt, (2 + cos 4πt) sin 6πt, sin 8πt)` winds three times round
the vertical axis and projects to the closed braid code of the figure eight.
-/

noncomputable section

open scoped ContDiff Real

namespace Canon.KnotExample

/-- The distance of the figure eight curve from the vertical axis. -/
def eightRadius (t : ℝ) : ℝ := 2 + Real.cos (4 * π * t)

lemma eightRadius_pos (t : ℝ) : 0 < eightRadius t := by
  linarith [Real.neg_one_le_cos (4 * π * t), show eightRadius t = 2 + Real.cos (4 * π * t) from rfl]

/-- The figure eight in space. -/
def eightCurve (t : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[eightRadius t * Real.cos (6 * π * t), eightRadius t * Real.sin (6 * π * t),
    Real.sin (8 * π * t)]

lemma contDiff_eightCurve : ContDiff ℝ ∞ eightCurve := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [eightCurve, eightRadius] <;> fun_prop

lemma eightRadius_periodic : Function.Periodic eightRadius 1 := fun t => by
  rw [eightRadius, eightRadius, show 4 * π * (t + 1) = 4 * π * t + (2 : ℤ) * (2 * π) by
    push_cast; ring, Real.cos_add_int_mul_two_pi]

lemma eightCurve_periodic : Function.Periodic eightCurve 1 := by
  intro t
  have h3 : 6 * π * (t + 1) = 6 * π * t + (3 : ℤ) * (2 * π) := by push_cast; ring
  have h4 : 8 * π * (t + 1) = 8 * π * t + (4 : ℤ) * (2 * π) := by push_cast; ring
  simp only [eightCurve, h3, h4, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi,
    eightRadius_periodic t]

/-- The twelfth of the period at which the shadow returns to that of `m / 12`. -/
def eightPartner : Fin 12 → Fin 12 := ![0, 5, 10, 3, 8, 1, 6, 11, 4, 9, 2, 7]

lemma eq_eightPartner : ∀ m m' : Fin 12,
    ((m' : ℤ) - m = 4 ∨ (m' : ℤ) - m = -4 ∨ (m' : ℤ) - m = 8 ∨ (m' : ℤ) - m = -8) →
      ((m : ℕ) + m') % 6 = 0 → m' = eightPartner m ∧ (m : ℕ) % 3 ≠ 0 := by
  decide

lemma eightPartner_spec : ∀ m : Fin 12, (m : ℕ) % 3 ≠ 0 →
    eightPartner m ≠ m ∧ eightPartner (eightPartner m) = m ∧ (eightPartner m : ℕ) % 3 ≠ 0 ∧
      ((m : ℕ) + eightPartner m) % 6 = 0 ∧ ((m : ℤ) - eightPartner m) % 4 = 0 := by
  decide

lemma eightCurve_shadow_eq {s t : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) (ht : t ∈ Set.Ico (0 : ℝ) 1)
    (hx : eightCurve s 0 = eightCurve t 0) (hy : eightCurve s 1 = eightCurve t 1) :
    s = t ∨ ∃ m : Fin 12, (m : ℕ) % 3 ≠ 0 ∧
      t = (m : ℕ) / 12 ∧ s = (eightPartner m : ℕ) / 12 := by
  simp [eightCurve] at hx hy
  have hR : eightRadius s = eightRadius t := by
    refine (pow_left_inj₀ (eightRadius_pos s).le (eightRadius_pos t).le two_ne_zero).1 ?_
    have := congrArg₂ (fun a b => a ^ 2 + b ^ 2) hx hy
    linear_combination this - eightRadius s ^ 2 * Real.sin_sq_add_cos_sq (6 * π * s) +
      eightRadius t ^ 2 * Real.sin_sq_add_cos_sq (6 * π * t)
  rw [hR] at hx hy
  have hRt := (eightRadius_pos t).ne'
  obtain ⟨k, hk⟩ := exists_int_of_cos_sin (s := 3 * t) (t := 3 * s)
    (by rw [show 2 * π * (3 * t) = 6 * π * t by ring, show 2 * π * (3 * s) = 6 * π * s by ring,
      mul_left_cancel₀ hRt hx])
    (by rw [show 2 * π * (3 * t) = 6 * π * t by ring, show 2 * π * (3 * s) = 6 * π * s by ring,
      mul_left_cancel₀ hRt hy])
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨ht0, ht1⟩ := ht
  have hk1 : k < 3 := by exact_mod_cast (show (k : ℝ) < 3 by linarith)
  have hk2 : -3 < k := by exact_mod_cast (show ((-3 : ℤ) : ℝ) < k by push_cast; linarith)
  rcases eq_or_ne k 0 with rfl | hk0
  · exact Or.inl (by push_cast at hk; linarith)
  have hcos : Real.cos (4 * π * t) = Real.cos (4 * π * s) := by
    simp only [eightRadius] at hR
    linarith
  obtain ⟨n, hn | hn⟩ := Real.cos_eq_cos_iff.1 hcos
  · have h : 2 * s = n + 2 * t := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (by linear_combination hn)
    have h' : 2 * k = 3 * n := by
      have : ((2 * k : ℤ) : ℝ) = ((3 * n : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    exact absurd h' (by omega)
  · have h : 2 * s + 2 * t = n := mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
      (by linear_combination hn)
    have hT : ((3 * n - 2 * k : ℤ) : ℝ) = 12 * t := by push_cast; linarith
    have hS : ((3 * n + 2 * k : ℤ) : ℝ) = 12 * s := by push_cast; linarith
    have a0 : 0 ≤ 3 * n - 2 * k := by
      exact_mod_cast (show ((0 : ℤ) : ℝ) ≤ (3 * n - 2 * k : ℤ) by rw [hT]; push_cast; linarith)
    have a1 : 3 * n - 2 * k < 12 := by
      exact_mod_cast (show ((3 * n - 2 * k : ℤ) : ℝ) < ((12 : ℤ) : ℝ) by
        rw [hT]; push_cast; linarith)
    have b0 : 0 ≤ 3 * n + 2 * k := by
      exact_mod_cast (show ((0 : ℤ) : ℝ) ≤ (3 * n + 2 * k : ℤ) by rw [hS]; push_cast; linarith)
    have b1 : 3 * n + 2 * k < 12 := by
      exact_mod_cast (show ((3 * n + 2 * k : ℤ) : ℝ) < ((12 : ℤ) : ℝ) by
        rw [hS]; push_cast; linarith)
    obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le a0
    obtain ⟨b, hb⟩ := Int.eq_ofNat_of_zero_le b0
    rw [ha] at hT
    rw [hb] at hS
    push_cast at hT hS
    obtain ⟨hp, hm⟩ := eq_eightPartner ⟨a, by omega⟩ ⟨b, by omega⟩
      (by simp only; omega) (by simp only; omega)
    refine Or.inr ⟨⟨a, by omega⟩, hm, by simp only; linarith, ?_⟩
    rw [← hp]
    simp only
    linarith

/-- The horizontal velocity of the figure eight. -/
def eightVelocity (t : ℝ) : ℝ × ℝ :=
  (-(4 * π * Real.sin (4 * π * t)) * Real.cos (6 * π * t) -
      6 * π * eightRadius t * Real.sin (6 * π * t),
    -(4 * π * Real.sin (4 * π * t)) * Real.sin (6 * π * t) +
      6 * π * eightRadius t * Real.cos (6 * π * t))

lemma deriv_eight_shadow (t : ℝ) :
    deriv (fun u => (eightCurve u 0, eightCurve u 1)) t = eightVelocity t := by
  have h6 : HasDerivAt (fun u : ℝ => 6 * π * u) (6 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (6 * π)
  have h4 : HasDerivAt (fun u : ℝ => 4 * π * u) (4 * π) t := by
    simpa using (hasDerivAt_id t).const_mul (4 * π)
  have hR : HasDerivAt eightRadius (-(4 * π * Real.sin (4 * π * t))) t :=
    (h4.cos.const_add 2).congr_deriv (by ring)
  refine (((hR.mul h6.cos).prodMk (hR.mul h6.sin)).deriv).trans ?_
  refine Prod.ext ?_ ?_ <;> simp only [eightVelocity] <;> ring

lemma eightVelocity_ne_zero (t : ℝ) : eightVelocity t ≠ 0 := by
  intro h
  simp only [eightVelocity, Prod.mk_eq_zero] at h
  obtain ⟨h1, h2⟩ := h
  have e := Real.sin_sq_add_cos_sq (6 * π * t)
  exact (mul_pos (by positivity : (0 : ℝ) < 6 * π) (eightRadius_pos t)).ne' <| by
    linear_combination Real.cos (6 * π * t) * h2 - Real.sin (6 * π * t) * h1 -
      6 * π * eightRadius t * e

lemma eightCurve_twelfth (m : Fin 12) (hm : (m : ℕ) % 3 ≠ 0) :
    eightRadius ((eightPartner m : ℕ) / 12) = eightRadius ((m : ℕ) / 12) ∧
      Real.sin (4 * π * ((eightPartner m : ℕ) / 12)) = -Real.sin (4 * π * ((m : ℕ) / 12)) ∧
      Real.cos (6 * π * ((eightPartner m : ℕ) / 12)) = Real.cos (6 * π * ((m : ℕ) / 12)) ∧
      Real.sin (6 * π * ((eightPartner m : ℕ) / 12)) = Real.sin (6 * π * ((m : ℕ) / 12)) ∧
      Real.sin (8 * π * ((eightPartner m : ℕ) / 12)) = -Real.sin (8 * π * ((m : ℕ) / 12)) := by
  obtain ⟨-, -, -, h6, h4⟩ := eightPartner_spec m hm
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h6
  obtain ⟨k, hk⟩ := Int.dvd_of_emod_eq_zero h4
  have hj' : ((m : ℕ) : ℝ) + (eightPartner m : ℕ) = 6 * (j : ℤ) := by
    push_cast; exact_mod_cast hj
  have hk' : ((m : ℕ) : ℝ) - (eightPartner m : ℕ) = 4 * k := by exact_mod_cast hk
  have e4 : 4 * π * ((eightPartner m : ℕ) / 12 : ℝ) =
      -(4 * π * ((m : ℕ) / 12)) + (j : ℤ) * (2 * π) := by linear_combination π / 3 * hj'
  have e8 : 8 * π * ((eightPartner m : ℕ) / 12 : ℝ) =
      -(8 * π * ((m : ℕ) / 12)) + (2 * (j : ℤ) : ℤ) * (2 * π) := by
    push_cast; linear_combination 2 * π / 3 * hj'
  have e6 : 6 * π * ((eightPartner m : ℕ) / 12 : ℝ) =
      6 * π * ((m : ℕ) / 12) + (-k : ℤ) * (2 * π) := by
    push_cast; linear_combination -(π / 2) * hk'
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [eightRadius, eightRadius, e4, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  · rw [e4, Real.sin_add_int_mul_two_pi, Real.sin_neg]
  · rw [e6, Real.cos_add_int_mul_two_pi]
  · rw [e6, Real.sin_add_int_mul_two_pi]
  · rw [e8, Real.sin_add_int_mul_two_pi, Real.sin_neg]

lemma sin_twelfth_ne_zero (m : Fin 12) (hm : (m : ℕ) % 3 ≠ 0) :
    Real.sin (4 * π * ((m : ℕ) / 12)) ≠ 0 ∧ Real.sin (8 * π * ((m : ℕ) / 12)) ≠ 0 := by
  refine ⟨fun h => ?_, fun h => ?_⟩ <;> obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
  · have : ((m : ℕ) : ℤ) = 3 * n := by
      have h' : (((m : ℕ) : ℤ) : ℝ) = ((3 * n : ℤ) : ℝ) :=
        mul_left_cancel₀ Real.pi_ne_zero (by push_cast; linear_combination -3 * hn)
      exact_mod_cast h'
    omega
  · have : 2 * ((m : ℕ) : ℤ) = 3 * n := by
      have h' : ((2 * (m : ℕ) : ℤ) : ℝ) = ((3 * n : ℤ) : ℝ) :=
        mul_left_cancel₀ Real.pi_ne_zero (by push_cast; linear_combination -3 * hn)
      exact_mod_cast h'
    omega

lemma planeCross_twelfth (m : Fin 12) (hm : (m : ℕ) % 3 ≠ 0) :
    Link.planeCross (eightVelocity ((m : ℕ) / 12)) (eightVelocity ((eightPartner m : ℕ) / 12)) =
      -(48 * π ^ 2 * eightRadius ((m : ℕ) / 12)) * Real.sin (4 * π * ((m : ℕ) / 12)) := by
  obtain ⟨hR, h4, hc, hs, -⟩ := eightCurve_twelfth m hm
  simp only [Link.planeCross, eightVelocity, hR, h4, hc, hs]
  linear_combination -(48 * π ^ 2 * eightRadius ((m : ℕ) / 12) *
    Real.sin (4 * π * ((m : ℕ) / 12))) * Real.sin_sq_add_cos_sq (6 * π * ((m : ℕ) / 12))

/-- The figure eight as a link. -/
def eightKnot : Link where
  numComponents := 1
  curve _ := eightCurve
  smooth _ := contDiff_eightCurve
  periodic _ := eightCurve_periodic
  deriv_ne_zero _ t h := by
    refine eightVelocity_ne_zero t ?_
    rw [← deriv_eight_shadow]
    have hd := fun j => deriv_coord contDiff_eightCurve j t
    have hdj : ∀ j : Fin 3, DifferentiableAt ℝ (fun u => eightCurve u j) t := fun j =>
      (contDiff_euclidean.1 contDiff_eightCurve j).differentiable (by simp) t
    rw [((hdj 0).hasDerivAt.prodMk (hdj 1).hasDerivAt).deriv]
    rw [hd 0, hd 1, h]
    simp
  eq_imp i j s t h := by
    refine ⟨Subsingleton.elim i j, ?_⟩
    have hfr : ∀ u : ℝ, eightCurve (Int.fract u) = eightCurve u := fun u => by
      have := eightCurve_periodic.int_mul (-⌊u⌋) u
      rwa [mul_one, Int.cast_neg, ← sub_eq_add_neg, Int.self_sub_floor] at this
    have h' : eightCurve (Int.fract s) = eightCurve (Int.fract t) := by rw [hfr, hfr]; exact h
    have key : Int.fract s = Int.fract t := by
      refine (eightCurve_shadow_eq ⟨Int.fract_nonneg s, Int.fract_lt_one s⟩
        ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩ (by rw [h']) (by rw [h'])).resolve_right ?_
      rintro ⟨m, hm, ht, hs⟩
      have h2 : eightCurve (Int.fract s) 2 = eightCurve (Int.fract t) 2 := by rw [h']
      simp [eightCurve, ht, hs, (eightCurve_twelfth m hm).2.2.2.2] at h2
      exact (sin_twelfth_ne_zero m hm).2 (by linarith)
    obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 key
    exact ⟨-k, by push_cast; linarith⟩

lemma eightKnot_isKnot : eightKnot.IsKnot := rfl

lemma eightKnot_index (i : Fin eightKnot.numComponents) : i = ⟨0, Nat.zero_lt_one⟩ :=
  Fin.ext (Nat.lt_one_iff.1 i.2)

lemma eight_isDoublePoint {p : Fin eightKnot.numComponents × ℝ} (hp : p.2 ∈ Set.Ico (0 : ℝ) 1) :
    eightKnot.IsDoublePoint p ↔ ∃ m : Fin 12, (m : ℕ) % 3 ≠ 0 ∧ p.2 = (m : ℕ) / 12 := by
  constructor
  · rintro ⟨q, hq, hne, h⟩
    rw [Link.shadow, Link.shadow, Prod.mk.injEq] at h
    rcases eightCurve_shadow_eq hq hp h.1 h.2 with e | ⟨m, hm, hm', -⟩
    · exact absurd ⟨(eightKnot_index _).trans (eightKnot_index _).symm, 0, by simp [e]⟩ hne
    · exact ⟨m, hm, hm'⟩
  · rintro ⟨m, hm, hm'⟩
    refine ⟨(p.1, (eightPartner m : ℕ) / 12), ⟨by positivity, ?_⟩, ?_, ?_⟩
    · rw [div_lt_one (by norm_num)]
      exact_mod_cast (eightPartner m).isLt
    · rintro ⟨-, k, hk⟩
      rw [hm'] at hk
      simp only at hk
      have : ((m : ℕ) : ℤ) = (eightPartner m : ℕ) + 12 * k := by
        have h' : ((m : ℕ) : ℝ) = (eightPartner m : ℕ) + 12 * k := by linarith
        exact_mod_cast h'
      have := (eightPartner_spec m hm).1
      rw [Ne, Fin.ext_iff] at this
      omega
    · obtain ⟨hR, -, hc, hs, -⟩ := eightCurve_twelfth m hm
      rw [Link.shadow, Link.shadow, Prod.mk.injEq, hm']
      constructor <;> (show eightCurve _ _ = eightCurve _ _) <;> simp [eightCurve, hR, hc, hs]

lemma eight_shadow_deriv (i : Fin eightKnot.numComponents) (t : ℝ) :
    deriv (eightKnot.shadow i) t = eightVelocity t :=
  deriv_eight_shadow t

lemma eightKnot_isGeneric : eightKnot.IsGeneric := by
  have hi : ∀ i j : Fin eightKnot.numComponents, i = j := fun i j =>
    (eightKnot_index i).trans (eightKnot_index j).symm
  refine ⟨fun i t h => eightVelocity_ne_zero t ?_, fun p q r hp hq hr h₁ h₂ => ?_,
    fun p q hp hq hne h => ?_⟩
  · rw [← eight_shadow_deriv i t, h]
  · rw [Link.shadow, Link.shadow, Prod.mk.injEq] at h₁ h₂
    rcases eightCurve_shadow_eq hq hp h₁.1.symm h₁.2.symm with e | ⟨m, -, hm, hm'⟩
    · exact Or.inl (Prod.ext (hi _ _) e.symm)
    rcases eightCurve_shadow_eq hr hp h₂.1.symm h₂.2.symm with e | ⟨n, -, hn, hn'⟩
    · exact Or.inr (Or.inl (Prod.ext (hi _ _) e.symm))
    refine Or.inr (Or.inr (Prod.ext (hi _ _) ?_))
    have hmn : m = n := Fin.ext (by
      have h12 : ((m : ℕ) : ℝ) = (n : ℕ) := by linarith
      exact_mod_cast h12)
    rw [hm', hn', hmn]
  · rw [Link.shadow, Link.shadow, Prod.mk.injEq] at h
    rcases eightCurve_shadow_eq hq hp h.1.symm h.2.symm with e | ⟨m, hm, hm', hm''⟩
    · exact absurd (Prod.ext (hi _ _) e.symm) hne
    rw [eight_shadow_deriv, eight_shadow_deriv, hm', hm'', planeCross_twelfth m hm]
    exact mul_ne_zero (neg_ne_zero.2 (mul_pos (by positivity) (eightRadius_pos _)).ne')
      (sin_twelfth_ne_zero m hm).1

/-- The visit of a crossing of the figure eight code, counted in twelfths of the period. -/
def eightVisit (c : Fin 4) (b : Bool) : Fin 12 :=
  if b then ![4, 1, 10, 7] c else ![8, 5, 2, 11] c

lemma eightVisit_injective : ∀ (c c' : Fin 4) (b b' : Bool),
    eightVisit c b = eightVisit c' b' → c = c' ∧ b = b' := by decide

lemma eightVisit_range : ∀ m : Fin 12,
    (m : ℕ) % 3 ≠ 0 ↔ ∃ x : Fin 4 × Bool, eightVisit x.1 x.2 = m := by
  decide

lemma eightVisit_partner : ∀ c : Fin 4, eightPartner (eightVisit c true) = eightVisit c false := by
  decide

/-- The crossing and strand that follow a visit. -/
def eightNext (c : Fin 4) (b : Bool) : Fin 4 :=
  if b then ![1, 2, 3, 0] c else ![2, 3, 0, 1] c

lemma eightVisit_next : ∀ (c : Fin 4) (b : Bool),
    LinkDiagram.figureEight.edge (c, LinkDiagram.figureEight.outSlot c b) =
        (eightNext c b, LinkDiagram.figureEight.inSlot (eightNext c b) (!b)) ∧
      ∃ d : ℕ, 1 ≤ d ∧ d ≤ 2 ∧ ((eightVisit c b : ℕ) + d) % 12 = eightVisit (eightNext c b) (!b) ∧
        ∀ m : Fin 12, (eightVisit c b : ℕ) < m → (m : ℕ) < eightVisit c b + d →
          (m : ℕ) % 3 = 0 := by
  intro c b
  refine ⟨by fin_cases c <;> cases b <;> rfl, ?_⟩
  by_cases h : (eightVisit c b : ℕ) % 3 = 1
  · exact ⟨1, by revert h; revert c b; decide⟩
  · exact ⟨2, by revert h; revert c b; decide⟩

lemma eightVisit_upper : ∀ c : Fin 4, (eightVisit c true : ℕ) % 3 = 1 := by decide

lemma eightVisit_height (c : Fin 4) :
    Real.sin (8 * π * ((eightVisit c false : ℕ) / 12)) <
      Real.sin (8 * π * ((eightVisit c true : ℕ) / 12)) := by
  have h := (eightCurve_twelfth _ ((eightVisit_range _).2 ⟨(c, true), rfl⟩)).2.2.2.2
  rw [eightVisit_partner] at h
  rw [h]
  suffices 0 < Real.sin (8 * π * ((eightVisit c true : ℕ) / 12)) by linarith
  have h1 : ∀ a : Fin 12, (a : ℕ) % 3 = 1 → 0 < Real.sin (8 * π * ((a : ℕ) / 12)) := by
    intro a ha
    have e : 8 * π * ((a : ℕ) / 12 : ℝ) = 2 * π / 3 + (((a : ℕ) / 3 : ℕ) : ℤ) * (2 * π) := by
      have hn : (a : ℕ) = 3 * ((a : ℕ) / 3) + 1 := by omega
      have hr : ((a : ℕ) : ℝ) = 3 * (((a : ℕ) / 3 : ℕ) : ℝ) + 1 := by exact_mod_cast hn
      rw [hr, Int.cast_natCast]; ring
    rw [e, Real.sin_add_int_mul_two_pi]
    exact Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  exact h1 _ (eightVisit_upper c)

lemma eightVisit_sign (c : Fin 4) : LinkDiagram.figureEight.isPositive c = true ↔
    0 < -Real.sin (4 * π * ((eightVisit c true : ℕ) / 12)) := by
  have hpos : 0 < Real.sin (π / 3) :=
    Real.sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [Real.pi_pos])
  fin_cases c
  · simp [LinkDiagram.figureEight, eightVisit]
    rw [show 4 * π * ((4 : ℝ) / 12) = π / 3 + π by ring, Real.sin_add_pi]
    linarith
  · simp [LinkDiagram.figureEight, eightVisit]
    rw [show 4 * π * (12 : ℝ)⁻¹ = π / 3 by ring]
    linarith
  · simp [LinkDiagram.figureEight, eightVisit]
    rw [show 4 * π * ((10 : ℝ) / 12) = π / 3 + π + (1 : ℤ) * (2 * π) by push_cast; ring,
      Real.sin_add_int_mul_two_pi, Real.sin_add_pi]
    linarith
  · simp [LinkDiagram.figureEight, eightVisit]
    rw [show 4 * π * ((7 : ℝ) / 12) = π / 3 + (1 : ℤ) * (2 * π) by push_cast; ring,
      Real.sin_add_int_mul_two_pi]
    linarith

theorem figureEight_isProjectionOf : LinkDiagram.figureEight.IsProjectionOf eightKnot := by
  refine ⟨eightKnot_isGeneric,
    fun x => (⟨0, Nat.zero_lt_one⟩, (eightVisit x.1 x.2 : ℕ) / 12), ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨c, b⟩ ⟨c', b'⟩ h
    have h12 : ((eightVisit c b : ℕ) : ℝ) = (eightVisit c' b' : ℕ) := by
      have := (Prod.ext_iff.1 h).2
      simp only at this; linarith
    obtain ⟨h1, h2⟩ := eightVisit_injective c c' b b' (Fin.ext (by exact_mod_cast h12))
    exact Prod.ext h1 h2
  · intro p
    constructor
    · rintro ⟨x, rfl⟩
      have hx : ((eightVisit x.1 x.2 : ℕ) / 12 : ℝ) ∈ Set.Ico (0 : ℝ) 1 := by
        refine ⟨by positivity, ?_⟩
        rw [div_lt_one (by norm_num)]
        exact_mod_cast (eightVisit x.1 x.2).isLt
      exact ⟨hx, (eight_isDoublePoint hx).2 ⟨_, (eightVisit_range _).2 ⟨x, rfl⟩, rfl⟩⟩
    · rintro ⟨hp, hd⟩
      obtain ⟨m, hm, hm'⟩ := (eight_isDoublePoint hp).1 hd
      obtain ⟨x, hx⟩ := (eightVisit_range m).1 hm
      exact ⟨x, Prod.ext (eightKnot_index _).symm (by simp [hx, hm'])⟩
  · intro c
    revert c
    show ∀ c : Fin 4, _
    intro c
    have hm : (eightVisit c true : ℕ) % 3 ≠ 0 := (eightVisit_range _).2 ⟨(c, true), rfl⟩
    obtain ⟨hR, -, hc, hs, -⟩ := eightCurve_twelfth _ hm
    rw [eightVisit_partner] at hR hc hs
    refine ⟨?_, ?_, ?_⟩
    · rw [Link.shadow, Link.shadow, Prod.mk.injEq]
      constructor <;> (show eightCurve _ _ = eightCurve _ _) <;> simp [eightCurve, hR, hc, hs]
    · show eightCurve _ 2 < eightCurve _ 2
      simpa [eightCurve] using eightVisit_height c
    · rw [eight_shadow_deriv, eight_shadow_deriv]
      simp only
      rw [← eightVisit_partner, planeCross_twelfth _ hm, neg_mul, ← mul_neg,
        mul_pos_iff_of_pos_left (mul_pos (by positivity) (eightRadius_pos _))]
      exact eightVisit_sign c
  · intro c b
    revert c
    show ∀ c : Fin 4, _
    intro c
    obtain ⟨hedge, d, hd1, hd2, hd, hfree⟩ := eightVisit_next c b
    refine ⟨eightNext c b, !b, hedge, rfl, (d : ℝ) / 12, by positivity, ?_, ?_, ?_⟩
    · rw [div_le_one (by norm_num)]
      exact_mod_cast (show d ≤ 12 by omega)
    · refine ⟨(((eightVisit c b : ℕ) + d) / 12 : ℕ), ?_⟩
      have h := Nat.div_add_mod ((eightVisit c b : ℕ) + d) 12
      rw [hd] at h
      have hr : (12 : ℝ) * (((eightVisit c b : ℕ) + d) / 12 : ℕ) +
          (eightVisit (eightNext c b) (!b) : ℕ) = (eightVisit c b : ℕ) + (d : ℕ) := by
        exact_mod_cast h
      simp only [Int.cast_natCast]
      linarith
    · intro u hu hdu
      simp only at hu
      have hv : ((eightVisit c b : ℕ) : ℝ) + d ≤ 13 := by
        exact_mod_cast (show (eightVisit c b : ℕ) + d ≤ 13 by
          have := (eightVisit c b).isLt
          omega)
      rcases lt_or_ge u 1 with hu1 | hu1
      · have hu' : u ∈ Set.Ico (0 : ℝ) 1 :=
          ⟨le_of_lt (lt_of_le_of_lt (by positivity) hu.1), hu1⟩
        obtain ⟨n, hn, hn'⟩ := (eight_isDoublePoint (p := (⟨0, Nat.zero_lt_one⟩, u)) hu').1 hdu
        simp only at hn'
        exact hn (hfree n
          (by exact_mod_cast (show ((eightVisit c b : ℕ) : ℝ) < (n : ℕ) by linarith [hu.1]))
          (by exact_mod_cast (show ((n : ℕ) : ℝ) < (eightVisit c b : ℕ) + (d : ℕ) by
            linarith [hu.2])))
      · have hu' : u - 1 ∈ Set.Ico (0 : ℝ) 1 := ⟨by linarith, by linarith [hu.2]⟩
        have hd' : eightKnot.IsDoublePoint (⟨0, Nat.zero_lt_one⟩, u - 1) := by
          obtain ⟨q, hq, hne, heq⟩ := hdu
          have hne' : ¬(q.1 = (⟨0, Nat.zero_lt_one⟩ : Fin eightKnot.numComponents) ∧
              ∃ k : ℤ, u - 1 = q.2 + k) := fun ⟨h1, k, hk⟩ =>
            hne ⟨h1, k + 1, show u = q.2 + ((k + 1 : ℤ) : ℝ) by push_cast; linarith⟩
          refine ⟨q, hq, hne', heq.trans ?_⟩
          show (eightCurve u 0, eightCurve u 1) = (eightCurve (u - 1) 0, eightCurve (u - 1) 1)
          rw [eightCurve_periodic.sub_eq u]
        obtain ⟨n, hn, hn'⟩ := (eight_isDoublePoint hu').1 hd'
        simp only at hn'
        have : (n : ℕ) < 1 := by
          exact_mod_cast (show ((n : ℕ) : ℝ) < 1 by linarith [hu.2])
        omega
  · rw [show LinkDiagram.figureEight.numFreeCircles = 0 from rfl]
    have : IsEmpty {i : Fin eightKnot.numComponents //
        ∀ _x : Fin LinkDiagram.figureEight.numCrossings × Bool,
          (⟨0, Nat.zero_lt_one⟩ : Fin eightKnot.numComponents) ≠ i} :=
      ⟨fun i => i.2 (⟨0, Nat.succ_pos 3⟩, true) (eightKnot_index i.1).symm⟩
    exact Nat.card_of_isEmpty.symm

end Canon.KnotExample

end
