import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopyExtension
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Topology.ContinuousMap.Weierstrass

/-!
# Links with one maximum and one minimum on each component

Suppose each component of a link has the height `3k + cos 2πt`, with a different `k` for each.
Then a point can share its height only with the point at the opposite parameter. The chord
between the two, divided by its sine, is a nowhere vanishing path, which may be replaced by a
polynomial and then by a constant. So the link is the standard unlink.
-/

noncomputable section

open scoped ContDiff Topology
open Set Function Real

namespace Canon

namespace SlabLink

variable {n : ℕ}

/-- The sine of a turn of the circle. -/
def turnSin (t : ℝ) : ℝ := sin (2 * π * t)

/-- The cosine of a turn of the circle. -/
def turnCos (t : ℝ) : ℝ := cos (2 * π * t)

/-- The sine of a turn has period one. -/
lemma turnSin_periodic : Periodic turnSin 1 := fun t => by
  simp [turnSin, mul_add, sin_add_two_pi]

/-- The cosine of a turn has period one. -/
lemma turnCos_periodic : Periodic turnCos 1 := fun t => by
  simp [turnCos, mul_add, cos_add_two_pi]

/-- The sine of a turn is smooth. -/
lemma contDiff_turnSin : ContDiff ℝ ∞ turnSin := by unfold turnSin; fun_prop

/-- The cosine of a turn is smooth. -/
lemma contDiff_turnCos : ContDiff ℝ ∞ turnCos := by unfold turnCos; fun_prop

/-- The derivative of the sine of a turn. -/
lemma hasDerivAt_turnSin (t : ℝ) : HasDerivAt turnSin (2 * π * turnCos t) t := by
  exact (((hasDerivAt_id t).const_mul (2 * π)).sin).congr_deriv (by simp [turnCos]; ring)

/-- The derivative of the cosine of a turn. -/
lemma hasDerivAt_turnCos (t : ℝ) : HasDerivAt turnCos (-(2 * π * turnSin t)) t := by
  exact (((hasDerivAt_id t).const_mul (2 * π)).cos).congr_deriv (by simp [turnSin]; ring)

/-- The sine of a turn vanishes exactly at the half-integers. -/
lemma turnSin_eq_zero_iff {t : ℝ} : turnSin t = 0 ↔ ∃ m : ℤ, 2 * t = m := by
  rw [turnSin, sin_eq_zero_iff]
  refine exists_congr fun m => ⟨fun h => ?_, fun h => ?_⟩
  · exact mul_left_cancel₀ pi_ne_zero (by linarith)
  · rw [← h]; ring

/-- Two times have the same cosine exactly when they are equal or opposite up to whole turns. -/
lemma turnCos_eq_iff {s t : ℝ} :
    turnCos s = turnCos t ↔ (∃ m : ℤ, t = s + m) ∨ ∃ m : ℤ, t = -s + m := by
  have hp : (2 * π) ≠ 0 := by positivity
  rw [turnCos, turnCos, cos_eq_cos_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨m, h | h⟩
    · exact Or.inl ⟨m, mul_left_cancel₀ hp (by linarith)⟩
    · exact Or.inr ⟨m, mul_left_cancel₀ hp (by linarith)⟩
  · rintro (⟨m, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨m, Or.inl (by ring)⟩
    · exact ⟨m, Or.inr (by ring)⟩

/-- A point of space from its shadow, a complex number, and its height. -/
def point (z : ℂ) (h : ℝ) : EuclideanSpace ℝ (Fin 3) := !₂[z.re, z.im, h]

/-- A point of space determines its shadow and its height. -/
lemma point_eq_iff {z w : ℂ} {g h : ℝ} : point z g = point w h ↔ z = w ∧ g = h := by
  constructor
  · intro e
    have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) e
    have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) e
    have e₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) e
    simp [point] at e₀ e₁ e₂
    exact ⟨Complex.ext e₀ e₁, e₂⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- A point with smooth shadow and height moves smoothly. -/
lemma contDiff_point {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → ℂ}
    {g : X → ℝ} (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) :
    ContDiff ℝ ∞ fun x => point (f x) (g x) := by
  refine contDiff_euclidean.2 fun j => ?_
  fin_cases j <;> simp [point]
  · exact Complex.reCLM.contDiff.comp hf
  · exact Complex.imCLM.contDiff.comp hf
  · exact hg

/-- The velocity of a point consists of those of its shadow and height. -/
lemma hasDerivAt_point {f : ℝ → ℂ} {g : ℝ → ℝ} {f' : ℂ} {g' t : ℝ} (hf : HasDerivAt f f' t)
    (hg : HasDerivAt g g' t) : HasDerivAt (fun u => point (f u) (g u)) (point f' g') t := by
  have h : ∀ j : Fin 3, HasDerivAt (fun u => point (f u) (g u) j) (point f' g' j) t := fun j => by
    fin_cases j <;> simp [point]
    · exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hf
    · exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hf
    · exact hg
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt, hasFDerivWithinAt_euclidean]
  exact fun j => (h j).hasDerivWithinAt.hasFDerivWithinAt.congr_fderiv (by ext; simp)

/-- Shadows that give embedded curves at the heights `3k + cos 2πt`: opposite parameters are
apart, and the shadow moves at the highest and the lowest point. -/
structure IsShadow (φ : ℝ → ℂ) : Prop where
  smooth : ContDiff ℝ ∞ φ
  periodic : Periodic φ 1
  ne_neg : ∀ t, turnSin t ≠ 0 → φ t ≠ φ (-t)
  deriv_ne_zero : ∀ t, turnSin t = 0 → deriv φ t ≠ 0

/-- The link with shadows `φ` at the heights given by `k`. -/
def ofShadows (k : Fin n ≃ Fin n) {φ : Fin n → ℝ → ℂ} (h : ∀ i, IsShadow (φ i)) : Link where
  numComponents := n
  curve i t := point (φ i t) (3 * (k i : ℕ) + turnCos t)
  smooth i := contDiff_point (h i).smooth (contDiff_const.add contDiff_turnCos)
  periodic i t := by simp [(h i).periodic t, turnCos_periodic t]
  deriv_ne_zero i t := by
    rw [(hasDerivAt_point (((h i).smooth.differentiable (by simp) t).hasDerivAt)
      ((hasDerivAt_turnCos t).const_add _)).deriv]
    intro h0
    have h0' := point_eq_iff.1 (h0.trans (show (0 : EuclideanSpace ℝ (Fin 3)) = point 0 0 by
      ext j; fin_cases j <;> simp [point]))
    refine (h i).deriv_ne_zero t ?_ h0'.1
    exact (mul_eq_zero.1 (neg_eq_zero.1 h0'.2)).resolve_left (by positivity)
  eq_imp i j s t e := by
    obtain ⟨hz, hh⟩ := point_eq_iff.1 e
    have hs := abs_le.1 (abs_cos_le_one (2 * π * s))
    have ht := abs_le.1 (abs_cos_le_one (2 * π * t))
    simp only [← turnCos.eq_def] at hs ht
    have hk : ((k i : ℕ) : ℤ) - (k j : ℕ) = 0 := by
      have h₁ : ((((k i : ℕ) : ℤ) - (k j : ℕ) : ℤ) : ℝ) < ((1 : ℤ) : ℝ) := by push_cast; linarith
      have h₂ : ((-1 : ℤ) : ℝ) < ((((k i : ℕ) : ℤ) - (k j : ℕ) : ℤ) : ℝ) := by push_cast; linarith
      rw [Int.cast_lt] at h₁ h₂
      omega
    obtain rfl : i = j := k.injective (Fin.ext (by omega))
    refine ⟨rfl, ?_⟩
    rcases turnCos_eq_iff.1 (by linarith : turnCos s = turnCos t) with ⟨m, hm⟩ | ⟨m, hm⟩
    · exact ⟨m, hm⟩
    · by_cases hsin : turnSin s = 0
      · obtain ⟨l, hl⟩ := turnSin_eq_zero_iff.1 hsin
        exact ⟨m - l, by push_cast; linarith⟩
      · refine absurd (hz.trans ?_) ((h i).ne_neg s hsin)
        rw [hm]
        exact (h i).periodic.int_mul m (-s) ▸ by simp

/-- A smooth family of shadows gives isotopic links. -/
lemma isIsotopic_ofShadows (k : Fin n ≃ Fin n) {Φ : Fin n → ℝ → ℝ → ℂ}
    (hΦ : ∀ i, ContDiff ℝ ∞ (uncurry (Φ i))) (h : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, IsShadow (Φ i u))
    {φ ψ : Fin n → ℝ → ℂ} {hφ : ∀ i, IsShadow (φ i)} {hψ : ∀ i, IsShadow (ψ i)}
    (h₀ : ∀ i, φ i = Φ i 0) (h₁ : ∀ i, ψ i = Φ i 1) :
    (ofShadows k hφ).IsIsotopic (ofShadows k hψ) := by
  refine Link.isIsotopic_of_family
    (H := fun i u t => point (Φ i u t) (3 * (k i : ℕ) + turnCos t)) (a := 0) (b := 1)
    (fun i => contDiff_point (hΦ i) (contDiff_const.add (contDiff_turnCos.comp contDiff_snd)))
    (fun u hu => ⟨ofShadows k fun i => h i u (by rwa [uIcc_of_le zero_le_one] at hu),
      Equiv.refl _, fun i => rfl⟩)
    (Equiv.refl _) (fun i => ?_) (Equiv.refl _) (fun i => ?_)
  · funext t
    show point (φ i t) (3 * (k i : ℕ) + turnCos t) = _
    rw [h₀ i]
  · funext t
    show point (ψ i t) (3 * (k i : ℕ) + turnCos t) = _
    rw [h₁ i]

variable {φ : ℝ → ℂ}

/-- The shadow of the unit circle in the plane `y = 0`, times a nowhere vanishing polynomial in the
cosine, is a shadow. -/
lemma isShadow_mul {q : ℝ → ℂ} (hq : ContDiff ℝ ∞ q) (h0 : ∀ x ∈ Icc (-1 : ℝ) 1, q x ≠ 0) :
    IsShadow fun t => turnSin t * q (turnCos t) := by
  have hc : ∀ t, turnCos t ∈ Icc (-1 : ℝ) 1 := fun t => abs_le.1 (abs_cos_le_one _)
  refine ⟨(Complex.ofRealCLM.contDiff.comp contDiff_turnSin).mul (hq.comp contDiff_turnCos),
    fun t => by simp [turnSin_periodic t, turnCos_periodic t], fun t ht he => ?_, fun t ht => ?_⟩
  · simp only [turnSin, turnCos, mul_neg, sin_neg, cos_neg, Complex.ofReal_neg, neg_mul] at he
    exact mul_ne_zero (Complex.ofReal_ne_zero.2 ht) (h0 _ (hc t)) (CharZero.eq_neg_self_iff.1 he)
  · have hd := (hasDerivAt_turnSin t).ofReal_comp.mul
      ((hq.differentiable (by simp) _).hasDerivAt.scomp t (hasDerivAt_turnCos t))
    rw [show (fun t => (turnSin t : ℂ) * q (turnCos t)) =
      (fun y => (turnSin y : ℂ)) * q ∘ turnCos from rfl, hd.deriv]
    have hcos : turnCos t ≠ 0 := fun h => by
      have := sin_sq_add_cos_sq (2 * π * t)
      simp only [← turnSin.eq_def, ← turnCos.eq_def, ht, h] at this
      simp at this
    simp [ht, pi_ne_zero, hcos, h0 _ (hc t)]

/-- The chord between opposite parameters, divided by twice the sine, extends to a continuous
path without zeros on half a turn. -/
lemma exists_chordPath (h : IsShadow φ) :
    ∃ W : ℝ → ℂ, ContinuousOn W (Icc 0 (1 / 2)) ∧ (∀ t ∈ Icc (0 : ℝ) (1 / 2), W t ≠ 0) ∧
      (∀ t ∈ Icc (0 : ℝ) (1 / 2), φ t - φ (-t) = (2 * turnSin t : ℝ) • W t) ∧
      ∀ t, t = 0 ∨ t = 1 / 2 → deriv φ t = (2 * π * turnCos t : ℝ) • W t := by
  set w : ℝ → ℂ := fun t => φ t - φ (-t) with hw
  set s : ℝ → ℝ := fun t => 2 * turnSin t with hs
  have hwd : ∀ t, HasDerivAt w (deriv φ t + deriv φ (-t)) t := fun t => by
    have h₁ := ((h.smooth.differentiable (by simp) t).hasDerivAt)
    have h₂ := ((h.smooth.differentiable (by simp) (-t)).hasDerivAt).scomp t
      ((hasDerivAt_id t).neg)
    exact (h₁.sub h₂).congr_deriv (by simp)
  have hsd : ∀ t, HasDerivAt s (2 * (2 * π * turnCos t)) t := fun t =>
    (hasDerivAt_turnSin t).const_mul 2
  have hwc : Continuous w := continuous_iff_continuousAt.2 fun t => (hwd t).continuousAt
  have hsc : Continuous s := continuous_iff_continuousAt.2 fun t => (hsd t).continuousAt
  have hend : ∀ a : ℝ, a = 0 ∨ a = 1 / 2 → w a = 0 ∧ s a = 0 ∧ deriv φ (-a) = deriv φ a ∧
      turnSin a = 0 ∧ turnCos a ≠ 0 := by
    have hper : ∀ t, deriv φ (t + 1) = deriv φ t := fun t => by
      rw [← deriv_comp_add_const φ 1 t]; exact congrArg (deriv · t) (funext h.periodic)
    rintro a (rfl | rfl)
    · simp [hw, hs, turnSin, turnCos]
    · have e : φ (-(1 / 2)) = φ (1 / 2) := by
        rw [← h.periodic (-(1 / 2))]; norm_num
      have e' : deriv φ (-(1 / 2)) = deriv φ (1 / 2) := by
        rw [← hper (-(1 / 2))]; norm_num
      have hπ : 2 * π * (1 / 2) = π := by ring
      refine ⟨sub_eq_zero.2 e.symm, ?_, e', ?_, ?_⟩ <;> simp [hs, turnSin, turnCos, hπ, -one_div]
  set W : ℝ → ℂ := fun t =>
    if t = 0 ∨ t = 1 / 2 then (2 * π * turnCos t : ℝ)⁻¹ • deriv φ t else (s t)⁻¹ • w t with hW
  have hne0 : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ¬(t = 0 ∨ t = 1 / 2) → turnSin t ≠ 0 := by
    intro t ht hne h0
    obtain ⟨m, hm⟩ := turnSin_eq_zero_iff.1 h0
    have : m = 0 ∨ m = 1 := by
      have h₁ : ((-1 : ℤ) : ℝ) < (m : ℝ) := by push_cast; linarith [ht.1]
      have h₂ : (m : ℝ) < ((2 : ℤ) : ℝ) := by push_cast; linarith [ht.2]
      rw [Int.cast_lt] at h₁ h₂
      omega
    rcases this with rfl | rfl
    · exact hne (Or.inl (by simpa using hm))
    · exact hne (Or.inr (by push_cast at hm; linarith))
  refine ⟨W, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · by_cases he : t = 0 ∨ t = 1 / 2
    · obtain ⟨w0, s0, hdd, -, hc⟩ := hend t he
      have hs' : 2 * (2 * π * turnCos t) ≠ 0 := by
        simp [pi_ne_zero, hc]
      have hlim := ((hasDerivAt_iff_tendsto_slope.1 (hsd t)).inv₀ hs').smul
        (hasDerivAt_iff_tendsto_slope.1 (hwd t))
      have hval : (2 * (2 * π * turnCos t))⁻¹ • (deriv φ t + deriv φ (-t)) = W t := by
        simp only [hW, if_pos he, hdd, ← two_smul ℝ, smul_smul]
        congr 1
        field_simp
      rw [← continuousWithinAt_sdiff_self, ContinuousWithinAt, ← hval]
      refine (hlim.mono_left (nhdsWithin_mono t fun y hy => hy.2)).congr' ?_
      have hev : ∀ᶠ y in 𝓝 t, y ≠ if t = 0 then 1 / 2 else 0 := by
        refine isOpen_ne.mem_nhds ?_
        rcases he with rfl | rfl <;> norm_num
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hev] with y hy hy'
      have hyt : y ≠ t := hy.2
      have hy2 : ¬(y = 0 ∨ y = 1 / 2) := by
        rcases he with rfl | rfl <;> simp at hy' hyt ⊢ <;> tauto
      simp only [hW, if_neg hy2, slope, vsub_eq_sub, w0, s0, sub_zero, smul_smul, smul_eq_mul]
      congr 1
      have : y - t ≠ 0 := sub_ne_zero.2 hyt
      field_simp
    · refine (((hsc.continuousAt.inv₀ (mul_ne_zero two_ne_zero (hne0 t ht he))).smul
        hwc.continuousAt).congr_of_eventuallyEq ?_).continuousWithinAt
      have hev : ∀ᶠ y in 𝓝 t, y ≠ 0 ∧ y ≠ 1 / 2 :=
        Filter.Eventually.and (isOpen_ne.mem_nhds fun h => he (Or.inl h))
          (isOpen_ne.mem_nhds fun h => he (Or.inr h))
      filter_upwards [hev] with y hy
      exact if_neg (not_or.2 hy)
  · by_cases he : t = 0 ∨ t = 1 / 2
    · simp only [hW, if_pos he]
      exact smul_ne_zero (inv_ne_zero (mul_ne_zero (by positivity) (hend t he).2.2.2.2))
        (h.deriv_ne_zero t (hend t he).2.2.2.1)
    · have hs0 := hne0 t ht he
      simp only [hW, if_neg he]
      exact smul_ne_zero (inv_ne_zero (mul_ne_zero two_ne_zero hs0))
        (sub_ne_zero.2 (h.ne_neg t hs0))
  · by_cases he : t = 0 ∨ t = 1 / 2
    · obtain ⟨w0, s0, -⟩ := hend t he
      simp only [hw, hs] at w0 s0
      rw [w0, s0, zero_smul]
    · simp only [hW, if_neg he]
      rw [smul_inv_smul₀ (mul_ne_zero two_ne_zero (hne0 t ht he))]
  · simp only [hW, if_pos ht]
    rw [smul_inv_smul₀ (mul_ne_zero (by positivity) (hend t ht).2.2.2.2)]

/-- A polynomial in the cosine that is nowhere zero and within reach of the chord path of a
shadow by a straight segment avoiding zero. -/
lemma exists_polynomial_path (h : IsShadow φ) :
    ∃ q : ℝ → ℂ, ContDiff ℝ ∞ q ∧ (∀ x ∈ Icc (-1 : ℝ) 1, q x ≠ 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1,
        IsShadow fun t => ((1 - u : ℝ) : ℂ) * φ t + (u : ℂ) * (turnSin t * q (turnCos t)) := by
  obtain ⟨W, hWc, hW0, hWw, hWd⟩ := exists_chordPath h
  obtain ⟨m, hm, hmin⟩ : ∃ m > 0, ∀ t ∈ Icc (0 : ℝ) (1 / 2), m ≤ ‖W t‖ := by
    obtain ⟨a, ha, hle⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 (by norm_num)) hWc.norm
    exact ⟨‖W a‖, norm_pos_iff.2 (hW0 a ha), fun t ht => hle ht⟩
  set τ : ℝ → ℝ := fun x => arccos x / (2 * π) with hτ
  have hτm : ∀ x, τ x ∈ Icc (0 : ℝ) (1 / 2) := fun x => by
    refine ⟨div_nonneg (arccos_nonneg x) (by positivity), ?_⟩
    rw [hτ, div_le_iff₀ (by positivity)]
    linarith [arccos_le_pi x]
  have hfc : ContinuousOn (fun x => W (τ x)) (Icc (-1) 1) :=
    hWc.comp (continuous_arccos.div_const _).continuousOn fun x _ => hτm x
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _
    (Complex.continuous_re.comp_continuousOn hfc) (m / 2) (half_pos hm)
  obtain ⟨Q, hQ⟩ := exists_polynomial_near_of_continuousOn (-1) 1 _
    (Complex.continuous_im.comp_continuousOn hfc) (m / 2) (half_pos hm)
  set q : ℝ → ℂ := fun x => ((P.eval x : ℝ) : ℂ) + ((Q.eval x : ℝ) : ℂ) * Complex.I with hq
  have hclose : ∀ x ∈ Icc (-1 : ℝ) 1, ‖q x - W (τ x)‖ < m := fun x hx => by
    have h₁ : |(q x - W (τ x)).re| < m / 2 := by simpa [hq] using hP x hx
    have h₂ : |(q x - W (τ x)).im| < m / 2 := by simpa [hq] using hQ x hx
    linarith [Complex.norm_le_abs_re_add_abs_im (q x - W (τ x))]
  -- the segment from the chord path to the polynomial avoids zero
  have hseg : ∀ u ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) (1 / 2),
      ((1 - u : ℝ) : ℂ) * W t + (u : ℂ) * q (turnCos t) ≠ 0 := by
    intro u hu t ht h0
    have hτt : τ (turnCos t) = t := by
      rw [hτ, turnCos]
      simp only
      rw [arccos_cos (by have := ht.1; positivity) (by nlinarith [ht.2, pi_pos])]
      field_simp
    have h₁ : ‖q (turnCos t) - W t‖ < m := by
      simpa [hτt] using hclose (turnCos t) (abs_le.1 (abs_cos_le_one _))
    have h₂ : W t = -((u : ℂ) * (q (turnCos t) - W t)) := by push_cast at h0; linear_combination h0
    have h₃ : ‖W t‖ = u * ‖q (turnCos t) - W t‖ := by
      conv_lhs => rw [h₂]
      rw [norm_neg, norm_mul, Complex.norm_real, norm_of_nonneg hu.1]
    linarith [hmin t ht, mul_le_of_le_one_left (norm_nonneg (q (turnCos t) - W t)) hu.2]
  have hpoly : ∀ R : Polynomial ℝ, ContDiff ℝ ∞ fun x => R.eval x := fun R => by
    simp only [Polynomial.eval_eq_sum_range]
    fun_prop
  have hqs : ContDiff ℝ ∞ q :=
    (Complex.ofRealCLM.contDiff.comp (hpoly P)).add
      ((Complex.ofRealCLM.contDiff.comp (hpoly Q)).mul contDiff_const)
  have hq0 : ∀ x ∈ Icc (-1 : ℝ) 1, q x ≠ 0 := fun x hx h0 => by
    have hc : turnCos (τ x) = x := by
      rw [turnCos, hτ]
      simp only
      rw [mul_div_cancel₀ _ (by positivity), cos_arccos hx.1 hx.2]
    exact hseg 1 (by simp) (τ x) (hτm x) (by simp [hc, h0])
  refine ⟨q, hqs, hq0, fun u hu => ?_⟩
  have hσ := isShadow_mul hqs hq0
  set ψ : ℝ → ℂ := fun t => ((1 - u : ℝ) : ℂ) * φ t + (u : ℂ) * (turnSin t * q (turnCos t))
  have hper : Periodic ψ 1 := fun t => by
    simp [ψ, h.periodic t, turnSin_periodic t, turnCos_periodic t]
  have hψs : ContDiff ℝ ∞ ψ :=
    (contDiff_const.mul h.smooth).add (contDiff_const.mul hσ.smooth)
  have hodd : ∀ t ∈ Icc (0 : ℝ) (1 / 2), turnSin t ≠ 0 → ψ t ≠ ψ (-t) := by
    intro t ht hs he
    refine hseg u hu t ht ?_
    have h₁ := hWw t ht
    simp only [turnSin, turnCos, ψ, mul_neg, sin_neg, cos_neg, Complex.ofReal_neg] at he h₁ hs ⊢
    rw [Complex.real_smul] at h₁
    push_cast at he h₁ ⊢
    refine (mul_eq_zero.1 (?_ : (2 : ℂ) * (sin (2 * π * t) : ℝ) * _ = 0)).resolve_left
      (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.2 hs))
    push_cast
    linear_combination he - (1 - (u : ℂ)) * h₁
  refine ⟨hψs, hper, fun t hs => ?_, fun t hs => ?_⟩
  · -- reduce the parameter to half a turn
    set r := t - round t with hr
    have habs := abs_le.1 (abs_sub_round t)
    have hsr : turnSin r ≠ 0 := by
      simpa [hr, show turnSin (t - round t) = turnSin t by
        simpa using turnSin_periodic.sub_int_mul_eq (x := t) (round t)] using hs
    have e₁ : ψ r = ψ t := by simpa [hr] using hper.sub_int_mul_eq (x := t) (round t)
    have e₂ : ψ (-r) = ψ (-t) := by
      rw [show -r = -t + (round t : ℤ) by simp [hr]; ring]
      simpa using hper.int_mul (round t) (-t)
    rw [← e₁, ← e₂]
    rcases le_or_gt 0 r with hpos | hneg
    · exact hodd r ⟨hpos, habs.2⟩ hsr
    · have := hodd (-r) ⟨by linarith, by linarith [habs.1]⟩
        (by simpa [turnSin, mul_neg] using hsr)
      rw [neg_neg] at this
      exact this.symm
  · obtain ⟨l, hl⟩ := turnSin_eq_zero_iff.1 hs
    obtain ⟨a, k, ha, rfl⟩ : ∃ a : ℝ, ∃ k : ℤ, (a = 0 ∨ a = 1 / 2) ∧ t = a + k := by
      rcases Int.even_or_odd' l with ⟨k, rfl | rfl⟩
      · exact ⟨0, k, Or.inl rfl, by push_cast at hl; linarith⟩
      · exact ⟨1 / 2, k, Or.inr rfl, by push_cast at hl; linarith⟩
    rw [← deriv_comp_add_const ψ (k : ℝ) a, show (fun x => ψ (x + k)) = ψ from
      funext fun x => by simpa using hper.int_mul k x]
    have ham : a ∈ Icc (0 : ℝ) (1 / 2) := by rcases ha with rfl | rfl <;> norm_num
    have hsa : turnSin a = 0 := turnSin_eq_zero_iff.2 (by
      rcases ha with rfl | rfl
      · exact ⟨0, by simp⟩
      · exact ⟨1, by norm_num⟩)
    have hd : HasDerivAt ψ ((2 * π * turnCos a : ℝ) *
        (((1 - u : ℝ) : ℂ) * W a + (u : ℂ) * q (turnCos a))) a := by
      have h₁ := ((h.smooth.differentiable (by simp) a).hasDerivAt)
      have h₂ := (hasDerivAt_turnSin a).ofReal_comp.mul
        ((hqs.differentiable (by simp) _).hasDerivAt.scomp a (hasDerivAt_turnCos a))
      refine ((h₁.const_mul ((1 - u : ℝ) : ℂ)).add (h₂.const_mul (u : ℂ))).congr_deriv ?_
      simp [hsa, hWd a ha]
      ring
    rw [hd.deriv]
    refine mul_ne_zero (Complex.ofReal_ne_zero.2 (mul_ne_zero (by positivity) fun h => ?_))
      (hseg u hu a ham)
    have := sin_sq_add_cos_sq (2 * π * a)
    simp only [← turnSin.eq_def, ← turnCos.eq_def, hsa, h] at this
    simp at this

/-- A link whose components have the heights `3k + cos 2πt`, with a different `k` for each, is
the standard unlink. -/
theorem isIsotopic_unlink (L : Link) (k : Fin L.numComponents ≃ Fin L.numComponents)
    (h : ∀ i t, L.curve i t 2 = 3 * (k i : ℕ) + turnCos t) :
    L.IsIsotopic (Link.unlink L.numComponents) := by
  set φ : Fin L.numComponents → ℝ → ℂ := fun i t => ⟨L.curve i t 0, L.curve i t 1⟩
  have hφs : ∀ i, ContDiff ℝ ∞ (φ i) := fun i => by
    rw [show φ i = fun t => Complex.equivRealProdCLM.symm (L.curve i t 0, L.curve i t 1) from
      funext fun t => Complex.ext (by simp [φ, Complex.equivRealProdCLM_symm_apply_re])
        (by simp [φ, Complex.equivRealProdCLM_symm_apply_im])]
    exact Complex.equivRealProdCLM.symm.contDiff.comp
      ((contDiff_euclidean.1 (L.smooth i) 0).prodMk (contDiff_euclidean.1 (L.smooth i) 1))
  have hcurve : ∀ i t, L.curve i t = point (φ i t) (3 * (k i : ℕ) + turnCos t) := fun i t => by
    ext j
    fin_cases j <;> simp [point, φ, h]
  have hφ : ∀ i, IsShadow (φ i) := fun i => by
    refine ⟨hφs i, fun t => ?_, fun t ht he => ?_, fun t ht h0 => ?_⟩
    · simp [φ, L.periodic i t]
    · obtain ⟨-, m, hm⟩ := L.eq_imp i i t (-t) (by
        rw [hcurve, hcurve, he]; simp [turnCos, mul_neg])
      exact ht (turnSin_eq_zero_iff.2 ⟨-m, by push_cast; linarith⟩)
    · refine L.deriv_ne_zero i t ?_
      rw [funext (hcurve i), (hasDerivAt_point ((hφs i).differentiable (by simp) t).hasDerivAt
        ((hasDerivAt_turnCos t).const_add _)).deriv, h0, ht]
      ext j
      fin_cases j <;> simp [point]
  choose q hqs hq0 hseg using fun i => exists_polynomial_path (hφ i)
  -- a polynomial path shrinks to a constant, and a constant turns to one
  have h₁ : L.IsIsotopic (ofShadows k hφ) :=
    Link.isIsotopic_of_curve_eq (Equiv.refl _) (Equiv.refl _) fun i => funext (hcurve i)
  have hu₁ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ x ∈ Icc (-1 : ℝ) 1, (1 - u) * x + u ∈ Icc (-1 : ℝ) 1 :=
    fun u hu x hx => ⟨by nlinarith [hu.1, hu.2, hx.1], by nlinarith [hu.1, hu.2, hx.2]⟩
  have hone : (1 : ℝ) ∈ Icc (-1 : ℝ) 1 := by norm_num
  have hq₁ : ∀ i, IsShadow fun t => (turnSin t : ℂ) * q i (turnCos t) := fun i =>
    isShadow_mul (hqs i) (hq0 i)
  have hq₂ : ∀ i, IsShadow fun t => (turnSin t : ℂ) * q i 1 := fun i =>
    isShadow_mul contDiff_const fun _ _ => hq0 i 1 hone
  have hone' : IsShadow fun t => (turnSin t : ℂ) * 1 :=
    isShadow_mul contDiff_const fun _ _ => one_ne_zero
  have h₂ : (ofShadows k hφ).IsIsotopic (ofShadows k hq₁) :=
    isIsotopic_ofShadows k
      (Φ := fun i u t => ((1 - u : ℝ) : ℂ) * φ i t + (u : ℂ) * (turnSin t * q i (turnCos t)))
      (fun i => ((Complex.ofRealCLM.contDiff.comp (contDiff_const.sub contDiff_fst)).mul
        ((hφs i).comp contDiff_snd)).add ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
          ((hq₁ i).smooth.comp contDiff_snd)))
      hseg (fun i => funext fun t => by simp) (fun i => funext fun t => by simp)
  have h₃ : (ofShadows k hq₁).IsIsotopic (ofShadows k hq₂) :=
    isIsotopic_ofShadows k
      (Φ := fun i u t => (turnSin t : ℂ) * q i ((1 - u) * turnCos t + u))
      (fun i => (Complex.ofRealCLM.contDiff.comp (contDiff_turnSin.comp contDiff_snd)).mul
        ((hqs i).comp (((contDiff_const.sub contDiff_fst).mul
          (contDiff_turnCos.comp contDiff_snd)).add contDiff_fst)))
      (fun i u hu => isShadow_mul (q := fun x => q i ((1 - u) * x + u))
        ((hqs i).comp ((contDiff_const.mul contDiff_id).add contDiff_const))
        fun x hx => hq0 i _ (hu₁ u hu x hx))
      (fun i => funext fun t => by simp) (fun i => funext fun t => by simp)
  have h₄ : (ofShadows k hq₂).IsIsotopic (ofShadows k fun _ => hone') :=
    isIsotopic_ofShadows k
      (Φ := fun i u t => (turnSin t : ℂ) * Complex.exp (((1 - u : ℝ) : ℂ) * Complex.log (q i 1)))
      (fun i => (Complex.ofRealCLM.contDiff.comp (contDiff_turnSin.comp contDiff_snd)).mul
        (Complex.contDiff_exp.comp ((Complex.ofRealCLM.contDiff.comp
          (contDiff_const.sub contDiff_fst)).mul contDiff_const)))
      (fun i u _ => isShadow_mul contDiff_const fun _ _ => Complex.exp_ne_zero _)
      (fun i => funext fun t => by simp [Complex.exp_log (hq0 i 1 hone)])
      (fun i => funext fun t => by simp)
  refine h₁.trans (h₂.trans (h₃.trans (h₄.trans ?_)))
  -- a convex path of linear maps turns the circles into the horizontal plane
  refine Link.isIsotopic_of_family (n := L.numComponents) (a := 0) (b := 1)
    (H := fun i u t => !₂[(1 - u) * turnSin t + u * (3 * (k i : ℕ) + turnCos t), u * turnSin t,
      (1 - u) * (3 * (k i : ℕ) + turnCos t)])
    (fun i => ?_) (fun u hu => ?_) (Equiv.refl _) (fun i => funext fun t => ?_) k
    (fun i => funext fun t => ?_)
  · refine contDiff_euclidean.2 fun j => ?_
    have hs : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnSin p.2 := contDiff_turnSin.comp contDiff_snd
    have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => turnCos p.2 := contDiff_turnCos.comp contDiff_snd
    fin_cases j <;> simp [uncurry] <;> fun_prop
  · rw [uIcc_of_le zero_le_one] at hu
    -- each map of the path is injective, so its image of the link is a link
    let T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun v =>
      !₂[(1 - u) * v 0 + u * v 2, (1 - u) * v 1 + u * v 0, (1 - u) * v 2 + u * v 1]
    have hT : IsLinearMap ℝ T := by
      constructor <;> intros <;> ext j <;> fin_cases j <;> simp [T] <;> ring
    let Tc : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      LinearMap.toContinuousLinearMap hT.mk'
    have hker : ∀ v, T v = 0 → v = 0 := fun v h0 => by
      have e₀ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h0
      have e₁ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h0
      have e₂ := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h0
      simp [T] at e₀ e₁ e₂
      have hdet : (1 - u) ^ 3 + u ^ 3 ≠ 0 := by
        have h₁ := pow_nonneg hu.1 3
        have h₂ := pow_nonneg (sub_nonneg.2 hu.2) 3
        rcases le_or_gt u (1 / 2) with h | h
        · have : 0 < (1 - u) ^ 3 := pow_pos (by linarith) 3
          linarith
        · have : 0 < u ^ 3 := pow_pos (by linarith) 3
          linarith
      have v₀ : v 0 = 0 := (mul_eq_zero.1 (show ((1 - u) ^ 3 + u ^ 3) * v 0 = 0 by
        linear_combination (1 - u) ^ 2 * e₀ - u * (1 - u) * e₂ + u ^ 2 * e₁)).resolve_left hdet
      have v₁ : v 1 = 0 := (mul_eq_zero.1 (show ((1 - u) ^ 3 + u ^ 3) * v 1 = 0 by
        linear_combination (1 - u) ^ 2 * e₁ - u * (1 - u) * e₀ + u ^ 2 * e₂)).resolve_left hdet
      have v₂ : v 2 = 0 := (mul_eq_zero.1 (show ((1 - u) ^ 3 + u ^ 3) * v 2 = 0 by
        linear_combination (1 - u) ^ 2 * e₂ - u * (1 - u) * e₁ + u ^ 2 * e₀)).resolve_left hdet
      ext j
      fin_cases j <;> assumption
    let M := ofShadows k fun _ => hone'
    refine ⟨{ numComponents := L.numComponents
              curve := fun i t => Tc (M.curve i t)
              smooth := fun i => Tc.contDiff.comp (M.smooth i)
              periodic := fun i t => congrArg Tc (M.periodic i t)
              deriv_ne_zero := fun i t h0 => M.deriv_ne_zero i t (hker _ ?_)
              eq_imp := fun i j s t e => M.eq_imp i j s t (sub_eq_zero.1 (hker _ ?_)) },
      Equiv.refl _, fun i => funext fun t => ?_⟩
    · exact ((Tc.hasFDerivAt.comp_hasDerivAt t
        ((M.smooth i).differentiable (by simp) t).hasDerivAt).deriv.symm.trans h0)
    · show Tc (_ - _) = 0
      rw [map_sub, sub_eq_zero]
      exact e
    · show T (point _ _) = _
      ext j
      fin_cases j <;> simp [T, point]
  · show point _ _ = _
    ext j
    fin_cases j <;> simp [point]; rfl
  · show Link.unitCircleAt ((k i : ℕ) : ℝ) t = _
    ext j
    fin_cases j <;> simp [Link.unitCircleAt, turnSin, turnCos]

end SlabLink

end Canon
