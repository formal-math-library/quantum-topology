/-
The model of a field that turns over once, and its changes by rotations.
-/
import Canon.Lemmas.EulerStructure.Vect.DiscDegree
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Complex.Determinant

/-!
# Bubbles

The direction of the pole rotated by the pair of a complex number `a` and a real number `b` is
the bubble of `(a, b)`; the way from the pole to the bubble has a zero half-way where `a` is
zero.  The rotation by the conjugate pair takes the bubble back to the pole.

## Main definitions

* `Sutured.CountedSpinc.turn`: the rotation by a pair, normalised.
* `Sutured.CountedSpinc.bubbleField`: the way from the pole to the bubble.

## Main results

* `Sutured.CountedSpinc.bubbleField_eq_zero_iff`.
* `Sutured.CountedSpinc.turn_conj_bubble`, `Sutured.CountedSpinc.turn_bubble_of_snd_eq_zero`.
* `Sutured.CountedSpinc.exists_hasFDerivAt_bubbleField`.
-/

open Set Filter Topology EulerVect ComplexConjugate

noncomputable section

namespace Sutured.CountedSpinc

/-- The rotation by a pair, divided by its factor. -/
def turn (s : ℂ × ℂ) (v : ℝ × ℂ) : ℝ × ℂ :=
  (Complex.normSq s.1 + Complex.normSq s.2)⁻¹ • spinorRotation s v

/-- The pole rotated by the pair `(a, b)`. -/
def bubble (a : ℂ) (b : ℝ) : ℝ × ℂ :=
  if b = 0 then (1, 0) else turn (a, (b : ℂ)) (1, 0)

/-- The way from the pole to the bubble. -/
def bubbleField (c : ℝ) (a : ℂ) (b : ℝ) : ℝ × ℂ :=
  (1 - c) • ((1 : ℝ), (0 : ℂ)) + c • bubble a b

theorem turn_one (v : ℝ × ℂ) : turn (1, 0) v = v := by
  simp [turn, spinorRotation_apply]

theorem turn_add_smul (s : ℂ × ℂ) (k l : ℝ) (v w : ℝ × ℂ) :
    turn s (k • v + l • w) = k • turn s v + l • turn s w := by
  simp only [turn, map_add, map_smul, smul_add, smul_comm _ k, smul_comm _ l]

theorem turn_eq_zero_iff {s : ℂ × ℂ} (hs : s ≠ 0) {v : ℝ × ℂ} : turn s v = 0 ↔ v = 0 := by
  rw [turn, smul_eq_zero, or_iff_right (inv_ne_zero (normSq_add_pos hs).ne')]
  exact map_eq_zero_iff _ (injective_spinorRotation hs)

theorem continuousOn_turn {X : Type*} [TopologicalSpace X] {A : Set X} {s : X → ℂ × ℂ}
    {v : X → ℝ × ℂ} (hs : ContinuousOn s A) (h0 : ∀ x ∈ A, s x ≠ 0) (hv : ContinuousOn v A) :
    ContinuousOn (fun x => turn (s x) (v x)) A :=
  (((Complex.continuous_normSq.comp_continuousOn hs.fst).add
    (Complex.continuous_normSq.comp_continuousOn hs.snd)).inv₀
      fun x hx => (normSq_add_pos (h0 x hx)).ne').smul
    ((continuousOn_spinorRotation hs).clm_apply hv)

theorem bubble_eq_turn {a : ℂ} {b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    bubble a b = turn (a, (b : ℂ)) (1, 0) := by
  by_cases hb : b = 0
  · subst hb
    have ha : a ≠ 0 := h.resolve_right (not_not.2 rfl)
    rw [bubble, if_pos rfl, turn]
    simp [spinorRotation_apply, ha]
  · rw [bubble, if_neg hb]

theorem pair_ne_zero {a : ℂ} {b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) : ((a, (b : ℂ)) : ℂ × ℂ) ≠ 0 := by
  simp only [ne_eq, Prod.mk_eq_zero, Complex.ofReal_eq_zero, not_and_or]
  exact h

theorem bubbleField_of_zero (c : ℝ) (a : ℂ) : bubbleField c a 0 = (1, 0) := by
  simp [bubbleField, bubble]

/-- The bubble is the opposite pole where `a` vanishes, and only there. -/
theorem bubbleField_eq_zero_iff {c : ℝ} {a : ℂ} {b : ℝ} :
    bubbleField c a b = 0 ↔ b ≠ 0 ∧ a = 0 ∧ c = 1 / 2 := by
  by_cases hb : b = 0
  · simp [hb, bubbleField_of_zero]
  have hn : Complex.normSq a + b * b ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg a) (mul_self_pos.2 hb)).ne'
  have e : bubbleField c a b = ((1 - c) + c * ((Complex.normSq a - b * b) /
      (Complex.normSq a + b * b)), ((c * (2 * b) / (Complex.normSq a + b * b) : ℝ) : ℂ) * conj a) := by
    rw [bubbleField, bubble, if_neg hb, turn]
    refine Prod.ext ?_ ?_
    · simp [spinorRotation_apply]
      field_simp
      simp
    · simp [spinorRotation_apply, Complex.real_smul]
      ring
  rw [e, Prod.mk_eq_zero]
  constructor
  · rintro ⟨h1, h2⟩
    rw [mul_eq_zero, Complex.ofReal_eq_zero, map_eq_zero] at h2
    have ha : a = 0 := h2.resolve_left fun hc => by
      rw [div_eq_zero_iff, or_iff_left hn, mul_eq_zero,
        or_iff_left (mul_ne_zero two_ne_zero hb)] at hc
      rw [hc] at h1
      simp at h1
    subst ha
    have hbb : b * b ≠ 0 := mul_ne_zero hb hb
    rw [Complex.normSq_zero, zero_sub, zero_add, neg_div, div_self hbb] at h1
    exact ⟨hb, rfl, by linarith⟩
  · rintro ⟨-, rfl, rfl⟩
    rw [Complex.normSq_zero, zero_sub, zero_add, neg_div, div_self (mul_ne_zero hb hb)]
    norm_num

theorem continuousOn_bubbleField {X : Type*} [TopologicalSpace X] {A : Set X} {c : X → ℝ}
    {a : X → ℂ} {b : X → ℝ} (hc : ContinuousOn c A) (ha : ContinuousOn a A) (hb : ContinuousOn b A)
    (h0 : ∀ x ∈ A, a x ≠ 0 ∨ b x ≠ 0) :
    ContinuousOn (fun x => bubbleField (c x) (a x) (b x)) A := by
  refine ((continuousOn_const.sub hc).smul continuousOn_const).add (hc.smul ?_)
  refine (continuousOn_turn (s := fun x => (a x, ((b x : ℝ) : ℂ))) (v := fun _ => ((1 : ℝ), (0 : ℂ)))
    (ha.prodMk (Complex.continuous_ofReal.comp_continuousOn hb))
    (fun x hx => pair_ne_zero (h0 x hx)) continuousOn_const).congr fun x hx => ?_
  exact bubble_eq_turn (h0 x hx)

/-- The rotation by the conjugate pair takes the bubble back to the pole. -/
theorem turn_conj_bubble {a : ℂ} {b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    turn (conj a, -(b : ℂ)) (bubble a b) = (1, 0) := by
  have hn := normSq_add_pos (pair_ne_zero h)
  rw [bubble_eq_turn h, turn, turn, map_smul,
    show ((conj a, -(b : ℂ)) : ℂ × ℂ) = (conj ((a, (b : ℂ)) : ℂ × ℂ).1, -((a, (b : ℂ)) : ℂ × ℂ).2)
      from rfl, spinorRotation_conj]
  simp only [Complex.normSq_conj, Complex.normSq_neg, smul_smul] at hn ⊢
  rw [show (Complex.normSq a + Complex.normSq (b : ℂ))⁻¹ *
    ((Complex.normSq a + Complex.normSq (b : ℂ))⁻¹ *
      (Complex.normSq a + Complex.normSq (b : ℂ)) ^ 2) = 1 by field_simp, one_smul]

/-- The rotation by the pair takes the pole to the bubble. -/
theorem turn_north {a : ℂ} {b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) :
    turn (a, (b : ℂ)) (1, 0) = bubble a b :=
  (bubble_eq_turn h).symm

/-- A rotation about the pole turns `a` by twice its angle. -/
theorem turn_bubble_of_snd_eq_zero {α : ℂ} (hα : α ≠ 0) (a : ℂ) (b : ℝ) :
    turn (α, 0) (bubble a b) = bubble ((α / ‖α‖) ^ 2 * a) b := by
  have hn : Complex.normSq α ≠ 0 := (Complex.normSq_pos.2 hα).ne'
  by_cases hb : b = 0
  · simp [bubble, hb, turn, spinorRotation_apply, hn]
  rw [bubble, if_neg hb, bubble, if_neg hb]
  have hk : ‖(α / (‖α‖ : ℂ)) ^ 2‖ = 1 := by simp [hα]
  have hnorm : Complex.normSq ((α / (‖α‖ : ℂ)) ^ 2 * a) = Complex.normSq a := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, norm_mul, hk, one_mul]
  have hsq : ((‖α‖ : ℂ)) ^ 2 = (Complex.normSq α : ℂ) := by
    rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq]
  refine Prod.ext ?_ ?_
  · simp [turn, spinorRotation_apply, hnorm]
    field_simp
  · have hnC : (Complex.normSq α : ℂ) ≠ 0 := by exact_mod_cast hn
    simp [turn, spinorRotation_apply, div_pow, hsq]
    field_simp

/-- The determinant of a real linear map of the plane. -/
theorem det_eq_area (A : ℂ →L[ℝ] ℂ) :
    A.det = (A 1).re * (A Complex.I).im - (A 1).im * (A Complex.I).re := by
  show LinearMap.det _ = _
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.basisOneI]
  ring

/-- **The sign of the zero of the way.**  Where `a` has a zero with derivative `A` in the plane,
`b` is one and `c` is a half with derivative `k` in time, the derivative has the determinant of
`A` times `2 k`. -/
theorem exists_hasFDerivAt_bubbleField {c : ℝ → ℝ} {a : ℝ × ℂ → ℂ} {b : ℝ × ℂ → ℝ} {u₀ : ℝ × ℂ}
    {k : ℝ} {A : ℂ →L[ℝ] ℂ} (hc : HasDerivAt c k u₀.1) (hc0 : c u₀.1 = 1 / 2)
    (ha : HasFDerivAt a (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)) u₀) (ha0 : a u₀ = 0)
    (hb : ∀ᶠ u in 𝓝 u₀, b u = 1) :
    ∃ L : ℝ × ℂ →L[ℝ] ℝ × ℂ,
      HasFDerivAt (fun u => bubbleField (c u.1) (a u) (b u)) L u₀ ∧ L.det = 2 * k * A.det := by
  set L₁ : ℝ × ℂ →L[ℝ] ℝ := (-(2 * k)) • ContinuousLinearMap.fst ℝ ℝ ℂ
  set L₂ : ℝ × ℂ →L[ℝ] ℂ :=
    Complex.conjCLE.toContinuousLinearMap.comp (A.comp (ContinuousLinearMap.snd ℝ ℝ ℂ))
  refine ⟨L₁.prod L₂, ?_, ?_⟩
  · have hn : HasFDerivAt (fun u => (‖a u‖ ^ 2 + 1)⁻¹) (0 : ℝ × ℂ →L[ℝ] ℝ) u₀ := by
      have h2 := (ha.norm_sq.add_const 1).congr_fderiv
        (show _ = (0 : ℝ × ℂ →L[ℝ] ℝ) by simp [ha0])
      exact ((hasDerivAt_inv (by simp [ha0] : ‖a u₀‖ ^ 2 + 1 ≠ 0)).comp_hasFDerivAt u₀ h2).congr_fderiv
        (by simp)
    have hcd : HasFDerivAt (fun u : ℝ × ℂ => c u.1) (k • ContinuousLinearMap.fst ℝ ℝ ℂ) u₀ :=
      hc.comp_hasFDerivAt u₀ hasFDerivAt_fst
    have h1 : HasFDerivAt (fun u => 1 - (2 * c u.1) * (‖a u‖ ^ 2 + 1)⁻¹) L₁ u₀ := by
      refine (((hcd.const_mul 2).mul hn).const_sub 1).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => by simp [L₁, ha0]; ring
    have h2 : HasFDerivAt
        (fun u => ((2 * c u.1 * (‖a u‖ ^ 2 + 1)⁻¹ : ℝ) : ℂ) * conj (a u)) L₂ u₀ := by
      have hs : HasFDerivAt (fun u => (2 * c u.1 * (‖a u‖ ^ 2 + 1)⁻¹))
          ((2 * k) • ContinuousLinearMap.fst ℝ ℝ ℂ) u₀ :=
        ((hcd.const_mul 2).mul hn).congr_fderiv
          (ContinuousLinearMap.ext fun v => by simp [ha0]; ring)
      refine ((Complex.ofRealCLM.hasFDerivAt.comp u₀ hs).mul
        (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp u₀ ha)).congr_fderiv ?_
      exact ContinuousLinearMap.ext fun v => by simp [L₂, ha0, hc0]
    refine (h1.prodMk h2).congr_of_eventuallyEq ?_
    filter_upwards [hb] with u hu
    have hpos : Complex.normSq (a u) + 1 ≠ 0 :=
      (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) one_pos).ne'
    rw [bubbleField, bubble, if_neg (by rw [hu]; norm_num), hu, turn,
      ← Complex.normSq_eq_norm_sq]
    refine Prod.ext ?_ ?_
    · simp [spinorRotation_apply]
      field_simp
      ring
    · simp [spinorRotation_apply, Complex.real_smul]
      ring
  · have hL : (L₁.prod L₂ : ℝ × ℂ →L[ℝ] ℝ × ℂ).toLinearMap = LinearMap.prodMap
        ((-(2 * k)) • (LinearMap.id : ℝ →ₗ[ℝ] ℝ)) (Complex.conjAe.toLinearMap ∘ₗ A.toLinearMap) := by
      ext v <;> simp [L₁, L₂]
    show LinearMap.det _ = _
    rw [hL, LinearMap.det_prodMap, LinearMap.det_smul, LinearMap.det_comp, Complex.det_conjAe,
      LinearMap.det_id, Module.finrank_self, pow_one]
    show _ = 2 * k * LinearMap.det A.toLinearMap
    ring

end Sutured.CountedSpinc
