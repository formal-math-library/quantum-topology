import Canon.Lemmas.Quantum.NLTS.Expander.ShearMass
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.NumberTheory.LegendreSymbol.AddCharacter
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Almost invariant functions under an abelian plane normalised by shears

Let a copy of `(ZMod p)²` act by translations on a finite group `G` that also contains elements
conjugating it by the elementary shears. A function on `G` that moves little under the two unit
translations and under the shears moves little under every translation.
-/

namespace NLTS.Expander

open Finset Real

variable {G : Type*} [Group G] [Fintype G]

/-- The squared distance from a function on a finite group to its translate by an element. -/
noncomputable def moveSq (g : G) (f : G → ℂ) : ℝ :=
  ∑ x, ‖f (g * x) - f x‖ ^ 2

lemma moveSq_mul_le (g h : G) (f : G → ℂ) :
    moveSq (g * h) f ≤ 2 * moveSq g f + 2 * moveSq h f := by
  have e : ∑ x, ‖f (g * (h * x)) - f (h * x)‖ ^ 2 = moveSq g f :=
    Equiv.sum_comp (Equiv.mulLeft h) fun y ↦ ‖f (g * y) - f y‖ ^ 2
  have key : moveSq (g * h) f ≤
      ∑ x, (2 * ‖f (g * (h * x)) - f (h * x)‖ ^ 2 + 2 * ‖f (h * x) - f x‖ ^ 2) := by
    refine sum_le_sum fun x _ ↦ ?_
    rw [mul_assoc]
    have t := norm_sub_le_norm_sub_add_norm_sub (f (g * (h * x))) (f (h * x)) (f x)
    have t₀ := norm_nonneg (f (g * (h * x)) - f x)
    nlinarith [sq_nonneg (‖f (g * (h * x)) - f (h * x)‖ - ‖f (h * x) - f x‖)]
  refine key.trans (le_of_eq ?_)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum, e]
  rfl

variable {p : ℕ} [Fact p.Prime]

/-- The standard pairing of two points of the finite plane. -/
def pairing (c u : ZMod p × ZMod p) : ZMod p := c.1 * u.1 + c.2 * u.2

/-- The Fourier coefficient, along a plane of translations, of a function on a finite group. -/
noncomputable def planeCoeff (e : ZMod p × ZMod p → G) (f : G → ℂ)
    (c : ZMod p × ZMod p) (x : G) : ℂ :=
  ∑ u, ZMod.stdAddChar (pairing c u) * f (e u * x)

/-- The spectral weight at a character of the plane. -/
noncomputable def planeWeight (e : ZMod p × ZMod p → G) (f : G → ℂ)
    (c : ZMod p × ZMod p) : ℝ :=
  ∑ x, ‖planeCoeff e f c x‖ ^ 2

/-- Orthogonality of the characters of the finite plane. -/
lemma sum_stdAddChar_pairing (d : ZMod p × ZMod p) :
    ∑ c : ZMod p × ZMod p, ZMod.stdAddChar (pairing c d) =
      if d = 0 then (p : ℂ) ^ 2 else 0 := by
  have h := ZMod.isPrimitive_stdAddChar p
  have e₁ := AddChar.sum_mulShift d.1 h
  have e₂ := AddChar.sum_mulShift d.2 h
  simp only [Fintype.sum_prod_type, pairing, AddChar.map_add_eq_mul, ← mul_sum, ← sum_mul, e₁, e₂,
    ZMod.card]
  rcases d with ⟨a, b⟩
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp [ha, hb, sq]

/-- The Plancherel identity on the finite plane. -/
lemma sum_normSq_fourier (g : ZMod p × ZMod p → ℂ) :
    ∑ c, ‖∑ u, ZMod.stdAddChar (pairing c u) * g u‖ ^ 2 = (p : ℝ) ^ 2 * ∑ u, ‖g u‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  have conj_char : ∀ z : ZMod p,
      (starRingEnd ℂ) (ZMod.stdAddChar z) = ZMod.stdAddChar (-z) := fun z ↦ by
    rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj]
    exact Circle.norm_coe _
  have hsum : ∀ (v : ZMod p × ZMod p) (c : ZMod p × ZMod p) (u : ZMod p × ZMod p),
      ZMod.stdAddChar (pairing c v) * g v *
        (starRingEnd ℂ) (ZMod.stdAddChar (pairing c u) * g u) =
      ZMod.stdAddChar (pairing c (v - u)) * (g v * (starRingEnd ℂ) (g u)) := fun v c u ↦ by
    rw [map_mul, conj_char, show pairing c (v - u) = pairing c v + -pairing c u by
      simp [pairing]; ring, AddChar.map_add_eq_mul]
    ring
  simp only [← Complex.mul_conj', map_sum, sum_mul_sum, hsum]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun v _ ↦ ?_
  rw [sum_comm]
  simp only [← sum_mul, sum_stdAddChar_pairing, sub_eq_zero, ite_mul, zero_mul,
    sum_ite_eq, mem_univ, if_true]

/-- The total spectral weight is a multiple of the squared norm. -/
lemma sum_planeWeight (e : ZMod p × ZMod p → G) (f : G → ℂ) :
    ∑ c, planeWeight e f c = (p : ℝ) ^ 4 * ∑ x, ‖f x‖ ^ 2 := by
  have inner : ∀ u : ZMod p × ZMod p,
      ∑ x, ‖f (e u * x)‖ ^ 2 = ∑ x, ‖f x‖ ^ 2 := fun u ↦
    Equiv.sum_comp (Equiv.mulLeft (e u)) fun y ↦ ‖f y‖ ^ 2
  simp only [planeWeight, planeCoeff]
  rw [sum_comm]
  simp only [sum_normSq_fourier]
  rw [← mul_sum, sum_comm]
  simp only [inner, sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul]
  push_cast
  ring

variable (e : ZMod p × ZMod p → G)

/-- A nearby translate has nearly the same spectral weight on every set. -/
lemma planeWeight_sum_le (f f' : G → ℂ) {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hd : ∑ x, ‖f' x - f x‖ ^ 2 ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2)
    (hn : ∑ x, ‖f' x‖ ^ 2 = ∑ x, ‖f x‖ ^ 2) (S : Finset (ZMod p × ZMod p)) :
    ∑ c ∈ S, planeWeight e f c ≤
      (∑ c ∈ S, planeWeight e f' c) + 3 * ε * ((p : ℝ) ^ 4 * ∑ x, ‖f x‖ ^ 2) := by
  set E := (p : ℝ) ^ 4 * ∑ x, ‖f x‖ ^ 2 with hE
  have pointwise : ∀ c, planeWeight e f c ≤
      (1 + ε) * planeWeight e f' c + (1 + ε⁻¹) * planeWeight e (fun x ↦ f' x - f x) c := by
    intro c
    simp only [planeWeight, mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    have hlin : planeCoeff e (fun x ↦ f' x - f x) c x =
        planeCoeff e f' c x - planeCoeff e f c x := by
      simp [planeCoeff, mul_sub, sum_sub_distrib]
    have t := norm_sub_norm_le (planeCoeff e f c x) (planeCoeff e f' c x)
    rw [norm_sub_rev, ← hlin] at t
    set a := ‖planeCoeff e f c x‖
    set b := ‖planeCoeff e f' c x‖
    set r := ‖planeCoeff e (fun x ↦ f' x - f x) c x‖
    have t' : a ^ 2 ≤ (b + r) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2
    have amgm : 2 * (b * r) ≤ ε * b ^ 2 + ε⁻¹ * r ^ 2 := by
      have hi : ε⁻¹ * ε = 1 := inv_mul_cancel₀ hε.ne'
      have key : 0 ≤ ε⁻¹ * (ε * b - r) ^ 2 := by positivity
      calc 2 * (b * r) = 2 * (b * r) * (ε⁻¹ * ε) := by rw [hi, mul_one]
        _ ≤ (ε * b) ^ 2 * ε⁻¹ + ε⁻¹ * r ^ 2 := by nlinarith
        _ = ε * b ^ 2 + ε⁻¹ * r ^ 2 := by field_simp
    calc a ^ 2 ≤ (b + r) ^ 2 := t'
      _ ≤ (1 + ε) * b ^ 2 + (1 + ε⁻¹) * r ^ 2 := by linarith
  have hnonneg : ∀ (g : G → ℂ) c, 0 ≤ planeWeight e g c := fun g c ↦
    sum_nonneg fun _ _ ↦ sq_nonneg _
  have h₁ : ∑ c ∈ S, planeWeight e f c ≤ (1 + ε) * (∑ c ∈ S, planeWeight e f' c) +
      (1 + ε⁻¹) * ∑ c ∈ S, planeWeight e (fun x ↦ f' x - f x) c := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun c _ ↦ pointwise c
  have h₂ : ∑ c ∈ S, planeWeight e f' c ≤ E := by
    refine (sum_le_univ_sum_of_nonneg (hnonneg f')).trans (le_of_eq ?_)
    rw [sum_planeWeight, hn]
  have h₃ : ∑ c ∈ S, planeWeight e (fun x ↦ f' x - f x) c ≤ ε ^ 2 * E := by
    refine (sum_le_univ_sum_of_nonneg (hnonneg _)).trans ?_
    rw [sum_planeWeight, hE, mul_left_comm]
    gcongr
  have hpos : 0 ≤ E := by positivity
  have h₄ : (1 + ε⁻¹) * ∑ c ∈ S, planeWeight e (fun x ↦ f' x - f x) c ≤ 2 * ε * E := by
    calc _ ≤ (1 + ε⁻¹) * (ε ^ 2 * E) := by gcongr
      _ = (ε ^ 2 + ε) * E := by field_simp
      _ ≤ 2 * ε * E := by gcongr; nlinarith
  have h₅ : ε * ∑ c ∈ S, planeWeight e f' c ≤ ε * E := by gcongr
  linarith

/-- Translating by an element that conjugates the plane by a linear map moves the spectral weight
by the transposed map. -/
lemma planeWeight_conj (f : G → ℂ) {k : G} {σ : ZMod p × ZMod p ≃ ZMod p × ZMod p}
    {τ : ZMod p × ZMod p → ZMod p × ZMod p}
    (hk : ∀ u, k * e u = e (σ u) * k) (hτ : ∀ c u, pairing c u = pairing (τ c) (σ u))
    (c : ZMod p × ZMod p) :
    planeWeight e (fun x ↦ f (k * x)) c = planeWeight e f (τ c) := by
  have hc : ∀ x, planeCoeff e (fun x ↦ f (k * x)) c x = planeCoeff e f (τ c) (k * x) := by
    intro x
    refine Fintype.sum_equiv σ _ _ fun u ↦ ?_
    simp only [← mul_assoc, hk, hτ c u]
  simp only [planeWeight, hc]
  exact Equiv.sum_comp (Equiv.mulLeft k) fun y ↦ ‖planeCoeff e f (τ c) y‖ ^ 2

/-- Spectral form of a translation: it multiplies each coefficient by a phase. -/
lemma moveSq_eq_sum (hadd : ∀ u v, e (u + v) = e u * e v) (f : G → ℂ) (v : ZMod p × ZMod p) :
    (p : ℝ) ^ 4 * moveSq (e v) f =
      ∑ c, ‖ZMod.stdAddChar (-pairing c v) - 1‖ ^ 2 * planeWeight e f c := by
  rw [moveSq, ← sum_planeWeight e]
  refine sum_congr rfl fun c _ ↦ ?_
  simp only [planeWeight, mul_sum]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [← mul_pow, ← norm_mul]
  congr 2
  have shift : ∑ u, ZMod.stdAddChar (pairing c u) * f (e v * (e u * x)) =
      ZMod.stdAddChar (-pairing c v) * ∑ u, ZMod.stdAddChar (pairing c u) * f (e u * x) := by
    rw [mul_sum]
    refine Fintype.sum_equiv (Equiv.addLeft v) _ _ fun u ↦ ?_
    simp only [Equiv.coe_addLeft, hadd, mul_assoc]
    rw [← mul_assoc (ZMod.stdAddChar (-pairing c v)) (ZMod.stdAddChar (pairing c (v + u))),
      ← AddChar.map_add_eq_mul]
    congr 2
    simp [pairing]
    ring
  simp only [planeCoeff, mul_sub, sum_sub_distrib, shift, sub_mul, one_mul]

lemma norm_stdAddChar_sub_one_le (z : ZMod p) : ‖ZMod.stdAddChar z - 1‖ ^ 2 ≤ 4 := by
  have h : ‖ZMod.stdAddChar z‖ = 1 := Circle.norm_coe _
  have := norm_sub_le (ZMod.stdAddChar z) (1 : ℂ)
  rw [h, norm_one] at this
  nlinarith [norm_nonneg (ZMod.stdAddChar z - 1)]

/-- A character value far from the origin is far from one. -/
lemma two_le_norm_stdAddChar_sub_one (z : ZMod p) (hz : (p : ℤ) ≤ 4 * |z.valMinAbs|) :
    2 ≤ ‖ZMod.stdAddChar (-z) - 1‖ ^ 2 := by
  have hz' : (-z) = (((-z.valMinAbs : ℤ)) : ZMod p) := by simp
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  set θ : ℝ := 2 * π * ((-z.valMinAbs : ℤ) : ℝ) / p with hθ
  have he : ZMod.stdAddChar (-z) = Complex.exp (θ * Complex.I) := by
    rw [hz', ZMod.stdAddChar_coe, hθ]
    congr 1
    push_cast
    ring
  have hub : 2 * |z.valMinAbs| ≤ (p : ℤ) := by
    have h := ZMod.valMinAbs_mem_Ioc z
    rcases abs_cases z.valMinAbs with h' | h' <;> linarith [h.1, h.2, h'.1]
  have hzR : (p : ℝ) ≤ 4 * |(z.valMinAbs : ℝ)| := by exact_mod_cast hz
  have hubR : 2 * |(z.valMinAbs : ℝ)| ≤ p := by exact_mod_cast hub
  have habs : |θ| = 2 * π * |(z.valMinAbs : ℝ)| / p := by
    simp [hθ, abs_div, abs_mul, abs_of_pos Real.pi_pos]
  have hcos : Real.cos θ ≤ 0 := by
    rw [← Real.cos_abs]
    refine Real.cos_nonpos_of_pi_div_two_le_of_le ?_ ?_
    · rw [habs, le_div_iff₀ hp]; nlinarith [Real.pi_pos]
    · rw [habs, div_le_iff₀ hp]; nlinarith [Real.pi_pos]
  rw [he, Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
    Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- **Finite relative property (T).** A function moved little by the unit translations of a plane
and by the elements conjugating it by shears is moved little by all translations of the plane. -/
theorem moveSq_plane_le (hadd : ∀ u v, e (u + v) = e u * e v) {k₁ k₁' k₂ k₂' : G}
    (hk₁ : ∀ u, k₁ * e u = e (u.1, u.2 - u.1) * k₁)
    (hk₁' : ∀ u, k₁' * e u = e (u.1, u.2 + u.1) * k₁')
    (hk₂ : ∀ u, k₂ * e u = e (u.1 - u.2, u.2) * k₂)
    (hk₂' : ∀ u, k₂' * e u = e (u.1 + u.2, u.2) * k₂')
    {f : G → ℂ} {ε : ℝ} (hε : 0 < ε) (hε₁ : ε ≤ 1)
    (hmove : ∀ g ∈ [k₁, k₁', k₂, k₂', e (1, 0), e (0, 1)],
      moveSq g f ≤ ε ^ 2 * ∑ x, ‖f x‖ ^ 2) (v : ZMod p × ZMod p) :
    moveSq (e v) f ≤ 88 * ε * ∑ x, ‖f x‖ ^ 2 := by
  classical
  set N := ∑ x, ‖f x‖ ^ 2 with hN
  set E := (p : ℝ) ^ 4 * N with hE
  set w := planeWeight e f with hw
  have hw0 : ∀ c, 0 ≤ w c := fun c ↦ sum_nonneg fun _ _ ↦ sq_nonneg _
  have hN0 : 0 ≤ N := by positivity
  have shear (k : G) (σ : ZMod p × ZMod p ≃ ZMod p × ZMod p)
      (τ : ZMod p × ZMod p → ZMod p × ZMod p) (hk : ∀ u, k * e u = e (σ u) * k)
      (hτ : ∀ c u, pairing c u = pairing (τ c) (σ u)) (hm : moveSq k f ≤ ε ^ 2 * N)
      (S : Finset (ZMod p × ZMod p)) :
      ∑ c ∈ S, w c ≤ (∑ c ∈ S, w (τ c)) + 3 * ε * E := by
    refine (planeWeight_sum_le e f (fun x ↦ f (k * x)) hε hε₁ hm
      (Equiv.sum_comp (Equiv.mulLeft k) fun y ↦ ‖f y‖ ^ 2) S).trans (le_of_eq ?_)
    simp only [planeWeight_conj e f hk hτ]
    rfl
  have far (v₀ : ZMod p × ZMod p) (hm : moveSq (e v₀) f ≤ ε ^ 2 * N) :
      ∑ c with (p : ℤ) ≤ 4 * |(pairing c v₀).valMinAbs|, w c ≤ ε * E / 2 := by
    have h₁ : ∑ c with (p : ℤ) ≤ 4 * |(pairing c v₀).valMinAbs|, 2 * w c ≤
        ∑ c, ‖ZMod.stdAddChar (-pairing c v₀) - 1‖ ^ 2 * w c := by
      refine le_trans (sum_le_sum fun c hc ↦ ?_)
        (sum_le_univ_sum_of_nonneg fun c ↦ mul_nonneg (sq_nonneg _) (hw0 c))
      exact mul_le_mul_of_nonneg_right
        (two_le_norm_stdAddChar_sub_one _ (mem_filter.1 hc).2) (hw0 c)
    rw [← moveSq_eq_sum e hadd, ← mul_sum] at h₁
    have h₂ : (p : ℝ) ^ 4 * moveSq (e v₀) f ≤ ε * E := by
      calc _ ≤ (p : ℝ) ^ 4 * (ε ^ 2 * N) := by gcongr
        _ = ε * (ε * E) := by rw [hE]; ring
        _ ≤ 1 * (ε * E) := by gcongr
        _ = ε * E := one_mul _
    linarith
  have hout : ∑ c with ¬ InBox c, w c ≤ ε * E := by
    have h := add_le_add (far (1, 0) (hmove _ (by simp))) (far (0, 1) (hmove _ (by simp)))
    refine le_trans ?_ (h.trans_eq (by ring))
    rw [← sum_union_inter]
    refine le_trans ?_ (le_add_of_nonneg_right (sum_nonneg fun c _ ↦ hw0 c))
    refine sum_le_sum_of_subset_of_nonneg ?_ fun c _ _ ↦ hw0 c
    intro c
    simp [InBox, pairing, -not_and, not_and_or]
  let σ₁ : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    ⟨fun u ↦ (u.1, u.2 - u.1), fun u ↦ (u.1, u.2 + u.1), fun u ↦ by simp, fun u ↦ by simp⟩
  let σ₂ : ZMod p × ZMod p ≃ ZMod p × ZMod p :=
    ⟨fun u ↦ (u.1 - u.2, u.2), fun u ↦ (u.1 + u.2, u.2), fun u ↦ by simp, fun u ↦ by simp⟩
  have mass := mass_nonzero_le w hw0
    (shear k₁ σ₁ (fun c ↦ (c.1 + c.2, c.2)) hk₁ (fun c u ↦ by simp [σ₁, pairing]; ring)
      (hmove _ (by simp)))
    (shear k₁' σ₁.symm (fun c ↦ (c.1 - c.2, c.2)) hk₁'
      (fun c u ↦ by simp [σ₁, pairing]; ring) (hmove _ (by simp)))
    (shear k₂ σ₂ (fun c ↦ (c.1, c.2 + c.1)) hk₂ (fun c u ↦ by simp [σ₂, pairing]; ring)
      (hmove _ (by simp)))
    (shear k₂' σ₂.symm (fun c ↦ (c.1, c.2 - c.1)) hk₂'
      (fun c u ↦ by simp [σ₂, pairing]; ring) (hmove _ (by simp)))
    hout
  have key : (p : ℝ) ^ 4 * moveSq (e v) f ≤ (p : ℝ) ^ 4 * (88 * ε * N) := by
    rw [moveSq_eq_sum e hadd]
    calc ∑ c, ‖ZMod.stdAddChar (-pairing c v) - 1‖ ^ 2 * w c
        ≤ ∑ c, if c ≠ 0 then 4 * w c else 0 := by
          refine sum_le_sum fun c _ ↦ ?_
          split_ifs with hc
          · exact mul_le_mul_of_nonneg_right (norm_stdAddChar_sub_one_le _) (hw0 c)
          · simp [not_not.1 hc, pairing]
      _ = 4 * ∑ c with c ≠ 0, w c := by rw [← sum_filter, mul_sum]
      _ ≤ 4 * (6 * (3 * ε * E) + 4 * (ε * E)) := by gcongr
      _ = (p : ℝ) ^ 4 * (88 * ε * N) := by rw [hE]; ring
  exact le_of_mul_le_mul_left key (pow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) 4)

end NLTS.Expander
