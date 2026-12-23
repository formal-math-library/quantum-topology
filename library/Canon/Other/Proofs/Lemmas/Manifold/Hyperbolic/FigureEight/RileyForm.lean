import Canon.Other.Proofs.Lemmas.CharacterVariety.FigureEight.Eigenvalues
import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Invariant forms of the representations at the six exceptional slopes

On the curve of Riley's representations the six exceptional slopes of the figure-eight knot leave
only representations at the complete structure and representations with real trace of the meridian
and real parameter, which preserve a Hermitian form.

## Main results

* `Canon.CharacterVariety.FigureEightGroup.exists_real_sq_of_exceptional`
* `Canon.CharacterVariety.FigureEightGroup.exists_invariant_form`
-/

noncomputable section

open Matrix
open scoped MatrixGroups ComplexConjugate

namespace Canon.CharacterVariety.FigureEightGroup

/-- A root of a cubic with three known roots is one of them. -/
theorem eq_or_eq_or_eq_of_cubic {b c d : ℝ} {f : ℝ → ℝ}
    (hf : ∀ x, f x = x ^ 3 + b * x ^ 2 + c * x + d) {r₁ r₂ r₃ : ℝ} (h₁ : f r₁ = 0) (h₂ : f r₂ = 0)
    (h₃ : f r₃ = 0) (h₁₂ : r₁ < r₂) (h₂₃ : r₂ < r₃) {u : ℂ}
    (hu : u ^ 3 + b * u ^ 2 + c * u + d = 0) : u = r₁ ∨ u = r₂ ∨ u = r₃ := by
  rw [hf] at h₁ h₂ h₃
  have d12 : r₁ ^ 2 + r₁ * r₂ + r₂ ^ 2 + b * (r₁ + r₂) + c = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h₁₂.ne) (by linear_combination h₁ - h₂)
  have d23 : r₂ ^ 2 + r₂ * r₃ + r₃ ^ 2 + b * (r₂ + r₃) + c = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 h₂₃.ne) (by linear_combination h₂ - h₃)
  have hb : r₁ + r₂ + r₃ + b = 0 :=
    mul_left_cancel₀ (sub_ne_zero.2 (h₁₂.trans h₂₃).ne) (by linear_combination d12 - d23)
  have hc : c = r₁ * r₂ + r₁ * r₃ + r₂ * r₃ := by linear_combination d12 - (r₁ + r₂) * hb
  have hd : d = -(r₁ * r₂ * r₃) := by linear_combination h₁ - r₁ * hc - r₁ ^ 2 * hb
  have hb' : b = -(r₁ + r₂ + r₃) := by linarith
  subst hb' hc hd
  push_cast at hu
  have : (u - r₁) * ((u - r₂) * (u - r₃)) = 0 := by linear_combination hu
  simpa [sub_eq_zero] using this

/-- The real numbers `u` that the exceptional slopes allow for the squared trace of the meridian. -/
def IsAdmissible (u : ℂ) : Prop :=
  ∃ r : ℝ, u = r ∧ 0 ≤ r ∧ 0 ≤ (r - 1) * (r - 5)

/-- A root of `u² - 5 u + 2 = ± T`, squared, is admissible or four, for the five values of `T`. -/
theorem admissible_of_polynomial {u : ℂ}
    (h : (u ^ 2 - 5 * u + 2) ^ 2 = 4 ∨ (u ^ 2 - 5 * u + 2) ^ 2 = u ∨
      (u ^ 2 - 5 * u + 2) ^ 2 = (u - 2) ^ 2 ∨ (u ^ 2 - 5 * u + 2) ^ 2 = u * (u - 3) ^ 2 ∨
      (u ^ 2 - 5 * u + 2) ^ 2 = (u ^ 2 - 4 * u + 2) ^ 2) :
    u = 4 ∨ IsAdmissible u := by
  have adm : ∀ r : ℝ, 0 ≤ r → 0 ≤ (r - 1) * (r - 5) → u = r → u = 4 ∨ IsAdmissible u :=
    fun r h0 h1 e => Or.inr ⟨r, e, h0, h1⟩
  have quad : ∀ (a e : ℝ), 0 ≤ e → (u - a) ^ 2 = (e : ℂ) → u = a + √e ∨ u = a - √e := by
    intro a e he hu
    have : (u - a) ^ 2 = ((√e : ℝ) : ℂ) ^ 2 := by
      rw [hu, ← Complex.ofReal_pow, Real.sq_sqrt he]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 this with h' | h'
    · exact Or.inl (by linear_combination h')
    · exact Or.inr (by linear_combination h')
  rcases h with h | h | h | h | h
  · have : (u * (u - 5)) * ((u - 1) * (u - 4)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h' <;> rcases mul_eq_zero.1 h' with h' | h'
    · exact adm 0 le_rfl (by norm_num) (by simpa using h')
    · exact adm 5 (by norm_num) (by norm_num) (by push_cast; linear_combination h')
    · exact adm 1 (by norm_num) (by norm_num) (by push_cast; linear_combination h')
    · exact Or.inl (by linear_combination h')
  · have : (u - 4) * (u ^ 3 + (-6 : ℝ) * u ^ 2 + (5 : ℝ) * u + (-1 : ℝ)) = 0 := by
      push_cast; linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact Or.inl (by linear_combination h')
    let f : ℝ → ℝ := fun x => x ^ 3 + (-6) * x ^ 2 + 5 * x + (-1)
    have hf : Continuous f := by fun_prop
    obtain ⟨r₁, ⟨hr₁, hr₁'⟩, e₁⟩ :=
      intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2) hf.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo (f 0) (f (1 / 2)) by norm_num [f])
    obtain ⟨r₂, ⟨hr₂, hr₂'⟩, e₂⟩ :=
      intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1) hf.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo (f 1) (f (1 / 2)) by norm_num [f])
    obtain ⟨r₃, ⟨hr₃, hr₃'⟩, e₃⟩ :=
      intermediate_value_Ioo (by norm_num : (5 : ℝ) ≤ 6) hf.continuousOn
        (show (0 : ℝ) ∈ Set.Ioo (f 5) (f 6) by norm_num [f])
    rcases eq_or_eq_or_eq_of_cubic (fun _ => rfl) e₁ e₂ e₃ (by linarith) (by linarith) h' with
      e | e | e
    · exact adm _ hr₁.le (by nlinarith) e
    · exact adm _ (by linarith) (by nlinarith) e
    · exact adm _ (by linarith) (by nlinarith) e
  · have : (u * (u - 4)) * (u ^ 2 - 6 * u + 4) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · rcases mul_eq_zero.1 h' with h' | h'
      · exact adm 0 le_rfl (by norm_num) (by simpa using h')
      · exact Or.inl (by linear_combination h')
    · have h5 := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      have h5' : √5 < 3 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
      have h5'' : 2 < √5 := by nlinarith [Real.sqrt_nonneg (5 : ℝ)]
      rcases quad 3 5 (by norm_num) (by push_cast; linear_combination h') with e | e
      · exact adm (3 + √5) (by linarith) (by nlinarith) (by push_cast; exact e)
      · exact adm (3 - √5) (by linarith) (by nlinarith) (by push_cast; exact e)
  · have : ((u - 1) * (u - 4)) * (u ^ 2 - 6 * u + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · rcases mul_eq_zero.1 h' with h' | h'
      · exact adm 1 (by norm_num) (by norm_num) (by push_cast; linear_combination h')
      · exact Or.inl (by linear_combination h')
    · have h8 := Real.sq_sqrt (show (0 : ℝ) ≤ 8 by norm_num)
      have h8' : √8 < 3 := by nlinarith [Real.sqrt_nonneg (8 : ℝ)]
      have h8'' : 2 < √8 := by nlinarith [Real.sqrt_nonneg (8 : ℝ)]
      rcases quad 3 8 (by norm_num) (by push_cast; linear_combination h') with e | e
      · exact adm (3 + √8) (by linarith) (by nlinarith) (by push_cast; exact e)
      · exact adm (3 - √8) (by linarith) (by nlinarith) (by push_cast; exact e)
  · have : (-u) * ((u - 4) * (2 * u - 1)) = 0 := by linear_combination h
    rcases mul_eq_zero.1 this with h' | h'
    · exact adm 0 le_rfl (by norm_num) (by simpa using h')
    rcases mul_eq_zero.1 h' with h' | h'
    · exact Or.inl (by linear_combination h')
    · exact adm (1 / 2) (by norm_num) (by norm_num) (by push_cast; linear_combination h' / 2)

/-- At an exceptional slope the trace of the meridian is real, with admissible square, unless the
meridian is parabolic. -/
theorem exists_real_sq_of_exceptional {m L : ℂ} (hm : m ≠ 0) (hL : L ≠ 0) {p q : ℤ}
    (hq : q = 1 ∨ q = -1) (hp : p.natAbs ≤ 4)
    (hcurve : m ^ 4 * L ^ 2 + (-m ^ 8 + m ^ 6 + 2 * m ^ 4 + m ^ 2 - 1) * L + m ^ 4 = 0)
    (hk : m ^ p * L ^ q = 1 ∨ m ^ p * L ^ q = -1) :
    m ^ 2 = 1 ∨ ∃ s : ℝ, m + m⁻¹ = s ∧ 0 ≤ (s ^ 2 - 1) * (s ^ 2 - 5) := by
  set u : ℂ := (m + m⁻¹) ^ 2 with hu
  have hLL : L + L⁻¹ = u ^ 2 - 5 * u + 2 := by
    rw [hu]; field_simp; linear_combination hcurve
  obtain ⟨ε, hε, hLp⟩ : ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      L + L⁻¹ = ε * (m ^ p + (m ^ p)⁻¹) := by
    have hmp : m ^ p ≠ 0 := zpow_ne_zero _ hm
    rcases hq with rfl | rfl <;> rcases hk with hk | hk <;>
      simp only [zpow_one, _root_.zpow_neg_one] at hk
    · refine ⟨1, Or.inl rfl, ?_⟩
      rw [eq_inv_of_mul_eq_one_left hk, inv_inv]; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have : L = -(m ^ p)⁻¹ := by field_simp; linear_combination hk
      rw [this, inv_neg, inv_inv]; ring
    · refine ⟨1, Or.inl rfl, ?_⟩
      have : L = m ^ p := by field_simp at hk; exact hk.symm
      rw [this]; ring
    · refine ⟨-1, Or.inr rfl, ?_⟩
      have : L = -m ^ p := by field_simp at hk; linear_combination hk
      rw [this, inv_neg]; ring
  have hcases : (u ^ 2 - 5 * u + 2) ^ 2 = 4 ∨ (u ^ 2 - 5 * u + 2) ^ 2 = u ∨
      (u ^ 2 - 5 * u + 2) ^ 2 = (u - 2) ^ 2 ∨ (u ^ 2 - 5 * u + 2) ^ 2 = u * (u - 3) ^ 2 ∨
      (u ^ 2 - 5 * u + 2) ^ 2 = (u ^ 2 - 4 * u + 2) ^ 2 := by
    have hsq : (u ^ 2 - 5 * u + 2) ^ 2 = (m ^ p.natAbs + (m ^ p.natAbs)⁻¹) ^ 2 := by
      rw [← hLL, hLp]
      have : m ^ p + (m ^ p)⁻¹ = m ^ p.natAbs + (m ^ p.natAbs)⁻¹ := by
        obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg p <;> simp [add_comm]
      rw [this]
      rcases hε with rfl | rfl <;> ring
    rw [hsq, hu]
    interval_cases p.natAbs
    · left; norm_num
    · right; left; ring
    · right; right; left; field_simp; ring
    · right; right; right; left; field_simp; ring
    · right; right; right; right; field_simp; ring
  rcases admissible_of_polynomial hcases with h4 | ⟨r, hr, h0, h1⟩
  · left
    rw [hu] at h4
    field_simp at h4
    have : (m ^ 2 - 1) ^ 2 = 0 := by linear_combination h4
    linear_combination eq_zero_of_pow_eq_zero this
  · right
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (show (m + m⁻¹) ^ 2 = ((√r : ℝ) : ℂ) ^ 2 by
      rw [← Complex.ofReal_pow, Real.sq_sqrt h0, ← hu, hr]) with e | e
    · exact ⟨√r, e, by rwa [Real.sq_sqrt h0]⟩
    · exact ⟨-√r, by simpa using e, by rwa [neg_sq, Real.sq_sqrt h0]⟩

/-- A representation on Riley's curve with real trace of the meridian and real parameter
preserves a non-zero Hermitian form. -/
theorem exists_invariant_form {m z : ℂ} (hm : m ≠ 0) (hm2 : m ^ 2 ≠ 1) {s : ℝ}
    (hs : m + m⁻¹ = s) (hs' : 0 ≤ (s ^ 2 - 1) * (s ^ 2 - 5)) (hz : z ≠ 0) (hr : riley m z = 0) :
    ∃ H : Matrix (Fin 2) (Fin 2) ℂ, H.IsHermitian ∧ H ≠ 0 ∧
      ∀ A B : SL(2, ℂ), A.1 = !![m, 1; 0, m⁻¹] → B.1 = !![m, 0; z, m⁻¹] →
        A.1ᴴ * H * A.1 = H ∧ B.1ᴴ * H * B.1 = H := by
  obtain ⟨y, rfl⟩ : ∃ y : ℝ, z = y := by
    set e := (s ^ 2 - 1) * (s ^ 2 - 5)
    have h2 : (2 * z + ((s : ℂ) ^ 2 - 5)) ^ 2 = ((√e : ℝ) : ℂ) ^ 2 := by
      rw [← Complex.ofReal_pow √e, Real.sq_sqrt hs']
      unfold riley at hr
      simp only [e]
      push_cast
      rw [← hs]
      field_simp at hr ⊢
      linear_combination 4 * m ^ 2 * hr
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h2 with h | h
    · exact ⟨(√e - s ^ 2 + 5) / 2, by push_cast; linear_combination h / 2⟩
    · exact ⟨(-√e - s ^ 2 + 5) / 2, by push_cast; linear_combination h / 2⟩
  have hy : (y : ℂ) ≠ 0 := hz
  by_cases him : m.im = 0
  · refine ⟨!![0, Complex.I; -Complex.I, 0], ?_, ?_, fun A B hA hB => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp
    · intro h; simpa using congrFun₂ h 0 1
    · have hc : conj m = m := Complex.conj_eq_iff_im.2 him
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [hA, hB, hc, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring
  · have hc : conj m = m⁻¹ := by
      have h1 := congrArg Complex.im hs
      simp [Complex.inv_im] at h1
      have hn : Complex.normSq m = 1 := by
        have h0 := (Complex.normSq_pos.2 hm).ne'
        field_simp at h1
        exact mul_left_cancel₀ him (by linear_combination h1)
      refine eq_inv_of_mul_eq_one_left ?_
      rw [mul_comm, Complex.mul_conj, hn, Complex.ofReal_one]
    have hd : m - m⁻¹ ≠ 0 := fun h => hm2 (by field_simp at h; linear_combination h)
    refine ⟨!![1, (m - m⁻¹)⁻¹; (m⁻¹ - m)⁻¹, (y : ℂ)⁻¹], ?_, ?_, fun A B hA hB => ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;> simp [hc]
    · intro h; simpa using congrFun₂ h 0 0
    · have hd' : m⁻¹ - m ≠ 0 := fun h => hd (by linear_combination -h)
      have hd2 : m ^ 2 - 1 ≠ 0 := sub_ne_zero.2 hm2
      have hd2' : 1 - m ^ 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hm2)
      constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
        simp [hA, hB, hc, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp <;> ring


/-- The longitude at the complete structure is a translation, up to sign, by a number that is not
real. -/
theorem longitude_parabolic {A B : SL(2, ℂ)} {z : ℂ} (hA : A.1 = !![1, 1; 0, 1])
    (hB : B.1 = !![1, 0; z, 1]) (hz : z ^ 2 - z + 1 = 0) :
    (longitude A B).1 = !![-1, 4 * z - 2; 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [longitude, hA, hB, Matrix.mul_apply, Fin.sum_univ_two, adjugate_fin_two] <;> grind

/-- At the complete structure no exceptional slope is killed. -/
theorem parabolic_not_killed {A B : SL(2, ℂ)} {z : ℂ} (hA : A.1 = !![1, 1; 0, 1])
    (hB : B.1 = !![1, 0; z, 1]) (hz : z ^ 2 - z + 1 = 0) {p q : ℤ} (hpq : IsCoprime p q)
    (hq : q.natAbs ≤ 1) :
    A ^ p * longitude A B ^ q ≠ 1 ∧ A ^ p * longitude A B ^ q ≠ -1 := by
  have hl := longitude_parabolic hA hB hz
  have him : (4 * z - 2).im ≠ 0 := by
    intro h
    simp at h
    have h2 := congrArg Complex.re hz
    simp [pow_two, h] at h2
    nlinarith [sq_nonneg (z.re - 1 / 2)]
  have hpow : ∀ n : ℤ, (A ^ n).1 = !![1, (n : ℂ); 0, 1] := by
    intro n
    induction n using Int.induction_on with
    | zero => ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [_root_.zpow_add_one, SpecialLinearGroup.coe_mul, ih, hA]
      ext i j; fin_cases i <;> fin_cases j <;> simp [add_comm]
    | pred n ih =>
      rw [_root_.zpow_sub_one, SpecialLinearGroup.coe_mul, ih, SpecialLinearGroup.coe_inv, hA]
      ext i j; fin_cases i <;> fin_cases j <;> simp [adjugate_fin_two] <;> ring
  suffices h : (A ^ p * longitude A B ^ q).1 0 1 ≠ 0 by
    refine ⟨fun e => h ?_, fun e => h ?_⟩ <;> simp [e]
  rw [SpecialLinearGroup.coe_mul, hpow]
  obtain rfl | rfl | rfl : q = 0 ∨ q = 1 ∨ q = -1 := by omega
  · rw [isCoprime_zero_right, Int.isUnit_iff] at hpq
    rcases hpq with rfl | rfl <;> simp
  · rw [zpow_one, hl]
    simp
    exact fun h => him (by simpa using congrArg Complex.im h)
  · rw [_root_.zpow_neg_one, SpecialLinearGroup.coe_inv, hl]
    simp [adjugate_fin_two]
    exact fun h => him (by simpa using congrArg Complex.im h)

end Canon.CharacterVariety.FigureEightGroup

end
