import Canon.NumberTheory.BinaryQuadraticForm.Basic
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.NumberTheory.Modular
import Mathlib.Tactic.IntervalCases

open Matrix QuadraticMap ModularGroup
open scoped MatrixGroups UpperHalfPlane

namespace BinaryQuadraticForm

section Coefficients

variable {R : Type*} [CommRing R]

/-- The coefficients of `[a, b, c]` are `a`, `b`, `c`. -/
theorem coeffs_mk (a b c : R) :
    (mk a b c).coeffA = a ∧ (mk a b c).coeffB = b ∧ (mk a b c).coeffC = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeffA, coeffB, coeffC, polar]
  ring

/-- Every binary form is `[Q(1,0), polar Q (1,0) (0,1), Q(0,1)]`. -/
theorem eq_mk (Q : BinaryQuadraticForm R) : Q = mk Q.coeffA Q.coeffB Q.coeffC := by
  refine QuadraticMap.ext fun v => ?_
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hadd : ∀ x y : Fin 2 → R, Q (x + y) = Q x + Q y + polar Q x y := fun x y => by
    simp only [polar]; abel
  conv_lhs => rw [hv]
  rw [hadd, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left, polar_smul_right,
    mk_apply]
  simp only [coeffA, coeffB, coeffC, smul_eq_mul]
  ring

end Coefficients

/-- A nonzero vector of `ℤ²` has a nonzero coordinate. -/
theorem ne_zero_or_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])

/-- A positive definite integral form `[a, b, c]` has `a > 0`. -/
theorem pos_of_posDef_mk {a b c : ℤ} (h : QuadraticMap.PosDef (mk a b c)) : 0 < a := by
  have := h ![1, 0] fun h0 => by simpa using congrFun h0 0
  simpa using this

/-- `x² + y²` is positive definite on `ℤ²`. -/
theorem posDef_mk_one_zero_one : QuadraticMap.PosDef (mk (1 : ℤ) 0 1) := by
  intro v hv
  simp only [mk_apply]
  rcases ne_zero_or_ne_zero hv with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0)]

/-- `x² + xy + y²` is positive definite on `ℤ²`. -/
theorem posDef_mk_one_one_one : QuadraticMap.PosDef (mk (1 : ℤ) 1 1) := by
  intro v hv
  simp only [mk_apply]
  rcases ne_zero_or_ne_zero hv with h | h
  · nlinarith [mul_self_pos.2 h, sq_nonneg (v 0 + v 1), sq_nonneg (v 1)]
  · nlinarith [mul_self_pos.2 h, sq_nonneg (v 0 + v 1), sq_nonneg (v 0)]

/-- `x² + y²` has discriminant `−4` and is definite. -/
theorem discr_mk_one_zero_one :
    (mk (1 : ℝ) 0 1).discr = -4 ∧ (mk (1 : ℝ) 0 1).IsDefinite := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℝ) 0 1
  have h : (mk (1 : ℝ) 0 1).discr = -4 := by rw [discr, ha, hb, hc]; norm_num [discrim]
  exact ⟨h, by rw [IsDefinite, h]; norm_num⟩

/-- `x² + xy + y²` has discriminant `−3` (not `−12`, as with Gauss's `a x² + 2b xy + c y²`). -/
theorem discr_mk_one_one_one : (mk (1 : ℤ) 1 1).discr = -3 := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℤ) 1 1
  rw [discr, ha, hb, hc]; norm_num [discrim]

/-- Non-instances: `x²` (discriminant `0`) and `x² − y²` are not definite. -/
theorem not_isDefinite_degenerate :
    ¬ (mk (1 : ℝ) 0 0).IsDefinite ∧ ¬ (mk (1 : ℝ) 0 (-1)).IsDefinite := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℝ) 0 0
  obtain ⟨ha', hb', hc'⟩ := coeffs_mk (1 : ℝ) 0 (-1)
  rw [IsDefinite, IsDefinite, discr, discr, ha, hb, hc, ha', hb', hc']
  norm_num [discrim]

/-- `−3` and `−4` are negative discriminants; `−2` (`≡ 2 mod 4`) and `5` (positive) are not. -/
theorem isNegDiscriminant_examples :
    IsNegDiscriminant (-3) ∧ IsNegDiscriminant (-4) ∧ ¬ IsNegDiscriminant (-2) ∧
      ¬ IsNegDiscriminant 5 := by
  unfold IsNegDiscriminant; decide

/-- The discriminant of a primitive positive definite form is a negative discriminant. -/
theorem isNegDiscriminant_of_mem {D : ℤ} {Q : BinaryQuadraticForm ℤ}
    (hQ : Q ∈ primitivePosDefForms D) : IsNegDiscriminant D := by
  obtain ⟨hD, hpos, -⟩ := hQ
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℤ, Q = mk a b c := ⟨_, _, _, eq_mk Q⟩
  obtain ⟨ha, hb, hc⟩ := coeffs_mk a b c
  rw [discr, ha, hb, hc, discrim] at hD
  subst hD
  have h1 := pos_of_posDef_mk hpos
  have h2 := hpos ![b, -2 * a] fun h => by
    have := congrFun h 1
    simp at this
    omega
  simp only [mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  refine ⟨by nlinarith, ?_⟩
  rcases Int.even_or_odd b with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · left
    rw [show (k + k) ^ 2 - 4 * a * c = 4 * (k ^ 2 - a * c) by ring]
    generalize k ^ 2 - a * c = m
    omega
  · right
    rw [show (2 * k + 1) ^ 2 - 4 * a * c = 4 * (k ^ 2 + k - a * c) + 1 by ring]
    generalize k ^ 2 + k - a * c = m
    omega

/-- `gcd(2, 1, 2) = 1`, so `[2, 1, 2]` is primitive; `[2, 0, 2]` is not. -/
theorem isPrimitive_examples : (mk (2 : ℤ) 1 2).IsPrimitive ∧ ¬ (mk (2 : ℤ) 0 2).IsPrimitive := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (2 : ℤ) 1 2
  obtain ⟨ha', hb', hc'⟩ := coeffs_mk (2 : ℤ) 0 2
  rw [IsPrimitive, IsPrimitive, ha, hb, hc, ha', hb', hc']
  decide

/-- `x² + y² ∈ Q_{−4}`. -/
theorem mk_one_zero_one_mem : mk (1 : ℤ) 0 1 ∈ primitivePosDefForms (-4) := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℤ) 0 1
  refine ⟨?_, posDef_mk_one_zero_one, ?_⟩
  · rw [discr, ha, hb, hc]; norm_num [discrim]
  · rw [IsPrimitive, ha, hb, hc]; decide

/-- Non-instances: the negative definite `−x² − y²` is not in `Q_{−4}`; the imprimitive
`2x² + 2y²` is not in `Q_{−16}`. -/
theorem not_mem_primitivePosDefForms :
    mk (-1 : ℤ) 0 (-1) ∉ primitivePosDefForms (-4) ∧
      mk (2 : ℤ) 0 2 ∉ primitivePosDefForms (-16) := by
  refine ⟨fun ⟨_, hpos, _⟩ => ?_, fun ⟨_, _, hp⟩ => isPrimitive_examples.2 hp⟩
  have := pos_of_posDef_mk hpos
  omega

/-- Degenerate: `Q_D` is empty for `D ≥ 0` (e.g. `D = 5`, where `[1, 1, −1]` has `A > 0`). -/
theorem primitivePosDefForms_five : primitivePosDefForms 5 = ∅ :=
  Set.eq_empty_of_forall_notMem fun _ hQ => by
    have := (isNegDiscriminant_of_mem hQ).1
    omega

/-- `[a, b, c] ∘ S = [c, −b, a]` for `S = (0 −1; 1 0)`. -/
theorem smul_S (a b c : ℤ) : MulOpposite.op S • mk a b c = mk c (-b) a := by
  refine QuadraticMap.ext fun v => ?_
  rw [op_smul_apply, coe_S]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- `[a, b, c] ∘ Tᵏ = [a, b + 2ka, ak² + bk + c]` for `Tᵏ = (1 k; 0 1)`. -/
theorem smul_T_zpow (k a b c : ℤ) :
    MulOpposite.op (T ^ k) • mk a b c = mk a (b + 2 * k * a) (a * k ^ 2 + b * k + c) := by
  refine QuadraticMap.ext fun v => ?_
  rw [op_smul_apply, coe_T_zpow]
  simp [dotProduct, Fin.sum_univ_two]
  ring

/-- The action preserves positive definiteness. -/
theorem posDef_smul {Q : BinaryQuadraticForm ℤ} (hQ : QuadraticMap.PosDef Q) (γ : SL(2, ℤ)) :
    QuadraticMap.PosDef (MulOpposite.op γ • Q) := by
  intro v hv
  rw [op_smul_apply]
  refine hQ _ fun h => hv ?_
  have := congrArg (Matrix.mulVec ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this

/-- Reduction: every positive definite `[a, b, c]` is `SL(2, ℤ)`-equivalent to a form
`[a', b', c']` of the same discriminant with `|b'| ≤ a' ≤ c'`. -/
theorem exists_reduced_aux (n : ℕ) : ∀ a b c : ℤ, a ≤ n → 0 < a → QuadraticMap.PosDef (mk a b c) →
    ∃ (γ : SL(2, ℤ)) (a' b' c' : ℤ), MulOpposite.op γ • mk a b c = mk a' b' c' ∧
      |b'| ≤ a' ∧ a' ≤ c' ∧ discrim a' b' c' = discrim a b c := by
  induction n with
  | zero => intro a b c hn ha; omega
  | succ n ih =>
    intro a b c hn ha hpos
    have h1 := Int.emod_add_mul_ediv (b + a) (2 * a)
    have h2 := Int.emod_nonneg (b + a) (show 2 * a ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (b + a) (show 0 < 2 * a by omega)
    generalize (b + a) / (2 * a) = q at h1
    generalize (b + a) % (2 * a) = r at h1 h2 h3
    have hT := smul_T_zpow (-q) a b c
    have hb : |b + 2 * -q * a| ≤ a := by
      rw [abs_le]; constructor <;> nlinarith
    by_cases hac : a ≤ a * (-q) ^ 2 + b * -q + c
    · exact ⟨T ^ (-q), a, _, _, hT, hb, hac, by unfold discrim; ring⟩
    · push Not at hac
      have hpos₂ := posDef_smul (posDef_smul hpos (T ^ (-q))) S
      rw [hT, smul_S] at hpos₂
      have hc₁ := pos_of_posDef_mk hpos₂
      obtain ⟨δ, a', b', c', hδ, h1', h2', h3'⟩ := ih _ _ _ (by push_cast at hn; linarith) hc₁ hpos₂
      refine ⟨T ^ (-q) * S * δ, a', b', c', ?_, h1', h2', ?_⟩
      · rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, hT, smul_S, hδ]
      · rw [h3']; unfold discrim; ring

/-- `z_Q = (−B + i√|D|)/2A` as a complex number. -/
theorem coe_upperHalfPlanePoint (Q : BinaryQuadraticForm ℤ) (hA : 0 < Q.coeffA)
    (hD : Q.discr < 0) : ((upperHalfPlanePoint Q hA hD : ℍ) : ℂ) =
      (-(Q.coeffB : ℂ) + (Real.sqrt (-(Q.discr : ℝ)) : ℂ) * Complex.I) / (2 * Q.coeffA) := by
  change (((-Q.coeffB / (2 * Q.coeffA) : ℝ) : ℂ) +
    ((Real.sqrt (-Q.discr) / (2 * Q.coeffA) : ℝ) : ℂ) * Complex.I) = _
  push_cast
  ring

/-- `z_Q` is a root of `Q(z, 1) = A z² + B z + C`. -/
theorem upperHalfPlanePoint_isRoot (Q : BinaryQuadraticForm ℤ) (hA : 0 < Q.coeffA)
    (hD : Q.discr < 0) :
    (Q.coeffA : ℂ) * (upperHalfPlanePoint Q hA hD : ℂ) ^ 2 +
      Q.coeffB * (upperHalfPlanePoint Q hA hD : ℂ) + Q.coeffC = 0 := by
  rw [coe_upperHalfPlanePoint]
  generalize hs : Real.sqrt (-(Q.discr : ℝ)) = s
  have hs2 : (s : ℂ) ^ 2 = 4 * Q.coeffA * Q.coeffC - Q.coeffB ^ 2 := by
    have h1 : s ^ 2 = -(Q.discr : ℝ) := by
      rw [← hs]; exact Real.sq_sqrt (by exact_mod_cast (neg_pos.2 hD).le)
    have h2 : ((s ^ 2 : ℝ) : ℂ) = ((-(Q.discr : ℝ) : ℝ) : ℂ) := by rw [h1]
    push_cast at h2
    rw [h2, discr, discrim]; push_cast; ring
  have hA' : (Q.coeffA : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  generalize hz' : (-(Q.coeffB : ℂ) + (s : ℂ) * Complex.I) / (2 * Q.coeffA) = z
  have hw : 2 * (Q.coeffA : ℂ) * z = -Q.coeffB + s * Complex.I := by
    rw [← hz']; field_simp
  have h4 : 4 * (Q.coeffA : ℂ) * ((Q.coeffA : ℂ) * z ^ 2 + Q.coeffB * z + Q.coeffC) = 0 := by
    linear_combination (2 * (Q.coeffA : ℂ) * z + (-(Q.coeffB : ℂ) + s * Complex.I) +
      2 * Q.coeffB) * hw + (s : ℂ) ^ 2 * Complex.I_sq - hs2
  exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (by norm_num) hA')

/-- `z_{[1,1,1]} = ρ = (−1 + i√3)/2`. -/
theorem upperHalfPlanePoint_mk_one_one_one (hA : 0 < (mk (1 : ℤ) 1 1).coeffA)
    (hD : (mk (1 : ℤ) 1 1).discr < 0) :
    upperHalfPlanePoint (mk 1 1 1) hA hD = UpperHalfPlane.ρ := by
  obtain ⟨ha, hb, -⟩ := coeffs_mk (1 : ℤ) 1 1
  apply UpperHalfPlane.ext
  rw [coe_upperHalfPlanePoint, ha, hb, discr_mk_one_one_one]
  norm_num [Complex.ext_iff, UpperHalfPlane.ρ]

/-- `x² + xy + y²` is reduced (`0 ≤ b ≤ a = c`). -/
theorem isReduced_mk_one_one_one : (mk (1 : ℝ) 1 1).IsReduced := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℝ) 1 1
  rw [IsReduced, ha, hb, hc]; norm_num

/-- Non-instances: `x² − xy + y²` (`b = −a`) and `2x² + y²` (`a > c`) are not reduced. -/
theorem not_isReduced_examples : ¬ (mk (1 : ℤ) (-1) 1).IsReduced ∧
    ¬ (mk (2 : ℤ) 0 1).IsReduced := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℤ) (-1) 1
  obtain ⟨ha', hb', hc'⟩ := coeffs_mk (2 : ℤ) 0 1
  rw [IsReduced, IsReduced, ha, hb, hc, ha', hb', hc']
  decide

/-- `Q_{−3}^red = {[1, 1, 1]}`. -/
theorem reducedForms_neg_three : reducedForms (-3) = {mk 1 1 1} := by
  ext Q
  rw [Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨hD, hpos, -⟩, hred⟩
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℤ, Q = mk a b c := ⟨_, _, _, eq_mk Q⟩
    obtain ⟨ha, hb, hc⟩ := coeffs_mk a b c
    rw [discr, ha, hb, hc, discrim] at hD
    rw [IsReduced, ha, hb, hc] at hred
    have ha0 := pos_of_posDef_mk hpos
    have hd2 : b * b - 4 * a * c = -3 := by rw [← hD]; ring
    have hle : -a < b ∧ b ≤ a ∧ a ≤ c := by
      rcases hred with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact ⟨h1, h2, h3.le⟩
      · exact ⟨by omega, h2, h3.le⟩
    obtain ⟨hb1, hb2, hac⟩ := hle
    have ha1 : a ≤ 1 := by
      nlinarith [mul_nonneg ha0.le (sub_nonneg.2 hac),
        mul_nonneg (by omega : (0 : ℤ) ≤ a - b) (by omega : (0 : ℤ) ≤ a + b)]
    obtain rfl : a = 1 := by omega
    have : b = 1 ∧ c = 1 := by interval_cases b <;> omega
    obtain ⟨rfl, rfl⟩ := this
    rfl
  · rintro rfl
    obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℤ) 1 1
    refine ⟨⟨discr_mk_one_one_one, posDef_mk_one_one_one, ?_⟩, ?_⟩
    · rw [IsPrimitive, ha, hb, hc]; decide
    · rw [IsReduced, ha, hb, hc]; decide

/-- The reduced but imprimitive `2x² + 2y²` is not in `Q_{−16}^red`. -/
theorem mk_two_zero_two_not_mem_reducedForms : mk (2 : ℤ) 0 2 ∉ reducedForms (-16) :=
  fun h => not_mem_primitivePosDefForms.2 h.1

/-- Degenerate: `h(D) = 0` when `D` is not a negative discriminant (`Q_D = ∅`). -/
theorem classNumber_eq_zero {D : ℤ} (hD : ¬ IsNegDiscriminant D) : classNumber D = 0 := by
  rw [classNumber, Nat.card_eq_zero]
  exact Or.inl ⟨fun q => hD (isNegDiscriminant_of_mem q.out.2)⟩

/-- `h(−2) = h(5) = 0`. -/
theorem classNumber_neg_two_five : classNumber (-2) = 0 ∧ classNumber 5 = 0 :=
  ⟨classNumber_eq_zero isNegDiscriminant_examples.2.2.1,
    classNumber_eq_zero isNegDiscriminant_examples.2.2.2⟩

/-- `h(−4) = 1`: every form in `Q_{−4}` is equivalent to `x² + y²`. -/
theorem classNumber_neg_four : classNumber (-4) = 1 := by
  have key : ∀ P ∈ primitivePosDefForms (-4),
      P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk 1 0 1) := by
    intro P hP
    obtain ⟨hD, hpos, -⟩ := hP
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℤ, P = mk a b c := ⟨_, _, _, eq_mk P⟩
    obtain ⟨ha, hb, hc⟩ := coeffs_mk a b c
    rw [discr, ha, hb, hc] at hD
    obtain ⟨γ, a', b', c', hγ, hb', hac', hd'⟩ :=
      exists_reduced_aux a.toNat a b c (by omega) (pos_of_posDef_mk hpos) hpos
    rw [hD, discrim] at hd'
    have hd2 : b' * b' - 4 * a' * c' = -4 := by rw [← hd']; ring
    obtain ⟨hb1, hb2⟩ := abs_le.1 hb'
    have ha0 : 0 ≤ a' := by omega
    have ha1 : a' ≤ 1 := by
      nlinarith [mul_nonneg ha0 (sub_nonneg.2 hac'),
        mul_nonneg (by omega : (0 : ℤ) ≤ a' - b') (by omega : (0 : ℤ) ≤ a' + b')]
    have hmk : mk a' b' c' = mk 1 0 1 := by
      interval_cases a'
      · have : b' = 0 := by omega
        subst this; omega
      · have : b' = 0 ∧ c' = 1 := by interval_cases b' <;> omega
        obtain ⟨rfl, rfl⟩ := this
        rfl
    refine ⟨(MulOpposite.op γ)⁻¹, ?_⟩
    show (MulOpposite.op γ)⁻¹ • mk 1 0 1 = mk a b c
    rw [← hmk, ← hγ, inv_smul_smul]
  rw [classNumber, Nat.card_eq_one_iff_unique]
  refine ⟨⟨fun x y => Quotient.inductionOn₂ x y fun P P' => Quotient.sound ?_⟩,
    ⟨Quotient.mk _ ⟨_, mk_one_zero_one_mem⟩⟩⟩
  exact MulAction.orbit_eq_iff.1
    ((MulAction.orbit_eq_iff.2 (key _ P.2)).trans (MulAction.orbit_eq_iff.2 (key _ P'.2)).symm)

/-- Characterisation: `gramForm f (x₁, x₂) = ‖x₁ f₁ + x₂ f₂‖²`. -/
theorem gramForm_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : Fin 2 → E) (x : Fin 2 → ℝ) : gramForm f x = ‖x 0 • f 0 + x 1 • f 1‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, gramForm, mk_apply]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
    real_inner_comm (f 0) (f 1)]
  ring

/-- Agreement with Mathlib: `gramForm f` is the form `x ↦ xᵀ G x` of the Gram matrix
`G = Matrix.gram ℝ f`. -/
theorem gramForm_eq_toQuadraticForm'_gram {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (f : Fin 2 → E) :
    gramForm f = (Matrix.gram ℝ f).toQuadraticForm' := by
  refine QuadraticMap.ext fun x => ?_
  rw [gramForm, mk_apply]
  simp only [Fin.isValue, inner_self_eq_norm_sq_to_K, RCLike.ofReal_real_eq_id, id_eq,
    Matrix.toQuadraticForm', LinearMap.BilinMap.toQuadraticMap_apply,
    Matrix.toLinearMap₂'_apply', dotProduct, Matrix.mulVec, Matrix.gram_apply,
    Fin.sum_univ_two, real_inner_comm (f 0) (f 1)]
  ring

/-- Agreement with Mathlib: the `disc(q)` under the root in `packingInvariant`, the Gram
determinant `ac − b²/4 = −Δ/4`, is Mathlib's `QuadraticForm.discr'`. -/
theorem discr'_eq_neg_discr_div_four (q : BinaryQuadraticForm ℝ) :
    QuadraticForm.discr' q = -q.discr / 4 := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℝ, q = mk a b c := ⟨_, _, _, eq_mk q⟩
  obtain ⟨ha, hb, hc⟩ := coeffs_mk a b c
  rw [discr, ha, hb, hc, discrim, QuadraticForm.discr', Matrix.det_fin_two]
  simp only [QuadraticForm.toMatrix', Fin.isValue, LinearMap.toMatrix₂'_apply,
    associated_apply, mk_apply, Pi.add_apply, Pi.single_eq_same, ne_eq, one_ne_zero,
    not_false_eq_true, Pi.single_eq_of_ne, add_zero, mul_zero, mul_one,
    Module.End.smul_def, half_moduleEnd_apply_eq_half_smul, invOf_eq_inv,
    smul_eq_mul, zero_ne_one, zero_mul, zero_add, add_sub_cancel_right,
    add_sub_cancel_left, neg_sub]
  ring

/-- Degenerate: the form of a dependent pair `f₁ = f₂` has discriminant `0` (not definite). -/
theorem discr_gramForm_self {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (v : E) :
    (gramForm ![v, v]).discr = 0 := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (inner ℝ v v) (2 * inner ℝ v v) (inner ℝ v v)
  show (mk (inner ℝ v v) (2 * inner ℝ v v) (inner ℝ v v)).discr = 0
  rw [discr, ha, hb, hc, discrim]
  ring

/-- The minimum of a form over `ℤ² ∖ 0` is `1` when it is attained at `(1, 0)` and bounded below
by `1`. -/
theorem sInf_values_eq_one (q : BinaryQuadraticForm ℝ) (h1 : q ![1, 0] = 1)
    (hge : ∀ x : Fin 2 → ℤ, x ≠ 0 → 1 ≤ q fun i => (x i : ℝ)) :
    sInf ((fun x : Fin 2 → ℤ => q fun i => (x i : ℝ)) '' {x | x ≠ 0}) = 1 := by
  refine IsLeast.csInf_eq ⟨⟨![1, 0], fun h => by simpa using congrFun h 0, ?_⟩, ?_⟩
  · have hx : (fun i => ((![1, 0] : Fin 2 → ℤ) i : ℝ)) = ![1, 0] := by
      funext i; fin_cases i <;> simp
    show (q fun i => ((![1, 0] : Fin 2 → ℤ) i : ℝ)) = 1
    rw [hx, h1]
  · rintro _ ⟨x, hx, rfl⟩; exact hge x hx

/-- The square lattice: `γ(x² + y²) = 1`. -/
theorem packingInvariant_mk_one_zero_one : packingInvariant (mk 1 0 1) = 1 := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℝ) 0 1
  rw [packingInvariant, sInf_values_eq_one _ (by simp), discr, ha, hb, hc, discrim]
  · norm_num
  · intro x hx
    simp only [mk_apply]
    have : (1 : ℤ) ≤ 1 * (x 0 * x 0) + 0 * (x 0 * x 1) + 1 * (x 1 * x 1) :=
      posDef_mk_one_zero_one x hx
    exact_mod_cast this

/-- The hexagonal lattice: `γ(x² + xy + y²) = 2/√3`, Hermite's constant `γ₂`. -/
theorem packingInvariant_mk_one_one_one : packingInvariant (mk 1 1 1) = 2 / √3 := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk (1 : ℝ) 1 1
  rw [packingInvariant, sInf_values_eq_one _ (by simp), discr, ha, hb, hc, discrim]
  · rw [show -((1 : ℝ) ^ 2 - 4 * 1 * 1) / 4 = (√3 / 2) ^ 2 by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num,
      Real.sqrt_sq (by positivity)]
    field_simp
  · intro x hx
    simp only [mk_apply]
    have : (1 : ℤ) ≤ 1 * (x 0 * x 0) + 1 * (x 0 * x 1) + 1 * (x 1 * x 1) :=
      posDef_mk_one_one_one x hx
    exact_mod_cast this

/-- Degenerate: the junk value `0` on the indefinite `x² − y²` (`Δ = 4`, `√(−Δ/4) = 0`). -/
theorem packingInvariant_mk_one_zero_neg_one : packingInvariant (mk (1 : ℝ) 0 (-1)) = 0 := by
  have h : (mk (1 : ℝ) 0 (-1)).discr = 4 := by
    simp only [discr, coeffA, coeffB, coeffC, discrim, mk_apply, QuadraticMap.polar]
    norm_num
  rw [packingInvariant, h, Real.sqrt_eq_zero'.2 (by norm_num), div_zero]

end BinaryQuadraticForm

open scoped UpperHalfPlane

namespace BinaryQuadraticFormBasicFallback

open BinaryQuadraticForm

/-- Test for `packingInvariant` (fallback `0`): on the definite `x² + xy + y²` the guards
hold and the value is `2/√3 ≠ 0`. -/
theorem packingInvariant_mk_one_one_one_ne_fallback :
    packingInvariant (mk 1 1 1) = 2 / √3 ∧ packingInvariant (mk 1 1 1) ≠ 0 := by
  refine ⟨packingInvariant_mk_one_one_one, ?_⟩
  rw [packingInvariant_mk_one_one_one]
  positivity

/-- Test for `upperHalfPlanePoint` (placeholder fallback `UpperHalfPlane.I`): `z_{[1,1,1]}` is
`ρ`, whose real part is `−1/2`, so it is not `I`. -/
theorem upperHalfPlanePoint_mk_one_one_one_ne_fallback (hA : 0 < (mk (1 : ℤ) 1 1).coeffA)
    (hD : (mk (1 : ℤ) 1 1).discr < 0) :
    upperHalfPlanePoint (mk 1 1 1) hA hD = UpperHalfPlane.ρ ∧
      upperHalfPlanePoint (mk 1 1 1) hA hD ≠ UpperHalfPlane.I := by
  refine ⟨upperHalfPlanePoint_mk_one_one_one hA hD, ?_⟩
  rw [upperHalfPlanePoint_mk_one_one_one hA hD]
  intro h
  have := congrArg UpperHalfPlane.re h
  norm_num [UpperHalfPlane.ρ, UpperHalfPlane.I, UpperHalfPlane.re] at this

end BinaryQuadraticFormBasicFallback

namespace BinaryQuadraticForm

/-- Separating object: over `ℤᵒᵈ` (the integers with the order reversed: a commutative ring with
a linear order that is not a strictly ordered ring) the form `x² − y²` has `Δ < 0` in that order
and vanishes at the nonzero vector `(1, 1)`; `IsDefinite`, which asks `IsStrictOrderedRing`, does
not apply to it.
Catalogue: nt-def-binary-quadratic-form-2. -/
theorem discr_neg_vanishes_orderDual :
    (mk (1 : ℤᵒᵈ) 0 (-1)).discr < 0 ∧ mk (1 : ℤᵒᵈ) 0 (-1) ![1, 1] = 0 ∧
      (![1, 1] : Fin 2 → ℤᵒᵈ) ≠ 0 ∧ ¬ IsStrictOrderedRing ℤᵒᵈ := by
  have hD : (mk (1 : ℤᵒᵈ) 0 (-1)).discr = 4 := by
    simp only [discr, coeffA, coeffB, coeffC, discrim, mk_apply, QuadraticMap.polar]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hD]
    exact (by decide : (0 : ℤ) < 4)
  · simp only [mk_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    norm_num
  · intro h
    have h0 := congrFun h 0
    simp only [Matrix.cons_val_zero, Pi.zero_apply, one_ne_zero] at h0
  · intro h
    have h01 : (0 : ℤᵒᵈ) ≤ 1 := h.toZeroLEOneClass.zero_le_one
    exact absurd (show (1 : ℤ) ≤ 0 from h01) (by decide)

/-- Instance over the integers: `x² + xy + y²` (`Δ = −3`) is definite; `ℤ` is a strictly ordered
ring, so `IsDefinite` applies to integral forms.
Catalogue: nt-def-binary-quadratic-form-2. -/
theorem isDefinite_mk_one_one_one_int : (mk (1 : ℤ) 1 1).IsDefinite := by
  rw [IsDefinite, discr_mk_one_one_one]
  decide

/-- A definite form takes no zero value at a nonzero vector: `4a·q(v) = (2ax + by)² − Δy²` over a
strictly ordered commutative ring.
Catalogue: nt-def-binary-quadratic-form-2. -/
theorem isDefinite_apply_ne_zero {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
    (Q : BinaryQuadraticForm R) (v : Fin 2 → R) : Q.IsDefinite → v ≠ 0 → Q v ≠ 0 := by
  intro hQ hv h0
  have hQv : Q v = mk Q.coeffA Q.coeffB Q.coeffC v :=
    congrArg (fun q : BinaryQuadraticForm R => q v) (eq_mk Q)
  rw [hQv, mk_apply] at h0
  rw [IsDefinite, discr, discrim] at hQ
  have key : 4 * Q.coeffA * (Q.coeffA * (v 0 * v 0) + Q.coeffB * (v 0 * v 1) +
      Q.coeffC * (v 1 * v 1)) = (2 * Q.coeffA * v 0 + Q.coeffB * v 1) ^ 2 +
      (4 * Q.coeffA * Q.coeffC - Q.coeffB ^ 2) * (v 1 * v 1) := by ring
  rw [h0, mul_zero] at key
  have hy : v 1 = 0 := by
    by_contra hy
    have hpos : 0 < (4 * Q.coeffA * Q.coeffC - Q.coeffB ^ 2) * (v 1 * v 1) :=
      mul_pos (by linarith) (mul_self_pos.2 hy)
    nlinarith [sq_nonneg (2 * Q.coeffA * v 0 + Q.coeffB * v 1)]
  have ha : Q.coeffA ≠ 0 := by
    intro ha
    rw [ha] at hQ
    nlinarith [sq_nonneg Q.coeffB]
  rw [hy] at h0
  have hx : v 0 = 0 := by
    have h1 : Q.coeffA * (v 0 * v 0) = 0 := by linear_combination h0
    rcases mul_eq_zero.1 h1 with h2 | h2
    · exact absurd h2 ha
    · exact mul_self_eq_zero.1 h2
  refine hv (funext fun i => ?_)
  fin_cases i
  · exact hx
  · exact hy

end BinaryQuadraticForm
