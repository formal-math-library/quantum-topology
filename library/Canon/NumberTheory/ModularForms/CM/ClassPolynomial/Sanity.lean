import Canon.NumberTheory.ModularForms.CM.ClassPolynomial
import Canon.NumberTheory.ModularForms.CM.Basic.Sanity

open Complex Matrix QuadraticMap ModularGroup BinaryQuadraticForm Polynomial
open scoped UpperHalfPlane MatrixGroups Real ModularForm

noncomputable section

private theorem aux_coeffs_mk (a b c : ℤ) :
    (mk a b c).coeffA = a ∧ (mk a b c).coeffB = b ∧ (mk a b c).coeffC = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeffA, coeffB, coeffC, polar]
  ring

private theorem aux_eq_mk (Q : BinaryQuadraticForm ℤ) : Q = mk Q.coeffA Q.coeffB Q.coeffC := by
  refine QuadraticMap.ext fun v => ?_
  have hv : v = v 0 • ![1, 0] + v 1 • ![0, 1] := by
    ext i; fin_cases i <;> simp
  have hadd : ∀ x y : Fin 2 → ℤ, Q (x + y) = Q x + Q y + polar Q x y := fun x y => by
    simp only [polar]; abel
  conv_lhs => rw [hv]
  rw [hadd, QuadraticMap.map_smul, QuadraticMap.map_smul, polar_smul_left, polar_smul_right,
    mk_apply]
  simp only [coeffA, coeffB, coeffC, smul_eq_mul]
  ring

private theorem aux_ne_zero_or_ne_zero {v : Fin 2 → ℤ} (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])

private theorem aux_pos_of_posDef_mk {a b c : ℤ} (h : QuadraticMap.PosDef (mk a b c)) : 0 < a := by
  have := h ![1, 0] fun h0 => by simpa using congrFun h0 0
  simpa using this

private theorem aux_posDef_101 : QuadraticMap.PosDef (mk (1 : ℤ) 0 1) := by
  intro v hv
  simp only [mk_apply]
  rcases aux_ne_zero_or_ne_zero hv with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0)]

private theorem aux_discr_101 : (mk (1 : ℤ) 0 1).discr = -4 := by
  obtain ⟨ha, hb, hc⟩ := aux_coeffs_mk (1 : ℤ) 0 1
  rw [BinaryQuadraticForm.discr, ha, hb, hc]; norm_num [discrim]

private theorem aux_smul_S (a b c : ℤ) : MulOpposite.op S • mk a b c = mk c (-b) a := by
  refine QuadraticMap.ext fun v => ?_
  rw [op_smul_apply, coe_S]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private theorem aux_smul_T_zpow (k a b c : ℤ) :
    MulOpposite.op (T ^ k) • mk a b c = mk a (b + 2 * k * a) (a * k ^ 2 + b * k + c) := by
  refine QuadraticMap.ext fun v => ?_
  rw [op_smul_apply, coe_T_zpow]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private theorem aux_posDef_smul {Q : BinaryQuadraticForm ℤ} (hQ : QuadraticMap.PosDef Q)
    (γ : SL(2, ℤ)) : QuadraticMap.PosDef (MulOpposite.op γ • Q) := by
  intro v hv
  rw [op_smul_apply]
  refine hQ _ fun h => hv ?_
  have := congrArg (Matrix.mulVec ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this

private theorem aux_exists_reduced (n : ℕ) : ∀ a b c : ℤ, a ≤ n → 0 < a →
    QuadraticMap.PosDef (mk a b c) → ∃ (γ : SL(2, ℤ)) (a' b' c' : ℤ),
      MulOpposite.op γ • mk a b c = mk a' b' c' ∧ |b'| ≤ a' ∧ a' ≤ c' ∧
        discrim a' b' c' = discrim a b c := by
  induction n with
  | zero => intro a b c hn ha; omega
  | succ n ih =>
    intro a b c hn ha hpos
    have h1 := Int.emod_add_mul_ediv (b + a) (2 * a)
    have h2 := Int.emod_nonneg (b + a) (show 2 * a ≠ 0 by omega)
    have h3 := Int.emod_lt_of_pos (b + a) (show 0 < 2 * a by omega)
    generalize (b + a) / (2 * a) = q at h1
    generalize (b + a) % (2 * a) = r at h1 h2 h3
    have hT := aux_smul_T_zpow (-q) a b c
    have hb : |b + 2 * -q * a| ≤ a := by
      rw [abs_le]; constructor <;> nlinarith
    by_cases hac : a ≤ a * (-q) ^ 2 + b * -q + c
    · exact ⟨T ^ (-q), a, _, _, hT, hb, hac, by unfold discrim; ring⟩
    · push Not at hac
      have hpos₂ := aux_posDef_smul (aux_posDef_smul hpos (T ^ (-q))) S
      rw [hT, aux_smul_S] at hpos₂
      have hc₁ := aux_pos_of_posDef_mk hpos₂
      obtain ⟨δ, a', b', c', hδ, h1', h2', h3'⟩ :=
        ih _ _ _ (by push_cast at hn; linarith) hc₁ hpos₂
      refine ⟨T ^ (-q) * S * δ, a', b', c', ?_, h1', h2', ?_⟩
      · rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, hT, aux_smul_S, hδ]
      · rw [h3']; unfold discrim; ring

private theorem aux_orbit_neg_four {P : BinaryQuadraticForm ℤ} (hD : P.discr = -4)
    (hpos : QuadraticMap.PosDef P) : P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk 1 0 1) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℤ, P = mk a b c := ⟨_, _, _, aux_eq_mk P⟩
  obtain ⟨ha, hb, hc⟩ := aux_coeffs_mk a b c
  rw [BinaryQuadraticForm.discr, ha, hb, hc] at hD
  obtain ⟨γ, a', b', c', hγ, hb', hac', hd'⟩ :=
    aux_exists_reduced a.toNat a b c (by omega) (aux_pos_of_posDef_mk hpos) hpos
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

private theorem aux_discr_11c (c : ℤ) : (mk (1 : ℤ) 1 c).discr = 1 - 4 * c := by
  obtain ⟨ha, hb, hc⟩ := aux_coeffs_mk (1 : ℤ) 1 c
  rw [BinaryQuadraticForm.discr, ha, hb, hc, discrim]; ring

private theorem aux_posDef_11c {c : ℤ} (hc : 1 ≤ c) : QuadraticMap.PosDef (mk (1 : ℤ) 1 c) := by
  intro v hv
  simp only [mk_apply]
  rcases aux_ne_zero_or_ne_zero hv with h | h
  · nlinarith [mul_self_pos.2 h, sq_nonneg (2 * v 0 + v 1), sq_nonneg (v 1),
      mul_nonneg (sub_nonneg.2 hc) (sq_nonneg (v 1))]
  · nlinarith [mul_self_pos.2 h, sq_nonneg (2 * v 0 + v 1),
      mul_nonneg (sub_nonneg.2 hc) (sq_nonneg (v 1))]

private theorem aux_orbit_11c {P : BinaryQuadraticForm ℤ} {c : ℤ} (hc : c = 1 ∨ c = 2)
    (hD : P.discr = 1 - 4 * c) (hpos : QuadraticMap.PosDef P) :
    P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk 1 1 c) := by
  obtain ⟨a, b, c₀, rfl⟩ : ∃ a b c : ℤ, P = mk a b c := ⟨_, _, _, aux_eq_mk P⟩
  obtain ⟨ha, hb, hc₀⟩ := aux_coeffs_mk a b c₀
  rw [BinaryQuadraticForm.discr, ha, hb, hc₀] at hD
  obtain ⟨γ, a', b', c', hγ, hb', hac', hd'⟩ :=
    aux_exists_reduced a.toNat a b c₀ (by omega) (aux_pos_of_posDef_mk hpos) hpos
  rw [hD, discrim] at hd'
  have hd2 : b' * b' - 4 * a' * c' = 1 - 4 * c := by rw [← hd']; ring
  obtain ⟨hb1, hb2⟩ := abs_le.1 hb'
  have ha0 : 0 ≤ a' := by omega
  have ha1 : a' ≤ 1 := by
    rcases hc with rfl | rfl <;>
    nlinarith [mul_nonneg ha0 (sub_nonneg.2 hac'),
      mul_nonneg (by omega : (0 : ℤ) ≤ a' - b') (by omega : (0 : ℤ) ≤ a' + b')]
  have hred : mk a' b' c' = mk 1 1 c ∨ mk a' b' c' = mk 1 (-1) c := by
    interval_cases a'
    · have : b' = 0 := by omega
      subst this; omega
    · have : (b' = 1 ∨ b' = -1) ∧ c' = c := by interval_cases b' <;> omega
      obtain ⟨rfl | rfl, rfl⟩ := this
      · exact Or.inl rfl
      · exact Or.inr rfl
  have h1 : mk a b c₀ ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk a' b' c') :=
    MulAction.mem_orbit_iff.2 ⟨(MulOpposite.op γ)⁻¹, by rw [← hγ, inv_smul_smul]⟩
  have h2 : mk a' b' c' ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk 1 1 c) := by
    rcases hred with h | h
    · rw [h]; exact MulAction.mem_orbit_self _
    · rw [h]
      refine MulAction.mem_orbit_iff.2 ⟨(MulOpposite.op (T ^ (1 : ℤ)))⁻¹, ?_⟩
      rw [inv_smul_eq_iff, aux_smul_T_zpow]
      congr 1; ring
  exact MulAction.orbit_eq_iff.1 ((MulAction.orbit_eq_iff.2 h1).trans (MulAction.orbit_eq_iff.2 h2))

private theorem aux_discr_mod (Q : BinaryQuadraticForm ℤ) : Q.discr % 4 = 0 ∨ Q.discr % 4 = 1 := by
  rw [BinaryQuadraticForm.discr, discrim]
  rcases Int.even_or_odd Q.coeffB with ⟨k, hk⟩ | ⟨k, hk⟩ <;> rw [hk]
  · left
    rw [show (k + k) ^ 2 - 4 * Q.coeffA * Q.coeffC = 4 * (k ^ 2 - Q.coeffA * Q.coeffC) by ring]
    generalize k ^ 2 - Q.coeffA * Q.coeffC = m
    omega
  · right
    rw [show (2 * k + 1) ^ 2 - 4 * Q.coeffA * Q.coeffC =
      4 * (k ^ 2 + k - Q.coeffA * Q.coeffC) + 1 by ring]
    generalize k ^ 2 + k - Q.coeffA * Q.coeffC = m
    omega

private theorem aux_mem_101 : mk (1 : ℤ) 0 1 ∈ primitivePosDefForms (-4) := by
  obtain ⟨ha, hb, hc⟩ := aux_coeffs_mk (1 : ℤ) 0 1
  exact ⟨aux_discr_101, aux_posDef_101, by rw [BinaryQuadraticForm.IsPrimitive, ha, hb, hc]; decide⟩

private theorem aux_mem_111 : mk (1 : ℤ) 1 1 ∈ primitivePosDefForms (-3) := by
  obtain ⟨ha, hb, hc⟩ := aux_coeffs_mk (1 : ℤ) 1 1
  exact ⟨by rw [aux_discr_11c]; norm_num, aux_posDef_11c le_rfl,
    by rw [BinaryQuadraticForm.IsPrimitive, ha, hb, hc]; decide⟩

/-- The root of `Q(X, 1)` in `ℍ` is unique. -/
private theorem aux_eq_zQ (Q : BinaryQuadraticForm ℤ) (hA : 0 < Q.coeffA) (hD : Q.discr < 0)
    (w : ℍ) (hw : (Q.coeffA : ℂ) * (w : ℂ) ^ 2 + Q.coeffB * w + Q.coeffC = 0) :
    w = upperHalfPlanePoint Q hA hD := by
  have hA' : (0 : ℝ) < Q.coeffA := by exact_mod_cast hA
  have hD0 : (0 : ℝ) < -(Q.discr : ℝ) := by
    have : (Q.discr : ℝ) < 0 := by exact_mod_cast hD
    linarith
  have hD' : (Q.discr : ℝ) = (Q.coeffB : ℝ) ^ 2 - 4 * Q.coeffA * Q.coeffC := by
    rw [BinaryQuadraticForm.discr, discrim]; push_cast; ring
  set x : ℝ := -Q.coeffB / (2 * Q.coeffA) with hxdef
  set y : ℝ := Real.sqrt (-Q.discr) / (2 * Q.coeffA) with hydef
  have hx : 2 * (Q.coeffA : ℝ) * x = -Q.coeffB := by rw [hxdef]; field_simp
  have hy : 4 * (Q.coeffA : ℝ) ^ 2 * y ^ 2 = 4 * Q.coeffA * Q.coeffC - Q.coeffB ^ 2 := by
    rw [hydef, div_pow, Real.sq_sqrt hD0.le, hD']; field_simp; ring
  have hxC : 2 * (Q.coeffA : ℂ) * (x : ℂ) = -Q.coeffB := by exact_mod_cast hx
  have hyC : 4 * (Q.coeffA : ℂ) ^ 2 * (y : ℂ) ^ 2 = 4 * Q.coeffA * Q.coeffC - Q.coeffB ^ 2 := by
    exact_mod_cast hy
  have key :
      (4 * (Q.coeffA : ℂ) ^ 2) * (((w : ℂ) - (x + y * I)) * ((w : ℂ) - (x - y * I))) = 0 := by
    linear_combination (4 * (Q.coeffA : ℂ)) * hw +
      (-4 * (Q.coeffA : ℂ) * w + 2 * Q.coeffA * x - Q.coeffB) * hxC + hyC -
      4 * (Q.coeffA : ℂ) ^ 2 * (y : ℂ) ^ 2 * Complex.I_sq
  have hA0 : (4 * (Q.coeffA : ℂ) ^ 2) ≠ 0 := by
    have : (Q.coeffA : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
    exact mul_ne_zero (by norm_num) (pow_ne_zero 2 this)
  rcases mul_eq_zero.1 ((mul_eq_zero.1 key).resolve_left hA0) with h | h
  · apply UpperHalfPlane.ext
    rw [sub_eq_zero.1 h]; rfl
  · exfalso
    have him := congrArg Complex.im (sub_eq_zero.1 h)
    have hy0 : 0 < y := div_pos (Real.sqrt_pos.2 hD0) (by linarith)
    simp at him
    linarith [w.im_pos]

private theorem aux_smul_mk (γ : SL(2, ℤ)) (a b c : ℤ) :
    MulOpposite.op γ • mk a b c = mk (a * γ 0 0 ^ 2 + b * γ 0 0 * γ 1 0 + c * γ 1 0 ^ 2)
      (2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) + 2 * c * γ 1 0 * γ 1 1)
      (a * γ 0 1 ^ 2 + b * γ 0 1 * γ 1 1 + c * γ 1 1 ^ 2) := by
  refine QuadraticMap.ext fun v => ?_
  rw [op_smul_apply]
  simp
  ring

/-- `z_{Q ∘ γ} = γ⁻¹ z_Q` for `Q = [a, b, c]` with root `z₀`. -/
private theorem aux_zQ_smul (γ : SL(2, ℤ)) (a b c : ℤ) (z₀ : ℍ)
    (h₀ : (a : ℂ) * (z₀ : ℂ) ^ 2 + b * z₀ + c = 0)
    (hA : 0 < (MulOpposite.op γ • mk a b c).coeffA)
    (hD : (MulOpposite.op γ • mk a b c).discr < 0) :
    upperHalfPlanePoint _ hA hD = γ⁻¹ • z₀ := by
  refine (aux_eq_zQ _ hA hD _ ?_).symm
  have hc := UpperHalfPlane.coe_specialLinearGroup_apply γ (γ⁻¹ • z₀)
  rw [smul_inv_smul] at hc
  simp only [algebraMap_int_eq, eq_intCast, Complex.ofReal_intCast] at hc
  have hd : ((γ 1 0 : ℂ) * ↑(γ⁻¹ • z₀) + γ 1 1) ≠ 0 := by
    have := UpperHalfPlane.denom_ne_zero γ (γ⁻¹ • z₀)
    rwa [ModularGroup.denom_apply] at this
  rw [eq_div_iff hd] at hc
  obtain ⟨hA', hB', hC'⟩ := aux_coeffs_mk (a * γ 0 0 ^ 2 + b * γ 0 0 * γ 1 0 + c * γ 1 0 ^ 2)
    (2 * a * γ 0 0 * γ 0 1 + b * (γ 0 0 * γ 1 1 + γ 0 1 * γ 1 0) + 2 * c * γ 1 0 * γ 1 1)
    (a * γ 0 1 ^ 2 + b * γ 0 1 * γ 1 1 + c * γ 1 1 ^ 2)
  rw [aux_smul_mk, hA', hB', hC']
  push_cast
  linear_combination (-(a : ℂ) * ((γ 0 0 : ℂ) * ↑(γ⁻¹ • z₀) + γ 0 1 +
    z₀ * ((γ 1 0 : ℂ) * ↑(γ⁻¹ • z₀) + γ 1 1)) - b * ((γ 1 0 : ℂ) * ↑(γ⁻¹ • z₀) + γ 1 1)) * hc +
    ((γ 1 0 : ℂ) * ↑(γ⁻¹ • z₀) + γ 1 1) ^ 2 * h₀

private lemma aux_slash {F : Type*} [FunLike F ℍ ℂ] {k : ℤ} [SlashInvariantFormClass F 𝒮ℒ k]
    (f : F) (γ : SL(2, ℤ)) (z : ℍ) : f (γ • z) * UpperHalfPlane.denom γ z ^ (-k) = f z := by
  have h := congr_fun (SlashInvariantForm.slash_action_eqn f (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩) z
  rwa [← ModularForm.SL_slash, ModularForm.SL_slash_apply] at h

private theorem aux_j_inv (γ : SL(2, ℤ)) (z : ℍ) :
    ModularForm.jInvariant (γ • z) = ModularForm.jInvariant z := by
  have h4 := aux_slash ModularForm.E₄ γ z
  have h12 : ModularForm.discriminant (γ • z) * UpperHalfPlane.denom γ z ^ (-12 : ℤ) =
      ModularForm.discriminant z := aux_slash CuspForm.discriminant γ z
  have hd : UpperHalfPlane.denom γ z ≠ 0 := UpperHalfPlane.denom_ne_zero _ _
  have hd3 : (UpperHalfPlane.denom γ z ^ (-4 : ℤ)) ^ 3 = UpperHalfPlane.denom γ z ^ (-12 : ℤ) := by
    rw [← zpow_natCast, ← _root_.zpow_mul]; norm_num
  rw [ModularForm.jInvariant, ModularForm.jInvariant, ← h4, ← h12, mul_pow, hd3]
  exact (mul_div_mul_right _ _ (zpow_ne_zero _ hd)).symm

private theorem aux_j0_inv (γ : SL(2, ℤ)) (z : ℍ) :
    ModularForm.normalizedHauptmodul (γ • z) = ModularForm.normalizedHauptmodul z := by
  rw [ModularForm.normalizedHauptmodul, ModularForm.normalizedHauptmodul, aux_j_inv]

private theorem aux_evalAtRoot_of_orbit (f : ℍ → ℂ) (hf : ∀ (γ : SL(2, ℤ)) z, f (γ • z) = f z)
    {a b c : ℤ} {z₀ : ℍ} (h₀ : (a : ℂ) * (z₀ : ℂ) ^ 2 + b * z₀ + c = 0)
    {P : BinaryQuadraticForm ℤ} (hP : P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk a b c))
    (hpos : QuadraticMap.PosDef P) (hD : P.discr < 0) : evalAtRoot f P = f z₀ := by
  obtain ⟨g, rfl⟩ := hP
  have hA : 0 < (g • mk a b c).coeffA := hpos ![1, 0] fun h => by simpa using congrFun h 0
  rw [evalAtRoot, dif_pos ⟨hA, hD⟩]
  exact (congrArg f (aux_zQ_smul g.unop a b c z₀ h₀ hA hD)).trans (hf _ _)

private theorem aux_I_root :
    ((1 : ℤ) : ℂ) * ((UpperHalfPlane.I : ℍ) : ℂ) ^ 2 + ((0 : ℤ) : ℂ) * UpperHalfPlane.I +
      ((1 : ℤ) : ℂ) = 0 := by
  rw [UpperHalfPlane.coe_I]; push_cast; rw [Complex.I_sq]; ring

private theorem aux_ρ_root :
    ((1 : ℤ) : ℂ) * ((UpperHalfPlane.ρ : ℍ) : ℂ) ^ 2 + ((1 : ℤ) : ℂ) * UpperHalfPlane.ρ +
      ((1 : ℤ) : ℂ) = 0 := by
  push_cast; linear_combination UpperHalfPlane.ρ_sq

private theorem aux_value_neg_four (f : ℍ → ℂ) (hf : ∀ (γ : SL(2, ℤ)) z, f (γ • z) = f z)
    {P : BinaryQuadraticForm ℤ} (hD : P.discr = -4) (hpos : QuadraticMap.PosDef P) :
    evalAtRoot f P = f UpperHalfPlane.I :=
  aux_evalAtRoot_of_orbit f hf aux_I_root (aux_orbit_neg_four hD hpos) hpos (by rw [hD]; norm_num)

private theorem aux_value_neg_three (f : ℍ → ℂ) (hf : ∀ (γ : SL(2, ℤ)) z, f (γ • z) = f z)
    {P : BinaryQuadraticForm ℤ} (hD : P.discr = -3) (hpos : QuadraticMap.PosDef P) :
    evalAtRoot f P = f UpperHalfPlane.ρ :=
  aux_evalAtRoot_of_orbit f hf aux_ρ_root
    (aux_orbit_11c (c := 1) (Or.inl rfl) (by rw [hD]; norm_num) hpos) hpos (by rw [hD]; norm_num)

private theorem aux_class_eq {p : BinaryQuadraticForm ℤ → Prop} {Q₀ : BinaryQuadraticForm ℤ}
    (h₀ : p Q₀) (h : ∀ P, p P → P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ Q₀)
    (c : Quotient ((MulAction.orbitRel (SL(2, ℤ))ᵐᵒᵖ (BinaryQuadraticForm ℤ)).comap
      ((↑) : {Q // p Q} → BinaryQuadraticForm ℤ))) : c = Quotient.mk _ ⟨Q₀, h₀⟩ :=
  Quotient.inductionOn c fun P => Quotient.sound (h P.1 P.2)

private abbrev PosDefClass (D : ℤ) : Type :=
  Quotient ((MulAction.orbitRel (SL(2, ℤ))ᵐᵒᵖ (BinaryQuadraticForm ℤ)).comap
    ((↑) : {Q : BinaryQuadraticForm ℤ // Q.discr = D ∧ QuadraticMap.PosDef Q} →
      BinaryQuadraticForm ℤ))

private theorem aux_all_four (c : PrimitiveClass (-4)) : c = Quotient.mk _ ⟨_, aux_mem_101⟩ :=
  aux_class_eq (p := (· ∈ primitivePosDefForms (-4))) aux_mem_101
    (fun _ hP => aux_orbit_neg_four hP.1 hP.2.1) c

private theorem aux_all_three (c : PrimitiveClass (-3)) : c = Quotient.mk _ ⟨_, aux_mem_111⟩ :=
  aux_class_eq (p := (· ∈ primitivePosDefForms (-3))) aux_mem_111
    (fun _ hP => aux_orbit_11c (c := 1) (Or.inl rfl) (by rw [hP.1]; norm_num) hP.2.1) c

private theorem aux_finprod_const {α M : Type*} [CommMonoid M] {f : α → M} {m : M} (a : α)
    (hα : ∀ c : α, c = a) (hf : ∀ c, f c = m) : ∏ᶠ c, f c = m := by
  rw [finprod_eq_single f a fun c hc => absurd (hα c) hc, hf]

private theorem aux_finsum_const {α M : Type*} [AddCommMonoid M] {f : α → M} {m : M} (a : α)
    (hα : ∀ c : α, c = a) (hf : ∀ c, f c = m) : ∑ᶠ c, f c = m := by
  rw [finsum_eq_single f a fun c hc => absurd (hα c) hc, hf]

private theorem aux_isEmpty_neg_one : IsEmpty (PrimitiveClass (-1)) :=
  ⟨fun c => by
    obtain ⟨P, -⟩ := Quotient.exists_rep c
    have h := aux_discr_mod P.1
    rw [P.2.1] at h
    omega⟩

/-- `z_{[1, 1, 1]} = ρ`: `evalAtRoot` evaluates at the root `(−B + √D)/2A` in `ℍ`. -/
theorem BinaryQuadraticForm.evalAtRoot_mk_one_one_one (f : ℍ → ℂ) :
    evalAtRoot f (mk 1 1 1) = f UpperHalfPlane.ρ := by
  obtain ⟨ha, hb, hc⟩ := aux_coeffs_mk (1 : ℤ) 1 1
  have hA : 0 < (mk (1 : ℤ) 1 1).coeffA := by rw [ha]; norm_num
  have hD : (mk (1 : ℤ) 1 1).discr < 0 := by rw [aux_discr_11c]; norm_num
  rw [evalAtRoot, dif_pos ⟨hA, hD⟩, ← aux_eq_zQ _ hA hD UpperHalfPlane.ρ
    (by rw [ha, hb, hc]; exact aux_ρ_root)]

/-- `H_{−4}(X) = X − 1728` (one class, `z = i`, `j(i) = 1728`). -/
theorem BinaryQuadraticForm.hilbertClassPolynomial_neg_four :
    hilbertClassPolynomial (-4) = X - C 1728 := by
  rw [hilbertClassPolynomial]
  exact aux_finprod_const _ aux_all_four fun c => by
    rw [aux_value_neg_four _ aux_j_inv c.out.2.1 c.out.2.2.1, ModularForm.jInvariant_I]

/-- `H_{−3}(X) = X` (one class, `z = ρ`, `j(ρ) = 0`). -/
theorem BinaryQuadraticForm.hilbertClassPolynomial_neg_three : hilbertClassPolynomial (-3) = X := by
  rw [hilbertClassPolynomial]
  exact aux_finprod_const _ aux_all_three fun c => by
    rw [aux_value_neg_three _ aux_j_inv c.out.2.1 c.out.2.2.1, ModularForm.jInvariant_ρ, map_zero,
      sub_zero]

/-- Degenerate: `H_{−1} = 1` (`−1` is not a discriminant, `Q_{−1} = ∅`). -/
theorem BinaryQuadraticForm.hilbertClassPolynomial_neg_one : hilbertClassPolynomial (-1) = 1 := by
  have := aux_isEmpty_neg_one
  rw [hilbertClassPolynomial, finprod_of_isEmpty]

/-- Characterisation: `deg H_D = h(D)` for every `D`. -/
theorem BinaryQuadraticForm.natDegree_hilbertClassPolynomial (D : ℤ) :
    (hilbertClassPolynomial D).natDegree = classNumber D := by
  rw [hilbertClassPolynomial, classNumber]
  rcases finite_or_infinite (PrimitiveClass D) with h | h
  · have := Fintype.ofFinite (PrimitiveClass D)
    rw [finprod_eq_prod_of_fintype, natDegree_prod_of_monic _ _ fun c _ => monic_X_sub_C _,
      Nat.card_eq_fintype_card]
    simp
  · rw [finprod_of_infinite_mulSupport, Nat.card_eq_zero_of_infinite, natDegree_one]
    exact Set.infinite_univ.mono fun c _ =>
      Function.mem_mulSupport.2 fun h1 => by simpa using congrArg natDegree h1

/-- `H*_{−4} = H_{−4}^{2/w(−4)} H_{−1}^{…} = (X − 1728)^{1/2}`. -/
theorem BinaryQuadraticForm.modifiedClassPolynomial_neg_four :
    modifiedClassPolynomial (-4) = Finsupp.single 1728 (1 / 2) := by
  have hS : (Finset.Icc 1 (Int.natAbs (-4))).filter (fun r : ℕ ↦ (r : ℤ) ^ 2 ∣ -4) = {1, 2} := by
    decide
  rw [modifiedClassPolynomial, hS, Finset.sum_pair (by norm_num),
    show (-4 : ℤ) / ((1 : ℕ) : ℤ) ^ 2 = -4 by norm_num,
    show (-4 : ℤ) / ((2 : ℕ) : ℤ) ^ 2 = -1 by norm_num, hilbertClassPolynomial_neg_four,
    hilbertClassPolynomial_neg_one, roots_X_sub_C, roots_one,
    Complex.quadraticOrder.unitCount_neg_four]
  simp [Multiset.toFinsupp_singleton, Finsupp.smul_single]
  norm_num

/-- `H*_{−3} = H_{−3}^{2/w(−3)} = X^{1/3}`. -/
theorem BinaryQuadraticForm.modifiedClassPolynomial_neg_three :
    modifiedClassPolynomial (-3) = Finsupp.single 0 (1 / 3) := by
  have hS : (Finset.Icc 1 (Int.natAbs (-3))).filter (fun r : ℕ ↦ (r : ℤ) ^ 2 ∣ -3) = {1} := by
    decide
  rw [modifiedClassPolynomial, hS, Finset.sum_singleton,
    show (-3 : ℤ) / ((1 : ℕ) : ℤ) ^ 2 = -3 by norm_num, hilbertClassPolynomial_neg_three, roots_X,
    Complex.quadraticOrder.unitCount_neg_three]
  simp [Multiset.toFinsupp_singleton, Finsupp.smul_single]
  norm_num

/-- Degenerate: `H*_{−1} = 1`, the zero exponent function (`−1` is not a discriminant). -/
theorem BinaryQuadraticForm.modifiedClassPolynomial_neg_one : modifiedClassPolynomial (-1) = 0 := by
  have hS : (Finset.Icc 1 (Int.natAbs (-1))).filter (fun r : ℕ ↦ (r : ℤ) ^ 2 ∣ -1) = {1} := by
    decide
  rw [modifiedClassPolynomial, hS, Finset.sum_singleton,
    show (-1 : ℤ) / ((1 : ℕ) : ℤ) ^ 2 = -1 by norm_num, hilbertClassPolynomial_neg_one, roots_one]
  simp

/-- `J(−4, −3) = j(i) − j(ρ) = 1728`. -/
theorem BinaryQuadraticForm.singularModuliDiffNorm_neg_four_neg_three :
    singularModuliDiffNorm (-4) (-3) = 1728 := by
  rw [singularModuliDiffNorm]
  refine aux_finprod_const (Quotient.mk _ ⟨_, aux_mem_101⟩, Quotient.mk _ ⟨_, aux_mem_111⟩)
    (fun c => Prod.ext (aux_all_four c.1) (aux_all_three c.2)) fun c => ?_
  rw [aux_value_neg_four _ aux_j_inv c.1.out.2.1 c.1.out.2.2.1,
    aux_value_neg_three _ aux_j_inv c.2.out.2.1 c.2.out.2.2.1, ModularForm.jInvariant_I,
    ModularForm.jInvariant_ρ, sub_zero]

/-- `J(−3, −4) = j(ρ) − j(i) = −1728` (the order of `D₁, D₂` fixes the sign). -/
theorem BinaryQuadraticForm.singularModuliDiffNorm_neg_three_neg_four :
    singularModuliDiffNorm (-3) (-4) = -1728 := by
  rw [singularModuliDiffNorm]
  refine aux_finprod_const (Quotient.mk _ ⟨_, aux_mem_111⟩, Quotient.mk _ ⟨_, aux_mem_101⟩)
    (fun c => Prod.ext (aux_all_three c.1) (aux_all_four c.2)) fun c => ?_
  rw [aux_value_neg_three _ aux_j_inv c.1.out.2.1 c.1.out.2.2.1,
    aux_value_neg_four _ aux_j_inv c.2.out.2.1 c.2.out.2.2.1, ModularForm.jInvariant_I,
    ModularForm.jInvariant_ρ, zero_sub]

/-- Degenerate: `J(−4, −4) = j(i) − j(i) = 0` (`D₁ = D₂` a negative discriminant). -/
theorem BinaryQuadraticForm.singularModuliDiffNorm_neg_four_neg_four :
    singularModuliDiffNorm (-4) (-4) = 0 := by
  rw [singularModuliDiffNorm]
  refine aux_finprod_const (Quotient.mk _ ⟨_, aux_mem_101⟩, Quotient.mk _ ⟨_, aux_mem_101⟩)
    (fun c => Prod.ext (aux_all_four c.1) (aux_all_four c.2)) fun c => ?_
  rw [aux_value_neg_four _ aux_j_inv c.1.out.2.1 c.1.out.2.2.1,
    aux_value_neg_four _ aux_j_inv c.2.out.2.1 c.2.out.2.2.1, sub_self]

/-- Degenerate: `J(−1, −4) = 1` (empty product, `Q_{−1} = ∅`). -/
theorem BinaryQuadraticForm.singularModuliDiffNorm_neg_one_neg_four :
    singularModuliDiffNorm (-1) (-4) = 1 := by
  have := aux_isEmpty_neg_one
  rw [singularModuliDiffNorm, finprod_of_isEmpty]

/-- `T(−4) = j₀(i) = 1728 − 744 = 984`. -/
theorem BinaryQuadraticForm.singularModuliTrace_neg_four : singularModuliTrace (-4) = 984 := by
  rw [singularModuliTrace]
  exact aux_finsum_const _ aux_all_four fun c => by
    rw [aux_value_neg_four _ aux_j0_inv c.out.2.1 c.out.2.2.1, ModularForm.normalizedHauptmodul_I]

/-- `T(−3) = j₀(ρ) = −744`. -/
theorem BinaryQuadraticForm.singularModuliTrace_neg_three : singularModuliTrace (-3) = -744 := by
  rw [singularModuliTrace]
  exact aux_finsum_const _ aux_all_three fun c => by
    rw [aux_value_neg_three _ aux_j0_inv c.out.2.1 c.out.2.2.1, ModularForm.normalizedHauptmodul_ρ]

/-- Degenerate: `T(−1) = 0` (empty sum). -/
theorem BinaryQuadraticForm.singularModuliTrace_neg_one : singularModuliTrace (-1) = 0 := by
  have := aux_isEmpty_neg_one
  rw [singularModuliTrace, finsum_of_isEmpty]

/-- `T*(−4) = j₀(i)/2 = 492` (`i` counted with weight `1/2`). -/
theorem BinaryQuadraticForm.modifiedSingularModuliTrace_neg_four :
    modifiedSingularModuliTrace (-4) = 492 := by
  have h₀ : (mk (1 : ℤ) 0 1).discr = -4 ∧ QuadraticMap.PosDef (mk (1 : ℤ) 0 1) :=
    ⟨aux_discr_101, aux_posDef_101⟩
  have hall : ∀ c : PosDefClass (-4), c = Quotient.mk _ ⟨_, h₀⟩ := fun c =>
    aux_class_eq (p := fun Q => Q.discr = -4 ∧ QuadraticMap.PosDef Q) h₀
      (fun _ hP => aux_orbit_neg_four hP.1 hP.2) c
  have hv : ∀ c : PosDefClass (-4),
      evalAtRoot ModularForm.normalizedHauptmodul (c.out : BinaryQuadraticForm ℤ) = 984 :=
    fun c => by
      rw [aux_value_neg_four _ aux_j0_inv c.out.2.1 c.out.2.2, ModularForm.normalizedHauptmodul_I]
  have hh := hurwitzClassNumber_neg_four
  rw [hurwitzClassNumber, finsum_eq_single _ _ fun c hc => absurd (hall c) hc] at hh
  rw [modifiedSingularModuliTrace, finsum_eq_single _ _ fun c hc => absurd (hall c) hc, hh, hv]
  norm_num

/-- `T*(−3) = j₀(ρ)/3 = −248` (`ρ` counted with weight `1/3`). -/
theorem BinaryQuadraticForm.modifiedSingularModuliTrace_neg_three :
    modifiedSingularModuliTrace (-3) = -248 := by
  have h₀ : (mk (1 : ℤ) 1 1).discr = -3 ∧ QuadraticMap.PosDef (mk (1 : ℤ) 1 1) :=
    ⟨by rw [aux_discr_11c]; norm_num, aux_posDef_11c le_rfl⟩
  have hall : ∀ c : PosDefClass (-3), c = Quotient.mk _ ⟨_, h₀⟩ := fun c =>
    aux_class_eq (p := fun Q => Q.discr = -3 ∧ QuadraticMap.PosDef Q) h₀
      (fun _ hP => aux_orbit_11c (c := 1) (Or.inl rfl) (by rw [hP.1]; norm_num) hP.2) c
  have hv : ∀ c : PosDefClass (-3),
      evalAtRoot ModularForm.normalizedHauptmodul (c.out : BinaryQuadraticForm ℤ) = -744 :=
    fun c => by
      rw [aux_value_neg_three _ aux_j0_inv c.out.2.1 c.out.2.2, ModularForm.normalizedHauptmodul_ρ]
  have hh := hurwitzClassNumber_neg_three
  rw [hurwitzClassNumber, finsum_eq_single _ _ fun c hc => absurd (hall c) hc] at hh
  rw [modifiedSingularModuliTrace, finsum_eq_single _ _ fun c hc => absurd (hall c) hc, hh, hv]
  norm_num

/-- Degenerate: `T*(−1) = 0` (empty sum: no form has discriminant `−1`). -/
theorem BinaryQuadraticForm.modifiedSingularModuliTrace_neg_one :
    modifiedSingularModuliTrace (-1) = 0 := by
  have : IsEmpty (PosDefClass (-1)) :=
    ⟨fun c => by
      obtain ⟨P, -⟩ := Quotient.exists_rep c
      have h := aux_discr_mod P.1
      rw [P.2.1] at h
      omega⟩
  rw [modifiedSingularModuliTrace, finsum_of_isEmpty]

private theorem aux_det_map {M : Matrix (Fin 2) (Fin 2) ℤ} :
    (M.map ((↑) : ℤ → ℝ)).det = M.det := by
  rw [show M.map ((↑) : ℤ → ℝ) = (Int.castRingHom ℝ).mapMatrix M from rfl, ← RingHom.map_det]
  rfl

/-- The element of `SL(2, ℤ)` with matrix `M`. -/
private def aux_toSL (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : M.det = 1) : SL(2, ℤ) := ⟨M, hM⟩

private theorem aux_intMatrixSMul {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : M.det = 1) (z : ℍ) :
    UpperHalfPlane.intMatrixSMul M z = aux_toSL M hM • z := by
  have hdet : (M.map ((↑) : ℤ → ℝ)).det ≠ 0 := by rw [aux_det_map, hM]; norm_num
  rw [UpperHalfPlane.intMatrixSMul, dif_pos hdet]
  change _ = Matrix.SpecialLinearGroup.mapGL ℝ (aux_toSL M hM) • z
  congr 1
  ext i j
  simp [aux_toSL]
  rfl

/-- Agreement: for `det M > 0`, `M z = (a z + b)/(c z + d)`. -/
theorem UpperHalfPlane.coe_intMatrixSMul {M : Matrix (Fin 2) (Fin 2) ℤ} (hM : 0 < M.det)
    (z : ℍ) : (intMatrixSMul M z : ℂ) = (M 0 0 * z + M 0 1) / (M 1 0 * z + M 1 1) := by
  have hdet : (M.map ((↑) : ℤ → ℝ)).det ≠ 0 := by rw [aux_det_map]; exact_mod_cast hM.ne'
  rw [intMatrixSMul, dif_pos hdet, UpperHalfPlane.coe_smul_of_det_pos]
  · simp [UpperHalfPlane.num, UpperHalfPlane.denom]
  · simpa [aux_det_map] using (Int.cast_pos.2 hM : (0 : ℝ) < M.det)

/-- `T_1` is the diagonal of `X × X`. -/
theorem UpperHalfPlane.heckeCorrespondence_one : heckeCorrespondence 1 = {p | p.1 = p.2} := by
  ext ⟨x, y⟩
  constructor
  · rintro ⟨z, M, hM, hp⟩
    simp only [Prod.mk.injEq] at hp
    obtain ⟨rfl, rfl⟩ := hp
    have hM' : M.det = 1 := by simpa using hM
    show Quotient.mk'' z = Quotient.mk'' (intMatrixSMul M z)
    rw [aux_intMatrixSMul hM']
    exact (Quotient.sound (MulAction.mem_orbit z _)).symm
  · rintro (h : x = y)
    subst h
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simp
    refine ⟨z, 1, by simp, ?_⟩
    show (Quotient.mk'' z, Quotient.mk'' z) = (Quotient.mk'' z, Quotient.mk'' (intMatrixSMul 1 z))
    rw [aux_intMatrixSMul h1, show aux_toSL 1 h1 = 1 from rfl, one_smul]

/-- Characterisation: `T_m` uses all of `M_m`, not only primitive matrices: `2 · 1 ∈ M_4` acts
trivially, so the diagonal lies in `T_4`. -/
theorem UpperHalfPlane.diagonal_subset_heckeCorrespondence_four :
    {p | p.1 = p.2} ⊆ heckeCorrespondence 4 := by
  rintro ⟨x, y⟩ (h : x = y)
  subst h
  obtain ⟨z, rfl⟩ := Quotient.exists_rep x
  have hdet : (!![2, 0; 0, 2] : Matrix (Fin 2) (Fin 2) ℤ).det = 4 := by
    rw [Matrix.det_fin_two_of]; norm_num
  refine ⟨z, !![2, 0; 0, 2], by rw [hdet]; rfl, ?_⟩
  have hz : intMatrixSMul !![2, 0; 0, 2] z = z := by
    apply UpperHalfPlane.ext
    rw [coe_intMatrixSMul (by rw [hdet]; norm_num)]
    simp
  rw [hz]

/-- `Φ_1(X, j(z)) = X − j(z)` (one class, `M⁰_1 = SL(2, ℤ)`). -/
theorem ModularForm.modularPolynomialAt_one (z : ℍ) :
    modularPolynomialAt 1 z = X - C (jInvariant z) := by
  have h1 : (1 : Matrix (Fin 2) (Fin 2) ℤ).det = ((1 : ℕ+) : ℕ) ∧
      ∀ d : ℤ, (∀ i j, d ∣ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j) → IsUnit d :=
    ⟨by simp, fun d hd => isUnit_of_dvd_one (by simpa using hd 0 0)⟩
  rw [modularPolynomialAt]
  refine aux_finprod_const (Quot.mk _ ⟨1, h1⟩) (fun c => ?_) fun c => ?_
  · induction c using Quot.ind with
    | mk M =>
      have hM : M.1.det = 1 := by simpa using M.2.1
      refine Quot.sound ⟨(aux_toSL M.1 hM)⁻¹, ?_⟩
      have h := congrArg (fun g : SL(2, ℤ) ↦ (g : Matrix (Fin 2) (Fin 2) ℤ))
        (inv_mul_cancel (aux_toSL M.1 hM))
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one] at h
      exact h
  · have hM : (c.out : Matrix (Fin 2) (Fin 2) ℤ).det = 1 := by simpa using c.out.2.1
    rw [aux_intMatrixSMul hM, aux_j_inv]

private theorem aux_range_j_infinite : (Set.range ModularForm.jInvariant).Infinite := by
  have hc : Continuous ModularForm.jInvariant := by
    unfold ModularForm.jInvariant
    have hΔ : Continuous ModularForm.discriminant :=
      ModularFormClass.continuous CuspForm.discriminant
    exact ((ModularFormClass.continuous ModularForm.E₄).pow 3).div hΔ
      ModularForm.discriminant_ne_zero
  have hpc : IsPreconnected (Set.range fun z => (ModularForm.jInvariant z).re) :=
    isPreconnected_range (Complex.continuous_re.comp hc)
  have hsub := hpc.Icc_subset (a := 0) (b := 1728)
    ⟨UpperHalfPlane.ρ, by simp [ModularForm.jInvariant_ρ]⟩
    ⟨UpperHalfPlane.I, by simp [ModularForm.jInvariant_I]⟩
  intro hfin
  exact Set.Icc_infinite (by norm_num : (0 : ℝ) < 1728) ((hfin.image Complex.re).subset
    (hsub.trans (by rintro _ ⟨z, rfl⟩; exact ⟨_, ⟨z, rfl⟩, rfl⟩)))

private theorem aux_eq_of_eval_j {P Q : ℤ[X][X]}
    (h : ∀ z : ℍ, (P.map (mapRingHom (Int.castRingHom ℂ))).eval (C (ModularForm.jInvariant z)) =
      (Q.map (mapRingHom (Int.castRingHom ℂ))).eval (C (ModularForm.jInvariant z))) : P = Q := by
  have hinj : Function.Injective (Polynomial.map (mapRingHom (Int.castRingHom ℂ))) :=
    Polynomial.map_injective _ (Polynomial.map_injective _ Int.cast_injective)
  apply hinj
  rw [← sub_eq_zero, ← Polynomial.map_sub]
  set R := (P - Q).map (mapRingHom (Int.castRingHom ℂ)) with hRdef
  have hR : ∀ z : ℍ, R.eval (C (ModularForm.jInvariant z)) = 0 := fun z => by
    rw [hRdef, Polynomial.map_sub, eval_sub, h z, sub_self]
  ext i : 1
  rw [coeff_zero]
  apply Polynomial.funext
  intro x
  rw [eval_zero]
  have hx : R.map (evalRingHom x) = 0 := by
    apply eq_zero_of_infinite_isRoot
    refine aux_range_j_infinite.mono ?_
    rintro _ ⟨z, rfl⟩
    show IsRoot _ _
    rw [IsRoot, eval_map, show ModularForm.jInvariant z =
      evalRingHom x (C (ModularForm.jInvariant z)) by simp, eval₂_at_apply, hR z, map_zero]
  simpa [coeff_map] using congrArg (fun p => p.coeff i) hx

/-- `Φ_1(X, Y) = X − Y` in `ℤ[X, Y]` (outer variable `Y`). -/
theorem ModularForm.modularPolynomial_one : modularPolynomial 1 = C X - X := by
  have hP : ∀ z : ℍ, ((C X - X : ℤ[X][X]).map (mapRingHom (Int.castRingHom ℂ))).eval
      (C (jInvariant z)) = modularPolynomialAt 1 z := fun z => by
    rw [modularPolynomialAt_one]; simp
  exact aux_eq_of_eval_j fun z =>
    (Classical.epsilon_spec (p := fun P : ℤ[X][X] => ∀ z : ℍ,
      (P.map (mapRingHom (Int.castRingHom ℂ))).eval (C (jInvariant z)) = modularPolynomialAt 1 z)
      ⟨_, hP⟩ z).trans (hP z).symm

/-- Agreement: `g(z) η(4z)⁶ = θ_M(z) E₄(4z)` with `θ_M(z) = Σ_{n ∈ ℤ} (−1)ⁿ q^{n²}`. -/
theorem ModularForm.singularModuliTraceForm_mul_eta (z : ℍ) :
    singularModuliTraceForm z * ModularForm.eta (4 * z) ^ 6 =
      (∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * n ^ 2 * z)) *
        E₄ (UpperHalfPlane.ofComplex (4 * z)) := by
  have hη : ModularForm.eta (4 * (z : ℂ)) ≠ 0 :=
    ModularForm.eta_ne_zero (show 0 < (4 * (z : ℂ)).im by simpa using z.im_pos)
  have hθ :
      jacobiTheta₂ (1 / 2) (2 * z) = ∑' n : ℤ, (-1 : ℂ) ^ n * cexp (2 * π * I * n ^ 2 * z) := by
    unfold jacobiTheta₂
    congr 1; ext n
    rw [jacobiTheta₂_term, show 2 * π * I * n * (1 / 2) + π * I * n ^ 2 * (2 * (z : ℂ)) =
      n * (π * I) + 2 * π * I * n ^ 2 * z by ring, Complex.exp_add, Complex.exp_int_mul,
      Complex.exp_pi_mul_I]
  rw [singularModuliTraceForm, div_mul_cancel₀ _ (pow_ne_zero 6 hη), hθ]

private theorem aux_eta_add_four (w : ℂ) : ModularForm.eta (w + 4) ^ 6 = ModularForm.eta w ^ 6 := by
  have hq : ∀ n : ℕ, ModularForm.eta_q n (w + 4) = ModularForm.eta_q n w := fun n => by
    rw [ModularForm.eta_q_eq_cexp, ModularForm.eta_q_eq_cexp]
    exact Complex.exp_eq_exp_iff_exists_int.2 ⟨4 * (n + 1), by push_cast; ring⟩
  simp only [ModularForm.eta, hq, mul_pow]
  congr 1
  simp only [Function.Periodic.qParam, ← Complex.exp_nat_mul]
  exact Complex.exp_eq_exp_iff_exists_int.2 ⟨1, by push_cast; ring⟩

/-- Characterisation: `g(z + 1) = g(z)` (`g` has a `q`-expansion in integral powers of `q`). -/
theorem ModularForm.singularModuliTraceForm_vadd_one (z : ℍ) :
    singularModuliTraceForm ((1 : ℝ) +ᵥ z) = singularModuliTraceForm z := by
  have hz : 0 < (4 * (z : ℂ)).im := by simpa using z.im_pos
  have hz' : 0 < (4 * (((1 : ℝ) +ᵥ z : ℍ) : ℂ)).im := by simpa using ((1 : ℝ) +ᵥ z).im_pos
  have h4 : UpperHalfPlane.ofComplex (4 * (((1 : ℝ) +ᵥ z : ℍ) : ℂ)) =
      T • T • T • T • UpperHalfPlane.ofComplex (4 * (z : ℂ)) := by
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.modular_T_smul, UpperHalfPlane.modular_T_smul,
      UpperHalfPlane.ofComplex_apply_of_im_pos hz, UpperHalfPlane.ofComplex_apply_of_im_pos hz']
    apply UpperHalfPlane.ext
    simp [UpperHalfPlane.coe_vadd]
    ring
  have hT : ∀ w : ℍ, E₄ (T • w) = E₄ w := fun w => by
    have h := ModularForm.apply_smul_mul_denom_zpow ModularForm.E₄ T w
    rwa [ModularForm.denom_T_eq_one, _root_.one_zpow, mul_one] at h
  rw [singularModuliTraceForm, singularModuliTraceForm, h4, hT, hT, hT, hT, UpperHalfPlane.coe_vadd,
    show (2 : ℂ) * (((1 : ℝ) : ℂ) + z) = 2 * z + 2 by push_cast; ring, jacobiTheta₂_add_right,
    show (4 : ℂ) * (((1 : ℝ) : ℂ) + z) = 4 * z + 4 by push_cast; ring, aux_eta_add_four]

/-- Non-instance: no `g_2` (`q^{−2}` is not in the plus space: `−2 ≢ 0, 3 mod 4`). -/
theorem ModularForm.TraceGeneratingForm.isEmpty_two : IsEmpty (TraceGeneratingForm 2) :=
  ⟨fun f => by
    have h1 := f.coeff_neg_m
    rw [f.coeff_plus _ (by decide)] at h1
    exact zero_ne_one h1⟩

/-- Non-instance: no `g_3` (`−3 ≡ 1 mod 4`). -/
theorem ModularForm.TraceGeneratingForm.isEmpty_three : IsEmpty (TraceGeneratingForm 3) :=
  ⟨fun f => by
    have h1 := f.coeff_neg_m
    rw [f.coeff_plus _ (by decide)] at h1
    exact zero_ne_one h1⟩

/-- Characterisation: the coefficients `B_m(n)` determine `g_m` (its `q`-expansion). -/
theorem ModularForm.TraceGeneratingForm.toFun_eq_of_coeff_eq {m : ℕ+}
    (f g : TraceGeneratingForm m) (h : f.coeff = g.coeff) : f.toFun = g.toFun :=
  funext fun z => (f.hasSum_qExpansion z).unique (by rw [h]; exact g.hasSum_qExpansion z)
