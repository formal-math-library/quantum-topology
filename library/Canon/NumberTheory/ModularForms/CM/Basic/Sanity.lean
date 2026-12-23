import Canon.NumberTheory.ModularForms.CM.Basic
import Canon.NumberTheory.ModularForms.LevelOne.Discriminant.Sanity
import Mathlib.Algebra.Module.ZLattice.Summable
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.NumberField.CanonicalEmbedding.Basic
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.IntervalCases

open Complex Matrix QuadraticMap ModularGroup BinaryQuadraticForm
open scoped UpperHalfPlane MatrixGroups NumberField Real

private theorem coeffs_mk' (a b c : ℤ) :
    (mk a b c).coeffA = a ∧ (mk a b c).coeffB = b ∧ (mk a b c).coeffC = c := by
  refine ⟨?_, ?_, ?_⟩ <;> simp [coeffA, coeffB, coeffC, polar]
  ring

private theorem eq_mk' (Q : BinaryQuadraticForm ℤ) : Q = mk Q.coeffA Q.coeffB Q.coeffC := by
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

private theorem ne_zero_or_ne_zero' {v : Fin 2 → ℤ} (hv : v ≠ 0) : v 0 ≠ 0 ∨ v 1 ≠ 0 := by
  by_contra h
  push Not at h
  exact hv (funext fun i => by fin_cases i <;> simp [h.1, h.2])

private theorem pos_of_posDef_mk' {a b c : ℤ} (h : QuadraticMap.PosDef (mk a b c)) : 0 < a := by
  have := h ![1, 0] fun h0 => by simpa using congrFun h0 0
  simpa using this

private theorem posDef_mk_one_zero_one' : QuadraticMap.PosDef (mk (1 : ℤ) 0 1) := by
  intro v hv
  simp only [mk_apply]
  rcases ne_zero_or_ne_zero' hv with h | h
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 1)]
  · nlinarith [mul_self_pos.2 h, mul_self_nonneg (v 0)]

private theorem discr_mk_one_zero_one' : (mk (1 : ℤ) 0 1).discr = -4 := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk' (1 : ℤ) 0 1
  rw [BinaryQuadraticForm.discr, ha, hb, hc]; norm_num [discrim]

private theorem smul_S' (a b c : ℤ) : MulOpposite.op S • mk a b c = mk c (-b) a := by
  refine QuadraticMap.ext fun v => ?_
  rw [op_smul_apply, coe_S]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private theorem smul_T_zpow' (k a b c : ℤ) :
    MulOpposite.op (T ^ k) • mk a b c = mk a (b + 2 * k * a) (a * k ^ 2 + b * k + c) := by
  refine QuadraticMap.ext fun v => ?_
  rw [op_smul_apply, coe_T_zpow]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private theorem posDef_smul' {Q : BinaryQuadraticForm ℤ} (hQ : QuadraticMap.PosDef Q)
    (γ : SL(2, ℤ)) : QuadraticMap.PosDef (MulOpposite.op γ • Q) := by
  intro v hv
  rw [op_smul_apply]
  refine hQ _ fun h => hv ?_
  have := congrArg (Matrix.mulVec ((γ⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ)) h
  rwa [Matrix.mulVec_mulVec, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one, Matrix.one_mulVec, Matrix.mulVec_zero] at this

private theorem exists_reduced' (n : ℕ) : ∀ a b c : ℤ, a ≤ n → 0 < a →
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
    have hT := smul_T_zpow' (-q) a b c
    have hb : |b + 2 * -q * a| ≤ a := by
      rw [abs_le]; constructor <;> nlinarith
    by_cases hac : a ≤ a * (-q) ^ 2 + b * -q + c
    · exact ⟨T ^ (-q), a, _, _, hT, hb, hac, by unfold discrim; ring⟩
    · push Not at hac
      have hpos₂ := posDef_smul' (posDef_smul' hpos (T ^ (-q))) S
      rw [hT, smul_S'] at hpos₂
      have hc₁ := pos_of_posDef_mk' hpos₂
      obtain ⟨δ, a', b', c', hδ, h1', h2', h3'⟩ :=
        ih _ _ _ (by push_cast at hn; linarith) hc₁ hpos₂
      refine ⟨T ^ (-q) * S * δ, a', b', c', ?_, h1', h2', ?_⟩
      · rw [MulOpposite.op_mul, MulOpposite.op_mul, mul_smul, mul_smul, hT, smul_S', hδ]
      · rw [h3']; unfold discrim; ring

/-- Every positive definite form of discriminant `−4` is equivalent to `x² + y²`. -/
private theorem orbit_neg_four {P : BinaryQuadraticForm ℤ} (hD : P.discr = -4)
    (hpos : QuadraticMap.PosDef P) : P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk 1 0 1) := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℤ, P = mk a b c := ⟨_, _, _, eq_mk' P⟩
  obtain ⟨ha, hb, hc⟩ := coeffs_mk' a b c
  rw [BinaryQuadraticForm.discr, ha, hb, hc] at hD
  obtain ⟨γ, a', b', c', hγ, hb', hac', hd'⟩ :=
    exists_reduced' a.toNat a b c (by omega) (pos_of_posDef_mk' hpos) hpos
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

/-- Forms in one orbit have stabilisers of the same order. -/
private theorem card_stabilizer_eq {Q P : BinaryQuadraticForm ℤ}
    (h : P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ Q) :
    Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ P) =
      Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ Q) := by
  obtain ⟨g, rfl⟩ := h
  rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, Subgroup.card_map_of_injective]
  exact (MulAut.conj g).injective

private theorem int_aux {p q r s : ℤ} (h1 : p * p + r * r = 1) (h2 : q * q + s * s = 1)
    (h3 : p * s - q * r = 1) :
    (p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) ∨ (p = -1 ∧ q = 0 ∧ r = 0 ∧ s = -1) ∨
      (p = 0 ∧ q = -1 ∧ r = 1 ∧ s = 0) ∨ (p = 0 ∧ q = 1 ∧ r = -1 ∧ s = 0) := by
  have hp1 : -1 ≤ p := by nlinarith
  have hp2 : p ≤ 1 := by nlinarith
  have hr1 : -1 ≤ r := by nlinarith
  have hr2 : r ≤ 1 := by nlinarith
  have hq1 : -1 ≤ q := by nlinarith
  have hq2 : q ≤ 1 := by nlinarith
  have hs1 : -1 ≤ s := by nlinarith
  have hs2 : s ≤ 1 := by nlinarith
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> omega

/-- The stabiliser of `x² + y²` in `SL(2, ℤ)` is `{±1, ±S}`. -/
private theorem mem_stab_one_zero_one (γ : SL(2, ℤ)) :
    MulOpposite.op γ • mk (1 : ℤ) 0 1 = mk 1 0 1 ↔
      γ ∈ ({1, -1, S, -S} : Finset SL(2, ℤ)) := by
  constructor
  · intro h
    have hv : ∀ v, mk (1 : ℤ) 0 1 ((γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = mk 1 0 1 v :=
      fun v => by rw [← op_smul_apply, h]
    have e1 := hv ![1, 0]
    have e2 := hv ![0, 1]
    have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at hdet
    simp at e1 e2
    have key := int_aux (p := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (q := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) (r := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
      (s := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (by linarith) (by linarith) (by linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; refine Subtype.ext ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
    · right; left; refine Subtype.ext ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
    · right; right; left; refine Subtype.ext ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, coe_S]
    · right; right; right; refine Subtype.ext ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4, coe_S]
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl <;> refine QuadraticMap.ext fun v => ?_ <;>
      rw [op_smul_apply] <;> simp [dotProduct, Fin.sum_univ_two, coe_S] <;> ring

private theorem card_stab_one_zero_one :
    Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (mk (1 : ℤ) 0 1)) = 4 := by
  let e : MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (mk (1 : ℤ) 0 1) ≃
      {γ : SL(2, ℤ) // γ ∈ ({1, -1, S, -S} : Finset SL(2, ℤ))} :=
    { toFun := fun g => ⟨g.1.unop, (mem_stab_one_zero_one _).1 (MulAction.mem_stabilizer_iff.1 g.2)⟩
      invFun := fun γ => ⟨MulOpposite.op γ.1,
        MulAction.mem_stabilizer_iff.2 ((mem_stab_one_zero_one _).2 γ.2)⟩
      left_inv := fun g => rfl
      right_inv := fun γ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]
  decide

/-- Stabilisers whose elements are listed by a finset. -/
private theorem card_stab_of_iff {Q : BinaryQuadraticForm ℤ} (F : Finset SL(2, ℤ))
    (h : ∀ γ : SL(2, ℤ), MulOpposite.op γ • Q = Q ↔ γ ∈ F) :
    Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ Q) = F.card := by
  let e : MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ Q ≃ {γ : SL(2, ℤ) // γ ∈ F} :=
    { toFun := fun g => ⟨g.1.unop, (h _).1 (MulAction.mem_stabilizer_iff.1 g.2)⟩
      invFun := fun γ => ⟨MulOpposite.op γ.1, MulAction.mem_stabilizer_iff.2 ((h _).2 γ.2)⟩
      left_inv := fun g => rfl
      right_inv := fun γ => rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]

/-- The element `!![p, q; r, s]` of `SL(2, ℤ)`. -/
private def slMk (p q r s : ℤ) (h : p * s - q * r = 1) : SL(2, ℤ) :=
  ⟨!![p, q; r, s], by rw [Matrix.det_fin_two_of]; exact h⟩

private theorem coeffs_mk_one_one (c : ℤ) : (mk (1 : ℤ) 1 c).discr = 1 - 4 * c := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk' (1 : ℤ) 1 c
  rw [BinaryQuadraticForm.discr, ha, hb, hc, discrim]; ring

private theorem posDef_mk_one_one {c : ℤ} (hc : 1 ≤ c) : QuadraticMap.PosDef (mk (1 : ℤ) 1 c) := by
  intro v hv
  simp only [mk_apply]
  rcases ne_zero_or_ne_zero' hv with h | h
  · nlinarith [mul_self_pos.2 h, sq_nonneg (2 * v 0 + v 1), sq_nonneg (v 1),
      mul_nonneg (sub_nonneg.2 hc) (sq_nonneg (v 1))]
  · nlinarith [mul_self_pos.2 h, sq_nonneg (2 * v 0 + v 1),
      mul_nonneg (sub_nonneg.2 hc) (sq_nonneg (v 1))]

/-- For `c ∈ {1, 2}` (discriminants `−3`, `−7`), every positive definite form of discriminant
`1 − 4c` is equivalent to `x² + xy + c y²`: the reduced ones are `x² ± xy + c y²`, and `T` maps
`x² − xy + c y²` to `x² + xy + c y²`. -/
private theorem orbit_mk_one_one {P : BinaryQuadraticForm ℤ} {c : ℤ} (hc : c = 1 ∨ c = 2)
    (hD : P.discr = 1 - 4 * c) (hpos : QuadraticMap.PosDef P) :
    P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk 1 1 c) := by
  obtain ⟨a, b, c₀, rfl⟩ : ∃ a b c : ℤ, P = mk a b c := ⟨_, _, _, eq_mk' P⟩
  obtain ⟨ha, hb, hc₀⟩ := coeffs_mk' a b c₀
  rw [BinaryQuadraticForm.discr, ha, hb, hc₀] at hD
  obtain ⟨γ, a', b', c', hγ, hb', hac', hd'⟩ :=
    exists_reduced' a.toNat a b c₀ (by omega) (pos_of_posDef_mk' hpos) hpos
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
      rw [inv_smul_eq_iff, smul_T_zpow']
      congr 1; ring
  exact MulAction.orbit_eq_iff.1 ((MulAction.orbit_eq_iff.2 h1).trans (MulAction.orbit_eq_iff.2 h2))

private theorem abs_le_one_of_mul_self_lt {r : ℤ} (h : r * r < 4) : -1 ≤ r ∧ r ≤ 1 :=
  ⟨by nlinarith, by nlinarith⟩

/-- The integral solutions of `Q(γ e₁) = 1`, `Q(γ e₂) = 1`, `Q(γ (e₁ + e₂)) = 3`, `det γ = 1` for
`Q = x² + xy + y²`. -/
private theorem int_aux_one {p q r s : ℤ} (h1 : p * p + p * r + r * r = 1)
    (h2 : q * q + q * s + s * s = 1)
    (h3 : (p + q) * (p + q) + (p + q) * (r + s) + (r + s) * (r + s) = 3)
    (h4 : p * s - q * r = 1) :
    (p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) ∨ (p = -1 ∧ q = 0 ∧ r = 0 ∧ s = -1) ∨
      (p = 0 ∧ q = -1 ∧ r = 1 ∧ s = 1) ∨ (p = 0 ∧ q = 1 ∧ r = -1 ∧ s = -1) ∨
      (p = -1 ∧ q = -1 ∧ r = 1 ∧ s = 0) ∨ (p = 1 ∧ q = 1 ∧ r = -1 ∧ s = 0) := by
  obtain ⟨hp1, hp2⟩ := abs_le_one_of_mul_self_lt (r := p) (by nlinarith [sq_nonneg (p + 2 * r)])
  obtain ⟨hr1, hr2⟩ := abs_le_one_of_mul_self_lt (r := r) (by nlinarith [sq_nonneg (2 * p + r)])
  obtain ⟨hq1, hq2⟩ := abs_le_one_of_mul_self_lt (r := q) (by nlinarith [sq_nonneg (q + 2 * s)])
  obtain ⟨hs1, hs2⟩ := abs_le_one_of_mul_self_lt (r := s) (by nlinarith [sq_nonneg (2 * q + s)])
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> omega

/-- The integral solutions of `Q(γ e₁) = 1`, `Q(γ e₂) = 2`, `Q(γ (e₁ + e₂)) = 4`, `det γ = 1` for
`Q = x² + xy + 2y²`. -/
private theorem int_aux_two {p q r s : ℤ} (h1 : p * p + p * r + 2 * r * r = 1)
    (h2 : q * q + q * s + 2 * s * s = 2)
    (h3 : (p + q) * (p + q) + (p + q) * (r + s) + 2 * (r + s) * (r + s) = 4)
    (h4 : p * s - q * r = 1) :
    (p = 1 ∧ q = 0 ∧ r = 0 ∧ s = 1) ∨ (p = -1 ∧ q = 0 ∧ r = 0 ∧ s = -1) := by
  obtain ⟨hp1, hp2⟩ := abs_le_one_of_mul_self_lt (r := p) (by nlinarith [sq_nonneg (4 * r + p)])
  obtain ⟨hr1, hr2⟩ := abs_le_one_of_mul_self_lt (r := r) (by nlinarith [sq_nonneg (2 * p + r)])
  obtain ⟨hq1, hq2⟩ := abs_le_one_of_mul_self_lt (r := q) (by nlinarith [sq_nonneg (4 * s + q)])
  obtain ⟨hs1, hs2⟩ := abs_le_one_of_mul_self_lt (r := s) (by nlinarith [sq_nonneg (2 * q + s)])
  interval_cases p <;> interval_cases q <;> interval_cases r <;> interval_cases s <;> omega

/-- The stabiliser of `x² + xy + y²` in `SL(2, ℤ)` has six elements, `±1`, `±ST`, `±(ST)²`. -/
private theorem card_stab_one_one_one :
    Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (mk (1 : ℤ) 1 1)) = 6 := by
  refine (card_stab_of_iff ({slMk 1 0 0 1 (by norm_num), slMk (-1) 0 0 (-1) (by norm_num),
    slMk 0 (-1) 1 1 (by norm_num), slMk 0 1 (-1) (-1) (by norm_num),
    slMk (-1) (-1) 1 0 (by norm_num), slMk 1 1 (-1) 0 (by norm_num)} : Finset SL(2, ℤ))
    fun γ => ?_).trans (by decide)
  constructor
  · intro h
    have hv : ∀ v, mk (1 : ℤ) 1 1 ((γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = mk 1 1 1 v :=
      fun v => by rw [← op_smul_apply, h]
    have e1 := hv ![1, 0]
    have e2 := hv ![0, 1]
    have e3 := hv ![1, 1]
    have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at hdet
    simp at e1 e2 e3
    have key := int_aux_one (p := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (q := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) (r := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
      (s := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ |
      ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ <;>
    simp only [slMk] <;>
    [left; (right; left); (right; right; left); (right; right; right; left);
      (right; right; right; right; left); (right; right; right; right; right)] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> refine QuadraticMap.ext fun v => ?_ <;>
      rw [op_smul_apply] <;> simp [slMk, dotProduct, Fin.sum_univ_two] <;> ring

/-- The stabiliser of `x² + xy + 2y²` in `SL(2, ℤ)` is `{±1}`. -/
private theorem card_stab_one_one_two :
    Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (mk (1 : ℤ) 1 2)) = 2 := by
  refine (card_stab_of_iff ({1, -1} : Finset SL(2, ℤ)) fun γ => ?_).trans (by decide)
  constructor
  · intro h
    have hv : ∀ v, mk (1 : ℤ) 1 2 ((γ : Matrix (Fin 2) (Fin 2) ℤ) *ᵥ v) = mk 1 1 2 v :=
      fun v => by rw [← op_smul_apply, h]
    have e1 := hv ![1, 0]
    have e2 := hv ![0, 1]
    have e3 := hv ![1, 1]
    have hdet := Matrix.SpecialLinearGroup.det_coe γ
    rw [Matrix.det_fin_two] at hdet
    simp at e1 e2 e3
    have key := int_aux_two (p := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 0)
      (q := (γ : Matrix (Fin 2) (Fin 2) ℤ) 0 1) (r := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 0)
      (s := (γ : Matrix (Fin 2) (Fin 2) ℤ) 1 1) (by linarith) (by linarith) (by linarith)
      (by linarith)
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases key with ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · left; refine Subtype.ext ?_; ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
    · right; refine Subtype.ext ?_
      ext i j; fin_cases i <;> fin_cases j <;> simp [h1, h2, h3, h4]
  · intro h
    simp only [Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl <;> refine QuadraticMap.ext fun v => ?_ <;>
      rw [op_smul_apply] <;> simp

/-- `h*(D)` for `D = 1 − 4c`, `c ∈ {1, 2}`: the single class of `x² + xy + c y²`, with weight
`2 / n` for a stabiliser of order `n`. -/
private theorem hurwitzClassNumber_mk_one_one {c : ℤ} (hc : c = 1 ∨ c = 2) {n : ℕ}
    (hn : Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (mk (1 : ℤ) 1 c)) = n) :
    hurwitzClassNumber (1 - 4 * c) = 2 / n := by
  have hmem : (mk (1 : ℤ) 1 c).discr = 1 - 4 * c ∧ QuadraticMap.PosDef (mk (1 : ℤ) 1 c) :=
    ⟨coeffs_mk_one_one c, posDef_mk_one_one (by omega)⟩
  have hcard : ∀ P : {Q : BinaryQuadraticForm ℤ // Q.discr = 1 - 4 * c ∧ QuadraticMap.PosDef Q},
      Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (P : BinaryQuadraticForm ℤ)) = n := fun P =>
    (card_stabilizer_eq (orbit_mk_one_one hc P.2.1 P.2.2)).trans hn
  unfold hurwitzClassNumber
  rw [finsum_eq_single _ (Quotient.mk _ ⟨mk 1 1 c, hmem⟩)]
  · rw [hcard]
  · intro d hd
    obtain ⟨P, rfl⟩ := Quotient.exists_rep d
    exact absurd (Quotient.sound (orbit_mk_one_one hc P.2.1 P.2.2)) hd

private theorem isNegDiscriminant_of_posDef {D : ℤ} {Q : BinaryQuadraticForm ℤ}
    (hD : Q.discr = D) (hpos : QuadraticMap.PosDef Q) : IsNegDiscriminant D := by
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℤ, Q = mk a b c := ⟨_, _, _, eq_mk' Q⟩
  obtain ⟨ha, hb, hc⟩ := coeffs_mk' a b c
  rw [BinaryQuadraticForm.discr, ha, hb, hc, discrim] at hD
  subst hD
  have h1 := pos_of_posDef_mk' hpos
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

private theorem natCard_subtype_eq {α : Type*} {P : α → Prop} (S : Finset α)
    (h : ∀ a, P a ↔ a ∈ S) : Nat.card {a // P a} = S.card := by
  rw [Nat.card_congr (Equiv.subtypeEquivRight h), Nat.card_eq_fintype_card, Fintype.card_coe]

private theorem coe_baseCMPoint (D : ℤ) (hD : D < 0) :
    ((UpperHalfPlane.baseCMPoint D hD : ℍ) : ℂ) =
      (((D % 2 : ℤ) / 2 : ℝ) : ℂ) + ((Real.sqrt (-(D : ℝ)) / 2 : ℝ) : ℂ) * Complex.I := rfl

private theorem baseCMPoint_spec (D : ℤ) (hD : D < 0) : ∃ s : ℂ, s ^ 2 = -(D : ℂ) ∧
    ((UpperHalfPlane.baseCMPoint D hD : ℍ) : ℂ) = (((D % 2 : ℤ) : ℂ) + s * Complex.I) / 2 := by
  refine ⟨(Real.sqrt (-(D : ℝ)) : ℂ), ?_, ?_⟩
  · have h : (0 : ℝ) ≤ -(D : ℝ) := by
      have : (D : ℝ) < 0 := by exact_mod_cast hD
      linarith
    rw [← Complex.ofReal_pow, Real.sq_sqrt h]
    push_cast; ring
  · rw [coe_baseCMPoint]
    push_cast; ring

private theorem coe_zQ (Q : BinaryQuadraticForm ℤ) (hA : 0 < Q.coeffA) (hD : Q.discr < 0) :
    ((upperHalfPlanePoint Q hA hD : ℍ) : ℂ) = ((-Q.coeffB / (2 * Q.coeffA) : ℝ) : ℂ) +
      ((Real.sqrt (-Q.discr) / (2 * Q.coeffA) : ℝ) : ℂ) * Complex.I := rfl

/-- In an imaginary quadratic field, `N(x) = φ(x) · conj φ(x)` for every complex embedding `φ`. -/
private theorem norm_eq_mul_conj
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    [Algebra.IsQuadraticExtension ℚ K]
    (φ : K →+* ℂ) (x : K) :
    ((Algebra.norm ℚ x : ℚ) : ℂ) = φ x * (starRingEnd ℂ) (φ x) := by
  classical
  have hφ : NumberField.ComplexEmbedding.conjugate φ ≠ φ := fun h =>
    NumberField.InfinitePlace.isComplex_mk_iff.1
      (NumberField.IsTotallyComplex.isComplex _) (NumberField.ComplexEmbedding.isReal_iff.2 h)
  have huniv : (Finset.univ : Finset (K →+* ℂ)) =
      {φ, NumberField.ComplexEmbedding.conjugate φ} := by
    refine (Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_).symm
    rw [Finset.card_univ, NumberField.Embeddings.card, Algebra.IsQuadraticExtension.finrank_eq_two,
      Finset.card_pair hφ.symm]
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f x) (fun σ => σ x)
    fun _ => by simp [RingHom.equivRatAlgHom_apply], huniv, Finset.prod_pair hφ.symm,
    NumberField.ComplexEmbedding.conjugate_coe_eq] at h
  rw [← h]; rfl

private theorem sq_norm_embedding
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    [Algebra.IsQuadraticExtension ℚ K]
    (φ : K →+* ℂ) (x : K) :
    ‖φ x‖ ^ 2 = ((Algebra.norm ℚ x : ℚ) : ℝ) := by
  have h := norm_eq_mul_conj φ x
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at h
  exact_mod_cast h.symm

open scoped Classical in
/-- The norm form dominates the square of the sup norm on the mixed space. -/
private theorem sq_norm_mixedEmbedding_le
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    [Algebra.IsQuadraticExtension ℚ K]
    (x : K) :
    ‖NumberField.mixedEmbedding K x‖ ^ 2 ≤ ((Algebra.norm ℚ x : ℚ) : ℝ) := by
  classical
  have hN : 0 ≤ ((Algebra.norm ℚ x : ℚ) : ℝ) := by
    rw [← sq_norm_embedding (Classical.arbitrary (K →+* ℂ)) x]; positivity
  rw [← Real.le_sqrt (norm_nonneg _) hN, NumberField.mixedEmbedding.norm_eq_sup'_normAtPlace,
    Finset.sup'_le_iff]
  intro w _
  rw [NumberField.mixedEmbedding.normAtPlace_apply, ← NumberField.InfinitePlace.norm_embedding_eq,
    ← sq_norm_embedding w.embedding x, Real.sqrt_sq (norm_nonneg _)]

open scoped Classical in
/-- Gaussian summability over the lattice `𝓞 K ⊆ K_ℝ`. -/
private theorem summable_exp_neg_mul_sq {K : Type*} [Field K] [NumberField K] {c : ℝ}
    (hc : 0 < c) :
    Summable fun z : NumberField.mixedEmbedding.integerLattice K => Real.exp (-c * ‖z‖ ^ 2) := by
  set L := NumberField.mixedEmbedding.integerLattice K
  set n := Module.finrank ℤ L + 1
  have hs := (ZLattice.summable_norm_rpow L (-((2 * n : ℕ) : ℝ)) (by
    simp only [n]; push_cast; linarith)).mul_left ((n.factorial : ℝ) / c ^ n)
  refine Summable.of_norm_bounded_eventually hs ?_
  filter_upwards [Filter.eventually_cofinite_ne 0] with z hz
  have ht : 0 < ‖z‖ := norm_pos_iff.2 hz
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.rpow_neg (norm_nonneg _), Real.rpow_natCast,
    neg_mul, Real.exp_neg]
  have h1 := Real.pow_div_factorial_le_exp (x := c * ‖z‖ ^ 2) (by positivity) n
  calc (Real.exp (c * ‖z‖ ^ 2))⁻¹ ≤ ((c * ‖z‖ ^ 2) ^ n / n.factorial)⁻¹ :=
        inv_anti₀ (by positivity) h1
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm 2 n]; field_simp

/-- `−4` and `−23` are fundamental discriminants. -/
theorem Int.isFundamentalDiscriminant_neg_four_neg_twentyThree :
    Int.IsFundamentalDiscriminant (-4) ∧ Int.IsFundamentalDiscriminant (-23) := by
  refine ⟨⟨by omega, fun D' r hr hD' h => ?_⟩, ⟨by omega, fun D' r hr hD' h => ?_⟩⟩
  · have hD : D' ≤ -1 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ D') (sq_nonneg r)]
    have hr2 : r ≤ 2 := by nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -D' - 1) (sq_nonneg r)]
    have : r = 2 := by omega
    subst this
    norm_num at h
    omega
  · have hD : D' ≤ -1 := by
      by_contra hc; push Not at hc; nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ D') (sq_nonneg r)]
    have hr4 : r ≤ 4 := by nlinarith [mul_nonneg (by omega : (0 : ℤ) ≤ -D' - 1) (sq_nonneg r)]
    interval_cases r <;> norm_num at h <;> omega

/-- Non-instances: `−12 = −3 · 2²`, `−16 = −4 · 2²` and `−1 ≢ 0, 1 (mod 4)` are not
fundamental. -/
theorem Int.not_isFundamentalDiscriminant_examples :
    ¬ Int.IsFundamentalDiscriminant (-12) ∧ ¬ Int.IsFundamentalDiscriminant (-16) ∧
      ¬ Int.IsFundamentalDiscriminant (-1) :=
  ⟨fun h => h.2 (-3) 2 (by norm_num) (by omega) (by norm_num),
    fun h => h.2 (-4) 2 (by norm_num) (by omega) (by norm_num),
    fun h => by have := h.1; omega⟩

/-- `z_{−4} = i`. -/
theorem UpperHalfPlane.baseCMPoint_neg_four :
    UpperHalfPlane.baseCMPoint (-4) (by norm_num) = UpperHalfPlane.I := by
  apply UpperHalfPlane.ext
  rw [coe_baseCMPoint, UpperHalfPlane.coe_I]
  have h : Real.sqrt (-((-4 : ℤ) : ℝ)) = 2 := by
    rw [show -((-4 : ℤ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h]; norm_num

/-- `z_{−3} = (1 + i√3)/2` is a root of `X² − X + 1` (discriminant `−3`). -/
theorem UpperHalfPlane.baseCMPoint_neg_three_isRoot :
    ((UpperHalfPlane.baseCMPoint (-3) (by norm_num) : ℍ) : ℂ) ^ 2 -
      (UpperHalfPlane.baseCMPoint (-3) (by norm_num) : ℂ) + 1 = 0 := by
  obtain ⟨s, hs, hz⟩ := baseCMPoint_spec (-3) (by norm_num)
  rw [hz, show ((-3 : ℤ) % 2 : ℤ) = 1 by decide]
  push_cast at hs ⊢
  linear_combination (-1 / 4 : ℂ) * hs + (s ^ 2 / 4) * Complex.I_sq

/-- `O_{−4} = ℤ[i]`, the Gaussian integers. -/
theorem Complex.quadraticOrder_neg_four :
    Complex.quadraticOrder (-4) (by norm_num) = Algebra.adjoin ℤ {Complex.I} := by
  rw [Complex.quadraticOrder, UpperHalfPlane.baseCMPoint_neg_four, UpperHalfPlane.coe_I]

/-- Characterisation: `O_{−16} = ℤ[2i] ⊆ O_{−4} = ℤ[i]` (orders of discriminant `f² d` lie in
the maximal one). -/
theorem Complex.quadraticOrder_neg_sixteen_le :
    Complex.quadraticOrder (-16) (by norm_num) ≤ Complex.quadraticOrder (-4) (by norm_num) := by
  have h16 : ((UpperHalfPlane.baseCMPoint (-16) (by norm_num) : ℍ) : ℂ) = 2 * Complex.I := by
    rw [coe_baseCMPoint]
    have h : Real.sqrt (-((-16 : ℤ) : ℝ)) = 4 := by
      rw [show -((-16 : ℤ) : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
    rw [h]; norm_num
  rw [Complex.quadraticOrder, Complex.quadraticOrder, UpperHalfPlane.baseCMPoint_neg_four,
    UpperHalfPlane.coe_I, h16, Algebra.adjoin_le_iff, Set.singleton_subset_iff]
  have hI : Complex.I ∈ Algebra.adjoin ℤ ({Complex.I} : Set ℂ) := Algebra.subset_adjoin rfl
  simpa [two_mul] using Subalgebra.add_mem _ hI hI

/-- Degenerate: `r_D(0) = 1` for `D < 0` (only `λ = 0` has norm `0`). -/
theorem Complex.quadraticOrder.reprCount_zero {D : ℤ} (hD : D < 0) :
    Complex.quadraticOrder.reprCount D 0 = 1 := by
  rw [Complex.quadraticOrder.reprCount]
  refine (natCard_subtype_eq ({(0, 0)} : Finset (ℤ × ℤ)) fun ⟨t, u⟩ => ?_).trans rfl
  simp only [Finset.mem_singleton, Prod.mk.injEq, Nat.cast_zero, mul_zero]
  constructor
  · intro h
    have hu : u ^ 2 = 0 := by
      nlinarith [sq_nonneg t, sq_nonneg u, mul_nonneg (by omega : (0 : ℤ) ≤ -D - 1) (sq_nonneg u)]
    have ht : t ^ 2 = 0 := by nlinarith
    exact ⟨pow_eq_zero_iff (n := 2) (by norm_num) |>.1 ht,
      pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hu⟩
  · rintro ⟨rfl, rfl⟩; ring

/-- `w(−4) = 4`, the units `±1, ±i` of `ℤ[i]`. -/
theorem Complex.quadraticOrder.unitCount_neg_four :
    Complex.quadraticOrder.unitCount (-4) = 4 := by
  rw [Complex.quadraticOrder.unitCount, Complex.quadraticOrder.reprCount]
  refine (natCard_subtype_eq ({(2, 0), (-2, 0), (0, 1), (0, -1)} : Finset (ℤ × ℤ))
    fun ⟨t, u⟩ => ?_).trans rfl
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one]
  constructor
  · intro h
    have ht1 : -2 ≤ t := by nlinarith [sq_nonneg u]
    have ht2 : t ≤ 2 := by nlinarith [sq_nonneg u]
    have hu1 : -1 ≤ u := by nlinarith [sq_nonneg t]
    have hu2 : u ≤ 1 := by nlinarith [sq_nonneg t]
    interval_cases t <;> interval_cases u <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- `w(−3) = 6`, the sixth roots of unity in `ℤ[(1 + √−3)/2]`. -/
theorem Complex.quadraticOrder.unitCount_neg_three :
    Complex.quadraticOrder.unitCount (-3) = 6 := by
  rw [Complex.quadraticOrder.unitCount, Complex.quadraticOrder.reprCount]
  refine (natCard_subtype_eq
    ({(2, 0), (-2, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)} : Finset (ℤ × ℤ))
    fun ⟨t, u⟩ => ?_).trans rfl
  simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, Nat.cast_one]
  constructor
  · intro h
    have ht1 : -2 ≤ t := by nlinarith [sq_nonneg u]
    have ht2 : t ≤ 2 := by nlinarith [sq_nonneg u]
    have hu1 : -1 ≤ u := by nlinarith [sq_nonneg t]
    have hu2 : u ≤ 1 := by nlinarith [sq_nonneg t]
    interval_cases t <;> interval_cases u <;> simp_all
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;>
      norm_num

/-- `h*(−4) = 1/2`: one class, that of `x² + y²`, whose stabiliser `{±1, ±S}` has order
`2` in `PSL(2, ℤ)`. -/
theorem BinaryQuadraticForm.hurwitzClassNumber_neg_four : hurwitzClassNumber (-4) = 1 / 2 := by
  have hmem : (mk (1 : ℤ) 0 1).discr = -4 ∧ QuadraticMap.PosDef (mk (1 : ℤ) 0 1) :=
    ⟨discr_mk_one_zero_one', posDef_mk_one_zero_one'⟩
  have hcard : ∀ P : {Q : BinaryQuadraticForm ℤ // Q.discr = -4 ∧ QuadraticMap.PosDef Q},
      Nat.card (MulAction.stabilizer (SL(2, ℤ))ᵐᵒᵖ (P : BinaryQuadraticForm ℤ)) = 4 := fun P =>
    (card_stabilizer_eq (orbit_neg_four P.2.1 P.2.2)).trans card_stab_one_zero_one
  unfold hurwitzClassNumber
  rw [finsum_eq_single _ (Quotient.mk _ ⟨mk 1 0 1, hmem⟩)]
  · rw [hcard]; norm_num
  · intro c hc
    obtain ⟨P, rfl⟩ := Quotient.exists_rep c
    exact absurd (Quotient.sound (orbit_neg_four P.2.1 P.2.2)) hc

/-- `h*(−3) = 1/3`: one class, that of `x² + xy + y²`, whose stabiliser `{±1, ±ST, ±(ST)²}`
has order `3` in `PSL(2, ℤ)`. -/
theorem BinaryQuadraticForm.hurwitzClassNumber_neg_three : hurwitzClassNumber (-3) = 1 / 3 := by
  have h := hurwitzClassNumber_mk_one_one (Or.inl rfl) card_stab_one_one_one
  norm_num at h
  exact h

/-- `h*(−7) = 1`: one class, that of `x² + xy + 2y²`, with trivial stabiliser in
`PSL(2, ℤ)`. -/
theorem BinaryQuadraticForm.hurwitzClassNumber_neg_seven : hurwitzClassNumber (-7) = 1 := by
  have h := hurwitzClassNumber_mk_one_one (Or.inr rfl) card_stab_one_one_two
  norm_num at h
  exact h

/-- Degenerate: `h*(D) = 0` when `D` is not a negative discriminant (e.g. `D = −1, 0, 5`): there
are no positive definite forms of discriminant `D`. -/
theorem BinaryQuadraticForm.hurwitzClassNumber_eq_zero {D : ℤ} (hD : ¬ IsNegDiscriminant D) :
    hurwitzClassNumber D = 0 := by
  unfold hurwitzClassNumber
  refine finsum_eq_zero_of_forall_eq_zero fun c => ?_
  obtain ⟨P, -⟩ := Quotient.exists_rep c
  exact absurd (isNegDiscriminant_of_posDef P.2.1 P.2.2) hD

/-- `h_o(−4) = h(−4) / (w(−4)/2) = 1/2`. -/
theorem BinaryQuadraticForm.weightedClassNumber_neg_four : weightedClassNumber (-4) = 1 / 2 := by
  have hcl : classNumber (-4) = 1 := by
    obtain ⟨ha, hb, hc⟩ := coeffs_mk' (1 : ℤ) 0 1
    have hmem : mk (1 : ℤ) 0 1 ∈ primitivePosDefForms (-4) :=
      ⟨discr_mk_one_zero_one', posDef_mk_one_zero_one', by rw [IsPrimitive, ha, hb, hc]; decide⟩
    have key : ∀ P ∈ primitivePosDefForms (-4),
        P ∈ MulAction.orbit (SL(2, ℤ))ᵐᵒᵖ (mk 1 0 1) := fun P hP => orbit_neg_four hP.1 hP.2.1
    rw [classNumber, Nat.card_eq_one_iff_unique]
    refine ⟨⟨fun x y => Quotient.inductionOn₂ x y fun P P' => Quotient.sound ?_⟩,
      ⟨Quotient.mk _ ⟨_, hmem⟩⟩⟩
    exact MulAction.orbit_eq_iff.1
      ((MulAction.orbit_eq_iff.2 (key _ P.2)).trans (MulAction.orbit_eq_iff.2 (key _ P'.2)).symm)
  rw [weightedClassNumber, hcl, Complex.quadraticOrder.unitCount_neg_four]
  norm_num

/-- Degenerate: `h_o(−1) = 0` (`Q_{−1} = ∅`, `−1 ≢ 0, 1 mod 4`). -/
theorem BinaryQuadraticForm.weightedClassNumber_neg_one : weightedClassNumber (-1) = 0 := by
  have hcl : classNumber (-1) = 0 := by
    rw [classNumber, Nat.card_eq_zero]
    refine Or.inl ⟨fun q => ?_⟩
    have := isNegDiscriminant_of_posDef q.out.2.1 q.out.2.2.1
    exact absurd this (by unfold IsNegDiscriminant; omega)
  rw [weightedClassNumber, hcl]
  simp

/-- `i` is a CM point (`i² + 1 = 0`). -/
theorem UpperHalfPlane.isCMPoint_I : UpperHalfPlane.IsCMPoint UpperHalfPlane.I :=
  ⟨1, 0, 1, one_ne_zero, by rw [UpperHalfPlane.coe_I]; push_cast; rw [Complex.I_sq]; ring⟩

/-- Characterisation: every base point `z_D` is a CM point, a root of
`4X² − 4(D mod 2)X + ((D mod 2)² − D)`. -/
theorem UpperHalfPlane.isCMPoint_baseCMPoint (D : ℤ) (hD : D < 0) :
    UpperHalfPlane.IsCMPoint (UpperHalfPlane.baseCMPoint D hD) := by
  obtain ⟨s, hs, hz⟩ := baseCMPoint_spec D hD
  refine ⟨4, -4 * (D % 2), (D % 2) ^ 2 - D, by norm_num, ?_⟩
  rw [hz]
  push_cast
  linear_combination (s ^ 2) * Complex.I_sq - hs

/-- The point `i · 2^{1/4}` of `ℍ`, a root of `X⁴ − 2` and of no integral quadratic. -/
private noncomputable def quarticPoint : ℍ :=
  ⟨Complex.I * (Real.sqrt (Real.sqrt 2) : ℂ), by simp [Real.sqrt_pos]⟩

/-- Non-instance: `i · 2^{1/4}` is not a CM point (else `√2 = c/a` would be rational). -/
theorem UpperHalfPlane.not_isCMPoint_quarticPoint : ¬ UpperHalfPlane.IsCMPoint quarticPoint := by
  rintro ⟨a, b, c, ha, h⟩
  have hz2 : ((quarticPoint : ℍ) : ℂ) ^ 2 = -(Real.sqrt 2 : ℂ) := by
    change (Complex.I * (Real.sqrt (Real.sqrt 2) : ℂ)) ^ 2 = _
    rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow, Real.sq_sqrt (Real.sqrt_nonneg 2)]
    ring
  rw [hz2] at h
  have hre := congrArg Complex.re h
  change ((a : ℂ) * -(Real.sqrt 2 : ℂ) + b * (Complex.I * (Real.sqrt (Real.sqrt 2) : ℂ)) +
    c).re = (0 : ℂ).re at hre
  simp at hre
  exact (irrational_sqrt_two.intCast_mul ha).ne_int c (by linarith)

/-- `i = z_{x² + y²} ∈ Z_{−4}`. -/
theorem UpperHalfPlane.I_mem_cmPoints_neg_four :
    UpperHalfPlane.I ∈ UpperHalfPlane.cmPoints (-4) := by
  obtain ⟨ha, hb, hc⟩ := coeffs_mk' (1 : ℤ) 0 1
  refine ⟨BinaryQuadraticForm.mk 1 0 1, ⟨discr_mk_one_zero_one', posDef_mk_one_zero_one',
    by rw [IsPrimitive, ha, hb, hc]; decide⟩, by rw [ha]; norm_num,
    by rw [discr_mk_one_zero_one']; norm_num, ?_⟩
  apply UpperHalfPlane.ext
  rw [coe_zQ, ha, hb, discr_mk_one_zero_one', UpperHalfPlane.coe_I]
  have h : Real.sqrt (-((-4 : ℤ) : ℝ)) = 2 := by
    rw [show -((-4 : ℤ) : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [h]; norm_num

/-- Non-instance: `i ∉ Z_{−16}`: the only form of discriminant `−16` with root `i` is the
imprimitive `2x² + 2y²`. -/
theorem UpperHalfPlane.I_not_mem_cmPoints_neg_sixteen :
    UpperHalfPlane.I ∉ UpperHalfPlane.cmPoints (-16) := by
  rintro ⟨Q, ⟨hD, -, hprim⟩, hA, hQ, hz⟩
  obtain ⟨a, b, c, rfl⟩ : ∃ a b c : ℤ, Q = BinaryQuadraticForm.mk a b c := ⟨_, _, _, eq_mk' Q⟩
  obtain ⟨ha, hb, hc⟩ := coeffs_mk' a b c
  have h := congrArg (fun w : ℍ => (w : ℂ)) hz
  simp only [coe_zQ, UpperHalfPlane.coe_I] at h
  rw [ha, hb, hD] at h
  have ha0 : (0 : ℝ) < a := by rw [ha] at hA; exact_mod_cast hA
  have hs : Real.sqrt (-((-16 : ℤ) : ℝ)) = 4 := by
    rw [show -((-16 : ℤ) : ℝ) = 4 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  rw [hs] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add] at hre him
  have hb0 : b = 0 := by
    rcases div_eq_zero_iff.1 hre with h0 | h0
    · exact_mod_cast neg_eq_zero.1 h0
    · linarith
  have ha2 : a = 2 := by
    rw [div_eq_one_iff_eq (ne_of_gt (by linarith))] at him
    exact_mod_cast (by linarith : (a : ℝ) = 2)
  rw [BinaryQuadraticForm.discr, ha, hb, hc, discrim, hb0, ha2] at hD
  have hc2 : c = 2 := by linarith
  rw [IsPrimitive, ha, hb, hc, hb0, ha2, hc2] at hprim
  exact absurd hprim (by decide)

private theorem cmDiscriminant_eq (z : ℍ) (n : ℕ)
    (h1 : ∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * (z : ℂ) ^ 2 + b * z + c = 0 ∧
      b ^ 2 - 4 * a * c = -(n : ℤ))
    (h2 : ∀ m : ℕ, (∃ a b c : ℤ, a ≠ 0 ∧ (a : ℂ) * (z : ℂ) ^ 2 + b * z + c = 0 ∧
      b ^ 2 - 4 * a * c = -(m : ℤ)) → n ≤ m) :
    UpperHalfPlane.cmDiscriminant z = -n := by
  unfold UpperHalfPlane.cmDiscriminant
  congr 2
  exact le_antisymm (Nat.sInf_le h1) (le_csInf ⟨n, h1⟩ h2)

/-- The discriminant of the CM point `i` is `−4` (`x² + 1`; no integral quadratic with
root `i` has discriminant of smaller absolute value). -/
theorem UpperHalfPlane.cmDiscriminant_I : UpperHalfPlane.cmDiscriminant UpperHalfPlane.I = -4 := by
  have hI : ((UpperHalfPlane.I : ℍ) : ℂ) = Complex.I := UpperHalfPlane.coe_I
  have hroot : ((1 : ℤ) : ℂ) * ((UpperHalfPlane.I : ℍ) : ℂ) ^ 2 +
      ((0 : ℤ) : ℂ) * (UpperHalfPlane.I : ℂ) + ((1 : ℤ) : ℂ) = 0 := by
    rw [hI]; push_cast; rw [Complex.I_sq]; ring
  refine cmDiscriminant_eq _ 4 ⟨1, 0, 1, one_ne_zero, hroot, by norm_num⟩ ?_
  rintro m ⟨a, b, c, ha, hroot, hd⟩
  rw [hI, Complex.I_sq] at hroot
  have hre := congrArg Complex.re hroot
  have him := congrArg Complex.im hroot
  simp at hre him
  have hc : c = a := by exact_mod_cast (by linarith : (c : ℝ) = a)
  have hb : b = 0 := by exact_mod_cast him
  rw [hc, hb] at hd
  have h1 : 1 ≤ a ^ 2 := by nlinarith [Int.one_le_abs ha, sq_abs a]
  have h4 : (4 : ℤ) ≤ m := by nlinarith
  exact_mod_cast h4

/-- Degenerate: a point that is not a CM point, e.g. `i · 2^{1/4}`, gets the junk value `0`. -/
theorem UpperHalfPlane.cmDiscriminant_quarticPoint :
    UpperHalfPlane.cmDiscriminant quarticPoint = 0 := by
  unfold UpperHalfPlane.cmDiscriminant
  rw [Nat.sInf_eq_zero.2 (Or.inr (Set.eq_empty_of_forall_notMem fun n hn => by
    obtain ⟨a, b, c, ha, h, -⟩ := hn
    exact UpperHalfPlane.not_isCMPoint_quarticPoint ⟨a, b, c, ha, h⟩))]
  rfl

/-- Characterisation: `j(z) Δ(z) = E₄(z)³` at every CM point. -/
theorem UpperHalfPlane.singularModulus_mul_discriminant (z : {z : ℍ // IsCMPoint z}) :
    UpperHalfPlane.singularModulus z * ModularForm.discriminant z = ModularForm.E₄ z ^ 3 := by
  rw [UpperHalfPlane.singularModulus, ModularForm.jInvariant,
    div_mul_cancel₀ _ (ModularForm.discriminant_ne_zero _)]

/-- Characterisation: a singular modulus vanishes exactly where `E₄` does (so `j(ρ) = 0` iff
`E₄(ρ) = 0`; no constant `744` is subtracted). -/
theorem UpperHalfPlane.singularModulus_eq_zero_iff (z : {z : ℍ // IsCMPoint z}) :
    UpperHalfPlane.singularModulus z = 0 ↔ ModularForm.E₄ z = 0 := by
  rw [UpperHalfPlane.singularModulus, ModularForm.jInvariant,
    div_eq_zero_iff, or_iff_left (ModularForm.discriminant_ne_zero _)]
  exact pow_eq_zero_iff (by norm_num)

/-- `j(z_{−4}) = j(i) = 1728`. -/
theorem UpperHalfPlane.singularModulus_baseCMPoint_neg_four :
    UpperHalfPlane.singularModulus ⟨UpperHalfPlane.baseCMPoint (-4) (by norm_num),
      UpperHalfPlane.isCMPoint_baseCMPoint _ _⟩ = 1728 := by
  change ModularForm.jInvariant (UpperHalfPlane.baseCMPoint (-4) (by norm_num)) = 1728
  rw [UpperHalfPlane.baseCMPoint_neg_four, ModularForm.jInvariant_I]

/-- `j(z_{−3}) = 0`, since `z_{−3} = ρ + 1 = T ρ`, `E₄` has period `1` and `E₄(ρ) = 0`. -/
theorem UpperHalfPlane.singularModulus_baseCMPoint_neg_three :
    UpperHalfPlane.singularModulus ⟨UpperHalfPlane.baseCMPoint (-3) (by norm_num),
      UpperHalfPlane.isCMPoint_baseCMPoint _ _⟩ = 0 := by
  have hz : UpperHalfPlane.baseCMPoint (-3) (by norm_num) =
      ModularGroup.T • UpperHalfPlane.ρ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_T_smul, UpperHalfPlane.coe_vadd]
    apply Complex.ext <;> norm_num [UpperHalfPlane.baseCMPoint, UpperHalfPlane.ρ]
  have hT := ModularForm.apply_smul_mul_denom_zpow ModularForm.E₄ ModularGroup.T
    UpperHalfPlane.ρ
  rw [ModularForm.denom_T_eq_one, _root_.one_zpow, mul_one, ModularForm.E₄_ρ] at hT
  rw [UpperHalfPlane.singularModulus_eq_zero_iff]
  change ModularForm.E₄ (UpperHalfPlane.baseCMPoint (-3) (by norm_num)) = 0
  rw [hz, hT]

/-- Characterisation: `Θ_A(z + 1) = Θ_A(z)`, as `N(𝔞) ∣ N(x)` for `x ∈ 𝔞` (the exponents are
integers). -/
theorem NumberField.idealClassThetaSeries_vadd_one {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra.IsQuadraticExtension ℚ K] (A : ClassGroup (𝓞 K)) (z : ℍ) :
    NumberField.idealClassThetaSeries A ((1 : ℝ) +ᵥ z) = NumberField.idealClassThetaSeries A z := by
  unfold NumberField.idealClassThetaSeries
  dsimp only
  generalize (ClassGroup.mk0_surjective A).choose = I
  refine tsum_congr fun x => ?_
  obtain ⟨k, hk⟩ := Ideal.absNorm_dvd_norm_of_mem x.2
  have hne : (Ideal.absNorm (I : Ideal (𝓞 K)) : ℚ) ≠ 0 := by
    rw [Nat.cast_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact nonZeroDivisors.ne_zero I.2
  have hq : ((Algebra.norm ℤ (x : 𝓞 K) : ℚ) / (Ideal.absNorm (I : Ideal (𝓞 K)) : ℚ)) = k := by
    rw [hk]; push_cast; field_simp
  rw [hq, UpperHalfPlane.coe_vadd]
  push_cast
  rw [show 2 * (π : ℂ) * Complex.I * k * (1 + z) =
    2 * π * Complex.I * k * z + k * (2 * π * Complex.I) by ring, Complex.exp_add,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- Characterisation: `f_χ(z + 1) = f_χ(z)`. -/
theorem NumberField.classCharacterForm_vadd_one {K : Type*} [Field K] [NumberField K]
    [IsTotallyComplex K] [Algebra.IsQuadraticExtension ℚ K] (χ : ClassGroup (𝓞 K) →* ℂˣ)
    (z : ℍ) :
    NumberField.classCharacterForm χ ((1 : ℝ) +ᵥ z) = NumberField.classCharacterForm χ z := by
  simp only [NumberField.classCharacterForm, NumberField.idealClassThetaSeries_vadd_one]

/-- Characterisation: `Θ_A(z) → 1` as `Im z → ∞`: the constant term is the single term `x = 0`,
every other `x ∈ 𝔞` has `N(x)/N(𝔞) ≥ 1` (dominated convergence, the norm form being positive
definite on the lattice `𝔞`). -/
theorem NumberField.tendsto_idealClassThetaSeries_atImInfty
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    [Algebra.IsQuadraticExtension ℚ K]
    (A : ClassGroup (𝓞 K)) :
    Filter.Tendsto (NumberField.idealClassThetaSeries A) UpperHalfPlane.atImInfty (nhds 1) := by
  classical
  unfold NumberField.idealClassThetaSeries
  dsimp only
  generalize (ClassGroup.mk0_surjective A).choose = J
  set N : ℚ := (Ideal.absNorm (J : Ideal (𝓞 K)) : ℚ) with hNdef
  have hN : 0 < N := by
    rw [hNdef, Nat.cast_pos, Nat.pos_iff_ne_zero, Ne, Ideal.absNorm_eq_zero_iff]
    exact nonZeroDivisors.ne_zero J.2
  set e : ↥J.1 → ℚ := fun x => (Algebra.norm ℤ (x : 𝓞 K) : ℚ) / N with he_def
  set v : ↥J.1 → NumberField.mixedEmbedding.integerLattice K := fun x =>
    ⟨NumberField.mixedEmbedding K ((x : 𝓞 K) : K), LinearMap.mem_range_self _ (x : 𝓞 K)⟩
  have hv : Function.Injective v := fun x y h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext
      (NumberField.RingOfIntegers.coe_injective (NumberField.mixedEmbedding_injective K h'))
  have hle : ∀ x, ‖v x‖ ^ 2 / (N : ℝ) ≤ (e x : ℝ) := fun x => by
    simp only [he_def, Rat.cast_div, Algebra.coe_norm_int]
    gcongr
    exact sq_norm_mixedEmbedding_le _
  have he0 : ∀ x, 0 ≤ e x := fun x => by
    have := (div_nonneg (sq_nonneg _) (by exact_mod_cast hN.le)).trans (hle x)
    exact_mod_cast this
  have hepos : ∀ x, x ≠ 0 → 0 < e x := fun x hx => by
    refine lt_of_le_of_ne (he0 x) (Ne.symm ?_)
    simp only [he_def, div_ne_zero_iff, Int.cast_ne_zero, Algebra.norm_ne_zero_iff, ne_eq]
    exact ⟨fun h => hx (Subtype.ext h), hN.ne'⟩
  have hnorm : ∀ (z : ℍ) x, ‖cexp (2 * π * I * ((e x : ℚ) : ℂ) * (z : ℂ))‖ =
      Real.exp (-(2 * π * (e x : ℝ) * z.im)) := fun z x => by
    rw [Complex.norm_exp]; congr 1; simp
  have him : Filter.Tendsto UpperHalfPlane.im UpperHalfPlane.atImInfty Filter.atTop :=
    Filter.tendsto_comap
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := UpperHalfPlane.atImInfty)
    (f := fun z x => cexp (2 * π * I * ((e x : ℚ) : ℂ) * (z : ℂ)))
    (g := fun x => if x = 0 then 1 else 0)
    (bound := fun x => Real.exp (-(2 * π / N) * ‖v x‖ ^ 2))
    ((summable_exp_neg_mul_sq (K := K) (c := 2 * π / N) (by positivity)).comp_injective hv)
    (fun x => by
      by_cases hx : x = 0
      · subst hx
        simp [he_def]
      · simp only [hx, if_false]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        simp_rw [hnorm]
        refine Real.tendsto_exp_atBot.comp ?_
        simp_rw [neg_mul_eq_neg_mul]
        exact him.const_mul_atTop_of_neg (by have := hepos x hx; simp; positivity))
    (by
      filter_upwards [him.eventually (Filter.eventually_ge_atTop 1)] with z hz x
      rw [hnorm]
      have h1 := hle x
      have h2 : (0 : ℝ) ≤ e x := by exact_mod_cast he0 x
      refine Real.exp_le_exp.2 ?_
      rw [div_le_iff₀ (by exact_mod_cast hN)] at h1
      have : 2 * π / N * ‖v x‖ ^ 2 ≤ 2 * π * (e x : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hN)]
        nlinarith [Real.pi_pos]
      nlinarith [Real.pi_pos, mul_nonneg (mul_nonneg Real.pi_pos.le h2) (sub_nonneg.2 hz)])
  rw [tsum_ite_eq] at key
  exact key

/-- Characterisation: the constant term of `f_1` is `h / w`: `f_1(z) → h_K / w_K` as `Im z → ∞`. -/
theorem NumberField.tendsto_classCharacterForm_one_atImInfty
    {K : Type*} [Field K] [NumberField K] [NumberField.IsTotallyComplex K]
    [Algebra.IsQuadraticExtension ℚ K] :
    Filter.Tendsto (NumberField.classCharacterForm (1 : ClassGroup (𝓞 K) →* ℂˣ))
      UpperHalfPlane.atImInfty
      (nhds ((NumberField.classNumber K : ℂ) / (NumberField.Units.torsionOrder K : ℂ))) := by
  have h := (tendsto_finsetSum Finset.univ fun A _ =>
    NumberField.tendsto_idealClassThetaSeries_atImInfty (K := K) A).const_mul
      (NumberField.Units.torsionOrder K : ℂ)⁻¹
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at h
  unfold NumberField.classCharacterForm
  simp only [MonoidHom.one_apply, Units.val_one, one_mul]
  rwa [div_eq_inv_mul, NumberField.classNumber]

/-- `η(z) η(23z) = q ∏ (1 − qⁿ)(1 − q^{23n})`, `q = e^{2πiz}` (the powers `q^{1/24}`
and `q^{23/24}` combine to `q`). -/
theorem ModularForm.etaProduct_twentyThree (z : ℍ) :
    ModularForm.etaProduct 23 z = cexp (2 * π * Complex.I * z) *
      ((∏' n, (1 - ModularForm.eta_q n z)) *
        ∏' n, (1 - ModularForm.eta_q n (((23 : ℕ) : ℂ) * z))) := by
  simp only [ModularForm.etaProduct, ModularForm.eta, Function.Periodic.qParam]
  rw [mul_mul_mul_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

/-- Agreement: `η(z) η(23z)` is the eta-quotient with exponents `a₁ = a₂₃ = 1`. -/
theorem ModularForm.etaProduct_twentyThree_eq_etaQuotient (z : ℍ) :
    ModularForm.etaProduct 23 z =
      ModularForm.etaQuotient (Finsupp.single 1 1 + Finsupp.single 23 1) z := by
  rw [ModularForm.etaQuotient, Finsupp.prod_add_index_of_disjoint, Finsupp.prod_single_index,
    Finsupp.prod_single_index, ModularForm.etaProduct]
  · simp
  · simp
  · simp
  · rw [Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero]
    simp

