import Canon.NumberTheory.Automorphic.FunctionField.Satake
import Mathlib.RepresentationTheory.Coinduced
import Mathlib.RingTheory.LaurentSeries

open Matrix
open scoped WithZero MatrixGroups

noncomputable section

/-- The `t`-adic valuation of `ℚ((t))`. -/
abbrev vL : Valuation (LaurentSeries ℚ) ℤᵐ⁰ := Valued.v

/-- `v(tᵐ) = exp(-m)` for the `t`-adic valuation of `ℚ((t))`. -/
lemma vL_single (m : ℤ) : vL (HahnSeries.single m (1 : ℚ)) = WithZero.exp (-m) :=
  LaurentSeries.valuation_single_zpow ℚ m

/-- `diag(t, 1) ∈ GL_2(ℚ((t)))`. -/
def diagT : GL (Fin 2) (LaurentSeries ℚ) :=
  GeneralLinearGroup.mkOfDetNeZero !![HahnSeries.single 1 1, 0; 0, 1]
    (by simp [Matrix.det_fin_two_of, HahnSeries.single_eq_zero_iff])

/-- `[[1, b], [0, 1]] ∈ GL_2(K)`. -/
def upperUnipotent {K : Type*} [Field K] (b : K) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, b; 0, 1] (by simp [Matrix.det_fin_two_of])

/-- `[[1, 0], [1, 1]] ∈ GL_2(K)`. -/
def lowerUnipotent (K : Type*) [Field K] : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [Matrix.det_fin_two_of])

namespace Matrix.GeneralLinearGroup

/-- `δ^{1/2} χ_a(diag(t, 1)) = q^{-1/2} a₁` on `GL_2`; with `a = (1, 1)` and `s = 2`
this is `1/2` (the sign of the `δ^{1/2}` exponent and of `ord` are both tested). -/
theorem unramifiedTorusCharacter_diagT :
    ((unramifiedTorusCharacter vL ![1, 1] (Units.mk0 (2 : ℚ) two_ne_zero) diagT : ℚˣ) : ℚ) =
      1 / 2 := by
  simp [unramifiedTorusCharacter, Fin.prod_univ_two, diagT, vL_single]

section General

variable {K E : Type*} [Field K] [Field E] (v : Valuation K ℤᵐ⁰) (s : Eˣ)

/-- The valuations of the entries of a square matrix are bounded by some `exp c`. -/
lemma exists_valuation_entry_le {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    ∃ c : ℤ, ∀ i j, v (A i j) ≤ WithZero.exp c := by
  obtain ⟨B, hB⟩ := Finite.bddAbove_range fun p : Fin n × Fin n => v (A p.1 p.2)
  refine ⟨WithZero.log B, fun i j => (hB ⟨(i, j), rfl⟩).trans ?_⟩
  rcases eq_or_ne B 0 with h | h
  · rw [h]; exact zero_le
  · rw [WithZero.exp_log h]

/-- The principal series is stable under right translation (conjugating a congruence subgroup
by `h` lands in a congruence subgroup of lower level). -/
theorem unramifiedPrincipalSeries_isRightTranslationStable {n : ℕ} (a : Fin n → Eˣ) :
    (unramifiedPrincipalSeries v a s).IsRightTranslationStable := by
  rintro h f ⟨⟨m, hm⟩, hf⟩
  obtain ⟨c, hc⟩ := exists_valuation_entry_le v (h : Matrix (Fin n) (Fin n) K)
  obtain ⟨c', hc'⟩ :=
    exists_valuation_entry_le v ((h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K)
  refine ⟨⟨(m + c + c').toNat, fun κ hκ g => ?_⟩, fun b g hb => ?_⟩
  · show f (g * κ * h) = f (g * h)
    rw [show g * κ * h = g * h * (h⁻¹ * κ * h) by group]
    refine hm _ (fun i j => ?_) _
    have hX : ((h⁻¹ * κ * h : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) - 1 =
        ((h⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) * ((κ : Matrix (Fin n) (Fin n) K) - 1) *
          (h : Matrix (Fin n) (Fin n) K) := by
      rw [Units.val_mul, Units.val_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
        ← Units.val_mul h⁻¹ h, inv_mul_cancel, Units.val_one]
    rw [← Matrix.sub_apply, hX, Matrix.mul_apply]
    refine v.map_sum_le fun l _ => ?_
    rw [Matrix.mul_apply, Finset.sum_mul]
    refine v.map_sum_le fun k _ => ?_
    rw [map_mul, map_mul]
    calc v ((h⁻¹ : GL (Fin n) K) i k) * v (((κ : Matrix (Fin n) (Fin n) K) - 1) k l) * v (h l j)
        ≤ WithZero.exp c' * WithZero.exp (-(((m + c + c').toNat : ℕ) : ℤ)) * WithZero.exp c := by
          gcongr
          · exact hc' i k
          · rw [Matrix.sub_apply]; exact hκ k l
          · exact hc l j
      _ = WithZero.exp (c' + -(((m + c + c').toNat : ℕ) : ℤ) + c) := by
          rw [WithZero.exp_add, WithZero.exp_add]
      _ ≤ WithZero.exp (-(m : ℤ)) := WithZero.exp_le_exp.2 (by omega)
  · simpa only [mul_assoc] using hf b (g * h) hb

/-- Non-instance: a constant function is not in the principal series once the character is
nontrivial on some upper-triangular `b`. -/
theorem const_one_notMem_unramifiedPrincipalSeries {n : ℕ} (a : Fin n → Eˣ) (b : GL (Fin n) K)
    (hb : (b : Matrix (Fin n) (Fin n) K).BlockTriangular id)
    (hψ : (unramifiedTorusCharacter v a s b : E) ≠ 1) :
    (fun _ => (1 : E)) ∉ unramifiedPrincipalSeries v a s := fun h =>
  hψ (by have := h.2 b 1 hb; simp only [mul_one] at this; exact this.symm)

/-- Degenerate: `(W, W)` is never an unramified constituent (the zero quotient is not
irreducible). -/
theorem not_isUnramifiedConstituent_self {n : ℕ} (a : Fin n → Eˣ)
    (W : Submodule E (GL (Fin n) K → E)) : ¬ IsUnramifiedConstituent v a s W W :=
  fun h => lt_irrefl _ h.2.2.1

variable (K) (n : ℕ) in
/-- The upper-triangular Borel subgroup `B_n(K)` of `GL_n(K)`. -/
def upperTriangularBorel : Subgroup (GL (Fin n) K) where
  carrier := {b | (b : Matrix (Fin n) (Fin n) K).BlockTriangular id}
  one_mem' := by
    show ((1 : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).BlockTriangular id
    rw [Units.val_one]; exact Matrix.blockTriangular_one
  mul_mem' {b b'} hb hb' := by
    show ((b * b' : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).BlockTriangular id
    rw [Units.val_mul]; exact hb.mul hb'
  inv_mem' {b} hb := by
    show ((b⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K).BlockTriangular id
    let _ := b.invertible
    rw [Matrix.coe_units_inv]; exact Matrix.blockTriangular_inv_of_blockTriangular hb

/-- The diagonal of a product of upper-triangular matrices is the product of the diagonals. -/
lemma upperTriangularBorel_mul_apply_self {n : ℕ} {b b' : GL (Fin n) K}
    (hb : b ∈ upperTriangularBorel K n) (hb' : b' ∈ upperTriangularBorel K n) (i : Fin n) :
    (b * b') i i = b i i * b' i i := by
  rw [Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i]
  · intro k _ hki
    rcases lt_or_gt_of_ne hki with h | h
    · rw [hb h, zero_mul]
    · rw [hb' h, mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- The diagonal entries of an invertible upper-triangular matrix are nonzero. -/
lemma upperTriangularBorel_apply_self_ne_zero {n : ℕ} {b : GL (Fin n) K}
    (hb : b ∈ upperTriangularBorel K n) (i : Fin n) : b i i ≠ 0 := by
  have h := Matrix.GeneralLinearGroup.det_ne_zero b
  rw [Matrix.det_of_isUpperTriangular hb] at h
  exact Finset.prod_ne_zero_iff.1 h i (Finset.mem_univ i)

/-- `δ^{1/2} χ_a` is multiplicative on the upper-triangular Borel. -/
lemma unramifiedTorusCharacter_mul_of_mem {n : ℕ} (a : Fin n → Eˣ) {b b' : GL (Fin n) K}
    (hb : b ∈ upperTriangularBorel K n) (hb' : b' ∈ upperTriangularBorel K n) :
    unramifiedTorusCharacter v a s (b * b') =
      unramifiedTorusCharacter v a s b * unramifiedTorusCharacter v a s b' := by
  simp only [unramifiedTorusCharacter, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [upperTriangularBorel_mul_apply_self hb hb', map_mul,
    WithZero.log_mul ((v.ne_zero_iff).2 (upperTriangularBorel_apply_self_ne_zero hb i))
      ((v.ne_zero_iff).2 (upperTriangularBorel_apply_self_ne_zero hb' i)), neg_add, zpow_add]

/-- The character `δ^{1/2} χ_a` of `B_n(K)` as a one-dimensional representation on `E`. -/
def torusCharacterBorelRep {n : ℕ} (a : Fin n → Eˣ) :
    Representation E (upperTriangularBorel K n) E where
  toFun b := (unramifiedTorusCharacter v a s b : E) • LinearMap.id
  map_one' := by ext; simp [unramifiedTorusCharacter]
  map_mul' b b' := by
    ext
    simp [unramifiedTorusCharacter_mul_of_mem v s a b.2 b'.2, mul_comm]

/-- Agreement with Mathlib: the principal series is `Representation.coindV` along the inclusion
`B_n(K) → GL_n(K)` of the character `δ^{1/2} χ_a`, intersected with the smooth functions. -/
theorem mem_unramifiedPrincipalSeries_iff_coindV {n : ℕ} (a : Fin n → Eˣ)
    (f : GL (Fin n) K → E) :
    f ∈ unramifiedPrincipalSeries v a s ↔
      (∃ m : ℕ, ∀ κ : GL (Fin n) K,
        (∀ i j, v (κ i j - (1 : Matrix (Fin n) (Fin n) K) i j) ≤ WithZero.exp (-(m : ℤ))) →
        ∀ g, f (g * κ) = f g) ∧
      f ∈ Representation.coindV (upperTriangularBorel K n).subtype
        (torusCharacterBorelRep v s a) := by
  rw [Representation.mem_coindV]
  refine ⟨fun h => ⟨h.1, fun b g => ?_⟩, fun h => ⟨h.1, fun b g hb => ?_⟩⟩
  · simpa [torusCharacterBorelRep] using h.2 b g b.2
  · simpa [torusCharacterBorelRep] using h.2 ⟨b, hb⟩ g

end General

section GLOne

variable {K E : Type*} [Field K] [Field E] (v : Valuation K ℤᵐ⁰) (a : Fin 1 → Eˣ) (s : Eˣ)

/-- On `GL_1`, matrix multiplication is multiplication of the entries. -/
lemma glOne_mul_apply (g h : GL (Fin 1) K) : (g * h) 0 0 = g 0 0 * h 0 0 := by
  simp [Matrix.mul_apply]

/-- The entry of an element of `GL_1` is nonzero. -/
lemma glOne_apply_ne_zero (g : GL (Fin 1) K) : g 0 0 ≠ 0 := by
  intro h
  have : (g⁻¹ * g) 0 0 = (1 : GL (Fin 1) K) 0 0 := by rw [inv_mul_cancel]
  rw [glOne_mul_apply, h, mul_zero] at this
  simp at this

/-- Every `1 × 1` matrix is upper-triangular. -/
lemma blockTriangular_fin_one (b : Matrix (Fin 1) (Fin 1) K) : b.BlockTriangular id :=
  fun i j hij => absurd hij (by simp [Subsingleton.elim i j])

/-- Agreement: on `GL_1` the character is the unramified character `g ↦ a^{ord g}`. -/
theorem unramifiedTorusCharacter_glOne (g : GL (Fin 1) K) :
    unramifiedTorusCharacter v a s g = a 0 ^ (-WithZero.log (v (g 0 0))) := by
  simp [unramifiedTorusCharacter]

/-- On `GL_1`, `δ^{1/2} χ_a` is multiplicative. -/
lemma unramifiedTorusCharacter_glOne_mul (g h : GL (Fin 1) K) :
    unramifiedTorusCharacter v a s (g * h) =
      unramifiedTorusCharacter v a s g * unramifiedTorusCharacter v a s h := by
  rw [unramifiedTorusCharacter_glOne, unramifiedTorusCharacter_glOne,
    unramifiedTorusCharacter_glOne, glOne_mul_apply, map_mul,
    WithZero.log_mul ((v.ne_zero_iff).2 (glOne_apply_ne_zero g))
      ((v.ne_zero_iff).2 (glOne_apply_ne_zero h)), neg_add, zpow_add]

/-- On `GL_1`, `δ^{1/2} χ_a(1) = 1`. -/
lemma unramifiedTorusCharacter_glOne_one : unramifiedTorusCharacter v a s 1 = 1 := by
  simp [unramifiedTorusCharacter_glOne]

/-- On `GL_1`, `δ^{1/2} χ_a` is trivial on the level-one congruence subgroup `1 + 𝔪`. -/
lemma unramifiedTorusCharacter_glOne_eq_one (κ : GL (Fin 1) K)
    (hκ : ∀ i j, v (κ i j - (1 : Matrix (Fin 1) (Fin 1) K) i j) ≤ WithZero.exp (-((1 : ℕ) : ℤ))) :
    unramifiedTorusCharacter v a s κ = 1 := by
  have h : v (κ 0 0 - 1) < 1 := by
    have := hκ 0 0
    rw [Matrix.one_apply_eq] at this
    exact this.trans_lt (by rw [← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num)
  have h1 : v (κ 0 0) = 1 := by
    rw [show κ 0 0 = 1 + (κ 0 0 - 1) by ring]; exact v.map_one_add_of_lt h
  rw [unramifiedTorusCharacter_glOne, h1, WithZero.log_one, neg_zero, zpow_zero]

/-- Test (`n = 1`): every vector of the principal series is `f(1)` times the character. -/
theorem unramifiedPrincipalSeries_glOne {f : GL (Fin 1) K → E}
    (hf : f ∈ unramifiedPrincipalSeries v a s) (g : GL (Fin 1) K) :
    f g = unramifiedTorusCharacter v a s g * f 1 := by
  simpa using hf.2 g 1 (blockTriangular_fin_one _)

/-- On `GL_1`, the character itself lies in the principal series (smooth of level one). -/
lemma unramifiedTorusCharacter_mem_glOne :
    (fun g => (unramifiedTorusCharacter v a s g : E)) ∈ unramifiedPrincipalSeries v a s :=
  ⟨⟨1, fun κ hκ g => by
    show (unramifiedTorusCharacter v a s (g * κ) : E) = unramifiedTorusCharacter v a s g
    rw [unramifiedTorusCharacter_glOne_mul, unramifiedTorusCharacter_glOne_eq_one v a s κ hκ,
      mul_one]⟩, fun b g _ => by simp [unramifiedTorusCharacter_glOne_mul]⟩

/-- Test (`n = 1`): `(⊥, Ind(χ_a))` is an unramified irreducible constituent. -/
theorem isUnramifiedConstituent_glOne :
    IsUnramifiedConstituent v a s ⊥ (unramifiedPrincipalSeries v a s) := by
  have hmem := unramifiedTorusCharacter_mem_glOne v a s
  have hne : (fun g => (unramifiedTorusCharacter v a s g : E)) ∉ (⊥ : Submodule E _) := by
    intro h
    have := congrFun ((Submodule.mem_bot E).1 h) 1
    simp [unramifiedTorusCharacter_glOne_one] at this
  refine ⟨fun h f hf => ?_, unramifiedPrincipalSeries_isRightTranslationStable v s a,
    bot_lt_iff_ne_bot.2 fun h => hne (h ▸ hmem), le_rfl, ?_, _, hmem, hne, ?_⟩
  · rw [Submodule.mem_bot] at hf ⊢; subst hf; rfl
  · intro U _ _ hU
    by_cases h0 : U = ⊥
    · exact Or.inl h0
    right
    obtain ⟨f, hfU, hf0⟩ := (Submodule.ne_bot_iff U).1 h0
    have hf := unramifiedPrincipalSeries_glOne v a s (hU hfU)
    have h1 : f 1 ≠ 0 := fun h1 => hf0 (funext fun g => by simp [hf g, h1])
    refine le_antisymm hU fun f' hf' => ?_
    have : f' = (f' 1 / f 1) • f := funext fun g => by
      rw [Pi.smul_apply, smul_eq_mul, hf g, unramifiedPrincipalSeries_glOne v a s hf' g]
      field_simp
    rw [this]
    exact U.smul_mem _ hfU
  · rintro κ ⟨κ', rfl⟩
    have h1 : v (map v.integer.subtype κ' 0 0) ≤ 1 := by
      rw [GeneralLinearGroup.map_apply]; exact (κ' 0 0).2
    have h2 : v (map v.integer.subtype κ'⁻¹ 0 0) ≤ 1 := by
      rw [GeneralLinearGroup.map_apply]; exact (κ'⁻¹ 0 0).2
    have h3 : v (map v.integer.subtype κ'⁻¹ 0 0) * v (map v.integer.subtype κ' 0 0) = 1 := by
      rw [← map_mul, ← glOne_mul_apply, ← map_mul, inv_mul_cancel, map_one]; simp
    have h4 : v (map v.integer.subtype κ' 0 0) = 1 :=
      le_antisymm h1 (calc 1 = _ := h3.symm
        _ ≤ 1 * v (map v.integer.subtype κ' 0 0) := by gcongr
        _ = _ := one_mul _)
    have h5 : unramifiedTorusCharacter v a s (map v.integer.subtype κ') = 1 := by
      rw [unramifiedTorusCharacter_glOne, h4]; simp
    rw [Submodule.mem_bot]
    funext g
    simp [unramifiedTorusCharacter_glOne_mul, h5]

/-- The one-dimensional representation `g ↦ δ^{1/2} χ_a(g)` of `GL_1(K)` on `E`. -/
def torusCharacterRep : Representation E (GL (Fin 1) K) E where
  toFun g := (unramifiedTorusCharacter v a s g : E) • LinearMap.id
  map_one' := by ext; simp [unramifiedTorusCharacter_glOne_one]
  map_mul' g h := by ext; simp [unramifiedTorusCharacter_glOne_mul, mul_comm]

/-- Test (`n = 1`): the character `δ^{1/2} χ_a` of `GL_1(K)` has Satake parameter `{a₁}`. -/
theorem isSatakeParameter_glOne :
    IsSatakeParameter v s (torusCharacterRep v a s) {a 0} := by
  refine ⟨a, rfl, ⊥, _, isUnramifiedConstituent_glOne v a s,
    (LinearMap.proj (1 : GL (Fin 1) K)).comp (unramifiedPrincipalSeries v a s).subtype,
    ?_, ?_, ?_⟩
  · intro c
    refine ⟨⟨c • fun g => (unramifiedTorusCharacter v a s g : E),
      Submodule.smul_mem _ c (unramifiedTorusCharacter_mem_glOne v a s)⟩, ?_⟩
    simp [unramifiedTorusCharacter_glOne_one]
  · intro f
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, Submodule.mem_bot]
    constructor
    · intro h
      funext g
      rw [unramifiedPrincipalSeries_glOne v a s f.2 g, h, mul_zero]
      rfl
    · intro h
      rw [h]
      rfl
  · intro h f f' hf'
    simp [torusCharacterRep, hf', unramifiedPrincipalSeries_glOne v a s f.2 h]

end GLOne

/-- `[[1, 1], [0, 1]]` lies in the unipotent radical `N_1` of `GL_2`. -/
theorem isInUnipotentRadical_upperUnipotent : IsInUnipotentRadical 1 (upperUnipotent (1 : ℚ)) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [upperUnipotent]

/-- Non-instance: the lower unipotent `[[1, 0], [1, 1]]` is not in `N_1` (wrong parabolic). -/
theorem not_isInUnipotentRadical_lowerUnipotent : ¬ IsInUnipotentRadical 1 (lowerUnipotent ℚ) :=
  fun h => by simpa [lowerUnipotent] using h 1 0

/-- Degenerate: on `GL_1` (no proper parabolic) every function is cuspidal. -/
theorem isCuspidal_glOne {A F E : Type*} [CommRing A] [TopologicalSpace A] [Field F] [Field E]
    (ι : F →+* A) (f : GL (Fin 1) A → E) : IsCuspidal ι f :=
  fun r h0 h1 => absurd h1 (by omega)

/-- Non-instance: a nonzero constant is not cuspidal on `GL_2` when `N_1(F) = N_1(A)`
(`A = F = ℚ`), where the constant term of `f` is `f` itself. -/
theorem not_isCuspidal_const :
    ¬ IsCuspidal (n := 2) (E := ℚ) (RingHom.id ℚ) (fun _ : GL (Fin 2) ℚ => (1 : ℚ)) := by
  intro h
  obtain ⟨m, ψ, u, hψ, hf⟩ := h 1 (by norm_num) (by norm_num) 1
  have h1 : IsInUnipotentRadical 1 (1 : GL (Fin 2) ℚ) := fun i j => by
    by_cases hij : i = j <;> simp [hij]
  have hu : ∀ j, ψ j (u j) = ψ j 1 := fun j => by
    simpa [GeneralLinearGroup.map_id] using (hψ j).2.2 (u j) 1 (hψ j).2.1 h1
  have := hf 1 h1
  simp [hu] at this

/-- The upper-right entry of `[[1, b], [0, 1]]` is `b`. -/
lemma upperUnipotent_apply_zero_one {K : Type*} [Field K] (b : K) : upperUnipotent b 0 1 = b := by
  simp [upperUnipotent]

/-- `[[1, t⁻ⁿ], [0, 1]] ∈ H_n` (the upper-right entry may have a pole of order `n`). -/
theorem upperUnipotent_mem_mirabolicLevelSubgroup (n : ℕ) (hn : 1 ≤ n) :
    upperUnipotent (HahnSeries.single (-(n : ℤ)) (1 : ℚ)) ∈ mirabolicLevelSubgroup vL n hn := by
  show _ ∧ _ ∧ _ ∧ _
  refine ⟨by simp [upperUnipotent], by simp [upperUnipotent], by simp [upperUnipotent], ?_⟩
  rw [upperUnipotent_apply_zero_one, vL_single, neg_neg]

/-- Non-instance: `[[1, t^{-(n+1)}], [0, 1]] ∉ H_n`. -/
theorem upperUnipotent_notMem_mirabolicLevelSubgroup (n : ℕ) (hn : 1 ≤ n) :
    upperUnipotent (HahnSeries.single (-((n : ℤ) + 1)) (1 : ℚ)) ∉
      mirabolicLevelSubgroup vL n hn := by
  rintro ⟨-, -, -, h4⟩
  rw [upperUnipotent_apply_zero_one, vL_single, neg_neg, WithZero.exp_le_exp] at h4
  omega

/-- Non-instance: `H_n` lies in the mirabolic subgroup, so `[[1, 0], [1, 1]] ∉ H_n`. -/
theorem lowerUnipotent_notMem_mirabolicLevelSubgroup (n : ℕ) (hn : 1 ≤ n) :
    lowerUnipotent (LaurentSeries ℚ) ∉ mirabolicLevelSubgroup vL n hn := by
  rintro ⟨h10, -⟩
  simp [lowerUnipotent] at h10

/-- `diag(u, 1) ∈ GL_2(K)` for `u ≠ 0`. -/
def diagLeft {K : Type*} [Field K] (u : K) (h : u ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![u, 0; 0, 1] (by simp [Matrix.det_fin_two_of, h])

/-- `1 + tᵐ ≠ 0` in `ℚ((t))` (its constant coefficient is `1` or `2`). -/
lemma one_add_single_ne_zero (m : ℤ) : (1 + HahnSeries.single m (1 : ℚ) : LaurentSeries ℚ) ≠ 0 := by
  intro h
  have := congrArg (fun f : LaurentSeries ℚ => f.coeff 0) h
  by_cases hm : m = 0
  · subst hm
    simp only [HahnSeries.coeff_add, HahnSeries.coeff_single_same, HahnSeries.coeff_one] at this
    norm_num at this
  · simp [Ne.symm hm] at this

/-- The `(0, 0)` entry of `diag(1 + tᵐ, 1)` minus one is `tᵐ`. -/
lemma diagLeft_one_add_single_sub_one (m : ℤ) :
    (diagLeft _ (one_add_single_ne_zero m) : GL (Fin 2) (LaurentSeries ℚ)) 0 0 - 1 =
      HahnSeries.single m 1 := by
  simp [diagLeft]

/-- `diag(1 + tⁿ, 1) ∈ H_n` (the `(0, 0)` entry may be any element of `1 + tⁿO`). -/
theorem diagLeft_mem_mirabolicLevelSubgroup (n : ℕ) (hn : 1 ≤ n) :
    diagLeft _ (one_add_single_ne_zero n) ∈ mirabolicLevelSubgroup vL n hn := by
  refine ⟨by simp [diagLeft], by simp [diagLeft], ?_, by simp [diagLeft]⟩
  rw [diagLeft_one_add_single_sub_one, vL_single]

/-- Non-instance: `diag(1 + t^{n-1}, 1) ∉ H_n` (`g₀₀ - 1` must lie in `tⁿO`). -/
theorem diagLeft_notMem_mirabolicLevelSubgroup (n : ℕ) (hn : 1 ≤ n) :
    diagLeft _ (one_add_single_ne_zero ((n : ℤ) - 1)) ∉ mirabolicLevelSubgroup vL n hn := by
  rintro ⟨-, -, h3, -⟩
  rw [diagLeft_one_add_single_sub_one, vL_single, WithZero.exp_le_exp] at h3
  omega

end Matrix.GeneralLinearGroup

namespace FunctionField

open Matrix.GeneralLinearGroup

/-- `ℚ` over itself has no places (every valuation subring containing `ℚ` is `ℚ`). -/
instance : IsEmpty (Place ℚ ℚ) :=
  ⟨fun x => x.2.1 (by ext c; simpa using x.2.2 c)⟩

/-- The (vacuous) normalisation data over `ℚ / ℚ`. -/
def normalizationRat : PlaceNormalization ℚ ℚ ℚ where
  val x := isEmptyElim x
  isEquiv x := isEmptyElim x
  exists_uniformizer x := isEmptyElim x
  sqrtq x := isEmptyElim x
  sqrtq_sq x := isEmptyElim x

/-- Degenerate: with no places, every family is the Satake collection (the condition is local at
every place, with no global constraint). -/
theorem isSatakeCollection_of_isEmpty (n : ℕ) (Γ : Place ℚ ℚ → Multiset ℚˣ) :
    IsSatakeCollection (n := n) normalizationRat (V := fun _ => ℚ) (fun x => isEmptyElim x) Γ :=
  fun x => isEmptyElim x

/-- Each entry of a Satake collection of `GL_n` has exactly `n` elements. -/
theorem IsSatakeCollection.card_eq {k F E : Type*} [Field k] [Field F] [Algebra k F] [Field E]
    {n : ℕ} {N : PlaceNormalization E k F} {V : Place k F → Type*} [∀ x, AddCommGroup (V x)]
    [∀ x, Module E (V x)] {ρ : ∀ x : Place k F, Representation E (GL (Fin n) x.Completion) (V x)}
    {Γ : Place k F → Multiset Eˣ} (h : IsSatakeCollection N ρ Γ) (x : Place k F) :
    Multiset.card (Γ x) = n := by
  obtain ⟨a, ha, -⟩ := h x
  simp [← ha]

/-- `diag(ϖ, 1) ∈ GL_2(K)` for `ϖ ≠ 0`. -/
def diagUniformizer {K : Type*} [Field K] (ϖ : K) (h : ϖ ≠ 0) : GL (Fin 2) K :=
  GeneralLinearGroup.mkOfDetNeZero !![ϖ, 0; 0, 1] (by simp [Matrix.det_fin_two_of, h])

/-- For every place normalisation, `δ_B(diag(ϖ_x, 1)) = q_x⁻¹` at a uniformizer `ϖ_x`,
i.e. `(δ^{1/2} χ_{(1,1)}(diag(ϖ_x, 1)))² · q_x = 1` (this uses `sqrtq x ^ 2 = q_x`). -/
theorem PlaceNormalization.unramifiedTorusCharacter_sq_mul_residueCard {k F E : Type*} [Field k]
    [Field F] [Algebra k F] [Field E] (N : PlaceNormalization E k F) (x : Place k F)
    (ϖ : x.Completion) (hϖ : N.val x ϖ = WithZero.exp (-1)) (hϖ0 : ϖ ≠ 0) :
    ((unramifiedTorusCharacter (N.val x) ![1, 1] (N.sqrtq x) (diagUniformizer ϖ hϖ0) : Eˣ) :
      E) ^ 2 * x.residueCard = 1 := by
  have hs := N.sqrtq_sq x
  have h00 : (diagUniformizer ϖ hϖ0) 0 0 = ϖ := by simp [diagUniformizer]
  have h11 : (diagUniformizer ϖ hϖ0) 1 1 = 1 := by simp [diagUniformizer]
  simp only [unramifiedTorusCharacter, Fin.prod_univ_two, h00, h11, hϖ, map_one]
  rw [← hs]
  simp

/-- Characterisation (uses `isEquiv`): `N.val x c ≤ 1` exactly on the integers `O_x`, so `val x`
is equivalent to the canonical valuation of `K_x`. -/
theorem PlaceNormalization.val_le_one_iff {k F E : Type*} [Field k] [Field F] [Algebra k F]
    [Field E] (N : PlaceNormalization E k F) (x : Place k F) (c : x.Completion) :
    N.val x c ≤ 1 ↔ c ∈ x.integers := by
  have := (N.isEquiv x) c 1
  show N.val x c ≤ 1 ↔ Valued.v c ≤ 1
  simpa only [map_one] using this

/-- Test (uses `isEquiv` and `exists_uniformizer`): every uniformizer `ϖ` of `O_x` has
`N.val x ϖ = exp (-1)`, i.e. `ord_x ϖ = 1`, so `val x` is the normalised valuation. -/
theorem PlaceNormalization.val_eq_exp_neg_one_of_isUniformizer {k F E : Type*} [Field k]
    [Field F] [Algebra k F] [Field E] (N : PlaceNormalization E k F) (x : Place k F)
    {ϖ : x.integers} (h : x.IsUniformizer ϖ) : N.val x ϖ = WithZero.exp (-1) := by
  have hm : ∀ c : x.integers, c ∈ IsLocalRing.maximalIdeal x.integers ↔ N.val x c < 1 :=
    fun c => by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
        Valuation.Integer.not_isUnit_iff_valuation_lt_one, (N.isEquiv x).lt_one_iff_lt_one]
  obtain ⟨π, hπ⟩ := N.exists_uniformizer x
  have hπ1 : N.val x π < 1 := by
    rw [hπ, ← WithZero.exp_zero, WithZero.exp_lt_exp]; norm_num
  obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.1
    (h ▸ (hm ⟨π, (N.val_le_one_iff x π).1 hπ1.le⟩).2 hπ1)
  have hge : WithZero.exp (-1) ≤ N.val x ϖ := by
    rw [← hπ, show π = r * ϖ from (congrArg Subtype.val hr).symm, map_mul]
    exact mul_le_of_le_one_left' ((N.val_le_one_iff x r).2 r.2)
  have hlt := (hm ϖ).1 (h ▸ Ideal.mem_span_singleton_self ϖ)
  have h0 : N.val x ϖ ≠ 0 := ne_of_gt (WithZero.exp_pos.trans_le hge)
  rw [← WithZero.exp_log h0] at hge hlt ⊢
  rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at hlt
  rw [WithZero.exp_le_exp] at hge
  rw [show WithZero.log (N.val x ϖ) = -1 by omega]

section Attached

variable {k F E : Type*} [Field k] [Field F] [Algebra k F] [Field E] {n : ℕ}
  (π : UnramifiedCuspidalAutomorphicRep E k F n)

/-- `f_π` is a nonzero vector of `π`. -/
theorem UnramifiedCuspidalAutomorphicRep.attachedFunction_ne_zero :
    π.attachedFunction ∈ π.carrier ∧ π.attachedFunction ≠ 0 :=
  ⟨(Classical.choose_spec π.unramified).1, (Classical.choose_spec π.unramified).2.1⟩

/-- `f_π` is right `GL_n(O)`-invariant, i.e. a function on `Bun_n(F_q)`, and cuspidal. -/
theorem UnramifiedCuspidalAutomorphicRep.attachedFunction_invariant_cuspidal :
    (∀ κ ∈ (GeneralLinearGroup.map (integralAdeles k F).subtype).range, ∀ g,
      π.attachedFunction (g * κ) = π.attachedFunction g) ∧ IsCuspidal π.diag π.attachedFunction :=
  ⟨(Classical.choose_spec π.unramified).2.2,
    π.cuspidal _ (Classical.choose_spec π.unramified).1⟩

/-- The right translates of `f_π` span `π` (uses `stable`, `irreducible` and `unramified`). -/
theorem UnramifiedCuspidalAutomorphicRep.span_translates_attachedFunction :
    Submodule.span E (Set.range fun h : GL (Fin n) (AdeleRing k F) =>
      fun g => π.attachedFunction (g * h)) = π.carrier := by
  have hmem := π.attachedFunction_ne_zero.1
  have hle : Submodule.span E (Set.range fun h : GL (Fin n) (AdeleRing k F) =>
      fun g => π.attachedFunction (g * h)) ≤ π.carrier :=
    Submodule.span_le.2 (by rintro _ ⟨h, rfl⟩; exact π.stable h _ hmem)
  have hstab : (Submodule.span E (Set.range fun h : GL (Fin n) (AdeleRing k F) =>
      fun g => π.attachedFunction (g * h))).IsRightTranslationStable := by
    intro h f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨h', rfl⟩ := hx
      exact Submodule.subset_span ⟨h * h', funext fun g => by simp only [mul_assoc]⟩
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact Submodule.smul_mem _ c hx
  have hf : π.attachedFunction ∈ Submodule.span E (Set.range fun h : GL (Fin n) (AdeleRing k F) =>
      fun g => π.attachedFunction (g * h)) :=
    Submodule.subset_span ⟨1, funext fun g => by simp only [mul_one]⟩
  rcases π.irreducible.2 _ hle hstab with h | h
  · rw [h, Submodule.mem_bot] at hf
    exact absurd hf π.attachedFunction_ne_zero.2
  · exact h

end Attached

/-- Over `ℚ / ℚ` (no places) the adele ring is the zero ring. -/
instance : Subsingleton (AdeleRing ℚ ℚ) :=
  ⟨fun _ _ => RestrictedProduct.ext _ _ fun x => isEmptyElim x⟩

/-- Over `ℚ / ℚ`, `GL_n(A)` is trivial. -/
lemma subsingleton_gl_adeleRing_rat (n : ℕ) : Subsingleton (GL (Fin n) (AdeleRing ℚ ℚ)) :=
  ⟨fun _ _ => Units.ext (Matrix.ext fun _ _ => Subsingleton.elim _ _)⟩

/-- The ring map `ℚ → A` into the zero adele ring of `ℚ / ℚ`. -/
def diagRat : ℚ →+* AdeleRing ℚ ℚ where
  toFun _ := 0
  map_one' := Subsingleton.elim _ _
  map_mul' _ _ := Subsingleton.elim _ _
  map_zero' := rfl
  map_add' _ _ := Subsingleton.elim _ _

/-- Degenerate: over `ℚ / ℚ` (no places, `GL_1(A)` trivial) the space of all functions is an
unramified cuspidal automorphic representation of `GL_1`. -/
theorem exists_unramifiedCuspidalAutomorphicRep_rat_one :
    ∃ π : UnramifiedCuspidalAutomorphicRep ℚ ℚ ℚ 1, π.carrier = ⊤ := by
  have hG := subsingleton_gl_adeleRing_rat 1
  have h1 : (fun _ => (1 : ℚ)) ≠ (0 : GL (Fin 1) (AdeleRing ℚ ℚ) → ℚ) := fun h => by
    simpa using congrFun h 1
  refine ⟨{
    diag := diagRat
    diag_apply := fun _ x => isEmptyElim x
    carrier := ⊤
    automorphic := fun f _ _ _ => congrArg f (Subsingleton.elim _ _)
    smooth := fun f _ =>
      IsLocallyConstant.of_constant f fun _ _ => congrArg f (Subsingleton.elim _ _)
    cuspidal := fun f _ => isCuspidal_glOne _ f
    stable := fun _ _ _ => Submodule.mem_top
    irreducible := ⟨fun h => h1 ((Submodule.mem_bot ℚ).1 (h ▸ Submodule.mem_top)), ?_⟩
    unramified := ⟨fun _ => 1, Submodule.mem_top, h1, fun _ _ _ => rfl⟩ }, rfl⟩
  intro U _ _
  by_cases h0 : U = ⊥
  · exact Or.inl h0
  right
  obtain ⟨f, hfU, hf0⟩ := (Submodule.ne_bot_iff U).1 h0
  have hf1 : f 1 ≠ 0 := fun h => hf0 (funext fun g => by rw [Subsingleton.elim g 1, h]; rfl)
  refine eq_top_iff.2 fun f' _ => ?_
  have : f' = (f' 1 / f 1) • f := funext fun g => by
    rw [Pi.smul_apply, smul_eq_mul, Subsingleton.elim g 1]
    field_simp
  rw [this]
  exact U.smul_mem _ hfU

/-- Degenerate: over `ℚ / ℚ` there is no unramified cuspidal automorphic representation of `GL_2`
(on the trivial group `GL_2(A)` cuspidality forces every function to vanish). -/
theorem isEmpty_unramifiedCuspidalAutomorphicRep_rat_two :
    IsEmpty (UnramifiedCuspidalAutomorphicRep ℚ ℚ ℚ 2) := by
  refine ⟨fun π => ?_⟩
  have hG := subsingleton_gl_adeleRing_rat 2
  obtain ⟨f, hf, hf0, -⟩ := π.unramified
  refine hf0 (funext fun g => ?_)
  obtain ⟨m, ψ, u, -, hfu⟩ := π.cuspidal f hf 1 (by norm_num) (by norm_num) 1
  have := hfu g fun _ _ => Subsingleton.elim _ _
  rw [mul_one] at this
  rw [this]
  exact Finset.sum_eq_zero fun j _ => by rw [Subsingleton.elim (g * u j) g, sub_self]

end FunctionField

namespace UpperHalfPlane

/-- Degenerate point `τ = i`: the section `toSL2R` is the identity there, so `f(i) = φ(1)`. -/
theorem ofSLTwoFunction_I (k : ℤ) (φ : SL(2, ℝ) → ℂ) : ofSLTwoFunction k φ I = φ 1 := by
  have h : I.toSL2R = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  simp [ofSLTwoFunction, h, denom]

/-- `φ(g) = (c i + d)^{-k}` (weight `k`) gives the constant modular form `f ≡ 1`. -/
theorem ofSLTwoFunction_denom_zpow_neg (k : ℤ) (τ : UpperHalfPlane) :
    ofSLTwoFunction k (fun g => denom g Complex.I ^ (-k)) τ = 1 := by
  have h : denom τ.toSL2R Complex.I ≠ 0 := by
    simpa [coe_I] using denom_ne_zero τ.toSL2R I
  simp only [ofSLTwoFunction]
  rw [zpow_neg, inv_mul_cancel₀ (zpow_ne_zero k h)]

end UpperHalfPlane

