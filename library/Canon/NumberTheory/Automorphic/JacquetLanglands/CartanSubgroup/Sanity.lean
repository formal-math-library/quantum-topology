import Canon.NumberTheory.Automorphic.JacquetLanglands.CartanSubgroup
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.RingTheory.Valuation.Integral
import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Matrix.ToLin

open MeasureTheory Polynomial ValuativeRel WithZero
open scoped ENNReal NNReal IsMulCommutative

noncomputable section

namespace AutomorphicForm

/-- `diag(1, 2) ∈ M₂(ℚ)`. -/
abbrev diagOneTwo : Matrix (Fin 2) (Fin 2) ℚ := Matrix.diagonal ![1, 2]

/-- `diag(1, 2)` as an element of `GL₂(ℚ)`. -/
def diagOneTwoUnit : GL (Fin 2) ℚ :=
  ⟨diagOneTwo, Matrix.diagonal ![1, 1 / 2],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num⟩

/-- `diag(3, 5)` as an element of `GL₂(ℚ)`. -/
def diagThreeFive : GL (Fin 2) ℚ :=
  ⟨Matrix.diagonal ![3, 5], Matrix.diagonal ![1 / 3, 1 / 5],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> norm_num⟩

/-- A monic quadratic annihilating a non-scalar `b ∈ M₂(ℚ)` is its minimal polynomial. -/
theorem minpoly_eq_of_natDegree_two {b : Matrix (Fin 2) (Fin 2) ℚ} {p : ℚ[X]} (hp : p.Monic)
    (hd : p.natDegree = 2) (hb : b ∉ (algebraMap ℚ (Matrix (Fin 2) (Fin 2) ℚ)).range)
    (h : aeval b p = 0) : minpoly ℚ b = p := by
  have hint : IsIntegral ℚ b := ⟨p, hp, h⟩
  refine (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hp (minpoly.dvd ℚ b h) ?_).symm
  rw [hd]
  exact (minpoly.two_le_natDegree_iff hint).mpr hb

theorem minpoly_diagOneTwo : minpoly ℚ diagOneTwo = X ^ 2 - C 3 * X + C 2 := by
  have hfac : (X ^ 2 - C 3 * X + C 2 : ℚ[X]) = (X - C 1) * (X - C 2) := by
    have : ((X - C 1) * (X - C 2) : ℚ[X]) = X ^ 2 - (C 1 + C 2) * X + C 1 * C 2 := by ring
    rw [this, ← C_add, ← C_mul]; norm_num
  rw [hfac]
  refine minpoly_eq_of_natDegree_two ((monic_X_sub_C 1).mul (monic_X_sub_C 2)) ?_ ?_ ?_
  · rw [(monic_X_sub_C 1).natDegree_mul (monic_X_sub_C 2), natDegree_X_sub_C, natDegree_X_sub_C]
  · rintro ⟨a, ha⟩
    have h0 := congrFun (congrFun ha 0) 0
    have h1 := congrFun (congrFun ha 1) 1
    simp [Matrix.algebraMap_matrix_apply] at h0 h1
    rw [h0] at h1; norm_num at h1
  · ext i j; fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.algebraMap_matrix_apply]

/-- `diag(1, 2)` (eigenvalues `1 ≠ 2`) is regular.
Catalogue: nt-def-regular-semisimple-element-3. -/
theorem isRegularElement_diagOneTwo : IsRegularElement ℚ diagOneTwo := by
  have hfac : (X ^ 2 - C 3 * X + C 2 : ℚ[X]) = (X - C 1) * (X - C 2) := by
    have : ((X - C 1) * (X - C 2) : ℚ[X]) = X ^ 2 - (C 1 + C 2) * X + C 1 * C 2 := by ring
    rw [this, ← C_add, ← C_mul]; norm_num
  rw [IsRegularElement, minpoly_diagOneTwo, hfac]
  refine ⟨?_, separable_X_sub_C.mul separable_X_sub_C
    (isCoprime_X_sub_C_of_isUnit_sub (by norm_num))⟩
  rw [(monic_X_sub_C 1).natDegree_mul (monic_X_sub_C 2), natDegree_X_sub_C, natDegree_X_sub_C]

/-- `δ(diag(1, 2)) = (1 - 2)²/(1·2) = 1/2`.
Catalogue: nt-def-regular-semisimple-element-3. -/
theorem discriminantInvariant_diagOneTwo : discriminantInvariant ℚ diagOneTwo = 1 / 2 := by
  have hd : (X ^ 2 - C 3 * X + C 2 : ℚ[X]).natDegree = 2 := by compute_degree!
  rw [discriminantInvariant, minpoly_diagOneTwo, if_pos hd]
  simp [coeff_X, coeff_C, discrim]
  norm_num

/-- Non-instance: the unipotent `n(1) = (1 1; 0 1)` (eigenvalues `1, 1`) is not regular, although
its minimal polynomial `(X - 1)²` has degree 2.
Catalogue: nt-def-regular-semisimple-element-3. -/
theorem not_isRegularElement_upperRight :
    ¬ IsRegularElement ℚ ((Matrix.GeneralLinearGroup.upperRightHom (1 : ℚ) : GL (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) := by
  have hm : minpoly ℚ ((Matrix.GeneralLinearGroup.upperRightHom (1 : ℚ) : GL (Fin 2) ℚ) :
      Matrix (Fin 2) (Fin 2) ℚ) = (X - C 1) ^ 2 := by
    refine minpoly_eq_of_natDegree_two ((monic_X_sub_C 1).pow 2) ?_ ?_ ?_
    · rw [natDegree_pow, natDegree_X_sub_C]
    · rintro ⟨a, ha⟩
      have h01 := congrFun (congrFun ha 0) 1
      simp [Matrix.algebraMap_matrix_apply] at h01
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [sq, Matrix.mul_apply, Fin.sum_univ_two]
  rw [IsRegularElement, hm]
  rintro ⟨-, hs⟩
  have hsq := hs.squarefree (X - C 1) (by rw [sq])
  exact not_isUnit_X_sub_C 1 hsq

/-- Non-instance (degenerate case): the identity (eigenvalues `1, 1`) is singular.
Catalogue: nt-def-regular-semisimple-element-3. -/
theorem not_isRegularElement_one {F M : Type*} [Field F] [Ring M] [Algebra F M] [Nontrivial M] :
    ¬ IsRegularElement F (1 : M) := by
  rintro ⟨h, -⟩
  rw [minpoly.natDegree_eq_one_iff.mpr ⟨1, map_one _⟩] at h
  exact absurd h (by norm_num)

/-- `diag(3, 5) ∈ F[diag(1, 2)]^×` (`= 2·b + 1`, inverse `-(2/15)·b + 7/15`).
Catalogue: nt-def-cartan-subgroup-2. -/
theorem diagThreeFive_mem_cartanSubgroupOf : diagThreeFive ∈ cartanSubgroupOf ℚ diagOneTwo := by
  rw [cartanSubgroupOf, Submonoid.mem_units_iff]
  have hb := Algebra.self_mem_adjoin_singleton ℚ diagOneTwo
  constructor
  · have : (diagThreeFive : Matrix (Fin 2) (Fin 2) ℚ) =
        (2 : ℚ) • diagOneTwo + algebraMap ℚ _ 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagThreeFive] <;> norm_num
    change _ ∈ Algebra.adjoin ℚ {diagOneTwo}
    rw [this]
    exact add_mem (Subalgebra.smul_mem _ hb 2) (Subalgebra.algebraMap_mem _ 1)
  · have : ((diagThreeFive⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) =
        (-2 / 15 : ℚ) • diagOneTwo + algebraMap ℚ _ (7 / 15) := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [diagThreeFive, Matrix.algebraMap_matrix_apply] <;> norm_num
    change _ ∈ Algebra.adjoin ℚ {diagOneTwo}
    rw [this]
    exact add_mem (Subalgebra.smul_mem _ hb _) (Subalgebra.algebraMap_mem _ _)

/-- Non-instance: the unipotent `n(1)` is not in the Cartan subgroup of `diag(1, 2)` (the
diagonal torus): it does not commute with `diag(1, 2)`.
Catalogue: nt-def-cartan-subgroup-2. -/
theorem upperRight_not_mem_cartanSubgroupOf :
    Matrix.GeneralLinearGroup.upperRightHom (1 : ℚ) ∉ cartanSubgroupOf ℚ diagOneTwo := by
  intro h
  have h1 := Algebra.adjoin_le_centralizer_centralizer ℚ {diagOneTwo}
    ((Submonoid.mem_units_iff _ _).mp h).1
  rw [Subalgebra.mem_centralizer_iff] at h1
  have hc := h1 diagOneTwo (by
    rw [SetLike.mem_coe, Subalgebra.mem_centralizer_iff]; rintro g rfl; rfl)
  have h01 := congrFun (congrFun hc 0) 1
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h01

/-- Instance: `F[diag(1, 2)]^×` is a Cartan subgroup of `GL₂(ℚ)`.
Catalogue: nt-def-cartan-subgroup-2. -/
theorem isCartanSubgroup_diagOneTwo : IsCartanSubgroup ℚ (cartanSubgroupOf ℚ diagOneTwo) :=
  ⟨diagOneTwoUnit, isRegularElement_diagOneTwo, rfl⟩

/-- Non-instance: the scalars `F[1]^× = Z_F` are not a Cartan subgroup of `GL₂(ℚ)`.
Catalogue: nt-def-cartan-subgroup-2. -/
theorem not_isCartanSubgroup_scalars :
    ¬ IsCartanSubgroup ℚ (cartanSubgroupOf ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ)) := by
  rintro ⟨b, hb, hB⟩
  have hinv : ((b⁻¹ : GL (Fin 2) ℚ) : Matrix (Fin 2) (Fin 2) ℚ) ∈
      Algebra.adjoin ℚ {(b : Matrix (Fin 2) (Fin 2) ℚ)} := by
    rw [Matrix.coe_units_inv, Matrix.inv_def]
    have hadj : (b : Matrix (Fin 2) (Fin 2) ℚ).adjugate =
        algebraMap ℚ _ (Matrix.trace (b : Matrix (Fin 2) (Fin 2) ℚ)) - b := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.algebraMap_matrix_apply]
    rw [hadj]
    exact Subalgebra.smul_mem _ (sub_mem (Subalgebra.algebraMap_mem _ _)
      (Algebra.self_mem_adjoin_singleton ℚ _)) _
  have hmem : b ∈ cartanSubgroupOf ℚ (1 : Matrix (Fin 2) (Fin 2) ℚ) := by
    rw [hB, cartanSubgroupOf, Submonoid.mem_units_iff]
    exact ⟨Algebra.self_mem_adjoin_singleton ℚ _, hinv⟩
  have h1 := ((Submonoid.mem_units_iff _ _).mp hmem).1
  change (b : Matrix (Fin 2) (Fin 2) ℚ) ∈ Algebra.adjoin ℚ {1} at h1
  rw [Algebra.adjoin_singleton_one, Algebra.mem_bot] at h1
  have := minpoly.natDegree_eq_one_iff.mpr h1
  rw [hb.1] at this
  exact absurd this (by norm_num)

section Local

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private theorem normalizedAbsValue_le_one_of_mem {a : F} (ha : a ∈ 𝒪[F]) :
    IsNonarchimedeanLocalField.normalizedAbsValue F a ≤ 1 := by
  have hq : (1 : ℝ≥0) < Nat.card 𝓀[F] := by exact_mod_cast Finite.one_lt_card
  rw [Valuation.mem_integer_iff] at ha
  change WithZeroMulInt.toNNReal (ne_zero_of_lt hq)
      (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F (valuation F a)) ≤ 1
  rw [WithZeroMulInt.toNNReal_le_one_iff hq,
    ← map_one (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F), map_le_map_iff]
  exact ha

/-- Degenerate case: for the split Cartan subgroup (`E = F × F`), `c(B_F) = 1`.
Catalogue: nt-def-the-normalizing-factor-c-bf. -/
theorem normalizingFactor_prod : normalizingFactor F (F × F) = 1 := by
  rw [normalizingFactor, if_neg]
  intro h
  obtain ⟨y, hy⟩ := h.mul_inv_cancel (a := ((1 : F), (0 : F))) (by simp [Prod.ext_iff])
  have := congrArg Prod.snd hy
  simp at this

/-- For a quadratic field `E`, `c(B_F) = |ϖ|^{(t+1)/2} ≤ 1` (the discriminant is integral; a
wrong sign of the exponent gives `q^{(t+1)/2} ≥ 1`).
Catalogue: nt-def-the-normalizing-factor-c-bf. -/
theorem normalizingFactor_le_one (E : Type*) [Field E] [Algebra F E] [FiniteDimensional F E] :
    normalizingFactor F E ≤ 1 := by
  rw [normalizingFactor, if_pos (Field.toIsField E), NNReal.sqrt_le_one]
  refine csSup_le' ?_
  rintro d ⟨β, hβ, rfl⟩
  let _ : Algebra 𝒪[F] E := ((algebraMap F E).comp (𝒪[F]).subtype).toAlgebra
  have : IsScalarTower 𝒪[F] F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hint : IsIntegral 𝒪[F] (Algebra.discr F β) := Algebra.discr_isIntegral F hβ
  exact normalizedAbsValue_le_one_of_mem
    ((Valuation.integer.integers (valuation F)).mem_of_integral hint)

variable {M : Type*} [Ring M] [Algebra F M]

/-- Degenerate case: `ξ(1) = ∞` (the identity is singular).
Catalogue: nt-def-the-function-g. -/
theorem normalizingFunction_one [Nontrivial M] : normalizingFunction F (1 : Mˣ) = ⊤ := by
  rw [normalizingFunction, if_neg]
  simpa using (not_isRegularElement_one (F := F) (M := M))

/-- `ξ(g)·|δ(g)|^{1/2} = c(B_F)` for `g` regular with `δ(g) ≠ 0` (the exponent of `|δ|` in `ξ` is
`-1/2`).
Catalogue: nt-def-the-function-g. -/
theorem normalizingFunction_mul_sqrt {g : Mˣ} (hg : IsRegularElement F (g : M))
    (hδ : discriminantInvariant F (g : M) ≠ 0) :
    normalizingFunction F g *
      (NNReal.sqrt (IsNonarchimedeanLocalField.normalizedAbsValue F
        (discriminantInvariant F (g : M))) : ℝ≥0∞) =
      normalizingFactor F (Algebra.adjoin F {(g : M)}) := by
  rw [normalizingFunction, if_pos hg, ← ENNReal.coe_mul, div_mul_cancel₀]
  rw [Ne, NNReal.sqrt_eq_zero]
  exact (Valuation.ne_zero_iff _).mpr hδ

end Local

section Representatives

variable {F M' : Type*} [Field F] [Ring M'] [Algebra F M'] (R : CartanRepresentatives F M')

/-- `A_F ∈ S`: the diagonal torus is among the representatives for `GL₂(F)`.
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
theorem diagonal_mem_gl2 : (gl2Diagonal F).range ∈ R.gl2 := Set.mem_insert _ _

/-- Every representative extension in `S'` is separable.
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
theorem isSeparable_representative (i : R.Q) : Algebra.IsSeparable F (R.E i) := R.prop i

/-- `E_i^×` itself (not a larger group) is a member of `S'`.
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
theorem quadraticUnits_mem_innerForm (i : R.Q) : quadraticUnits (R.embedding i) ∈ R.innerForm :=
  ⟨i, rfl⟩

private theorem finiteDimensional_representative (i : R.Q) : FiniteDimensional F (R.E i) :=
  Module.finite_of_finrank_pos (by rw [R.finrank_eq i]; norm_num)

/-- In a separable quadratic `E_i`, `ι(y)` is regular iff `y ∉ F`. -/
private theorem isRegularElement_embedding_iff [Nontrivial M'] (i : R.Q) (y : R.E i) :
    IsRegularElement F (R.embedding i y) ↔ y ∉ (algebraMap F (R.E i)).range := by
  have := finiteDimensional_representative R i
  have := R.prop i
  rw [IsRegularElement, minpoly.algHom_eq _ (R.embedding i).toRingHom.injective,
    ← minpoly.natDegree_eq_one_iff]
  have hle := minpoly.natDegree_le (A := F) y
  have hpos := minpoly.natDegree_pos (Algebra.IsIntegral.isIntegral (R := F) y)
  rw [R.finrank_eq i] at hle
  exact ⟨fun h => by omega, fun h => ⟨by omega, Algebra.IsSeparable.isSeparable F y⟩⟩

/-- `E_i^×` is the group of units of `M'` lying, with their inverses, in `ι(E_i)`. -/
private theorem quadraticUnits_eq_units_range [Nontrivial M'] (i : R.Q) :
    quadraticUnits (R.embedding i) = (R.embedding i).range.toSubmonoid.units := by
  ext u
  rw [Submonoid.mem_units_iff]
  constructor
  · rintro ⟨v, rfl⟩
    exact ⟨⟨v, rfl⟩, ⟨(v⁻¹ : (R.E i)ˣ), rfl⟩⟩
  · rintro ⟨⟨a, ha⟩, ⟨c, hc⟩⟩
    have hac : a * c = 1 := (R.embedding i).toRingHom.injective (by
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul, map_one]
      erw [ha, hc]; exact u.mul_inv)
    exact ⟨⟨a, c, hac, by rw [mul_comm]; exact hac⟩, Units.ext ha⟩

/-- Every member `E_i^×` of `S'` is a Cartan subgroup of `G'_F` in the sense of
`IsCartanSubgroup` (`E_i^× = F[ι(x)]^×` for a primitive element `x` of `E_i`, and `ι(x)` is
regular).
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
theorem isCartanSubgroup_of_mem_innerForm [Nontrivial M'] :
    ∀ B ∈ R.innerForm, IsCartanSubgroup F B := by
  rintro B ⟨i, rfl⟩
  have := finiteDimensional_representative R i
  have := R.prop i
  obtain ⟨y, hy⟩ := Field.exists_primitive_element F (R.E i)
  have hdeg := (Field.primitive_element_iff_minpoly_natDegree_eq F y).mp hy
  rw [R.finrank_eq i] at hdeg
  have hy0 : y ≠ 0 := by
    rintro rfl
    rw [minpoly.zero] at hdeg
    simp at hdeg
  refine ⟨Units.map (R.embedding i).toMonoidHom (Units.mk0 y hy0), ?_, ?_⟩
  · exact ⟨hdeg ▸ (minpoly.algHom_eq _ (R.embedding i).toRingHom.injective y).symm ▸ rfl,
      (minpoly.algHom_eq _ (R.embedding i).toRingHom.injective y) ▸
        Algebra.IsSeparable.isSeparable F y⟩
  · simp only
    rw [quadraticUnits_eq_units_range, cartanSubgroupOf]
    have had : Algebra.adjoin F {y} = ⊤ := by
      rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
        (Algebra.IsAlgebraic.isAlgebraic y), hy, IntermediateField.top_toSubalgebra]
    have hs : Algebra.adjoin F {R.embedding i y} = (R.embedding i).range := by
      rw [← AlgHom.map_adjoin_singleton, had, Algebra.map_top]
    exact congrArg (fun S : Subalgebra F M' => S.toSubmonoid.units) hs.symm

/-- `S'` has no repetition: distinct representatives `E_i ≇ E_j` give distinct subgroups
`E_i^× ≠ E_j^×` of `G'_F` (equal unit groups give equal images `ι_i(E_i) = ι_j(E_j)`).
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
theorem injective_quadraticUnits [Nontrivial M'] :
    Function.Injective fun i => quadraticUnits (R.embedding i) := by
  have key : ∀ i j, quadraticUnits (R.embedding i) ≤ quadraticUnits (R.embedding j) →
      (R.embedding i).range ≤ (R.embedding j).range := by
    rintro i j h _ ⟨y, rfl⟩
    rcases eq_or_ne y 0 with rfl | hy
    · simp
    obtain ⟨v, hv⟩ := h ⟨Units.mk0 y hy, rfl⟩
    exact ⟨v, congrArg Units.val hv⟩
  intro i j h
  simp only at h
  have hr := le_antisymm (key i j h.le) (key j i h.ge)
  by_contra hij
  exact (R.pairwise_not_iso hij).false
    ((AlgEquiv.ofInjective _ (R.embedding i).toRingHom.injective).trans
      ((Subalgebra.equivOfEq _ _ hr).trans
        (AlgEquiv.ofInjective _ (R.embedding j).toRingHom.injective).symm))

/-- The class of a regular element of `B_F` lies in `C`.
Catalogue: nt-con-the-space-c-of-regular-cartan-elements-and-the-measure-c. -/
theorem mk_mem_regularSpace (i : R.Q) (b : quadraticUnits (R.embedding i))
    (hb : IsRegularElement F ((b : M'ˣ) : M')) :
    (⟨i, Quotient.mk _ b⟩ : Σ i, R.cartanQuotient i) ∈ R.regularSpace :=
  ⟨b, hb, rfl⟩

/-- When `Z_F = F^×` (the centre of `G'_F` is scalar), the class of `b ∈ B_F` lies in `C` iff `b`
is regular: regularity is constant on `Z_F`-cosets.
Catalogue: nt-con-the-space-c-of-regular-cartan-elements-and-the-measure-c. -/
theorem mk_mem_regularSpace_iff
    (hZ : ∀ z ∈ Subgroup.center M'ˣ, (z : M') ∈ (algebraMap F M').range)
    (i : R.Q) (b : quadraticUnits (R.embedding i)) :
    (⟨i, Quotient.mk _ b⟩ : Σ i, R.cartanQuotient i) ∈ R.regularSpace ↔
      IsRegularElement F ((b : M'ˣ) : M') := by
  refine ⟨?_, fun hb => ⟨b, hb, rfl⟩⟩
  rintro ⟨b', hb', hmk⟩
  rcases subsingleton_or_nontrivial M' with hM | hM
  · rwa [Subsingleton.elim ((b : M'ˣ) : M') ((b' : M'ˣ) : M')]
  have hrel := QuotientGroup.rightRel_apply.mp (Quotient.exact hmk)
  rw [Subgroup.mem_subgroupOf] at hrel
  obtain ⟨a, ha⟩ := hZ _ hrel
  obtain ⟨v, hv⟩ := b.2
  obtain ⟨v', hv'⟩ := b'.2
  have hb : ((b : M'ˣ) : M') = R.embedding i (v : R.E i) := by rw [← hv]; rfl
  have hb'' : ((b' : M'ˣ) : M') = R.embedding i (v' : R.E i) := by rw [← hv']; rfl
  have hmul : ((b : M'ˣ) : M') = algebraMap F M' a * ((b' : M'ˣ) : M') := by
    rw [ha]; simp
  rw [hb, hb'', ← (R.embedding i).commutes, ← map_mul] at hmul
  have hvv := (R.embedding i).toRingHom.injective hmul
  rw [hb'', isRegularElement_embedding_iff] at hb'
  rw [hb, isRegularElement_embedding_iff]
  rintro ⟨c, hc⟩
  apply hb'
  have ha0 : a ≠ 0 := by
    rintro rfl
    simp only [map_zero, zero_mul] at hvv
    exact v.ne_zero hvv
  refine ⟨a⁻¹ * c, ?_⟩
  rw [map_mul, hc, hvv, ← mul_assoc, ← map_mul, inv_mul_cancel₀ ha0, map_one, one_mul]

/-- Degenerate case: when `Z_F = F^×`, the class of `1` (the identity coset `Z_F`) is not in `C`.
Catalogue: nt-con-the-space-c-of-regular-cartan-elements-and-the-measure-c. -/
theorem one_not_mem_regularSpace [Nontrivial M']
    (hZ : ∀ z ∈ Subgroup.center M'ˣ, (z : M') ∈ (algebraMap F M').range) (i : R.Q) :
    (⟨i, Quotient.mk _ 1⟩ : Σ i, R.cartanQuotient i) ∉ R.regularSpace := by
  rw [mk_mem_regularSpace_iff R hZ]
  simpa using not_isRegularElement_one (F := F) (M := M')

/-- `µ` does not depend on the scale of the measures `μ₀` on `Z_F\B_F` (the factor
`1/μ₀(Z_F\B_F)`).
Catalogue: nt-con-the-space-c-of-regular-cartan-elements-and-the-measure-c. -/
theorem regularMeasure_smul [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [MeasurableSpace M'ˣ] (μ₀ : ∀ i, Measure (R.cartanQuotient i)) {t : ℝ≥0∞} (ht : t ≠ 0)
    (ht' : t ≠ ∞) : R.regularMeasure (fun i => t • μ₀ i) = R.regularMeasure μ₀ := by
  simp only [CartanRepresentatives.regularMeasure]
  congr 2; funext i; congr 1
  rw [withDensity_smul_measure, ← withDensity_smul' t _ ht']
  congr 1; funext q
  simp only [Pi.smul_apply, smul_eq_mul, Measure.smul_apply]
  rw [ENNReal.mul_inv (Or.inl ht) (Or.inl ht')]
  generalize (μ₀ i) Set.univ = m
  generalize ((IsNonarchimedeanLocalField.normalizedAbsValue F _ : ℝ≥0) : ℝ≥0∞) = d
  rw [show t * (2⁻¹ * (t⁻¹ * m⁻¹) * d) = t * t⁻¹ * (2⁻¹ * m⁻¹ * d) by ring,
    ENNReal.mul_inv_cancel ht ht', one_mul]

end Representatives

section HamiltonCartanPrep

namespace HamiltonCartanPrep

open scoped Quaternion

/-- The quaternion `i ∈ ℍ[ℝ]`, whose square is `-1`. -/
def quaternionI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩

theorem quaternionI_mul_self : quaternionI * quaternionI = -1 := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [quaternionI]

/-- `ℂ ↪ ℍ[ℝ]`, `a + bi ↦ a + b·i`. -/
def complexToQuaternion : ℂ →ₐ[ℝ] ℍ[ℝ] :=
  Complex.liftAux quaternionI quaternionI_mul_self

/-- The regular representation `ℂ →ₐ[ℝ] M₂(ℝ)` on the basis `1, i`. -/
def complexToMatrix : ℂ →ₐ[ℝ] Matrix (Fin 2) (Fin 2) ℝ :=
  Algebra.leftMulMatrix Complex.basisOneI

/-- Every quadratic extension of `ℝ` is `ℝ`-isomorphic to `ℂ`: it embeds in the algebraically
closed `ℂ`, and an injection between 2-dimensional `ℝ`-spaces is onto. -/
theorem nonempty_algEquiv_complex (E : Type) [Field E] [Algebra ℝ E]
    (h : Module.finrank ℝ E = 2) : Nonempty (E ≃ₐ[ℝ] ℂ) := by
  have : FiniteDimensional ℝ E := Module.finite_of_finrank_eq_succ h
  let φ : E →ₐ[ℝ] ℂ := IsAlgClosed.lift
  have hinj : Function.Injective φ.toLinearMap := (φ : E →+* ℂ).injective
  have hsurj : Function.Surjective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [h, Complex.finrank_real_complex])).1 hinj
  exact ⟨AlgEquiv.ofBijective φ ⟨hinj, hsurj⟩⟩

end HamiltonCartanPrep

end HamiltonCartanPrep

open scoped Quaternion in
/-- Instance: `S' = {ℂ^×}` for the Hamilton quaternions `M' = ℍ[ℝ]` over `F = ℝ`: one class of
separable quadratic extensions, `ℂ`, embedded in `ℍ[ℝ]` by `i ↦ i` and in `M₂(ℝ)` by the regular
representation.
See more: Jacquet–Langlands, Automorphic Forms on GL(2), §15, unnumbered, p.252-253, prose.
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
def hamiltonCartanReps_prepWitness : CartanRepresentatives ℝ ℍ[ℝ] where
  Q := Unit
  E _ := ℂ
  finrank_eq _ := Complex.finrank_real_complex
  prop _ := inferInstance
  embedding _ := HamiltonCartanPrep.complexToQuaternion
  pairwise_not_iso i j hij := (hij (Subsingleton.elim i j)).elim
  exists_iso E' _ _ h _ := ⟨(), HamiltonCartanPrep.nonempty_algEquiv_complex E' h⟩
  embeddingMatrix _ := HamiltonCartanPrep.complexToMatrix

open scoped Quaternion in
/-- The inner-form representative `ℂ^× ⊆ ℍ[ℝ]^×` of `hamiltonCartanReps_prepWitness` is not the
trivial group: it contains the quaternion `i`.
Catalogue: nt-con-representative-sets-s-and-s-for-conjugacy-classes-of-cartan. -/
theorem quaternionI_mem_innerForm_prepWitness :
    ∃ B ∈ hamiltonCartanReps_prepWitness.innerForm,
      ∃ u : ℍ[ℝ]ˣ, u ∈ B ∧ (u : ℍ[ℝ]) = HamiltonCartanPrep.quaternionI := by
  refine ⟨_, ⟨(), rfl⟩, Units.map HamiltonCartanPrep.complexToQuaternion.toMonoidHom
    ⟨Complex.I, -Complex.I, by simp, by simp⟩, ⟨_, rfl⟩, ?_⟩
  simp [HamiltonCartanPrep.complexToQuaternion]

end AutomorphicForm
