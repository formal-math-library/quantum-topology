import Canon.RepresentationTheory.QuantumGroup.SlTwo.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Trace
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.RingTheory.TwoSidedIdeal.Kernel

/-!
# The two-dimensional representation of `U_h(sl₂)`

The representation `U_h → Mat₂(ℚ⟦h⟧)` with `H ↦ diag(1, -1)`, `E ↦ e₁₂`, `F ↦ e₂₁`, descended
from the presentation of `U_h`; the action of `K^{±1}` on it; the `U_h`-module `ℚ⟦h⟧²` that it
gives; its trace; and the fact that this module has no `h`-saturated submodule besides `0` and
itself.
-/

noncomputable section

open PowerSeries QuantumSl2 Matrix

namespace UhTwoDimRep

/-- The matrices of `H, E, F` on the standard basis of `ℚ²`. -/
def genMatrix : Generator → Matrix (Fin 2) (Fin 2) ℚ
  | .H => Matrix.diagonal ![1, -1]
  | .E => Matrix.of ![![0, 1], ![0, 0]]
  | .F => Matrix.of ![![0, 0], ![1, 0]]

/-- The free algebra `B₁` acting on `ℚ²` through `genMatrix`. -/
def wordRep : Words 1 →ₐ[ℚ] Matrix (Fin 2) (Fin 2) ℚ :=
  FreeAlgebra.lift ℚ fun x => genMatrix x.2

/-- A letter of `B₁` goes to the matrix of its generator. -/
theorem wordRep_ι (x : Fin 1 × Generator) :
    wordRep (FreeAlgebra.ι ℚ x) = genMatrix x.2 := by
  rw [wordRep, FreeAlgebra.lift_ι_apply]

/-- The coefficientwise extension of `wordRep` to power series, as a matrix of power series. -/
def seriesRepFun (f : (Words 1)⟦X⟧) : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ :=
  Matrix.of fun i j => mk fun k => wordRep (coeff k f) i j

/-- The `h^k`-coefficient of an entry is that entry of the image of the `h^k`-coefficient. -/
theorem coeff_seriesRepFun (f : (Words 1)⟦X⟧) (i j : Fin 2) (k : ℕ) :
    coeff k (seriesRepFun f i j) = wordRep (coeff k f) i j := by
  simp [seriesRepFun]

/-- The coefficientwise extension `B₁⟦h⟧ → Mat₂(ℚ⟦h⟧)`, a `ℚ⟦h⟧`-algebra map. -/
def seriesRep : (Words 1)⟦X⟧ →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ where
  toFun := seriesRepFun
  map_one' := by
    ext i j k
    rw [coeff_seriesRepFun, coeff_one, Matrix.one_apply]
    split_ifs <;> simp_all [coeff_one]
  map_mul' f g := by
    ext i j k
    simp only [coeff_seriesRepFun, coeff_mul, map_sum, map_mul, Matrix.mul_apply,
      Matrix.sum_apply]
    rw [Finset.sum_comm]
  map_zero' := by ext; simp [coeff_seriesRepFun]
  map_add' f g := by ext; simp [coeff_seriesRepFun]
  commutes' c := by
    ext i j k
    rw [coeff_seriesRepFun, Matrix.algebraMap_matrix_apply]
    simp only [RingHom.algebraMap_toAlgebra', coeff_map, AlgHom.commutes,
      Matrix.algebraMap_matrix_apply, RingHom.id_apply]
    split_ifs <;> simp

/-- `seriesRep` is `seriesRepFun`. -/
theorem seriesRep_apply (f : (Words 1)⟦X⟧) : seriesRep f = seriesRepFun f := rfl

/-- A constant series goes to the constant matrix of its image. -/
theorem seriesRep_C (w : Words 1) : seriesRep (C w) = (wordRep w).map C := by
  ext i j k
  rw [seriesRep_apply, coeff_seriesRepFun, coeff_C, Matrix.map_apply, coeff_C]
  split_ifs <;> simp

/-- The generator `g` goes to the constant matrix `genMatrix g`. -/
theorem seriesRep_wordGen (i : Fin 1) (g : Generator) :
    seriesRep (wordGen i g) = (genMatrix g).map C := by
  rw [wordGen, seriesRep_C, wordRep_ι]

/-- `h` in `B₁⟦h⟧` is the image of `h ∈ ℚ⟦h⟧`. -/
theorem algebraMap_X : algebraMap ℚ⟦X⟧ (Words 1)⟦X⟧ X = X := by
  ext k
  simp only [RingHom.algebraMap_toAlgebra', map_X, coeff_X]

/-- `h⁻¹(v - v⁻¹)` has constant coefficient `1`. -/
theorem constantCoeff_vDiffShift : constantCoeff (mk fun k => coeff (k + 1) vDiff) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_mk]
  norm_num [vDiff]

/-- `(K - K⁻¹)/(v - v⁻¹)` acts as `H = diag(1, -1)`. -/
theorem seriesRep_cartanQuotient (i : Fin 1) :
    seriesRep (cartanQuotient i) = (genMatrix .H).map C := by
  have hW : seriesRep (mk fun k => coeff (k + 1) (wordExpH i (1 / 2) - wordExpH i (-1 / 2))) =
      (mk fun k => coeff (k + 1) vDiff) • (genMatrix .H).map C := by
    ext a b k
    rw [seriesRep_apply, coeff_seriesRepFun, coeff_mk, Matrix.smul_apply, smul_eq_mul,
      Matrix.map_apply, coeff_mul_C, coeff_mk]
    simp only [wordExpH, map_sub, coeff_mk, map_smul, map_pow, wordRep_ι, genMatrix,
      Matrix.diagonal_pow, Matrix.sub_apply, Matrix.smul_apply, Matrix.diagonal_apply, vDiff]
    fin_cases a <;> fin_cases b <;> simp
    · ring
    · rw [show (-1 / 2 : ℚ) ^ (k + 1) = (-1) ^ (k + 1) * (2 ^ (k + 1))⁻¹ by
        rw [div_eq_mul_inv, mul_pow, inv_pow]]
      have h1 : ((-1 : ℚ) ^ (k + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      linear_combination -((2 ^ (k + 1) : ℚ)⁻¹ / (k + 1).factorial) * h1
  have hD : (mk fun k => coeff (k + 1) vDiff)⁻¹ * mk (fun k => coeff (k + 1) vDiff) = 1 :=
    PowerSeries.inv_mul_cancel _ (by rw [constantCoeff_vDiffShift]; exact one_ne_zero)
  rw [cartanQuotient, map_smul, hW, smul_smul, hD, one_smul]

/-- The coefficientwise map kills every defining relation of `U_h`. -/
theorem seriesRep_relations {r : (Words 1)⟦X⟧} (hr : r ∈ relations 1) : seriesRep r = 0 := by
  rcases hr with ⟨i, rfl | rfl | rfl⟩ | ⟨i, j, g, g', hij, rfl⟩
  · simp only [map_sub, map_mul, two_mul, map_add, seriesRep_wordGen]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [map_add, map_sub, map_mul, two_mul, seriesRep_wordGen]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · simp only [map_sub, map_mul, seriesRep_wordGen, seriesRep_cartanQuotient]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [genMatrix, Matrix.mul_apply, Fin.sum_univ_two]
  · exact absurd (Subsingleton.elim i j) hij

/-- The reduction `Mat₂(ℚ⟦h⟧) → Mat₂(ℚ⟦h⟧/(h^m))` after `seriesRep`. -/
abbrev reduceRep (m : ℕ) :
    (Words 1)⟦X⟧ →+* Matrix (Fin 2) (Fin 2) (ℚ⟦X⟧ ⧸ Ideal.span {(X : ℚ⟦X⟧) ^ m}) :=
  (Ideal.Quotient.mk (Ideal.span {(X : ℚ⟦X⟧) ^ m})).mapMatrix.comp
    (seriesRep : (Words 1)⟦X⟧ →+* Matrix (Fin 2) (Fin 2) ℚ⟦X⟧)

/-- `J + (h^m)` is killed by `seriesRep` followed by reduction modulo `h^m`. -/
theorem span_relations_sup_le_ker (m : ℕ) :
    TwoSidedIdeal.span (relations 1) ⊔ TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m} ≤
      TwoSidedIdeal.ker (reduceRep m) := by
  refine sup_le (TwoSidedIdeal.span_le.2 fun r hr => ?_) (TwoSidedIdeal.span_le.2 ?_)
  · rw [SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.comp_apply, RingHom.coe_coe,
      seriesRep_relations hr, map_zero]
  · rw [Set.singleton_subset_iff, SetLike.mem_coe, TwoSidedIdeal.mem_ker, RingHom.comp_apply,
      RingHom.coe_coe, ← algebraMap_X, ← map_pow, AlgHom.commutes]
    ext a b
    rw [RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply,
      Matrix.zero_apply]
    split_ifs
    · exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self _)
    · exact map_zero _

/-- `seriesRep` kills the h-adic closure `⋂ₘ (J + h^m)` of the relation ideal. -/
theorem seriesRep_eq_zero_of_mem {f : (Words 1)⟦X⟧} (hf : f ∈ relationIdeal 1) :
    seriesRep f = 0 := by
  have hf' : f ∈ ⨅ m : ℕ, TwoSidedIdeal.span (relations 1) ⊔
      TwoSidedIdeal.span {(X : (Words 1)⟦X⟧) ^ m} := hf
  ext a b k
  have h := span_relations_sup_le_ker (k + 1) ((TwoSidedIdeal.mem_iInf _).1 hf' (k + 1))
  rw [TwoSidedIdeal.mem_ker] at h
  have hab := congrFun (congrFun h a) b
  rw [RingHom.comp_apply, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply,
    Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hab
  rw [Matrix.zero_apply, map_zero]
  exact X_pow_dvd_iff.1 hab k (Nat.lt_succ_self k)

/-- The representation `U_h → Mat₂(ℚ⟦h⟧)`, descended from the presentation. -/
def uhRep : Uh →ₐ[ℚ⟦X⟧] Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ :=
  RingQuot.liftAlgHom ℚ⟦X⟧ ⟨seriesRep, fun a b h => by
    rw [← sub_eq_zero, ← map_sub]
    exact seriesRep_eq_zero_of_mem h⟩

/-- The generators act by their matrices: `H ↦ diag(1, -1)`, `E ↦ e₁₂`, `F ↦ e₂₁`. -/
theorem uhRep_gen (g : Generator) : uhRep (gen (0 : Fin 1) g) = (genMatrix g).map C := by
  rw [gen, uhRep, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact seriesRep_wordGen 0 g

/-- `exp(s h H)` acts as `diag(exp(s h), exp(-s h))`. -/
theorem seriesRep_wordExpH (s : ℚ) :
    seriesRep (wordExpH (0 : Fin 1) s) =
      Matrix.diagonal ![rescale s (exp ℚ), rescale (-s) (exp ℚ)] := by
  ext a b k
  rw [seriesRep_apply, coeff_seriesRepFun]
  simp only [wordExpH, coeff_mk, map_smul, map_pow, wordRep_ι, genMatrix, Matrix.diagonal_pow,
    Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  fin_cases a <;> fin_cases b <;> simp [coeff_rescale, coeff_exp]
  · rw [div_eq_mul_inv]
  · rw [neg_pow, div_eq_mul_inv]
    ring

/-- `K = exp(hH/2)` acts as `diag(v, v⁻¹)`, `v = exp(h/2)`. -/
theorem uhRep_K : uhRep (K (0 : Fin 1)) =
    Matrix.diagonal ![rescale (1 / 2 : ℚ) (exp ℚ), rescale (-1 / 2 : ℚ) (exp ℚ)] := by
  rw [K, uhRep, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact (seriesRep_wordExpH (1 / 2)).trans (by rw [neg_div])

/-- `K⁻¹ = exp(-hH/2)` acts as `diag(v⁻¹, v)`. -/
theorem uhRep_Kinv : uhRep (Kinv (0 : Fin 1)) =
    Matrix.diagonal ![rescale (-1 / 2 : ℚ) (exp ℚ), rescale (1 / 2 : ℚ) (exp ℚ)] := by
  rw [Kinv, uhRep, RingQuot.liftAlgHom_mkAlgHom_apply]
  exact (seriesRep_wordExpH (-1 / 2)).trans (by norm_num)

/-- `U_h` acting on `ℚ⟦h⟧²` by endomorphisms. -/
def endRep : Uh →ₐ[ℚ⟦X⟧] Module.End ℚ⟦X⟧ (Fin 2 → ℚ⟦X⟧) :=
  (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ⟦X⟧ ≃ₐ[ℚ⟦X⟧] _).toAlgHom.comp uhRep

/-- `ℚ⟦h⟧²` as a `U_h`-module through `uhRep` (a local instance only). -/
abbrev vecModule : Module Uh (Fin 2 → ℚ⟦X⟧) := Module.compHom _ endRep.toRingHom

section

attribute [local instance] vecModule

/-- `x ∈ U_h` acts on `ℚ⟦h⟧²` by the matrix `uhRep x`. -/
theorem vec_smul (x : Uh) (v : Fin 2 → ℚ⟦X⟧) : x • v = uhRep x *ᵥ v := by
  show endRep x v = _
  rw [endRep, AlgHom.comp_apply]
  exact Matrix.toLin'_apply _ _

/-- `E` acts by `(w₀, w₁) ↦ (w₁, 0)`. -/
theorem gen_E_smul (w : Fin 2 → ℚ⟦X⟧) : (gen (0 : Fin 1) .E : Uh) • w = ![w 1, 0] := by
  rw [vec_smul, uhRep_gen]
  ext i : 1
  fin_cases i <;> simp [genMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `F` acts by `(w₀, w₁) ↦ (0, w₀)`. -/
theorem gen_F_smul (w : Fin 2 → ℚ⟦X⟧) : (gen (0 : Fin 1) .F : Uh) • w = ![0, w 0] := by
  rw [vec_smul, uhRep_gen]
  ext i : 1
  fin_cases i <;> simp [genMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- `K` acts by `(w₀, w₁) ↦ (v w₀, v⁻¹ w₁)`, `v = exp(h/2)`. -/
theorem K_smul (w : Fin 2 → ℚ⟦X⟧) : (K (0 : Fin 1) : Uh) • w =
    ![rescale (1 / 2 : ℚ) (exp ℚ) * w 0, rescale (-1 / 2 : ℚ) (exp ℚ) * w 1] := by
  rw [vec_smul, uhRep_K]
  ext i : 1
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- `K⁻¹` acts by `(w₀, w₁) ↦ (v⁻¹ w₀, v w₁)`. -/
theorem Kinv_smul (w : Fin 2 → ℚ⟦X⟧) : (Kinv (0 : Fin 1) : Uh) • w =
    ![rescale (-1 / 2 : ℚ) (exp ℚ) * w 0, rescale (1 / 2 : ℚ) (exp ℚ) * w 1] := by
  rw [vec_smul, uhRep_Kinv]
  ext i : 1
  fin_cases i <;> simp [Matrix.mulVec_diagonal]

/-- On `ℚ⟦h⟧²` the relation `EF - FE = (K - K⁻¹)/(v - v⁻¹)` is met with its `h`-dependence (as
on every `U_h`-module with a scalar tower; a check of the descent only):
`K - K⁻¹` acts as `(v - v⁻¹)` times the action of `EF - FE`. -/
theorem K_sub_Kinv_smul (w : Fin 2 → ℚ⟦X⟧) : (K (0 : Fin 1) - Kinv 0 : Uh) • w =
    (rescale (1 / 2 : ℚ) (exp ℚ) - rescale (-1 / 2 : ℚ) (exp ℚ)) •
      ((gen (0 : Fin 1) .E * gen 0 .F - gen 0 .F * gen 0 .E : Uh) • w) := by
  rw [sub_smul (K 0), sub_smul (gen 0 .E * gen 0 .F), mul_smul, mul_smul, K_smul, Kinv_smul,
    gen_F_smul, gen_E_smul, gen_F_smul, gen_E_smul]
  ext i : 1
  fin_cases i <;> simp <;> ring

/-- `H` acts by `(w₀, w₁) ↦ (w₀, -w₁)`. -/
theorem gen_H_smul (w : Fin 2 → ℚ⟦X⟧) : (gen (0 : Fin 1) .H : Uh) • w = ![w 0, -w 1] := by
  rw [vec_smul, uhRep_gen]
  ext i : 1
  fin_cases i <;> simp [genMatrix, Matrix.mulVec_diagonal]

/-- The scalar tower `(c • x) • v = c • (x • v)` for the action on `ℚ⟦h⟧²`. -/
theorem vecTower : IsScalarTower ℚ⟦X⟧ Uh (Fin 2 → ℚ⟦X⟧) :=
  ⟨fun c x v => by rw [vec_smul, vec_smul, map_smul, Matrix.smul_mulVec]⟩

/-- `e₀ = (1, 0)` is a highest weight vector of weight `1`, and `E e₁ = e₀`. -/
theorem highest_single :
    (gen (0 : Fin 1) .E : Uh) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) = 0 ∧
    (gen (0 : Fin 1) .H : Uh) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) = Pi.single 0 1 ∧
    (gen (0 : Fin 1) .E : Uh) • (Pi.single 1 1 : Fin 2 → ℚ⟦X⟧) = Pi.single 0 1 := by
  refine ⟨?_, ?_, ?_⟩ <;>
  · first | rw [gen_E_smul] | rw [gen_H_smul]
    ext i : 1
    fin_cases i <;> simp

/-- `K^{±1}` acts on `e₀` by `v^{±1}` and on `e₁` by `v^{∓1}`, `v = exp(h/2)`. -/
theorem K_single :
    (K (0 : Fin 1) : Uh) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) =
      rescale (1 / 2 : ℚ) (exp ℚ) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) ∧
    (K (0 : Fin 1) : Uh) • (Pi.single 1 1 : Fin 2 → ℚ⟦X⟧) =
      rescale (-1 / 2 : ℚ) (exp ℚ) • (Pi.single 1 1 : Fin 2 → ℚ⟦X⟧) ∧
    (Kinv (0 : Fin 1) : Uh) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) =
      rescale (-1 / 2 : ℚ) (exp ℚ) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) ∧
    (Kinv (0 : Fin 1) : Uh) • (Pi.single 1 1 : Fin 2 → ℚ⟦X⟧) =
      rescale (1 / 2 : ℚ) (exp ℚ) • (Pi.single 1 1 : Fin 2 → ℚ⟦X⟧) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · first | rw [K_smul] | rw [Kinv_smul]
    ext i : 1
    fin_cases i <;> simp

attribute [local instance] vecTower

/-- `e₀ = (1, 0)` generates `ℚ⟦h⟧²` over `U_h`: `w = (w₀ + w₁ F) e₀`. -/
theorem cyclic_single (w : Fin 2 → ℚ⟦X⟧) :
    ((w 0 • 1 + w 1 • gen (0 : Fin 1) .F : Uh)) • (Pi.single 0 1 : Fin 2 → ℚ⟦X⟧) = w := by
  rw [add_smul, smul_assoc, smul_assoc, one_smul, gen_F_smul]
  ext i : 1
  fin_cases i <;> simp

/-- The trace of the action of `x ∈ U_h` on `ℚ⟦h⟧²` is the trace of the matrix `uhRep x`. -/
theorem trace_endRep (x : Uh) :
    LinearMap.trace ℚ⟦X⟧ (Fin 2 → ℚ⟦X⟧) (endRep x) = Matrix.trace (uhRep x) := by
  rw [LinearMap.trace_eq_matrix_trace ℚ⟦X⟧ (Pi.basisFun ℚ⟦X⟧ (Fin 2)),
    LinearMap.toMatrix_eq_toMatrix', endRep, AlgHom.comp_apply]
  exact congrArg Matrix.trace (LinearMap.toMatrix'_toLin' (uhRep x))

/-- `ℚ⟦h⟧²` has no `h`-saturated `U_h`-submodule besides `0` and itself: a nonzero vector of such
a submodule `W` is `hⁿ w'` with a coordinate of `w'` invertible, `w' ∈ W`, and then `E` and `F`
carry `w'` to multiples of `e₀` and `e₁` by units. -/
theorem eq_bot_or_eq_top_of_saturated (W : Submodule Uh (Fin 2 → ℚ⟦X⟧))
    (hW : ∀ v : Fin 2 → ℚ⟦X⟧, (X : ℚ⟦X⟧) • v ∈ W → v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hbot
  have hsm : ∀ (c : ℚ⟦X⟧) (u : Fin 2 → ℚ⟦X⟧), u ∈ W → c • u ∈ W := fun c u hu => by
    rw [← algebraMap_smul Uh c u]
    exact W.smul_mem _ hu
  have hpow : ∀ (n : ℕ) (v : Fin 2 → ℚ⟦X⟧), (X : ℚ⟦X⟧) ^ n • v ∈ W → v ∈ W := by
    intro n
    induction n with
    | zero => intro v hv; simpa using hv
    | succ n ih =>
      intro v hv
      rw [pow_succ', mul_smul] at hv
      exact ih v (hW _ hv)
  -- the least order of a nonzero coefficient of `w`
  have hex : ∃ n : ℕ, ∃ i, coeff n (w i) ≠ 0 := by
    by_contra hne
    simp only [not_exists, not_not] at hne
    exact hw0 (funext fun i => PowerSeries.ext fun n => by simpa using hne n i)
  classical
  obtain ⟨i, hi⟩ := Nat.find_spec hex
  have hdvd : ∀ j, (X : ℚ⟦X⟧) ^ Nat.find hex ∣ w j := fun j =>
    X_pow_dvd_iff.2 fun m hm => by
      have := Nat.find_min hex hm
      simp only [not_exists, not_not] at this
      exact this j
  choose c hc using hdvd
  have hwc : w = (X : ℚ⟦X⟧) ^ Nat.find hex • c := funext fun j => by
    rw [Pi.smul_apply, smul_eq_mul, hc j]
  have hcW : c ∈ W := hpow _ c (hwc ▸ hw)
  have hci : IsUnit (c i) := by
    rw [isUnit_iff_constantCoeff, isUnit_iff_ne_zero, ← coeff_zero_eq_constantCoeff_apply]
    have h := hi
    have h2 := coeff_X_pow_mul (c i) (Nat.find hex) 0
    rw [zero_add] at h2
    rwa [hc i, h2] at h
  obtain ⟨u, hu⟩ := hci
  have hinv : (↑u⁻¹ : ℚ⟦X⟧) * c i = 1 := by
    rw [← hu]
    exact Units.inv_mul u
  -- both basis vectors lie in `W`
  have h01 : (![1, 0] : Fin 2 → ℚ⟦X⟧) ∈ W ∧ (![0, 1] : Fin 2 → ℚ⟦X⟧) ∈ W := by
    have hE : ∀ v : Fin 2 → ℚ⟦X⟧, v ∈ W → (![v 1, 0] : Fin 2 → ℚ⟦X⟧) ∈ W := fun v hv => by
      rw [← gen_E_smul]
      exact W.smul_mem _ hv
    have hF : ∀ v : Fin 2 → ℚ⟦X⟧, v ∈ W → (![0, v 0] : Fin 2 → ℚ⟦X⟧) ∈ W := fun v hv => by
      rw [← gen_F_smul]
      exact W.smul_mem _ hv
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · have h1 : (![0, 1] : Fin 2 → ℚ⟦X⟧) ∈ W := by
        have := hsm (↑u⁻¹ : ℚ⟦X⟧) _ (hF c hcW)
        convert this using 1
        funext j
        fin_cases j <;> simp [hinv]
      exact ⟨by simpa using hE _ h1, h1⟩
    · have h0 : (![1, 0] : Fin 2 → ℚ⟦X⟧) ∈ W := by
        have := hsm (↑u⁻¹ : ℚ⟦X⟧) _ (hE c hcW)
        convert this using 1
        funext j
        fin_cases j <;> simp [hinv]
      exact ⟨h0, by simpa using hF _ h0⟩
  refine eq_top_iff.2 fun v _ => ?_
  have hv : v = v 0 • (![1, 0] : Fin 2 → ℚ⟦X⟧) + v 1 • (![0, 1] : Fin 2 → ℚ⟦X⟧) := by
    ext j
    fin_cases j <;> simp
  rw [hv]
  exact W.add_mem (hsm _ _ h01.1) (hsm _ _ h01.2)

end

end UhTwoDimRep

end
