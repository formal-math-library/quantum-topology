import Canon.Lemmas.BMW.TensorRep
import Canon.YangBaxter.Enhanced
import Canon.Lemmas.BMW.VectorDatum
import Canon.Lemmas.YangBaxter.WordOperator
import Canon.YangBaxter.Invariant
import Canon.YangBaxter.VectorRep
import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.YangBaxter.Markov
import Canon.Lemmas.YangBaxter.OneTangle

/-!
# Lemmas on the vector representations of the orthogonal and symplectic quantum groups

The closed formula `YangBaxter.vectorBraiding` is the braiding of a braiding datum of
Birman–Murakami–Wenzl type (`BMW.exists_isVector`), which gives its algebraic properties: the
Yang–Baxter equation, the skein relation with the cap and the cup, the cubic relation, the
inverse, and the partial trace against `K_{-2ρ}`.  Over the complex numbers the braiding and
`K_{-2ρ}` form an enhanced Yang–Baxter operator `YangBaxter.vectorOperator`, and the state sum
`YangBaxter.vectorFramedInvariant` is the trace that defines the invariant of that operator, so
that `YangBaxter.orthogonalInvariant` is Turaev's invariant of the closure of a braid.
-/

/-!
# The enhanced Yang–Baxter operator of a braiding datum

A braiding datum of Birman–Murakami–Wenzl type over the complex numbers, on a space with a basis,
gives an enhanced Yang–Baxter operator: the braiding, the charge, the twist parameter and `1`.
The charge may be multiplied by a sign, which multiplies the twist parameter by the same sign.
-/

open TensorProduct

namespace BMW

namespace Datum

variable {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum ℂ ℂ ι)
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Module.Basis ι ℂ V)

/-- The inverse of the charge operator. -/
noncomputable def opμinv : Module.End ℂ V :=
  Matrix.toLin b b (Matrix.diagonal fun i => (d.μ i)⁻¹)

omit [FiniteDimensional ℂ V] in
/-- The operator `opμinv` is a right inverse of the charge operator. -/
theorem opμ_mul_opμinv : d.opμ b * d.opμinv b = 1 := by
  rw [opμ, opμinv, Module.End.mul_eq_comp, ← Matrix.toLin_mul, Matrix.diagonal_mul_diagonal]
  have h : (fun i => d.μ i * (d.μ i)⁻¹) = fun _ => (1 : ℂ) := by
    funext i
    exact mul_inv_cancel₀ (d.hμ i)
  rw [h, Matrix.diagonal_one, Matrix.toLin_one]
  rfl

omit [FiniteDimensional ℂ V] in
/-- The operator `opμinv` is a left inverse of the charge operator. -/
theorem opμinv_mul_opμ : d.opμinv b * d.opμ b = 1 := by
  rw [opμ, opμinv, Module.End.mul_eq_comp, ← Matrix.toLin_mul, Matrix.diagonal_mul_diagonal]
  have h : (fun i => (d.μ i)⁻¹ * d.μ i) = fun _ => (1 : ℂ) := by
    funext i
    exact inv_mul_cancel₀ (d.hμ i)
  rw [h, Matrix.diagonal_one, Matrix.toLin_one]
  rfl

/-- The enhanced Yang–Baxter operator of a braiding datum over the complex numbers: the
braiding, the charge multiplied by a sign `s`, and the scalars `s a` and `1`. -/
noncomputable def enhanced (s : ℂˣ) (hs : (s : ℂ) * s = 1) :
    YangBaxter.EnhancedYangBaxterOperator V where
  R := LinearEquiv.ofLinearMap (d.opX b) (d.opXinv b) (d.opX_mul_opXinv b) (d.opXinv_mul_opX b)
  μ := LinearEquiv.ofLinearMap ((s : ℂ) • d.opμ b) ((s : ℂ) • d.opμinv b)
    (by
      rw [← Module.End.mul_eq_comp, smul_mul_smul_comm, hs, one_smul, opμ_mul_opμinv]
      rfl)
    (by
      rw [← Module.End.mul_eq_comp, smul_mul_smul_comm, hs, one_smul, opμinv_mul_opμ]
      rfl)
  a := s * Units.mk0 d.a d.ha
  b := 1
  yang_baxter := by
    have h := d.opX_braid b
    simp only [Module.End.mul_eq_comp, LinearMap.comp_assoc] at h
    exact h
  comm := by
    change d.opX b ∘ₗ TensorProduct.map ((s : ℂ) • d.opμ b) ((s : ℂ) • d.opμ b) =
      TensorProduct.map ((s : ℂ) • d.opμ b) ((s : ℂ) • d.opμ b) ∘ₗ d.opX b
    rw [TensorProduct.map_smul_left, TensorProduct.map_smul_right, smul_smul, hs, one_smul]
    exact d.opX_comp_map_opμ b
  trace_R := by
    change YangBaxter.partialTraceRight ℂ V V
      (d.opX b ∘ₗ LinearMap.lTensor V ((s : ℂ) • d.opμ b)) = _
    rw [LinearMap.lTensor_smul, LinearMap.comp_smul, map_smul, d.partialTraceRight_opX b,
      smul_smul]
    simp
  trace_R_symm := by
    change YangBaxter.partialTraceRight ℂ V V
      (d.opXinv b ∘ₗ LinearMap.lTensor V ((s : ℂ) • d.opμ b)) = _
    rw [LinearMap.lTensor_smul, LinearMap.comp_smul, map_smul, d.partialTraceRight_opXinv b,
      smul_smul]
    have hs' : (s : ℂ)⁻¹ = s := by
      have h0 : (s : ℂ) ≠ 0 := s.ne_zero
      field_simp
      linear_combination -hs
    simp [hs', mul_comm]

end Datum

end BMW

open TensorProduct

namespace BMW

namespace Datum

section Field

variable {F : Type*} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι] (d : Datum F F ι)

/-- The inverse of the braiding matrix, by the skein relation. -/
theorem matX_inv : d.matX⁻¹ = d.matX - (d.q - d.q⁻¹) • 1 + (d.q - d.q⁻¹) • d.matE := by
  apply Matrix.inv_eq_right_inv
  rw [mul_add, mul_sub, matX_mul_matX, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    matX_mul_matE, smul_smul]
  abel

/-- The inverse braiding operator has the inverse matrix. -/
theorem opXinv_eq {V : Type*} [AddCommGroup V] [Module F V] (b : Module.Basis ι F V) :
    d.opXinv b = op₂ b d.matX⁻¹ := by
  rw [matX_inv, opXinv, opX, opE, map_add, map_sub, map_smul, map_smul, map_one]

end Field

variable {N : ℕ} (d : Datum ℂ ℂ (Fin N))
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (b : Module.Basis (Fin N) ℂ V)

/-- The trace that defines the invariant of the enhanced Yang–Baxter operator of a braiding
datum, on the braid of a word, is the state sum of the word: the sum over the basis vectors of
the tensor power of the diagonal entry of the matrix of the word times the charges. -/
theorem trace_braidRep_enhanced (s : ℂˣ) (hs : (s : ℂ) * s = 1) (m : ℕ)
    (w : List (Fin (m - 1) × Bool)) :
    LinearMap.trace ℂ (⨂[ℂ]^m V)
        ((((d.enhanced b s hs).braidRep m (Braid.BraidGroup.mk m (FreeGroup.mk w)) :
            LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^m V)) : Module.End ℂ (⨂[ℂ]^m V)) ∘ₗ
          PiTensorProduct.map fun _ : Fin m => (d.enhanced b s hs).μ.toLinearMap) =
      ∑ f : Fin m → Fin N,
        YangBaxter.wordMatrix d.matX d.matX⁻¹ m w f f * ∏ j, ((s : ℂ) * d.μ (f j)) := by
  rw [YangBaxter.EnhancedYangBaxterOperator.braidRep_mk (d.enhanced b s hs) b d.matX d.matX⁻¹ rfl
    (d.opXinv_eq b)]
  have hμ : (d.enhanced b s hs).μ.toLinearMap =
      Matrix.toLin b b (Matrix.diagonal fun i => (s : ℂ) * d.μ i) := by
    change (s : ℂ) • d.opμ b = _
    rw [opμ, ← map_smul]
    congr 1
    ext i j
    by_cases h : i = j
    · subst h
      simp
    · simp [h]
  rw [hμ, YangBaxter.piTensorProduct_map_diagonal, YangBaxter.trace_toLin_comp_diagonal]

end Datum

end BMW

namespace YangBaxter

variable {K : Type*} [Field K]

/-- The composite of the cap and the cup of the vector representation, as a matrix on pairs of
indices: the entry in row `(c, d)` and column `(a, b)` is `γ_d / γ_a` if `c = d'` and `b = a'`,
and `0` otherwise. -/
def vectorCupCap (ε : ℤˣ) (N : ℕ) (q : K) : Matrix (Fin N × Fin N) (Fin N × Fin N) K :=
  fun cd ab =>
    if cd.1 = Fin.rev cd.2 ∧ ab.2 = Fin.rev ab.1 then
      vectorWeight ε N q cd.2 / vectorWeight ε N q ab.1
    else 0

/-- The twist parameter `ε q ^ (N - ε)` of the vector representation. -/
def vectorTwist (ε : ℤˣ) (N : ℕ) (q : K) : K := ((ε : ℤ) : K) * q ^ ((N : ℤ) - ε)

/-- The loop value `1 + (a - a⁻¹) / (q - q⁻¹)` of the vector representation, where `a` is the
twist parameter. -/
def vectorLoop (ε : ℤˣ) (N : ℕ) (q : K) : K :=
  1 + (vectorTwist ε N q - (vectorTwist ε N q)⁻¹) / (q - q⁻¹)

end YangBaxter

namespace BMW

open YangBaxter

section Field

variable {K : Type*} [Field K] {ε : ℤˣ} {N : ℕ} {q : K} {d : Datum K K (Fin N)}

/-- The braiding matrix of the datum of a vector representation is the closed formula. -/
theorem IsVector.matX_eq (h : IsVector ε N q d) : d.matX = vectorBraiding ε N q := by
  ext ⟨c, e⟩ ⟨a, b⟩
  exact h.X_eq c e a b

/-- The matrix of the cap followed by the cup of the datum of a vector representation. -/
theorem IsVector.matE_eq (h : IsVector ε N q d) : d.matE = vectorCupCap ε N q := by
  ext ⟨c, e⟩ ⟨a, b⟩
  simp only [Datum.matE, Matrix.of_apply, h.C_eq, h.D_eq, vectorCupCap]
  split_ifs <;> simp_all [div_eq_mul_inv]

/-- The twist parameter of the datum of a vector representation. -/
theorem IsVector.a_eq' (h : IsVector ε N q d) : d.a = vectorTwist ε N q := h.a_eq

/-- The loop value of the datum of a vector representation. -/
theorem IsVector.loopValue_eq (h : IsVector ε N q d) : d.loopValue = vectorLoop ε N q := by
  rw [Datum.loopValue, h.a_eq, h.q_eq, vectorLoop, vectorTwist]

variable (ε N q)

/-- In the orthogonal series, and in the symplectic series for even `N`, the closed formulas of
the vector representation form a braiding datum. -/
theorem exists_isVector (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    ∃ d : Datum K K (Fin N), IsVector ε N q d := by
  rcases Int.units_eq_one_or ε with h1 | h1
  · subst h1
    exact ⟨_, orthDatum_isVector K q hq hz N⟩
  · subst h1
    rcases h with h | ⟨r, rfl⟩
    · exact absurd h (by decide)
    · exact ⟨_, sympDatum_isVector K q hq hz r⟩

end Field

end BMW

namespace YangBaxter

section Field

variable {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : K)

/-- The square of the braiding of the vector representation. -/
theorem vectorBraiding_mul_self (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorBraiding ε N q * vectorBraiding ε N q =
      1 + (q - q⁻¹) • vectorBraiding ε N q -
        ((q - q⁻¹) * (vectorTwist ε N q)⁻¹) • vectorCupCap ε N q := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  rw [← hd.matX_eq, ← hd.matE_eq, ← hd.a_eq', ← hd.q_eq]
  exact d.matX_mul_matX

/-- The braiding of the vector representation acts on the invariant vector by the inverse of
the twist parameter. -/
theorem vectorBraiding_mul_vectorCupCap (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorBraiding ε N q * vectorCupCap ε N q = (vectorTwist ε N q)⁻¹ • vectorCupCap ε N q := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  rw [← hd.matX_eq, ← hd.matE_eq, ← hd.a_eq']
  exact d.matX_mul_matE

/-- The inverse of the braiding of the vector representation, by the skein relation. -/
theorem vectorBraiding_inv (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    (vectorBraiding ε N q)⁻¹ =
      vectorBraiding ε N q - (q - q⁻¹) • 1 + (q - q⁻¹) • vectorCupCap ε N q := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  rw [← hd.matX_eq, ← hd.matE_eq, ← hd.q_eq]
  exact d.matX_inv

/-- The braiding of the vector representation times its inverse is the identity. -/
theorem vectorBraiding_mul_inv (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorBraiding ε N q * (vectorBraiding ε N q)⁻¹ = 1 := by
  rw [vectorBraiding_inv ε N q hq hz h, mul_add, mul_sub, vectorBraiding_mul_self ε N q hq hz h,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    vectorBraiding_mul_vectorCupCap ε N q hq hz h, smul_smul]
  abel

/-- The cubic relation of the braiding of the vector representation: its eigenvalues are among
`q`, `-q⁻¹` and the inverse `ε q ^ (ε - N)` of the twist parameter. -/
theorem vectorBraiding_cubic (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    (vectorBraiding ε N q - q • 1) * (vectorBraiding ε N q + q⁻¹ • 1) *
      (vectorBraiding ε N q - (vectorTwist ε N q)⁻¹ • 1) = 0 := by
  have h1 : (vectorBraiding ε N q - q • 1) * (vectorBraiding ε N q + q⁻¹ • 1) =
      -((q - q⁻¹) * (vectorTwist ε N q)⁻¹) • vectorCupCap ε N q := by
    have h2 := vectorBraiding_mul_self ε N q hq hz h
    have h3 : (q • (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K)) * (q⁻¹ • 1) = 1 := by
      rw [smul_mul_smul_comm, mul_inv_cancel₀ hq, one_smul, mul_one]
    rw [sub_mul, mul_add, mul_add, h2, h3, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.one_mul, sub_smul, neg_smul]
    abel
  have h4 : vectorCupCap ε N q * vectorBraiding ε N q =
      (vectorTwist ε N q)⁻¹ • vectorCupCap ε N q := by
    obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
    rw [← hd.matX_eq, ← hd.matE_eq, ← hd.a_eq']
    exact d.matE_mul_matX
  rw [h1, Matrix.smul_mul, mul_sub, h4, Matrix.mul_smul, Matrix.mul_one, sub_self, smul_zero]

/-- The sum of the entries of `K_{-2ρ}` on the vector representation: the sign `ε` times the
loop value. -/
theorem sum_zpow_neg_vectorRho (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    ∑ i, q ^ (-vectorRho ε N i) = ((ε : ℤ) : K) * vectorLoop ε N q := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  rw [← hd.loopValue_eq, ← d.sum_μ, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd.μ_eq, ← mul_assoc, BMW.intCast_units_mul_self, one_mul]

/-- The partial trace of the braiding of the vector representation against `K_{-2ρ}` is the
scalar `q ^ (N - ε)`. -/
theorem sum_vectorBraiding_mul (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N)
    (x u : Fin N) :
    ∑ l, vectorBraiding ε N q (x, l) (u, l) * q ^ (-vectorRho ε N l) =
      if x = u then q ^ ((N : ℤ) - ε) else 0 := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  have h1 := d.sum_X_mul_μ x u
  simp only [hd.X_eq, hd.μ_eq, hd.a_eq] at h1
  have h2 : ∑ l, vectorBraiding ε N q (x, l) (u, l) * q ^ (-vectorRho ε N l) =
      ((ε : ℤ) : K) * ∑ l, vectorBraiding ε N q (x, l) (u, l) *
        (((ε : ℤ) : K) * q ^ (-vectorRho ε N l)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [mul_left_comm, ← mul_assoc (((ε : ℤ) : K)), BMW.intCast_units_mul_self, one_mul]
  rw [h2, h1]
  split_ifs
  · rw [← mul_assoc, BMW.intCast_units_mul_self, one_mul]
  · rw [mul_zero]

end Field

end YangBaxter

namespace YangBaxter

/-- The exponent sum of a word is the exponent sum of the braid that it represents. -/
theorem wordExponent_eq_toAdd_exponentSum {m : ℕ} (w : List (Fin (m - 1) × Bool)) :
    wordExponent w = Multiplicative.toAdd
      (Braid.BraidGroup.exponentSum m (Braid.BraidGroup.mk m (FreeGroup.mk w))) := by
  induction w with
  | nil =>
    have h1 : FreeGroup.mk ([] : List (Fin (m - 1) × Bool)) = 1 := rfl
    rw [h1, map_one, map_one]
    rfl
  | cons x w ih =>
    have hx : FreeGroup.mk (x :: w) = FreeGroup.mk [x] * FreeGroup.mk w := by
      rw [FreeGroup.mul_mk]
      rfl
    rw [wordExponent_cons, ih, hx, map_mul, Braid.BraidGroup.toAdd_exponentSum_mul]
    congr 1
    obtain ⟨i, b⟩ := x
    cases b
    · have h1 : FreeGroup.mk [(i, false)] = (FreeGroup.of i)⁻¹ := rfl
      rw [h1, map_inv, Braid.BraidGroup.mk_of, Braid.BraidGroup.toAdd_exponentSum_σ_inv]
      rfl
    · have h1 : FreeGroup.mk [(i, true)] = FreeGroup.of i := rfl
      rw [h1, Braid.BraidGroup.mk_of, Braid.BraidGroup.toAdd_exponentSum_σ]
      rfl

section Complex

variable (ε : ℤˣ) (N : ℕ) (q : ℂ) (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N)

/-- A braiding datum over the complex numbers whose braiding, cup, cap and charge are those of
the vector representation. -/
noncomputable def vectorDatum : BMW.Datum ℂ ℂ (Fin N) :=
  Classical.choose (BMW.exists_isVector ε N q hq hz h)

/-- The datum `vectorDatum` is given by the closed formulas of the vector representation. -/
theorem vectorDatum_isVector : BMW.IsVector ε N q (vectorDatum ε N q hq hz h) :=
  Classical.choose_spec (BMW.exists_isVector ε N q hq hz h)

/-- The enhanced Yang–Baxter operator of the vector representation of the quantum group of
`so_N` (for `ε = 1`) or `sp_N` (for `ε = -1` and `N` even): the braiding `vectorBraiding ε N q`,
the operator `K_{-2ρ}` and the scalars `q ^ (N - ε)` and `1`. -/
noncomputable def vectorOperator : EnhancedYangBaxterOperator (Fin N → ℂ) :=
  (vectorDatum ε N q hq hz h).enhanced (Pi.basisFun ℂ (Fin N))
    (Units.map (Int.castRingHom ℂ : ℤ →* ℂ) ε) (by
      rw [Units.coe_map]
      exact BMW.intCast_units_mul_self ε)

/-- The braiding of `vectorOperator` has the matrix `vectorBraiding ε N q`. -/
theorem vectorOperator_R :
    (vectorOperator ε N q hq hz h).R.toLinearMap =
      BMW.op₂ (Pi.basisFun ℂ (Fin N)) (vectorBraiding ε N q) := by
  rw [← (vectorDatum_isVector ε N q hq hz h).matX_eq]
  rfl

/-- The inverse of the braiding of `vectorOperator` has the inverse matrix. -/
theorem vectorOperator_R_symm :
    (vectorOperator ε N q hq hz h).R.symm.toLinearMap =
      BMW.op₂ (Pi.basisFun ℂ (Fin N)) (vectorBraiding ε N q)⁻¹ := by
  have h1 := (vectorDatum ε N q hq hz h).opXinv_eq (Pi.basisFun ℂ (Fin N))
  rw [(vectorDatum_isVector ε N q hq hz h).matX_eq] at h1
  exact h1

/-- The operator of the braid of a word, for `vectorOperator`, has the matrix of the word. -/
theorem vectorOperator_braidRep_mk (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    (((vectorOperator ε N q hq hz h).braidRep m (Braid.BraidGroup.mk m (FreeGroup.mk w)) :
        LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^m (Fin N → ℂ))) :
        Module.End ℂ (⨂[ℂ]^m (Fin N → ℂ))) =
      Matrix.toLin (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun ℂ (Fin N))
        (Basis.piTensorProduct fun _ : Fin m => Pi.basisFun ℂ (Fin N))
        (wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ m w) :=
  (vectorOperator ε N q hq hz h).braidRep_mk (Pi.basisFun ℂ (Fin N)) _ _
    (vectorOperator_R ε N q hq hz h) (vectorOperator_R_symm ε N q hq hz h) m w

include hq hz h in
/-- The matrix of a braid word, for the braiding of the vector representation, depends only on
the braid of the word. -/
theorem wordMatrix_vectorBraiding_congr {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (e : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ m w =
      wordMatrix (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ m w' := by
  have h1 := vectorOperator_braidRep_mk ε N q hq hz h m w
  rw [e, vectorOperator_braidRep_mk ε N q hq hz h m w'] at h1
  exact ((Matrix.toLin _ _).injective h1).symm

include hq hz h in
/-- The framed invariant of the closure of a braid word depends only on the braid. -/
theorem vectorFramedInvariant_congr {m : ℕ} {w w' : List (Fin (m - 1) × Bool)}
    (e : Braid.BraidGroup.mk m (FreeGroup.mk w) = Braid.BraidGroup.mk m (FreeGroup.mk w')) :
    vectorFramedInvariant ε N q m w = vectorFramedInvariant ε N q m w' := by
  rw [vectorFramedInvariant, vectorFramedInvariant,
    wordMatrix_vectorBraiding_congr ε N q hq hz h e]

/-- The enhancement of `vectorOperator` is the diagonal operator `K_{-2ρ}`. -/
theorem vectorOperator_μ :
    (vectorOperator ε N q hq hz h).μ.toLinearMap =
      Matrix.toLin' (Matrix.diagonal fun i => q ^ (-vectorRho ε N i)) := by
  change ((Units.map (Int.castRingHom ℂ : ℤ →* ℂ) ε : ℂˣ) : ℂ) •
    (vectorDatum ε N q hq hz h).opμ (Pi.basisFun ℂ (Fin N)) = _
  rw [BMW.Datum.opμ, ← map_smul, Matrix.toLin_eq_toLin']
  congr 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp only [Matrix.smul_apply, Matrix.diagonal_apply_eq, smul_eq_mul,
      (vectorDatum_isVector ε N q hq hz h).μ_eq, Units.coe_map]
    rw [← mul_assoc]
    change ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) * _ = _
    rw [BMW.intCast_units_mul_self, one_mul]
  · simp [hij]

/-- The first scalar of `vectorOperator` is `q ^ (N - ε)`. -/
theorem vectorOperator_a :
    ((vectorOperator ε N q hq hz h).a : ℂ) = q ^ ((N : ℤ) - ε) := by
  change ((Units.map (Int.castRingHom ℂ : ℤ →* ℂ) ε : ℂˣ) : ℂ) * (vectorDatum ε N q hq hz h).a = _
  rw [(vectorDatum_isVector ε N q hq hz h).a_eq, ← mul_assoc, Units.coe_map]
  change ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) * _ = _
  rw [BMW.intCast_units_mul_self, one_mul]

/-- The second scalar of `vectorOperator` is `1`. -/
theorem vectorOperator_b : (vectorOperator ε N q hq hz h).b = 1 := rfl

/-- The framed invariant is the trace of the operator of the braid composed with the tensor
power of the enhancement. -/
theorem vectorFramedInvariant_eq_trace (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    vectorFramedInvariant ε N q m w =
      LinearMap.trace ℂ (⨂[ℂ]^m (Fin N → ℂ))
        ((((vectorOperator ε N q hq hz h).braidRep m (Braid.BraidGroup.mk m (FreeGroup.mk w)) :
            LinearMap.GeneralLinearGroup ℂ (⨂[ℂ]^m (Fin N → ℂ))) :
            Module.End ℂ (⨂[ℂ]^m (Fin N → ℂ))) ∘ₗ
          PiTensorProduct.map fun _ : Fin m => (vectorOperator ε N q hq hz h).μ.toLinearMap) := by
  rw [vectorOperator, BMW.Datum.trace_braidRep_enhanced, vectorFramedInvariant,
    (vectorDatum_isVector ε N q hq hz h).matX_eq]
  refine Finset.sum_congr rfl fun f _ => ?_
  congr 1
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [(vectorDatum_isVector ε N q hq hz h).μ_eq, ← mul_assoc, Units.coe_map]
  change _ = ((ε : ℤ) : ℂ) * ((ε : ℤ) : ℂ) * _
  rw [BMW.intCast_units_mul_self, one_mul]

/-- The framed invariant is the invariant of the enhanced Yang–Baxter operator of the vector
representation, multiplied by the power of `q ^ (N - ε)` given by the exponent sum. -/
theorem vectorFramedInvariant_eq_invariant (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    vectorFramedInvariant ε N q m w =
      q ^ (((N : ℤ) - ε) * wordExponent w) *
        (vectorOperator ε N q hq hz h).invariant (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  rw [EnhancedYangBaxterOperator.invariant, vectorOperator_a, vectorOperator_b, Units.val_one,
    one_zpow, mul_one, ← vectorFramedInvariant_eq_trace, ← wordExponent_eq_toAdd_exponentSum,
    ← zpow_mul, ← mul_assoc, ← zpow_add₀ hq]
  rw [show ((N : ℤ) - ε) * wordExponent w + ((N : ℤ) - ε) * -wordExponent w = 0 by ring,
    zpow_zero, one_mul]

/-- The invariant `Q_N` is the invariant of the enhanced Yang–Baxter operator of the vector
representation of the quantum group of `so_N`. -/
theorem orthogonalInvariant_eq_invariant (m : ℕ) (w : List (Fin (m - 1) × Bool)) :
    orthogonalInvariant N q m w =
      (vectorOperator 1 N q hq hz (Or.inl rfl)).invariant
        (Braid.BraidGroup.mk m (FreeGroup.mk w)) := by
  rw [orthogonalInvariant, vectorFramedInvariant_eq_invariant 1 N q hq hz (Or.inl rfl), ← mul_assoc,
    ← zpow_add₀ hq]
  rw [show -(((N : ℤ) - 1) * wordExponent w) + ((N : ℤ) - ((1 : ℤˣ) : ℤ)) * wordExponent w = 0 by
    rw [Units.val_one]; ring, zpow_zero, one_mul]

include hq hz h in
/-- The framed invariant, corrected by the writhe, is invariant under the Markov moves. -/
theorem vectorFramedInvariant_markov {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (hm : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    q ^ (-(((N : ℤ) - ε) * wordExponent w)) * vectorFramedInvariant ε N q m w =
      q ^ (-(((N : ℤ) - ε) * wordExponent w')) * vectorFramedInvariant ε N q m' w' := by
  have h1 := (vectorOperator ε N q hq hz h).invariant_eq_of_markovEquiv hm
  rw [vectorFramedInvariant_eq_invariant ε N q hq hz h,
    vectorFramedInvariant_eq_invariant ε N q hq hz h, ← mul_assoc, ← mul_assoc, ← zpow_add₀ hq,
    ← zpow_add₀ hq, neg_add_cancel, neg_add_cancel, zpow_zero, one_mul, one_mul]
  exact h1

include hq hz in
/-- The invariant `Q_N` is invariant under the Markov moves. -/
theorem orthogonalInvariant_markov {m m' : ℕ} (w : List (Fin (m - 1) × Bool))
    (w' : List (Fin (m' - 1) × Bool))
    (hm : Braid.MarkovEquiv ⟨m, Braid.BraidGroup.mk m (FreeGroup.mk w)⟩
      ⟨m', Braid.BraidGroup.mk m' (FreeGroup.mk w')⟩) :
    orthogonalInvariant N q m w = orthogonalInvariant N q m' w' := by
  have h1 := (vectorOperator 1 N q hq hz (Or.inl rfl)).invariant_eq_of_markovEquiv hm
  rw [orthogonalInvariant_eq_invariant N q hq hz, orthogonalInvariant_eq_invariant N q hq hz]
  exact h1

end Complex

end YangBaxter

/-!
# Values of the invariants of the vector representations on braids on two strands

The framed invariant `YangBaxter.vectorFramedInvariant` of the unlinks, of the two curls, of the
Hopf link and of the trefoil, from the skein relation of the braiding and the partial traces
against `K_{-2ρ}`.
-/

namespace YangBaxter

variable {K : Type*} [Field K] (ε : ℤˣ) (N : ℕ) (q : K)

/-- The partial trace of the composite of the cap and the cup of the vector representation
against `K_{-2ρ}` is the sign `ε`. -/
theorem sum_vectorCupCap_mul (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N)
    (x u : Fin N) :
    ∑ l, vectorCupCap ε N q (x, l) (u, l) * q ^ (-vectorRho ε N l) =
      if x = u then ((ε : ℤ) : K) else 0 := by
  obtain ⟨d, hd⟩ := BMW.exists_isVector ε N q hq hz h
  have h1 := d.sum_C_mul_D_mul_μ x u
  have h2 : ∀ l, vectorCupCap ε N q (x, l) (u, l) = d.C x l * d.D u l := fun l => by
    rw [← hd.matE_eq]
    rfl
  have h3 : ∑ l, vectorCupCap ε N q (x, l) (u, l) * q ^ (-vectorRho ε N l) =
      ((ε : ℤ) : K) * ∑ l, d.C x l * d.D u l * d.μ l := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [h2, hd.μ_eq, mul_left_comm, ← mul_assoc (((ε : ℤ) : K)), BMW.intCast_units_mul_self,
      one_mul]
  rw [h3, h1]
  split_ifs
  · rw [mul_one]
  · rw [mul_zero]

/-- The framed invariant of the closure of the empty word on `m` strands, the unlink with `m`
components: the `m`-th power of the sum of the entries of `K_{-2ρ}`. -/
theorem vectorFramedInvariant_nil (m : ℕ) :
    vectorFramedInvariant ε N q m [] = (∑ i, q ^ (-vectorRho ε N i)) ^ m := by
  rw [vectorFramedInvariant]
  exact stateSum_nil (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ m
    fun i => q ^ (-vectorRho ε N i)

/-- The framed invariant of the closure of a word on two strands. -/
theorem vectorFramedInvariant_two (w : List (Fin (2 - 1) × Bool)) :
    vectorFramedInvariant ε N q 2 w =
      ∑ a, ∑ b, ((w.map fun x => bif x.2 then vectorBraiding ε N q
          else (vectorBraiding ε N q)⁻¹).prod) (a, b) (a, b) *
        (q ^ (-vectorRho ε N a) * q ^ (-vectorRho ε N b)) := by
  rw [vectorFramedInvariant]
  exact stateSum_two (vectorBraiding ε N q) (vectorBraiding ε N q)⁻¹ w
    fun i => q ^ (-vectorRho ε N i)

/-- The weighted trace of the identity on two strands. -/
theorem sum_one_mul (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    ∑ a : Fin N, ∑ b : Fin N, (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) K) (a, b) (a, b) *
        (q ^ (-vectorRho ε N a) * q ^ (-vectorRho ε N b)) = vectorLoop ε N q ^ 2 := by
  simp only [Matrix.one_apply_eq, one_mul, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [sum_zpow_neg_vectorRho ε N q hq hz h]
  linear_combination vectorLoop ε N q ^ 2 * BMW.intCast_units_mul_self (K := K) ε

/-- The weighted trace of the braiding on two strands. -/
theorem sum_vectorBraiding_mul_mul (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    ∑ a : Fin N, ∑ b : Fin N, vectorBraiding ε N q (a, b) (a, b) *
        (q ^ (-vectorRho ε N a) * q ^ (-vectorRho ε N b)) =
      vectorTwist ε N q * vectorLoop ε N q := by
  have h1 : ∀ a : Fin N, ∑ b : Fin N, vectorBraiding ε N q (a, b) (a, b) *
      (q ^ (-vectorRho ε N a) * q ^ (-vectorRho ε N b)) =
      q ^ ((N : ℤ) - ε) * q ^ (-vectorRho ε N a) := fun a => by
    have h2 := sum_vectorBraiding_mul ε N q hq hz h a a
    rw [if_pos rfl] at h2
    rw [← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [sum_zpow_neg_vectorRho ε N q hq hz h, vectorTwist]
  ring

/-- The weighted trace of the composite of the cap and the cup on two strands. -/
theorem sum_vectorCupCap_mul_mul (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    ∑ a : Fin N, ∑ b : Fin N, vectorCupCap ε N q (a, b) (a, b) *
        (q ^ (-vectorRho ε N a) * q ^ (-vectorRho ε N b)) = vectorLoop ε N q := by
  have h1 : ∀ a : Fin N, ∑ b : Fin N, vectorCupCap ε N q (a, b) (a, b) *
      (q ^ (-vectorRho ε N a) * q ^ (-vectorRho ε N b)) =
      ((ε : ℤ) : K) * q ^ (-vectorRho ε N a) := fun a => by
    have h2 := sum_vectorCupCap_mul ε N q hq hz h a a
    rw [if_pos rfl] at h2
    rw [← h2, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  simp only [h1, ← Finset.mul_sum]
  rw [sum_zpow_neg_vectorRho ε N q hq hz h, ← mul_assoc, BMW.intCast_units_mul_self, one_mul]

/-- The loop value and the twist parameter: `(q - q⁻¹) (δ - 1) = a - a⁻¹`. -/
theorem vectorLoop_spec (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) :
    (q - q⁻¹) * (vectorLoop ε N q - 1) = vectorTwist ε N q - (vectorTwist ε N q)⁻¹ := by
  have hz' : q - q⁻¹ ≠ 0 := by
    intro h0
    apply hz
    have : q ^ 2 - 1 = q * (q - q⁻¹) := by field_simp
    rw [this, h0, mul_zero]
  rw [vectorLoop]
  field_simp
  ring

/-- The framed invariant of the closure of `σ₀` on two strands, the unknot with a positive
curl, is `q ^ (N - ε)` times the invariant of the unknot without crossings. -/
theorem vectorFramedInvariant_pos_curl (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorFramedInvariant ε N q 2 [(0, true)] =
      q ^ ((N : ℤ) - ε) * vectorFramedInvariant ε N q 1 [] := by
  rw [vectorFramedInvariant_two, vectorFramedInvariant_nil, pow_one,
    sum_zpow_neg_vectorRho ε N q hq hz h]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true]
  rw [sum_vectorBraiding_mul_mul ε N q hq hz h, vectorTwist]
  ring

/-- The framed invariant of the closure of `σ₀⁻¹` on two strands, the unknot with a negative
curl, is `q ^ (ε - N)` times the invariant of the unknot without crossings. -/
theorem vectorFramedInvariant_neg_curl (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorFramedInvariant ε N q 2 [(0, false)] =
      q ^ ((ε : ℤ) - N) * vectorFramedInvariant ε N q 1 [] := by
  rw [vectorFramedInvariant_two, vectorFramedInvariant_nil, pow_one,
    sum_zpow_neg_vectorRho ε N q hq hz h]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_false]
  rw [vectorBraiding_inv ε N q hq hz h]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_vectorBraiding_mul_mul ε N q hq hz h, sum_vectorCupCap_mul_mul ε N q hq hz h,
    sum_one_mul ε N q hq hz h]
  have h1 := vectorLoop_spec ε N q hq hz
  have hε := BMW.intCast_units_mul_self (K := K) ε
  have h2 : q ^ ((ε : ℤ) - N) = ((ε : ℤ) : K) * (vectorTwist ε N q)⁻¹ := by
    rw [vectorTwist, mul_inv, ← zpow_neg, neg_sub, BMW.intCast_units_inv, ← mul_assoc, hε, one_mul]
  rw [h2]
  linear_combination (-vectorLoop ε N q) * h1 -
    (vectorTwist ε N q)⁻¹ * vectorLoop ε N q * hε

/-- The framed invariant of the closure of `σ₀ σ₀` on two strands, the Hopf link, is
`δ (δ + (q - q⁻¹) (a - a⁻¹))`, where `a` is the twist parameter and `δ` the loop value. -/
theorem vectorFramedInvariant_hopf (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorFramedInvariant ε N q 2 [(0, true), (0, true)] =
      vectorLoop ε N q * (vectorLoop ε N q +
        (q - q⁻¹) * (vectorTwist ε N q - (vectorTwist ε N q)⁻¹)) := by
  rw [vectorFramedInvariant_two]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true]
  rw [vectorBraiding_mul_self ε N q hq hz h]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_vectorBraiding_mul_mul ε N q hq hz h, sum_vectorCupCap_mul_mul ε N q hq hz h,
    sum_one_mul ε N q hq hz h]
  ring

/-- The cube of the braiding of the vector representation. -/
theorem vectorBraiding_cube (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorBraiding ε N q * (vectorBraiding ε N q * vectorBraiding ε N q) =
      (q - q⁻¹) • 1 + (1 + (q - q⁻¹) ^ 2) • vectorBraiding ε N q -
        ((q - q⁻¹) ^ 2 * (vectorTwist ε N q)⁻¹ + (q - q⁻¹) * (vectorTwist ε N q)⁻¹ ^ 2) •
          vectorCupCap ε N q := by
  rw [vectorBraiding_mul_self ε N q hq hz h, mul_sub, mul_add, Matrix.mul_one, Matrix.mul_smul,
    Matrix.mul_smul, vectorBraiding_mul_self ε N q hq hz h,
    vectorBraiding_mul_vectorCupCap ε N q hq hz h]
  generalize q - q⁻¹ = z
  generalize (vectorTwist ε N q)⁻¹ = t
  module

/-- The framed invariant of the closure of `σ₀ σ₀ σ₀` on two strands, a trefoil with its
blackboard framing. -/
theorem vectorFramedInvariant_trefoil (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0) (h : ε = 1 ∨ 2 ∣ N) :
    vectorFramedInvariant ε N q 2 [(0, true), (0, true), (0, true)] =
      vectorLoop ε N q * ((q - q⁻¹) * vectorLoop ε N q +
        (1 + (q - q⁻¹) ^ 2) * vectorTwist ε N q -
        ((q - q⁻¹) ^ 2 * (vectorTwist ε N q)⁻¹ + (q - q⁻¹) * (vectorTwist ε N q)⁻¹ ^ 2)) := by
  rw [vectorFramedInvariant_two]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one, cond_true]
  rw [vectorBraiding_cube ε N q hq hz h]
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, add_mul, sub_mul,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
  rw [sum_vectorBraiding_mul_mul ε N q hq hz h, sum_vectorCupCap_mul_mul ε N q hq hz h,
    sum_one_mul ε N q hq hz h]
  ring

/-- The braiding of the vector representation multiplies the invariant vector
`∑_x γ_x • e_{x'} ⊗ e_x` of the tensor square by the inverse of the twist parameter. -/
theorem sum_vectorBraiding_mul_vectorWeight (hq : q ≠ 0) (hz : q ^ 2 - 1 ≠ 0)
    (h : ε = 1 ∨ 2 ∣ N) (c d : Fin N) :
    ∑ x, vectorBraiding ε N q (c, d) (Fin.rev x, x) * vectorWeight ε N q x =
      (vectorTwist ε N q)⁻¹ * (if c = Fin.rev d then vectorWeight ε N q d else 0) := by
  obtain ⟨D, hD⟩ := BMW.exists_isVector ε N q hq hz h
  have h1 := D.twist_cup c d
  simp only [hD.X_eq, hD.C_eq, hD.a_eq', smul_eq_mul, mul_ite, mul_zero] at h1
  rw [mul_ite, mul_zero, ← h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (Fin.rev x)]
  · rw [if_pos rfl]
  · intro b _ hb
    rw [if_neg hb]
  · intro hx
    exact absurd (Finset.mem_univ _) hx

end YangBaxter
