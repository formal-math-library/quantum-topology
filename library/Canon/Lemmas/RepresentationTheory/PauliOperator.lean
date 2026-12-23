import Canon.Lemmas.RepresentationTheory.PauliOperators
import Mathlib.Analysis.Complex.Circle
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Operators with the relations of the Pauli matrices

Two involutions of a nonzero complex vector space that anticommute and leave no subspace other
than `0` and the whole space stable are, in a suitable basis, the Pauli matrices `X` and `Z`.
An involution that leaves no such subspace stable is `1` or `-1` on a line.
-/

namespace PauliRep

/-- The sign `(-1) ^ (a₂ * b₁)` for `a = (a₁, a₂)` and `b = (b₁, b₂)` in `(ℤ/2)²`, as a point of
the unit circle. -/
noncomputable def circleCocycle
    (p : Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2 × ZMod 2)) : Circle :=
  if p.1.toAdd.2 = 1 ∧ p.2.toAdd.1 = 1 then -1 else 1

/-- The sign on the unit circle is the sign `PauliRep.cocycle`. -/
theorem coe_circleCocycle (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    (circleCocycle (a, b) : ℂ) = (cocycle a b : ℂ) := by
  unfold circleCocycle cocycle
  split_ifs <;> simp

/-- The operator of the Pauli matrix `X ^ a₁ * Z ^ a₂` on `ℂ²`, as an endomorphism. -/
noncomputable def endOp (a : Multiplicative (ZMod 2 × ZMod 2)) : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLinAlgEquiv' (matrix a)

/-- The endomorphism `endOp a` is the invertible operator `op a`. -/
theorem endOp_eq_op (a : Multiplicative (ZMod 2 × ZMod 2)) :
    endOp a = (op a : (Fin 2 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ)) :=
  rfl

/-- The operator of `a` multiplies a vector by the matrix of `a`. -/
theorem endOp_apply (a : Multiplicative (ZMod 2 × ZMod 2)) (v : Fin 2 → ℂ) :
    endOp a v = (matrix a).mulVec v :=
  rfl

/-- The operator of the unit element is the identity. -/
theorem endOp_one : endOp 1 = 1 := by
  unfold endOp
  rw [matrix_one, map_one]

/-- The operators multiply up to the sign: `endOp a * endOp b = c (a, b) • endOp (a * b)`. -/
theorem endOp_mul (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    endOp a * endOp b = (circleCocycle (a, b) : ℂ) • endOp (a * b) := by
  unfold endOp
  rw [← map_mul, matrix_mul, map_smul, coe_circleCocycle]

/-- Every Pauli operator is invertible. -/
theorem isUnit_endOp (a : Multiplicative (ZMod 2 × ZMod 2)) : IsUnit (endOp a) := by
  have h := endOp_mul a a
  rw [mul_self, endOp_one] at h
  have hc : (circleCocycle (a, a) : ℂ) ≠ 0 := Circle.coe_ne_zero _
  refine IsUnit.of_mul_eq_one ((circleCocycle (a, a) : ℂ)⁻¹ • endOp a) ?_
  rw [mul_smul_comm, h, smul_smul, inv_mul_cancel₀ hc, one_smul]

/-- A subspace of `ℂ²` that the Pauli matrices map into itself is mapped into itself by every
matrix. -/
theorem mulVec_mem_of_forall_matrix {W : Submodule ℂ (Fin 2 → ℂ)}
    (hW : ∀ a, ∀ w ∈ W, (matrix a).mulVec w ∈ W) (M : Matrix (Fin 2) (Fin 2) ℂ)
    {w : Fin 2 → ℂ} (hw : w ∈ W) : M.mulVec w ∈ W := by
  rw [eq_smul_add M]
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec]
  exact W.add_mem (W.add_mem (W.add_mem (W.smul_mem _ (hW _ w hw)) (W.smul_mem _ (hW _ w hw)))
    (W.smul_mem _ (hW _ w hw))) (W.smul_mem _ (hW _ w hw))

/-- A subspace of `ℂ²` that the Pauli operators map into itself is `0` or `ℂ²`. -/
theorem eq_bot_or_eq_top_of_le_comap_endOp (W : Submodule ℂ (Fin 2 → ℂ))
    (hW : ∀ a, W ≤ W.comap (endOp a)) : W = ⊥ ∨ W = ⊤ := by
  by_cases hbot : W = ⊥
  · exact Or.inl hbot
  refine Or.inr (eq_top_iff.2 fun v _ => ?_)
  obtain ⟨w, hw, hw0⟩ := (Submodule.ne_bot_iff W).1 hbot
  obtain ⟨k, hk⟩ := Function.ne_iff.1 hw0
  have hk' : w k ≠ 0 := hk
  have key := mulVec_mem_of_forall_matrix (W := W) (fun a w hw => hW a hw)
    (Matrix.vecMulVec v (Pi.single k (w k)⁻¹)) hw
  have : (Matrix.vecMulVec v (Pi.single k (w k)⁻¹)).mulVec w = v := by
    rw [Matrix.vecMulVec_mulVec, op_smul_eq_smul]
    simp [hk']
  rwa [this] at key

/-- Two anticommuting involutions `X` and `Z` of a nonzero complex vector space, with no
subspace other than `0` and the whole space stable under both, are carried to the Pauli
operators of `(1, 0)` and `(0, 1)` by an isomorphism with `ℂ²`. -/
theorem exists_linearEquiv_of_anticommute {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (X Z : Module.End ℂ V) (hxx : X * X = 1) (hzz : Z * Z = 1) (hzx : Z * X = -(X * Z))
    (hirr : ∀ W : Submodule ℂ V, W ≤ W.comap X → W ≤ W.comap Z → W = ⊥ ∨ W = ⊤) :
    ∃ e : (Fin 2 → ℂ) ≃ₗ[ℂ] V,
      e.toLinearMap ∘ₗ endOp (Multiplicative.ofAdd (1, 0)) = X ∘ₗ e.toLinearMap ∧
        e.toLinearMap ∘ₗ endOp (Multiplicative.ofAdd (0, 1)) = Z ∘ₗ e.toLinearMap := by
  have hxx' : ∀ v, X (X v) = v := fun v => by
    rw [← Module.End.mul_apply, hxx, Module.End.one_apply]
  have hzz' : ∀ v, Z (Z v) = v := fun v => by
    rw [← Module.End.mul_apply, hzz, Module.End.one_apply]
  have hzx' : ∀ v, Z (X v) = -X (Z v) := fun v => by
    rw [← Module.End.mul_apply, hzx, LinearMap.neg_apply, Module.End.mul_apply]
  -- a nonzero vector fixed by `Z`
  obtain ⟨u, hu0, hu⟩ : ∃ u : V, u ≠ 0 ∧ Z u = u := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    by_cases h : v + Z v = 0
    · refine ⟨X v, fun h0 => hv ?_, ?_⟩
      · rw [← hxx' v, h0, map_zero]
      · rw [hzx', eq_neg_of_add_eq_zero_right h, map_neg, neg_neg]
    · exact ⟨v + Z v, h, by rw [map_add, hzz', add_comm]⟩
  have hxu : Z (X u) = -X u := by rw [hzx', hu]
  have hxu0 : X u ≠ 0 := fun h0 => hu0 (by rw [← hxx' u, h0, map_zero])
  let e : (Fin 2 → ℂ) →ₗ[ℂ] V :=
    (LinearMap.proj 0).smulRight u + (LinearMap.proj 1).smulRight (X u)
  have he : ∀ a : Fin 2 → ℂ, e a = a 0 • u + a 1 • X u := fun a => rfl
  have hcx : e ∘ₗ endOp (Multiplicative.ofAdd (1, 0)) = X ∘ₗ e := by
    refine LinearMap.ext fun a => ?_
    show e ((matrix (Multiplicative.ofAdd (1, 0))).mulVec a) = X (e a)
    rw [matrix_one_zero, he, he, map_add, map_smul, map_smul, hxx']
    simp [Matrix.mulVec, dotProduct, add_comm]
  have hcz : e ∘ₗ endOp (Multiplicative.ofAdd (0, 1)) = Z ∘ₗ e := by
    refine LinearMap.ext fun a => ?_
    show e ((matrix (Multiplicative.ofAdd (0, 1))).mulVec a) = Z (e a)
    rw [matrix_zero_one, he, he, map_add, map_smul, map_smul, hu, hxu]
    simp [Matrix.mulVec, dotProduct]
  have hinj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro a ha
    rw [he] at ha
    have ha' := congrArg Z ha
    rw [map_add, map_smul, map_smul, hu, hxu, map_zero, smul_neg] at ha'
    have h0 : (2 * a 0) • u = 0 := by
      have := congrArg₂ (· + ·) ha ha'
      simp only [add_zero] at this
      rw [← this]
      module
    have h1 : (2 * a 1) • X u = 0 := by
      have := congrArg₂ (· - ·) ha ha'
      simp only [sub_zero] at this
      rw [← this]
      module
    have a0 : a 0 = 0 := by
      rcases smul_eq_zero.1 h0 with h | h
      · simpa using h
      · exact absurd h hu0
    have a1 : a 1 = 0 := by
      rcases smul_eq_zero.1 h1 with h | h
      · simpa using h
      · exact absurd h hxu0
    funext i
    fin_cases i
    · exact a0
    · exact a1
  have hsurj : Function.Surjective e := by
    rw [← LinearMap.range_eq_top]
    refine (hirr (LinearMap.range e) ?_ ?_).resolve_left ?_
    · rintro _ ⟨a, rfl⟩
      exact ⟨endOp (Multiplicative.ofAdd (1, 0)) a,
        congrArg (fun f : (Fin 2 → ℂ) →ₗ[ℂ] V => f a) hcx⟩
    · rintro _ ⟨a, rfl⟩
      exact ⟨endOp (Multiplicative.ofAdd (0, 1)) a,
        congrArg (fun f : (Fin 2 → ℂ) →ₗ[ℂ] V => f a) hcz⟩
    · intro hbot
      have : u ∈ LinearMap.range e := ⟨![1, 0], by rw [he]; simp⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hu0 this
  exact ⟨LinearEquiv.ofBijective e ⟨hinj, hsurj⟩, hcx, hcz⟩

/-- An involution `s` of a nonzero complex vector space with no stable subspace other than `0`
and the whole space is the scalar `1` or `-1` on a line. -/
theorem exists_linearEquiv_of_involution {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (s : Module.End ℂ V) (hss : s * s = 1)
    (hirr : ∀ W : Submodule ℂ V, W ≤ W.comap s → W = ⊥ ∨ W = ⊤) :
    ∃ t : ℂ, (t = 1 ∨ t = -1) ∧ ∃ e : ℂ ≃ₗ[ℂ] V, ∀ z, e (t * z) = s (e z) := by
  have hss' : ∀ v, s (s v) = v := fun v => by
    rw [← Module.End.mul_apply, hss, Module.End.one_apply]
  obtain ⟨u, t, hu0, ht, hu⟩ : ∃ (u : V) (t : ℂ), u ≠ 0 ∧ (t = 1 ∨ t = -1) ∧ s u = t • u := by
    obtain ⟨v, hv⟩ := exists_ne (0 : V)
    by_cases h : v + s v = 0
    · exact ⟨v, -1, hv, Or.inr rfl, by rw [eq_neg_of_add_eq_zero_right h, neg_one_smul]⟩
    · exact ⟨v + s v, 1, h, Or.inl rfl, by rw [map_add, hss', add_comm, one_smul]⟩
  let e : ℂ →ₗ[ℂ] V := LinearMap.toSpanSingleton ℂ V u
  have he : ∀ z : ℂ, e z = z • u := fun z => rfl
  have hcomm : ∀ z, e (t * z) = s (e z) := fun z => by
    rw [he, he, map_smul, hu, smul_smul, mul_comm]
  have hinj : Function.Injective e := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    rw [he] at hz
    exact (smul_eq_zero.1 hz).resolve_right hu0
  have hsurj : Function.Surjective e := by
    rw [← LinearMap.range_eq_top]
    refine (hirr (LinearMap.range e) ?_).resolve_left ?_
    · rintro _ ⟨z, rfl⟩
      exact ⟨t * z, hcomm z⟩
    · intro hbot
      have : u ∈ LinearMap.range e := ⟨1, by rw [he, one_smul]⟩
      rw [hbot, Submodule.mem_bot] at this
      exact hu0 this
  exact ⟨t, ht, LinearEquiv.ofBijective e ⟨hinj, hsurj⟩, hcomm⟩

/-- The matrix `Z ^ a₁ * X ^ a₂` for `a = (a₁, a₂)` in `(ℤ/2)²`. -/
def matrixZX (a : Multiplicative (ZMod 2 × ZMod 2)) : Matrix (Fin 2) (Fin 2) ℂ :=
  (if a.toAdd.1 = 1 then !![1, 0; 0, -1] else 1) * (if a.toAdd.2 = 1 then !![0, 1; 1, 0] else 1)

/-- The operator of the matrix `Z ^ a₁ * X ^ a₂` on `ℂ²`. -/
noncomputable def endOpZX (a : Multiplicative (ZMod 2 × ZMod 2)) : Module.End ℂ (Fin 2 → ℂ) :=
  Matrix.toLinAlgEquiv' (matrixZX a)

/-- The Hadamard matrix. -/
def hadamard : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 1; 1, -1]

/-- Half the Hadamard matrix is a right inverse of the Hadamard matrix. -/
theorem hadamard_mul_hadamard : hadamard * ((2 : ℂ)⁻¹ • hadamard) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, Matrix.mul_apply] <;> norm_num

/-- Half the Hadamard matrix is a left inverse of the Hadamard matrix. -/
theorem smul_hadamard_mul_hadamard : ((2 : ℂ)⁻¹ • hadamard) * hadamard = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hadamard, Matrix.mul_apply] <;> norm_num

/-- The Hadamard matrix carries `X ^ a₁ * Z ^ a₂` to `Z ^ a₁ * X ^ a₂`. -/
theorem hadamard_mul_matrix (a : Multiplicative (ZMod 2 × ZMod 2)) :
    hadamard * matrix a = matrixZX a * hadamard := by
  revert a
  rw [forall_iff]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [matrix_zero_zero, matrix_one_zero, matrix_zero_one, matrix_one_one] <;>
    ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [hadamard, matrixZX, Matrix.mul_apply, Matrix.one_apply]

/-- The Hadamard matrix as a linear isomorphism of `ℂ²`. -/
noncomputable def hadamardEquiv : (Fin 2 → ℂ) ≃ₗ[ℂ] (Fin 2 → ℂ) :=
  LinearEquiv.ofLinearMap (Matrix.toLin' hadamard) (Matrix.toLin' ((2 : ℂ)⁻¹ • hadamard))
    (by rw [← Matrix.toLin'_mul, hadamard_mul_hadamard, Matrix.toLin'_one])
    (by rw [← Matrix.toLin'_mul, smul_hadamard_mul_hadamard, Matrix.toLin'_one])

/-- The Hadamard isomorphism carries the operator of `X ^ a₁ * Z ^ a₂` to that of
`Z ^ a₁ * X ^ a₂`. -/
theorem hadamardEquiv_comp_endOp (a : Multiplicative (ZMod 2 × ZMod 2)) :
    hadamardEquiv.toLinearMap ∘ₗ endOp a = endOpZX a ∘ₗ hadamardEquiv.toLinearMap := by
  show Matrix.toLin' hadamard ∘ₗ Matrix.toLin' (matrix a) =
    Matrix.toLin' (matrixZX a) ∘ₗ Matrix.toLin' hadamard
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hadamard_mul_matrix]

/-- The sign at a pair is `(-1) ^ (a₂ * b₁)`, with `a₂` and `b₁` read in `{0, 1}`. -/
theorem circleCocycle_apply (a b : Multiplicative (ZMod 2 × ZMod 2)) :
    circleCocycle (a, b) = (-1) ^ (a.toAdd.2.val * b.toAdd.1.val) := by
  have h0 : (0 : ZMod 2).val = 0 := rfl
  have h1 : (1 : ZMod 2).val = 1 := rfl
  revert a b
  simp only [forall_iff]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    simp [circleCocycle, h0, h1]

/-- The operator `endOp a` is that of the matrix `X ^ a₁ * Z ^ a₂`, with the exponents read in
`{0, 1}`. -/
theorem endOp_eq_toLin'_pow (a : Multiplicative (ZMod 2 × ZMod 2)) :
    endOp a = Matrix.toLin' ((!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ a.toAdd.1.val *
      !![1, 0; 0, -1] ^ a.toAdd.2.val) := by
  have h : (!![0, 1; 1, 0] : Matrix (Fin 2) (Fin 2) ℂ) ^ a.toAdd.1.val *
      !![1, 0; 0, -1] ^ a.toAdd.2.val = matrix a := by
    have h0 : (0 : ZMod 2).val = 0 := rfl
    have h1 : (1 : ZMod 2).val = 1 := rfl
    revert a
    rw [forall_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matrix, h0, h1]
  rw [h]
  rfl

/-- The operator `endOpZX a` is that of the matrix `Z ^ a₁ * X ^ a₂`, with the exponents read in
`{0, 1}`. -/
theorem endOpZX_eq_toLin'_pow (a : Multiplicative (ZMod 2 × ZMod 2)) :
    endOpZX a = Matrix.toLin' ((!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ^ a.toAdd.1.val *
      !![0, 1; 1, 0] ^ a.toAdd.2.val) := by
  have h : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℂ) ^ a.toAdd.1.val *
      !![0, 1; 1, 0] ^ a.toAdd.2.val = matrixZX a := by
    have h0 : (0 : ZMod 2).val = 0 := rfl
    have h1 : (1 : ZMod 2).val = 1 := rfl
    revert a
    rw [forall_iff]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [matrixZX, h0, h1]
  rw [h]
  rfl

/-- The Hadamard isomorphism is the operator of the matrix `!![1, 1; 1, -1]`. -/
theorem hadamardEquiv_toLinearMap :
    hadamardEquiv.toLinearMap = Matrix.toLin' (!![1, 1; 1, -1] : Matrix (Fin 2) (Fin 2) ℂ) :=
  rfl

end PauliRep

/-- The operators on `ℂ` by which `-1` in `ℤˣ` acts as the scalar `t`, and `1` as the identity. -/
noncomputable def Int.unitsSignOp (t : ℂ) (g : ℤˣ) : Module.End ℂ ℂ :=
  if g = 1 then 1 else t • 1

/-- The unit `1` acts as the identity. -/
theorem Int.unitsSignOp_one (t : ℂ) : Int.unitsSignOp t 1 = 1 :=
  if_pos rfl

/-- The unit `-1` acts as the scalar `t`. -/
theorem Int.unitsSignOp_neg_one (t : ℂ) : Int.unitsSignOp t (-1) = t • 1 :=
  if_neg (by decide)

/-- For `t * t = 1` the operators are invertible. -/
theorem Int.isUnit_unitsSignOp {t : ℂ} (ht : t * t = 1) (g : ℤˣ) :
    IsUnit (Int.unitsSignOp t g) := by
  unfold Int.unitsSignOp
  split_ifs
  · exact isUnit_one
  · exact IsUnit.of_mul_eq_one (t • 1) (by rw [smul_mul_smul_comm, ht, one_smul, one_mul])

/-- For `t * t = 1` the operators form a representation of `ℤˣ`. -/
theorem Int.unitsSignOp_mul {t : ℂ} (ht : t * t = 1) (g h : ℤˣ) :
    Int.unitsSignOp t g * Int.unitsSignOp t h = Int.unitsSignOp t (g * h) := by
  rcases Int.units_eq_one_or g with rfl | rfl <;> rcases Int.units_eq_one_or h with rfl | rfl <;>
    simp [Int.unitsSignOp_one, Int.unitsSignOp_neg_one, smul_smul, ht]
