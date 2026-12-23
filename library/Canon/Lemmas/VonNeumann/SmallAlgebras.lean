import Canon.Lemmas.VonNeumann.NormalMap
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Operators on the plane

Small von Neumann algebras used as examples: all operators on `ℂ²`, with the transposition, and
the diagonal ones, with the exchange of the two entries.

## Main definitions

* `VonNeumannAlgebra.Plane.transpose`: the transpose of an operator on `ℂ²`.
* `VonNeumannAlgebra.Plane.diag`: the algebra of diagonal operators on `ℂ²`.

## Main results

* `VonNeumannAlgebra.isNormalMap_of_finiteDimensional`: contractive linear maps out of algebras on
  finite-dimensional spaces are normal.
-/

universe u

open Filter Topology

noncomputable section

namespace VonNeumannAlgebra

section Normal

variable {H K : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- A contractive linear map out of an algebra on a finite-dimensional space is normal. -/
theorem isNormalMap_of_finiteDimensional [FiniteDimensional ℂ H] {M : VonNeumannAlgebra H}
    (f : M.toStarSubalgebra →ₗ[ℂ] (K →L[ℂ] K))
    (hf : ∀ x, ‖f x‖ ≤ ‖(x : H →L[ℂ] H)‖) : IsNormalMap fun x => f x := by
  refine ⟨hf, fun x _ => ?_⟩
  let p : M.toStarSubalgebra →ₗ[ℂ] (H →WOT[ℂ] H) :=
    { toFun := fun y => toWOT y
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let q : M.toStarSubalgebra →ₗ[ℂ] (K →WOT[ℂ] K) :=
    { toFun := fun y => ContinuousLinearMapWOT.ofCLM (f y)
      map_add' := fun a b => by rw [map_add]; rfl
      map_smul' := fun c a => by rw [map_smul]; rfl }
  have hp : Function.Injective p := fun a b h =>
    Subtype.ext (congrArg ContinuousLinearMapWOT.toCLM h)
  obtain ⟨g, hg⟩ := p.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hp)
  have hfin : FiniteDimensional ℂ (H →WOT[ℂ] H) := Module.Finite.of_surjective
    ({ toFun := ContinuousLinearMapWOT.ofCLM, map_add' := fun _ _ => rfl,
       map_smul' := fun _ _ => rfl } : (H →L[ℂ] H) →ₗ[ℂ] (H →WOT[ℂ] H))
    fun a => ⟨ContinuousLinearMapWOT.toCLM a, rfl⟩
  have hc := (q.comp g).continuous_of_finiteDimensional
  have hq : ∀ y, q.comp g (p y) = q y := fun y => congrArg q (LinearMap.congr_fun hg y)
  have h := (hc.tendsto (p x)).comp (tendsto_comap (f := p))
  rw [hq x] at h
  exact ((h.congr fun y => hq y).mono_left inf_le_left)

end Normal

namespace Plane

/-- The Hilbert space `ℂ²`. -/
abbrev Space : Type := EuclideanSpace ℂ (Fin 2)

/-- Matrices as operators. -/
abbrev op : Matrix (Fin 2) (Fin 2) ℂ ≃⋆ₐ[ℂ] (Space →L[ℂ] Space) :=
  Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)

/-- The matrix of an operator. -/
def mat (x : Space →L[ℂ] Space) : Matrix (Fin 2) (Fin 2) ℂ := op.symm x

@[simp] theorem mat_op (a : Matrix (Fin 2) (Fin 2) ℂ) : mat (op a) = a := op.symm_apply_apply a

@[simp] theorem op_mat (x : Space →L[ℂ] Space) : op (mat x) = x := op.apply_symm_apply x

theorem mat_injective : Function.Injective mat := op.symm.injective

@[simp] theorem mat_one : mat 1 = 1 := map_one op.symm

@[simp] theorem mat_zero : mat 0 = 0 := map_zero op.symm

theorem mat_mul (x y : Space →L[ℂ] Space) : mat (x * y) = mat x * mat y := map_mul op.symm x y

theorem mat_add (x y : Space →L[ℂ] Space) : mat (x + y) = mat x + mat y := map_add op.symm x y

theorem mat_smul (c : ℂ) (x : Space →L[ℂ] Space) : mat (c • x) = c • mat x := map_smul op.symm c x

theorem mat_star (x : Space →L[ℂ] Space) : mat (star x) = (mat x).conjTranspose :=
  map_star op.symm x

/-- Transposition, a homomorphism to the opposite algebra. -/
def transposeOp : (Space →L[ℂ] Space) →⋆ₐ[ℂ] (Space →L[ℂ] Space)ᵐᵒᵖ where
  toFun x := MulOpposite.op (op (mat x).transpose)
  map_one' := by simp
  map_mul' x y := by simp [mat_mul, Matrix.transpose_mul, ← MulOpposite.op_mul]
  map_zero' := by simp
  map_add' x y := by simp [mat_add, Matrix.transpose_add]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, mat_smul, Matrix.transpose_smul]
  map_star' x := by
    rw [← MulOpposite.op_star, ← map_star]
    refine congrArg (fun a => MulOpposite.op (op a)) ?_
    rw [mat_star]
    rfl

/-- The transpose of an operator on `ℂ²`. -/
def transpose : (Space →L[ℂ] Space) →ₗ[ℂ] (Space →L[ℂ] Space) where
  toFun x := (transposeOp x).unop
  map_add' x y := by rw [map_add, MulOpposite.unop_add]
  map_smul' c x := by rw [map_smul, MulOpposite.unop_smul]; rfl

/-- Transposition does not increase the norm. -/
theorem norm_transpose_le (x : Space →L[ℂ] Space) : ‖transpose x‖ ≤ ‖x‖ :=
  (MulOpposite.norm_unop (transposeOp x)).trans_le (NonUnitalStarAlgHom.norm_apply_le transposeOp x)

/-- The transpose of a product. -/
theorem transpose_mul (x y : Space →L[ℂ] Space) :
    transpose (x * y) = transpose y * transpose x := by
  show (transposeOp (x * y)).unop = _
  rw [map_mul, MulOpposite.unop_mul]
  rfl

/-- The transpose of the unit. -/
theorem transpose_one : transpose 1 = 1 := by
  show (transposeOp 1).unop = _
  rw [map_one, MulOpposite.unop_one]

/-- The transpose of an adjoint. -/
theorem transpose_star (x : Space →L[ℂ] Space) : transpose (star x) = star (transpose x) := by
  show (transposeOp (star x)).unop = _
  rw [map_star, MulOpposite.unop_star]
  rfl

/-- Transposition is an involution. -/
theorem transpose_transpose (x : Space →L[ℂ] Space) : transpose (transpose x) = x := by
  show op (mat (op (mat x).transpose)).transpose = x
  simp

/-- The projection onto the first axis. -/
def first : Space →L[ℂ] Space := op (Matrix.diagonal ![1, 0])

/-- The operator that sends the second axis to the first. -/
def lift : Space →L[ℂ] Space := op !![0, 1; 0, 0]

/-- These two operators do not commute. -/
theorem first_mul_lift_ne : first * lift ≠ lift * first := by
  intro h
  have h' := congrFun (congrFun (congrArg mat h) 0) 1
  simp [first, lift, mat_mul, Matrix.mul_apply, Matrix.diagonal] at h'

/-- The diagonal operators. -/
def diag : VonNeumannAlgebra Space := ofCommutant {first}

/-- An operator is diagonal when its matrix is. -/
theorem mem_diag_iff {x : Space →L[ℂ] Space} :
    x ∈ diag ↔ mat x 0 1 = 0 ∧ mat x 1 0 = 0 := by
  have hs : star first = first := by
    rw [first, ← map_star, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 2
    ext i
    fin_cases i <;> simp
  rw [diag, mem_ofCommutant]
  simp only [Set.mem_singleton_iff, forall_eq, hs, and_self]
  rw [← mat_injective.eq_iff, mat_mul, mat_mul,
    show mat first = Matrix.diagonal ![1, 0] by simp [first], ← Matrix.ext_iff]
  simp [Fin.forall_fin_two, Matrix.mul_apply, Matrix.diagonal]
  tauto

/-- The projection onto the first axis is diagonal. -/
theorem first_mem_diag : first ∈ diag := mem_diag_iff.2 (by simp [first])

/-- The matrix that exchanges the axes. -/
def swapMatrix : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- The exchange of the axes as an automorphism of all operators. -/
def swap : (Space →L[ℂ] Space) →⋆ₐ[ℂ] (Space →L[ℂ] Space) where
  toFun x := op ((mat x).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1))
  map_one' := by simp
  map_mul' x y := by simp [← map_mul, mat_mul, Matrix.submatrix_mul_equiv]
  map_zero' := by simp
  map_add' x y := by simp [← map_add, mat_add, Matrix.submatrix_add]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, mat_smul, Matrix.submatrix_smul]
  map_star' x := by
    rw [mat_star, ← Matrix.conjTranspose_submatrix, ← map_star]
    rfl

/-- The matrix of an exchanged operator. -/
theorem mat_swap (x : Space →L[ℂ] Space) (i j : Fin 2) :
    mat (swap x) i j = mat x (Equiv.swap 0 1 i) (Equiv.swap 0 1 j) := by
  show mat (op _) i j = _
  simp

/-- Exchanging twice changes nothing. -/
theorem swap_swap (x : Space →L[ℂ] Space) : swap (swap x) = x := by
  refine mat_injective (Matrix.ext fun i j => ?_)
  rw [mat_swap, mat_swap, Equiv.swap_apply_self, Equiv.swap_apply_self]

/-- The exchange keeps the diagonal operators. -/
theorem swap_mem_diag {x : Space →L[ℂ] Space} (hx : x ∈ diag) : swap x ∈ diag := by
  rw [mem_diag_iff] at hx ⊢
  simp [mat_swap, hx.1, hx.2]

/-- The exchange does not fix the projection onto the first axis. -/
theorem swap_first_ne : swap first ≠ first := fun h => by
  have := congrArg (fun a => mat a 0 0) h
  simp [mat_swap, first] at this

/-- An entry on the diagonal, a character of the diagonal operators. -/
def entry (i : Fin 2) : diag.toStarSubalgebra →⋆ₐ[ℂ] ℂ where
  toFun x := mat (x : Space →L[ℂ] Space) i i
  map_one' := by simp
  map_mul' x y := by
    have hx := mem_diag_iff.1 x.2
    fin_cases i <;> simp [mat_mul, Matrix.mul_apply, hx.1, hx.2]
  map_zero' := by simp
  map_add' x y := by simp [mat_add]
  commutes' c := by simp [Algebra.algebraMap_eq_smul_one, mat_smul]
  map_star' x := by simp [mat_star]

/-- A diagonal operator is given by its two entries, and every pair of numbers occurs. -/
theorem bijective_entry :
    Function.Bijective fun (x : diag.toStarSubalgebra) (i : Fin 2) => entry i x := by
  refine ⟨fun x y h => ?_, fun c => ?_⟩
  · refine Subtype.ext (mat_injective (Matrix.ext fun i j => ?_))
    have hx := mem_diag_iff.1 x.2
    have hy := mem_diag_iff.1 y.2
    fin_cases i <;> fin_cases j
    · exact congrFun h 0
    · exact hx.1.trans hy.1.symm
    · exact hx.2.trans hy.2.symm
    · exact congrFun h 1
  · exact ⟨⟨op (Matrix.diagonal c), mem_diag_iff.2 (by simp)⟩,
      funext fun i => by simp [entry]⟩

/-- The diagonal operators commute. -/
theorem diag_mul_comm (x y : diag.toStarSubalgebra) : x * y = y * x :=
  bijective_entry.1 (funext fun i => by simp only [map_mul, mul_comm])

/-- The exchange of entries that a bit prescribes. -/
def power : Bool → (Space →L[ℂ] Space) →⋆ₐ[ℂ] (Space →L[ℂ] Space)
  | false => StarAlgHom.id ℂ _
  | true => swap

/-- Two exchanges compose. -/
theorem power_power : ∀ (a b : Bool) (x : Space →L[ℂ] Space),
    power a (power b x) = power (xor a b) x
  | false, false, _ => rfl
  | false, true, _ => rfl
  | true, false, _ => rfl
  | true, true, x => swap_swap x

/-- It keeps the diagonal operators. -/
theorem power_mem : ∀ (b : Bool) {x : Space →L[ℂ] Space}, x ∈ diag → power b x ∈ diag
  | false, _, h => h
  | true, _, h => swap_mem_diag h

/-- The same map on the diagonal operators. -/
def diagPower (b : Bool) : diag.toStarSubalgebra →ₗ[ℂ] diag.toStarSubalgebra where
  toFun x := ⟨power b x.1, power_mem _ x.2⟩
  map_add' x y := Subtype.ext (map_add (power b) x.1 y.1)
  map_smul' r x := Subtype.ext (map_smul (power b) r x.1)

/-- It fixes the unit. -/
theorem diagPower_one (b : Bool) : diagPower b 1 = 1 := Subtype.ext (map_one (power b))

/-- It commutes with adjoints. -/
theorem diagPower_star (b : Bool) (x : diag.toStarSubalgebra) :
    diagPower b (star x) = star (diagPower b x) :=
  Subtype.ext (map_star (power b) x.1)

/-- It is multiplicative. -/
theorem diagPower_mul (b : Bool) (x y : diag.toStarSubalgebra) :
    diagPower b (x * y) = diagPower b x * diagPower b y :=
  Subtype.ext (map_mul (power b) x.1 y.1)

/-- Two exchanges of diagonal operators compose. -/
theorem diagPower_diagPower (a b : Bool) (x : diag.toStarSubalgebra) :
    diagPower a (diagPower b x) = diagPower (xor a b) x :=
  Subtype.ext (power_power a b x.1)

/-- It is injective. -/
theorem diagPower_injective (b : Bool) : Function.Injective (diagPower b) := fun x y h => by
  have h' := congrArg (diagPower b) h
  rw [diagPower_diagPower, diagPower_diagPower, Bool.xor_self] at h'
  exact h'

/-- It is normal. -/
theorem isNormalMap_diagPower (b : Bool) :
    IsNormalMap fun x => (diagPower b x : Space →L[ℂ] Space) :=
  isNormalMap_of_finiteDimensional
    (diag.toStarSubalgebra.subtype.toAlgHom.toLinearMap.comp (diagPower b))
    fun x => NonUnitalStarAlgHom.norm_apply_le (power b) x.1

end Plane

end VonNeumannAlgebra

end
