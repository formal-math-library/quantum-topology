/-
Rotations of the plane of two orthonormal vectors, as matrices.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Topology.Instances.Matrix

/-!
# Rotations and reflections in coordinates

For orthonormal vectors `u`, `v` of `ℝⁿ` the matrix `Matrix.rotationIn u v θ` rotates the plane of
`u` and `v` by the angle `θ`, from `u` towards `v`, and fixes its orthogonal complement; for a
unit vector `u` the matrix `Matrix.reflectionIn u` is the reflection in the hyperplane orthogonal
to `u`.
-/

noncomputable section

namespace Matrix

variable {n : ℕ} {u v : Fin n → ℝ}

/-- A pair of orthonormal vectors. -/
structure IsOrthoPair (u v : Fin n → ℝ) : Prop where
  left : u ⬝ᵥ u = 1
  right : v ⬝ᵥ v = 1
  inner : u ⬝ᵥ v = 0

/-- Interchanging the vectors of an orthonormal pair. -/
theorem IsOrthoPair.swap (h : IsOrthoPair u v) : IsOrthoPair v u :=
  ⟨h.right, h.left, by rw [dotProduct_comm]; exact h.inner⟩

/-- Negating the second vector of an orthonormal pair. -/
theorem IsOrthoPair.neg_right (h : IsOrthoPair u v) : IsOrthoPair u (-v) :=
  ⟨h.left, by simp [h.right], by simp [h.inner]⟩

/-- Negating the first vector of an orthonormal pair. -/
theorem IsOrthoPair.neg_left (h : IsOrthoPair u v) : IsOrthoPair (-u) v :=
  ⟨by simp [h.left], h.right, by simp [h.inner]⟩

theorem IsOrthoPair.inner' (h : IsOrthoPair u v) : v ⬝ᵥ u = 0 := h.swap.inner

/-- The orthonormal pair obtained by turning a pair in its plane. -/
theorem IsOrthoPair.turn (h : IsOrthoPair u v) (φ : ℝ) :
    IsOrthoPair (Real.cos φ • u + Real.sin φ • v) (-Real.sin φ • u + Real.cos φ • v) := by
  constructor <;>
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul,
      h.left, h.right, h.inner, h.inner']
  · linear_combination Real.cos_sq_add_sin_sq φ
  · linear_combination Real.cos_sq_add_sin_sq φ
  · ring

/-- An orthogonal matrix preserves dot products. -/
theorem dotProduct_mulVec_of_mem_orthogonalGroup {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ orthogonalGroup (Fin n) ℝ) (x y : Fin n → ℝ) : (A *ᵥ x) ⬝ᵥ (A *ᵥ y) = x ⬝ᵥ y := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    (mem_orthogonalGroup_iff' (Fin n) ℝ).1 hA, one_mulVec]

/-- An orthogonal matrix carries orthonormal pairs to orthonormal pairs. -/
theorem IsOrthoPair.mulVec (h : IsOrthoPair u v) {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A ∈ orthogonalGroup (Fin n) ℝ) : IsOrthoPair (A *ᵥ u) (A *ᵥ v) := by
  constructor <;> rw [dotProduct_mulVec_of_mem_orthogonalGroup hA]
  exacts [h.left, h.right, h.inner]

/-- The sum of the projections on two vectors. -/
def planeProjection (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec u u + vecMulVec v v

/-- The infinitesimal rotation from `u` towards `v`. -/
def planeTangent (u v : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  vecMulVec v u - vecMulVec u v

/-- The rotation by the angle `θ` from `u` towards `v`. -/
def rotationIn (u v : Fin n → ℝ) (θ : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  1 + (Real.cos θ - 1) • planeProjection u v + Real.sin θ • planeTangent u v

theorem planeTangent_neg_right (u v : Fin n → ℝ) : planeTangent u (-v) = -planeTangent u v := by
  simp [planeTangent, neg_vecMulVec, vecMulVec_neg, sub_eq_add_neg, add_comm]

theorem planeProjection_neg_right (u v : Fin n → ℝ) :
    planeProjection u (-v) = planeProjection u v := by
  simp [planeProjection, neg_vecMulVec, vecMulVec_neg]

theorem rotationIn_zero (u v : Fin n → ℝ) : rotationIn u v 0 = 1 := by simp [rotationIn]

theorem rotationIn_two_pi (u v : Fin n → ℝ) : rotationIn u v (2 * Real.pi) = 1 := by
  simp [rotationIn]

/-- Turning towards the opposite vector is turning by the opposite angle. -/
theorem rotationIn_neg_right (u v : Fin n → ℝ) (θ : ℝ) :
    rotationIn u (-v) θ = rotationIn u v (-θ) := by
  simp [rotationIn, planeTangent_neg_right, planeProjection_neg_right]

theorem planeProjection_mul_self (h : IsOrthoPair u v) :
    planeProjection u v * planeProjection u v = planeProjection u v := by
  simp [planeProjection, mul_add, add_mul, vecMulVec_mul_vecMulVec, h.left, h.right, h.inner,
    h.inner']

theorem planeProjection_mul_planeTangent (h : IsOrthoPair u v) :
    planeProjection u v * planeTangent u v = planeTangent u v := by
  simp [planeProjection, planeTangent, mul_sub, add_mul, vecMulVec_mul_vecMulVec, h.left, h.right,
    h.inner, h.inner']

theorem planeTangent_mul_planeProjection (h : IsOrthoPair u v) :
    planeTangent u v * planeProjection u v = planeTangent u v := by
  simp [planeProjection, planeTangent, mul_add, sub_mul, vecMulVec_mul_vecMulVec, h.left, h.right,
    h.inner, h.inner']
  abel

theorem planeTangent_mul_self (h : IsOrthoPair u v) :
    planeTangent u v * planeTangent u v = -planeProjection u v := by
  simp [planeProjection, planeTangent, mul_sub, sub_mul, vecMulVec_mul_vecMulVec, h.left, h.right,
    h.inner, h.inner']
  abel

/-- Rotations of one plane add their angles. -/
theorem rotationIn_mul (h : IsOrthoPair u v) (s t : ℝ) :
    rotationIn u v s * rotationIn u v t = rotationIn u v (s + t) := by
  simp only [rotationIn, Real.cos_add, Real.sin_add, mul_add, add_mul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, planeProjection_mul_self h, planeProjection_mul_planeTangent h,
    planeTangent_mul_planeProjection h, planeTangent_mul_self h]
  module

theorem transpose_rotationIn (u v : Fin n → ℝ) (θ : ℝ) :
    (rotationIn u v θ)ᵀ = rotationIn u v (-θ) := by
  simp [rotationIn, planeProjection, planeTangent, transpose_vecMulVec, sub_eq_add_neg,
    add_comm]

/-- A rotation is orthogonal. -/
theorem rotationIn_mem (h : IsOrthoPair u v) (θ : ℝ) :
    rotationIn u v θ ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_rotationIn, rotationIn_mul h, add_neg_cancel,
    rotationIn_zero]

/-- A rotation has determinant `1`. -/
theorem det_rotationIn (h : IsOrthoPair u v) (θ : ℝ) : (rotationIn u v θ).det = 1 := by
  have h1 : (rotationIn u v θ).det * (rotationIn u v θ).det = 1 := by
    have := congrArg Matrix.det ((mem_orthogonalGroup_iff (Fin n) ℝ).1 (rotationIn_mem h θ))
    simpa [det_mul] using this
  have h2 : 0 ≤ (rotationIn u v θ).det := by
    rw [← add_halves θ, ← rotationIn_mul h, det_mul]
    exact mul_self_nonneg _
  nlinarith

theorem rotationIn_mulVec (u v w : Fin n → ℝ) (θ : ℝ) :
    rotationIn u v θ *ᵥ w = w + (Real.cos θ - 1) • ((u ⬝ᵥ w) • u + (v ⬝ᵥ w) • v) +
      Real.sin θ • ((u ⬝ᵥ w) • v - (v ⬝ᵥ w) • u) := by
  simp only [rotationIn, planeProjection, planeTangent, add_mulVec, one_mulVec, smul_mulVec,
    sub_mulVec, vecMulVec_mulVec, op_smul_eq_smul]

/-- The rotation turns the first vector towards the second. -/
theorem rotationIn_mulVec_left (h : IsOrthoPair u v) (θ : ℝ) :
    rotationIn u v θ *ᵥ u = Real.cos θ • u + Real.sin θ • v := by
  rw [rotationIn_mulVec, h.left, h.inner']
  module

/-- The rotation of the second vector. -/
theorem rotationIn_mulVec_right (h : IsOrthoPair u v) (θ : ℝ) :
    rotationIn u v θ *ᵥ v = -Real.sin θ • u + Real.cos θ • v := by
  rw [rotationIn_mulVec, h.right, h.inner]
  module

/-- The rotation fixes what is orthogonal to its plane. -/
theorem rotationIn_mulVec_of_orthogonal {w : Fin n → ℝ} (hu : u ⬝ᵥ w = 0) (hv : v ⬝ᵥ w = 0)
    (θ : ℝ) : rotationIn u v θ *ᵥ w = w := by
  simp [rotationIn_mulVec, hu, hv]

/-- Conjugating a rotation by an orthogonal matrix moves its plane. -/
theorem conj_rotationIn {A : Matrix (Fin n) (Fin n) ℝ} (hA : A ∈ orthogonalGroup (Fin n) ℝ)
    (u v : Fin n → ℝ) (θ : ℝ) :
    A * rotationIn u v θ * Aᵀ = rotationIn (A *ᵥ u) (A *ᵥ v) θ := by
  simp only [rotationIn, planeProjection, planeTangent, mul_add, add_mul, mul_one,
    (mem_orthogonalGroup_iff (Fin n) ℝ).1 hA, mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul,
    mul_vecMulVec, vecMulVec_mul, vecMul_transpose]

/-- The reflection in the hyperplane orthogonal to `u`. -/
def reflectionIn (u : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℝ := 1 - (2 : ℝ) • vecMulVec u u

theorem reflectionIn_mulVec (u w : Fin n → ℝ) :
    reflectionIn u *ᵥ w = w - (2 * (u ⬝ᵥ w)) • u := by
  simp [reflectionIn, sub_mulVec, smul_mulVec, vecMulVec_mulVec, smul_smul]

theorem transpose_reflectionIn (u : Fin n → ℝ) : (reflectionIn u)ᵀ = reflectionIn u := by
  simp [reflectionIn]

theorem reflectionIn_mul_self (hu : u ⬝ᵥ u = 1) : reflectionIn u * reflectionIn u = 1 := by
  simp only [reflectionIn, mul_sub, sub_mul, mul_one, one_mul, smul_mul_assoc, mul_smul_comm,
    vecMulVec_mul_vecMulVec, hu, one_smul]
  module

theorem reflectionIn_mem (hu : u ⬝ᵥ u = 1) : reflectionIn u ∈ orthogonalGroup (Fin n) ℝ := by
  rw [mem_orthogonalGroup_iff, transpose_reflectionIn, reflectionIn_mul_self hu]

theorem det_reflectionIn (hu : u ⬝ᵥ u = 1) : (reflectionIn u).det = -1 := by
  have h : reflectionIn u = 1 + replicateCol Unit ((-2 : ℝ) • u) * replicateRow Unit u := by
    rw [reflectionIn, sub_eq_add_neg, ← neg_smul, vecMulVec_eq (ι := Unit), replicateCol_smul,
      Matrix.smul_mul]
  rw [h, det_one_add_replicateCol_mul_replicateRow, dotProduct_smul, hu]
  norm_num

/-- Two reflections make the rotation by twice the angle between their vectors. -/
theorem reflectionIn_mul_reflectionIn (h : IsOrthoPair u v) (θ : ℝ) :
    reflectionIn (Real.cos (θ / 2) • u + Real.sin (θ / 2) • v) * reflectionIn u =
      rotationIn u v θ := by
  have hc : Real.cos θ = 2 * Real.cos (θ / 2) ^ 2 - 1 := by
    rw [← Real.cos_two_mul]; congr 1; ring
  have hs : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    rw [← Real.sin_two_mul]; congr 1; ring
  have hp : Real.sin (θ / 2) ^ 2 = 1 - Real.cos (θ / 2) ^ 2 := Real.sin_sq _
  simp only [rotationIn, planeProjection, planeTangent, reflectionIn, hc, hs, add_vecMulVec,
    vecMulVec_add, smul_vecMulVec, vecMulVec_smul, mul_sub, sub_mul, mul_one, one_mul,
    smul_mul_assoc, mul_smul_comm, add_mul, vecMulVec_mul_vecMulVec, h.left, h.inner',
    one_smul, zero_smul, vecMulVec_zero, smul_zero, add_zero]
  match_scalars <;> first | ring1 | linear_combination (norm := ring1) (2 : ℝ) * hp |
    linear_combination (norm := ring1) (-2 : ℝ) * hp

/-- The coordinate vectors are orthonormal. -/
theorem isOrthoPair_single {i j : Fin n} (hij : i ≠ j) :
    IsOrthoPair (Pi.single i (1 : ℝ)) (Pi.single j 1) :=
  ⟨by simp, by simp, by simp [hij.symm]⟩

/-- A vector orthogonal to fewer than `n` given vectors. -/
theorem exists_unit_orthogonal {ι : Type*} [Fintype ι] (hι : Fintype.card ι < n)
    (f : ι → Fin n → ℝ) : ∃ w : Fin n → ℝ, w ⬝ᵥ w = 1 ∧ ∀ i, f i ⬝ᵥ w = 0 := by
  have hker : LinearMap.ker (Matrix.of f).mulVecLin ≠ ⊥ :=
    LinearMap.ker_ne_bot_of_finrank_lt (by simpa using hι)
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
  have hp : 0 < x ⬝ᵥ x :=
    lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (x i))
      fun h => hx0 (dotProduct_self_eq_zero.1 h.symm)
  refine ⟨(Real.sqrt (x ⬝ᵥ x))⁻¹ • x, ?_, fun i => ?_⟩
  · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
      Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  · rw [dotProduct_smul, show f i ⬝ᵥ x = 0 from congrFun (LinearMap.mem_ker.1 hx) i, smul_zero]

/-- A unit vector `b` in a subspace is turned out of a unit vector `a` of that subspace inside
any plane of `a` containing it; such a plane exists as soon as some unit vector of the subspace is
orthogonal to `a`. -/
theorem exists_turn_eq (V : Submodule ℝ (Fin n → ℝ)) {a b : Fin n → ℝ} (ha : a ∈ V) (hb : b ∈ V)
    (ha1 : a ⬝ᵥ a = 1) (hb1 : b ⬝ᵥ b = 1) (hV : ∃ w ∈ V, IsOrthoPair a w) :
    ∃ w ∈ V, ∃ α : ℝ, IsOrthoPair a w ∧ b = Real.cos α • a + Real.sin α • w := by
  set r : Fin n → ℝ := b - (a ⬝ᵥ b) • a with hr
  have har : a ⬝ᵥ r = 0 := by simp [hr, ha1]
  have hrr : r ⬝ᵥ r = 1 - (a ⬝ᵥ b) ^ 2 := by
    simp [hr, ha1, hb1, dotProduct_comm b a]; ring
  have hc : (a ⬝ᵥ b) ^ 2 ≤ 1 := by
    have : 0 ≤ r ⬝ᵥ r := Finset.sum_nonneg fun i _ => mul_self_nonneg (r i)
    linarith
  have hcos : Real.cos (Real.arccos (a ⬝ᵥ b)) = a ⬝ᵥ b :=
    Real.cos_arccos (by nlinarith) (by nlinarith)
  have hsin : Real.sin (Real.arccos (a ⬝ᵥ b)) = Real.sqrt (r ⬝ᵥ r) := by
    rw [Real.sin_arccos, hrr]
  by_cases h0 : r = 0
  · obtain ⟨w, hw, haw⟩ := hV
    refine ⟨w, hw, Real.arccos (a ⬝ᵥ b), haw, ?_⟩
    rw [hcos, hsin, h0, zero_dotProduct, Real.sqrt_zero, zero_smul, add_zero]
    exact sub_eq_zero.1 h0
  · have hp : 0 < r ⬝ᵥ r :=
      lt_of_le_of_ne (Finset.sum_nonneg fun i _ => mul_self_nonneg (r i))
        fun h => h0 (dotProduct_self_eq_zero.1 h.symm)
    have hrV : r ∈ V := V.sub_mem hb (V.smul_mem _ ha)
    refine ⟨(Real.sqrt (r ⬝ᵥ r))⁻¹ • r, V.smul_mem _ hrV, Real.arccos (a ⬝ᵥ b),
      ⟨ha1, ?_, by rw [dotProduct_smul, har, smul_zero]⟩, ?_⟩
    · rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← mul_assoc, ← mul_inv,
        Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
    · rw [hcos, hsin, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hp).ne', one_smul, hr,
        add_sub_cancel]

end Matrix

end
