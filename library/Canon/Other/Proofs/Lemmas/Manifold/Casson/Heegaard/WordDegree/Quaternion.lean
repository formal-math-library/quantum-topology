import Canon.Other.Proofs.Lemmas.Manifold.Casson.QuaternionCoordinates
import Mathlib.Analysis.Quaternion
import Mathlib.LinearAlgebra.Determinant

/-!
# `SU(2)` as the unit quaternions

A special unitary matrix of size two is the quaternion of the real and imaginary parts of its
first row. The three units of `Canon.CassonHeegaard.suTwoUnit` are `i`, `j`, `k`, so a curve in
`SU(2)` with velocity `v` has, as a curve of quaternions, derivative the value times the imaginary
quaternion with coordinates `v`.

## Main definitions

* `Canon.CassonHeegaard.toQuaternion`
* `Canon.CassonHeegaard.imQuaternion`
* `Canon.CassonHeegaard.quaternionEntries`

## Main results

* `Canon.CassonHeegaard.exists_toQuaternion_eq`
* `Canon.CassonHeegaard.HasTangent.hasDerivAt_toQuaternion`
* `Canon.CassonHeegaard.exists_path_to_neg_one`
* `Canon.CassonHeegaard.det_mulLeft_pos`
-/

noncomputable section

open Matrix Quaternion
open scoped ContDiff Quaternion

namespace Canon.CassonHeegaard

open CharacterVariety (ofCoords toCoords toCoords_ofCoords suTwo_apply)

/-- The imaginary quaternion with given coordinates. -/
def imQuaternion : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] where
  toFun s := ⟨0, s 0, s 1, s 2⟩
  map_add' _ _ := QuaternionAlgebra.ext (add_zero 0).symm rfl rfl rfl
  map_smul' c _ := QuaternionAlgebra.ext (mul_zero c).symm rfl rfl rfl

/-- The three coordinates of the imaginary part of a quaternion. -/
def imCoords : ℍ[ℝ] →ₗ[ℝ] Fin 3 → ℝ where
  toFun q := ![q.imI, q.imJ, q.imK]
  map_add' p q := by ext i; fin_cases i <;> simp
  map_smul' c q := by ext i; fin_cases i <;> simp

@[simp]
theorem re_imQuaternion (s : Fin 3 → ℝ) : (imQuaternion s).re = 0 := rfl

@[simp]
theorem imI_imQuaternion (s : Fin 3 → ℝ) : (imQuaternion s).imI = s 0 := rfl

@[simp]
theorem imJ_imQuaternion (s : Fin 3 → ℝ) : (imQuaternion s).imJ = s 1 := rfl

@[simp]
theorem imK_imQuaternion (s : Fin 3 → ℝ) : (imQuaternion s).imK = s 2 := rfl

theorem imCoords_imQuaternion (s : Fin 3 → ℝ) : imCoords (imQuaternion s) = s := by
  ext i; fin_cases i <;> rfl

theorem re_add_imQuaternion (q : ℍ[ℝ]) : (q.re : ℍ[ℝ]) + imQuaternion (imCoords q) = q := by
  ext <;> simp [imCoords]

/-- The quaternion of the first row. -/
def rowQuaternion : ℂ × ℂ →ₗ[ℝ] ℍ[ℝ] where
  toFun z := ⟨z.1.re, z.1.im, z.2.re, z.2.im⟩
  map_add' _ _ := QuaternionAlgebra.ext rfl rfl rfl rfl
  map_smul' c z := QuaternionAlgebra.ext (Complex.smul_re c z.1) (Complex.smul_im c z.1)
    (Complex.smul_re c z.2) (Complex.smul_im c z.2)

@[simp]
theorem re_rowQuaternion (z : ℂ × ℂ) : (rowQuaternion z).re = z.1.re := rfl

@[simp]
theorem imI_rowQuaternion (z : ℂ × ℂ) : (rowQuaternion z).imI = z.1.im := rfl

@[simp]
theorem imJ_rowQuaternion (z : ℂ × ℂ) : (rowQuaternion z).imJ = z.2.re := rfl

@[simp]
theorem imK_rowQuaternion (z : ℂ × ℂ) : (rowQuaternion z).imK = z.2.im := rfl

/-- The quaternion of a matrix of size two, read from its first row. -/
def matrixQuaternion (X : Matrix (Fin 2) (Fin 2) ℂ) : ℍ[ℝ] := rowQuaternion (X 0 0, X 0 1)

theorem matrixQuaternion_mul (X : Matrix (Fin 2) (Fin 2) ℂ) {Y : Matrix (Fin 2) (Fin 2) ℂ}
    (h11 : Y 1 1 = star (Y 0 0)) (h10 : Y 1 0 = -star (Y 0 1)) :
    matrixQuaternion (X * Y) = matrixQuaternion X * matrixQuaternion Y := by
  ext <;> simp [matrixQuaternion, Matrix.mul_apply, Fin.sum_univ_two, h11, h10] <;>
    ring

theorem matrixQuaternion_ofCoords (s : Fin 3 → ℝ) :
    matrixQuaternion (ofCoords s) = imQuaternion s := by
  ext <;> simp [matrixQuaternion, ofCoords]

/-- A special unitary matrix of size two as a quaternion. -/
def toQuaternion : SUTwoGroup →* ℍ[ℝ] where
  toFun A := matrixQuaternion A
  map_one' := by ext <;> simp [matrixQuaternion]
  map_mul' A B := by
    rw [coe_mul, matrixQuaternion_mul _ (suTwo_apply B).1 (suTwo_apply B).2]

theorem toQuaternion_apply (A : SUTwoGroup) : toQuaternion A = matrixQuaternion A := rfl

theorem norm_toQuaternion (A : SUTwoGroup) : ‖toQuaternion A‖ = 1 := by
  have h := congrArg Complex.re (mul_star_add_mul_star A)
  have e : normSq (toQuaternion A) = 1 := by
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.one_re] at h
    simp only [normSq_def', toQuaternion_apply, matrixQuaternion, re_rowQuaternion,
      imI_rowQuaternion, imJ_rowQuaternion, imK_rowQuaternion]
    linarith [h]
  rw [← abs_of_nonneg (norm_nonneg (toQuaternion A))]
  rwa [normSq_eq_norm_mul_self, ← sq, sq_eq_one_iff, ← abs_eq zero_le_one] at e

theorem toQuaternion_ne_zero (A : SUTwoGroup) : toQuaternion A ≠ 0 := fun h => by
  simpa [h] using norm_toQuaternion A

theorem toQuaternion_injective : Function.Injective toQuaternion := fun A B h => by
  have h0 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 0 = (B : Matrix (Fin 2) (Fin 2) ℂ) 0 0 :=
    Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h)
  have h1 : (A : Matrix (Fin 2) (Fin 2) ℂ) 0 1 = (B : Matrix (Fin 2) (Fin 2) ℂ) 0 1 :=
    Complex.ext (congrArg QuaternionAlgebra.imJ h) (congrArg QuaternionAlgebra.imK h)
  refine Subtype.ext (Matrix.ext fun i j => ?_)
  obtain ⟨a11, a10⟩ := suTwo_apply A
  obtain ⟨b11, b10⟩ := suTwo_apply B
  fin_cases i <;> fin_cases j <;> simp [h0, h1, a11, a10, b11, b10]

/-- The entries of the matrix of a quaternion. -/
def quaternionEntries : ℍ[ℝ] →ₗ[ℝ] Fin 2 → Fin 2 → ℂ where
  toFun q := ![![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩], ![⟨-q.imJ, q.imK⟩, ⟨q.re, -q.imI⟩]]
  map_add' p q := by
    ext r s; fin_cases r <;> fin_cases s <;> apply Complex.ext <;> simp [add_comm]
  map_smul' t q := by
    ext r s; fin_cases r <;> fin_cases s <;> apply Complex.ext <;> simp

theorem quaternionEntries_toQuaternion (A : SUTwoGroup) (r s : Fin 2) :
    quaternionEntries (toQuaternion A) r s = (A : Matrix (Fin 2) (Fin 2) ℂ) r s := by
  obtain ⟨a11, a10⟩ := suTwo_apply A
  fin_cases r <;> fin_cases s <;> apply Complex.ext <;>
    simp [quaternionEntries, toQuaternion_apply, matrixQuaternion, a11, a10]

/-- Every unit quaternion is the quaternion of a special unitary matrix. -/
theorem exists_toQuaternion_eq {q : ℍ[ℝ]} (h : ‖q‖ = 1) : ∃ A, toQuaternion A = q := by
  have e : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    rw [← normSq_def', normSq_eq_norm_mul_self, h, one_mul]
  let X : Matrix (Fin 2) (Fin 2) ℂ := !![⟨q.re, q.imI⟩, ⟨q.imJ, q.imK⟩;
    -star (⟨q.imJ, q.imK⟩ : ℂ), star (⟨q.re, q.imI⟩ : ℂ)]
  have hX : X ∈ specialUnitaryGroup (Fin 2) ℂ := by
    refine mem_specialUnitaryGroup_iff.2 ⟨mem_unitaryGroup_iff.2 ?_, ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [X, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] <;>
        (try constructor) <;> nlinarith
    · simp [X, det_fin_two, Complex.ext_iff]
      constructor <;> nlinarith
  exact ⟨⟨X, hX⟩, by ext <;> rfl⟩

theorem toQuaternion_oneParameter (l : Fin 3) (t : ℝ) :
    toQuaternion (oneParameter l t) =
      (Real.cos t : ℍ[ℝ]) + Real.sin t • imQuaternion (Pi.single l 1) := by
  rw [toQuaternion_apply, ← matrixQuaternion_ofCoords, ← suTwoUnit_eq_ofCoords]
  ext <;> fin_cases l <;> simp [oneParameter, matrixQuaternion, suTwoUnit, Complex.cos_ofReal_re, Complex.sin_ofReal_re]

/-- The derivative of a curve of unit quaternions from its velocity in `SU(2)`. -/
theorem HasTangent.hasDerivAt_toQuaternion {c : ℝ → SUTwoGroup} {D : Matrix (Fin 2) (Fin 2) ℂ}
    (h : HasTangent c D) :
    HasDerivAt (fun t => toQuaternion (c t))
      (toQuaternion (c 0) *
        imQuaternion (toCoords (star (c 0 : Matrix (Fin 2) (Fin 2) ℂ) * D))) 0 := by
  set A : Matrix (Fin 2) (Fin 2) ℂ := (c 0 : Matrix (Fin 2) (Fin 2) ℂ) with hA
  set s := toCoords (star A * D) with hs
  have hD : D = A * ofCoords s := by
    rw [hs, h.ofCoords_toCoords, ← mul_assoc, hA, CharacterVariety.self_mul_star_suTwo, one_mul]
  have e : matrixQuaternion D = toQuaternion (c 0) * imQuaternion s := by
    rw [hD, matrixQuaternion_mul _ (by simp [ofCoords]) (by simp [ofCoords]; ring),
      matrixQuaternion_ofCoords, toQuaternion_apply]
  rw [← e]
  exact (rowQuaternion.toContinuousLinearMap).hasFDerivAt.comp_hasDerivAt 0
    ((h 0 0).prodMk (h 0 1))

/-- A unit quaternion is on the great circle through `1` of a square root of `-1`. -/
theorem exists_axis {q : ℍ[ℝ]} (h : ‖q‖ = 1) :
    ∃ (θ : ℝ) (n : ℍ[ℝ]), θ ∈ Set.Icc 0 Real.pi ∧ n.re = 0 ∧ n * n = -1 ∧
      q = (Real.cos θ : ℍ[ℝ]) + Real.sin θ • n := by
  have e : q.re ^ 2 + (q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2) = 1 := by
    linarith [(normSq_def' (a := q)), show normSq q = 1 by
      rw [normSq_eq_norm_mul_self, h, one_mul]]
  set r := q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 with hr
  have hr0 : 0 ≤ r := by positivity
  have hre : |q.re| ≤ 1 := abs_le_one_iff_mul_self_le_one.2 (by nlinarith)
  obtain ⟨hlo, hhi⟩ := abs_le.1 hre
  refine ⟨Real.arccos q.re, if r = 0 then imQuaternion (Pi.single 0 1) else
    (Real.sqrt r)⁻¹ • imQuaternion (imCoords q),
    ⟨Real.arccos_nonneg _, Real.arccos_le_pi _⟩, ?_, ?_, ?_⟩
  · split_ifs <;> simp
  · split_ifs with hr1
    · ext <;> simp
    · have hs : Real.sqrt r * Real.sqrt r = r := Real.mul_self_sqrt hr0
      have hne : Real.sqrt r ≠ 0 := fun h0 => hr1 (by rw [← hs, h0, mul_zero])
      have hv : imQuaternion (imCoords q) * imQuaternion (imCoords q) = -(r : ℍ[ℝ]) := by
        rw [hr]
        ext <;> simp [imCoords, sq] <;> ring
      rw [smul_mul_smul_comm, hv, ← mul_inv, hs, smul_neg, Quaternion.smul_coe,
        inv_mul_cancel₀ hr1, coe_one]
  · rw [Real.cos_arccos hlo hhi, Real.sin_arccos, show 1 - q.re ^ 2 = r by linarith]
    split_ifs with hr1
    · have h1 : q.imI = 0 := by nlinarith
      have h2 : q.imJ = 0 := by nlinarith
      have h3 : q.imK = 0 := by nlinarith
      ext <;> simp [hr1, h1, h2, h3]
    · rw [smul_smul, mul_inv_cancel₀ (by positivity), one_smul, re_add_imQuaternion]

theorem normSq_cos_add_sin {n : ℍ[ℝ]} (h0 : n.re = 0) (hn : n * n = -1) (θ : ℝ) :
    normSq ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • n) = 1 := by
  have e := congrArg QuaternionAlgebra.re hn
  simp [h0] at e
  simp [normSq_def', h0]
  nlinarith [Real.sin_sq_add_cos_sq θ]

theorem norm_cos_add_sin {n : ℍ[ℝ]} (h0 : n.re = 0) (hn : n * n = -1) (θ : ℝ) :
    ‖(Real.cos θ : ℍ[ℝ]) + Real.sin θ • n‖ = 1 := by
  have h := normSq_cos_add_sin h0 hn θ
  rw [normSq_eq_norm_mul_self] at h
  nlinarith [norm_nonneg ((Real.cos θ : ℍ[ℝ]) + Real.sin θ • n)]

/-- A smooth path of unit quaternions from a given one to `-1`. -/
theorem exists_path_to_neg_one {q : ℍ[ℝ]} (h : ‖q‖ = 1) :
    ∃ γ : ℝ → ℍ[ℝ], ContDiff ℝ ∞ γ ∧ (∀ t, ‖γ t‖ = 1) ∧ γ 0 = q ∧ γ 1 = -1 := by
  obtain ⟨θ, n, -, h0, hn, rfl⟩ := exists_axis h
  refine ⟨fun t => Real.cos ((1 - t) * θ + t * Real.pi) • (1 : ℍ[ℝ]) +
    Real.sin ((1 - t) * θ + t * Real.pi) • n, ?_, fun t => ?_, ?_, ?_⟩
  · fun_prop
  · convert norm_cos_add_sin h0 hn ((1 - t) * θ + t * Real.pi) using 3
    ext <;> simp
  · ext <;> simp
  · ext <;> simp

/-- Multiplication by a non-zero quaternion keeps the orientation. -/
theorem det_mulLeft_pos {q : ℍ[ℝ]} (h : ‖q‖ = 1) : 0 < LinearMap.det (LinearMap.mulLeft ℝ q) := by
  obtain ⟨θ, n, -, h0, hn, rfl⟩ := exists_axis h
  set p : ℍ[ℝ] := (Real.cos (θ / 2) : ℍ[ℝ]) + Real.sin (θ / 2) • n
  have hp : (Real.cos θ : ℍ[ℝ]) + Real.sin θ • n = p * p := by
    have e1 := congrArg QuaternionAlgebra.re hn
    simp [h0] at e1
    have hc := Real.cos_two_mul' (θ / 2)
    have hs := Real.sin_two_mul (θ / 2)
    rw [mul_div_cancel₀ θ two_ne_zero] at hc hs
    rw [sq, sq] at hc
    simp only [hc, hs]
    ext <;> simp [p, h0] <;> nlinarith
  rw [hp, LinearMap.mulLeft_mul, LinearMap.det_comp]
  refine mul_self_pos.2 fun hdet => ?_
  have hp0 : p ≠ 0 := fun e => by simpa [p, e] using norm_cos_add_sin h0 hn (θ / 2)
  have := congrArg LinearMap.det (LinearMap.mulLeft_mul ℝ ℍ[ℝ] p⁻¹ p)
  rw [inv_mul_cancel₀ hp0, LinearMap.mulLeft_one, LinearMap.det_id, LinearMap.det_comp, hdet,
    mul_zero] at this
  exact one_ne_zero this

end Canon.CassonHeegaard

end
