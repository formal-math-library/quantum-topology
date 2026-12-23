/-
Exact vectors and matrices of Minkowski 4-space.
-/
import Canon.Lemmas.LowDimensionalTopology.HyperbolicPieces.Exact.Numbers
import Canon.Lemmas.Hyperbolic.Rigidity.ModelSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Exact vectors of Minkowski space

A vector is four exact numbers, the time first, and a matrix four vectors, the images of the unit
vectors.  The inverse of a Lorentz matrix applied to a vector is read from Lorentz products with
the columns, so words in matrices and their inverses are applied without transposing.

## Main definitions

* `LowDimensionalTopology.Exact.Vec`, `LowDimensionalTopology.Exact.vecVal`, `LowDimensionalTopology.Exact.lorentzNum`.
* `LowDimensionalTopology.Exact.Mat`, `LowDimensionalTopology.Exact.matVal`, `LowDimensionalTopology.Exact.applyMat`,
  `LowDimensionalTopology.Exact.applyInv`.

## Main results

* `LowDimensionalTopology.Exact.lorentz_vecVal`, `LowDimensionalTopology.Exact.matVal_vecVal`,
  `LowDimensionalTopology.Exact.eq_applyInv_of_lorentz`.
-/

open Hyperbolic.HyperboloidCoord

noncomputable section

namespace LowDimensionalTopology.Exact

/-- A vector: the time and three spatial coordinates. -/
abbrev Vec : Type := Num × Num × Num × Num

/-- A matrix: the images of the four unit vectors. -/
abbrev Mat : Type := Vec × Vec × Vec × Vec

/-- The vector with four real coordinates. -/
def point (a b c e : ℝ) : (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  (a, WithLp.toLp 2 ![b, c, e])

/-- The value of a vector. -/
def vecVal (θ : ℝ) (v : Vec) : (ℝ × EuclideanSpace ℝ (Fin 3)) :=
  point (numVal θ v.1) (numVal θ v.2.1) (numVal θ v.2.2.1) (numVal θ v.2.2.2)

/-- The Lorentz product. -/
def lorentzNum (v w : Vec) : Num :=
  numSub (numMul v.1 w.1)
    (numAdd (numAdd (numMul v.2.1 w.2.1) (numMul v.2.2.1 w.2.2.1)) (numMul v.2.2.2 w.2.2.2))

/-- The linear map with the given images of the unit vectors. -/
def matVal (θ : ℝ) (M : Mat) : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3))
    :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z => z.1 • vecVal θ M.1 + z.2 0 • vecVal θ M.2.1 + z.2 1 • vecVal θ M.2.2.1 +
        z.2 2 • vecVal θ M.2.2.2
      map_add' := fun z w => by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, add_smul]
        abel
      map_smul' := fun r z => by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
          smul_add, smul_smul] }

/-- One coordinate of a matrix applied to a vector. -/
def combineNum (v : Vec) (a b c e : Num) : Num :=
  numAdd (numAdd (numAdd (numMul v.1 a) (numMul v.2.1 b)) (numMul v.2.2.1 c)) (numMul v.2.2.2 e)

/-- A matrix applied to a vector. -/
def applyMat (M : Mat) (v : Vec) : Vec :=
  (combineNum v M.1.1 M.2.1.1 M.2.2.1.1 M.2.2.2.1,
    combineNum v M.1.2.1 M.2.1.2.1 M.2.2.1.2.1 M.2.2.2.2.1,
    combineNum v M.1.2.2.1 M.2.1.2.2.1 M.2.2.1.2.2.1 M.2.2.2.2.2.1,
    combineNum v M.1.2.2.2 M.2.1.2.2.2 M.2.2.1.2.2.2 M.2.2.2.2.2.2)

/-- The inverse of a Lorentz matrix applied to a vector. -/
def applyInv (M : Mat) (v : Vec) : Vec :=
  (lorentzNum v M.1, numNeg (lorentzNum v M.2.1), numNeg (lorentzNum v M.2.2.1),
    numNeg (lorentzNum v M.2.2.2))

/-- The unit vectors. -/
def unitVecs : Vec × Vec × Vec × Vec :=
  ((numConst 1 0, numConst 0 0, numConst 0 0, numConst 0 0),
    (numConst 0 0, numConst 1 0, numConst 0 0, numConst 0 0),
    (numConst 0 0, numConst 0 0, numConst 1 0, numConst 0 0),
    (numConst 0 0, numConst 0 0, numConst 0 0, numConst 1 0))

/-- Two points are equal with their coordinates. -/
theorem point_eq_iff {a b c e a' b' c' e' : ℝ} :
    point a b c e = point a' b' c' e' ↔ a = a' ∧ b = b' ∧ c = c' ∧ e = e' := by
  simp [point, Prod.ext_iff]

/-- A vector is the point of its coordinates. -/
theorem eq_point (z : (ℝ × EuclideanSpace ℝ (Fin 3))) : z = point z.1 (z.2 0) (z.2 1) (z.2 2) := by
  refine Prod.ext rfl ?_
  ext i
  fin_cases i <;> rfl

/-- The Lorentz product of two points. -/
theorem lorentz_point (a b c e a' b' c' e' : ℝ) :
    lorentzProd (point a b c e) (point a' b' c' e') = a * a' - (b * b' + c * c' + e * e') := by
  simp [lorentzProd_apply, point, PiLp.inner_apply, Fin.sum_univ_three]
  ring

variable (θ : ℝ)

/-- **The computed Lorentz product is the Lorentz product.** -/
theorem lorentz_vecVal (v w : Vec) :
    lorentzProd (vecVal θ v) (vecVal θ w) = numVal θ (lorentzNum v w) := by
  simp [vecVal, lorentz_point, lorentzNum]

/-- The map applied to a vector. -/
theorem matVal_apply (M : Mat) (z : (ℝ × EuclideanSpace ℝ (Fin 3))) :
    matVal θ M z = z.1 • vecVal θ M.1 + z.2 0 • vecVal θ M.2.1 + z.2 1 • vecVal θ M.2.2.1 +
      z.2 2 • vecVal θ M.2.2.2 :=
  rfl

/-- **The computed image is the image.** -/
theorem matVal_vecVal (M : Mat) (v : Vec) : matVal θ M (vecVal θ v) = vecVal θ (applyMat M v) := by
  rw [matVal_apply, eq_point (_ + _ + _ + _)]
  simp [vecVal, point, applyMat, combineNum]

/-- **A vector with the Lorentz products of the inverse image is the computed inverse image.** -/
theorem eq_applyInv_of_lorentz (M : Mat) (v : Vec) (z : (ℝ × EuclideanSpace ℝ (Fin 3)))
    (h₀ : lorentzProd z (point 1 0 0 0) = lorentzProd (vecVal θ v) (vecVal θ M.1))
    (h₁ : lorentzProd z (point 0 1 0 0) = lorentzProd (vecVal θ v) (vecVal θ M.2.1))
    (h₂ : lorentzProd z (point 0 0 1 0) = lorentzProd (vecVal θ v) (vecVal θ M.2.2.1))
    (h₃ : lorentzProd z (point 0 0 0 1) = lorentzProd (vecVal θ v) (vecVal θ M.2.2.2)) :
    z = vecVal θ (applyInv M v) := by
  rw [eq_point z, lorentz_vecVal, lorentz_point] at h₀ h₁ h₂ h₃
  rw [eq_point z, vecVal, point_eq_iff]
  simp only [applyInv, numVal_neg]
  refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith

/-- The values of the unit vectors. -/
theorem vecVal_unitVecs : vecVal θ unitVecs.1 = point 1 0 0 0 ∧
    vecVal θ unitVecs.2.1 = point 0 1 0 0 ∧ vecVal θ unitVecs.2.2.1 = point 0 0 1 0 ∧
      vecVal θ unitVecs.2.2.2 = point 0 0 0 1 := by
  simp [vecVal, unitVecs]

/-- Two linear maps that agree on the unit vectors are equal. -/
theorem ext_unit {S T : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] (ℝ × EuclideanSpace ℝ (Fin 3))}
    (h₀ : S (point 1 0 0 0) = T (point 1 0 0 0))
    (h₁ : S (point 0 1 0 0) = T (point 0 1 0 0)) (h₂ : S (point 0 0 1 0) = T (point 0 0 1 0))
    (h₃ : S (point 0 0 0 1) = T (point 0 0 0 1)) : S = T := by
  refine ContinuousLinearMap.ext fun z => ?_
  have hz : z = z.1 • point 1 0 0 0 + z.2 0 • point 0 1 0 0 + z.2 1 • point 0 0 1 0 +
      z.2 2 • point 0 0 0 1 := by
    conv_lhs => rw [eq_point z]
    simp [point, ← WithLp.toLp_add, ← WithLp.toLp_smul]
  rw [hz]
  simp only [map_add, map_smul, h₀, h₁, h₂, h₃]

/-- A matrix keeps the Lorentz product when its columns have those of the unit vectors. -/
theorem lorentz_matVal {M : Mat}
    (h : ∀ a ∈ [(M.1, unitVecs.1), (M.2.1, unitVecs.2.1), (M.2.2.1, unitVecs.2.2.1),
        (M.2.2.2, unitVecs.2.2.2)],
      ∀ b ∈ [(M.1, unitVecs.1), (M.2.1, unitVecs.2.1), (M.2.2.1, unitVecs.2.2.1),
        (M.2.2.2, unitVecs.2.2.2)],
        numVal θ (lorentzNum a.1 b.1) = numVal θ (lorentzNum a.2 b.2))
    (z w : (ℝ × EuclideanSpace ℝ (Fin 3))) : lorentzProd (matVal θ M z) (matVal θ M w) = lorentzProd
    z w := by
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, imp_true_iff, and_true,
    ← lorentz_vecVal] at h
  obtain ⟨⟨a₁, a₂, a₃, a₄⟩, ⟨b₁, b₂, b₃, b₄⟩, ⟨c₁, c₂, c₃, c₄⟩, e₁, e₂, e₃, e₄⟩ := h
  rw [matVal_apply, matVal_apply]
  simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul, a₁, a₂,
    a₃, a₄, b₁, b₂, b₃, b₄, c₁, c₂, c₃, c₄, e₁, e₂, e₃, e₄]
  obtain ⟨u₀, u₁, u₂, u₃⟩ := vecVal_unitVecs θ
  rw [u₀, u₁, u₂, u₃]
  conv_rhs => rw [eq_point z, eq_point w]
  simp only [lorentz_point]
  ring

section Computability

open Primrec

/-- The Lorentz product is primitive recursive. -/
theorem primrec_lorentzNum : Primrec₂ lorentzNum :=
  (primrec_numSub.comp (primrec_numMul.comp (fst.comp fst) (fst.comp snd))
    (primrec_numAdd.comp
      (primrec_numAdd.comp
        (primrec_numMul.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
        (primrec_numMul.comp (fst.comp (snd.comp (snd.comp fst)))
          (fst.comp (snd.comp (snd.comp snd)))))
      (primrec_numMul.comp (snd.comp (snd.comp (snd.comp fst)))
        (snd.comp (snd.comp (snd.comp snd)))))).to₂

/-- A matrix applied to a vector is primitive recursive. -/
theorem primrec_applyMat : Primrec₂ applyMat := by
  have hv₀ : Primrec fun p : Mat × Vec => p.2.1 := fst.comp snd
  have hv₁ : Primrec fun p : Mat × Vec => p.2.2.1 := fst.comp (snd.comp snd)
  have hv₂ : Primrec fun p : Mat × Vec => p.2.2.2.1 := fst.comp (snd.comp (snd.comp snd))
  have hv₃ : Primrec fun p : Mat × Vec => p.2.2.2.2 := snd.comp (snd.comp (snd.comp snd))
  have row : ∀ {f : Vec → Num}, Primrec f →
      Primrec fun p : Mat × Vec =>
        combineNum p.2 (f p.1.1) (f p.1.2.1) (f p.1.2.2.1) (f p.1.2.2.2) := fun hf =>
    primrec_numAdd.comp (primrec_numAdd.comp (primrec_numAdd.comp
      (primrec_numMul.comp hv₀ (hf.comp (fst.comp fst)))
      (primrec_numMul.comp hv₁ (hf.comp (fst.comp (snd.comp fst)))))
      (primrec_numMul.comp hv₂ (hf.comp (fst.comp (snd.comp (snd.comp fst))))))
      (primrec_numMul.comp hv₃ (hf.comp (snd.comp (snd.comp (snd.comp fst)))))
  exact (Primrec.pair (row fst) (Primrec.pair (row (fst.comp snd))
    (Primrec.pair (row (fst.comp (snd.comp snd))) (row (snd.comp (snd.comp snd)))))).to₂

/-- An inverse applied to a vector is primitive recursive. -/
theorem primrec_applyInv : Primrec₂ applyInv :=
  (Primrec.pair (primrec_lorentzNum.comp snd (fst.comp fst))
    (Primrec.pair (primrec_numNeg.comp (primrec_lorentzNum.comp snd (fst.comp (snd.comp fst))))
      (Primrec.pair
        (primrec_numNeg.comp (primrec_lorentzNum.comp snd (fst.comp (snd.comp (snd.comp fst)))))
        (primrec_numNeg.comp
          (primrec_lorentzNum.comp snd (snd.comp (snd.comp (snd.comp fst)))))))).to₂

end Computability

end LowDimensionalTopology.Exact
