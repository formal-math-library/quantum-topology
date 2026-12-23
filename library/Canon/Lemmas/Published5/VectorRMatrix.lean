/-
Jimbo's R-matrix is an automorphism of the square of the vector comodule of quantum `SL_n`.
-/
import Canon.Comodule.Monoidal
import Canon.Lemmas.Published5.PairOperators
import Canon.Lemmas.StandardForms.JimboHecke.Operators
import Canon.QuantumGroup.OqSL.VectorComodule

/-!
# The R-matrix on the square of the vector comodule

* `Published5.VectorRMatrix.comm_coact`: Jimbo's R-matrix on `V ⊗ V` commutes with the coaction of
  `O_q(SL_n)`, for the vector comodule `V`. On the coefficients this is the relation between the
  products of two generators and of the same generators with rows and columns exchanged.
* `Published5.VectorRMatrix.first_braid`: its multiples satisfy the braid relation on
  `V ⊗ (V ⊗ (V ⊗ Y))`.
-/

open scoped TensorProduct

open CategoryTheory MonoidalCategory

universe u

namespace Published5

namespace VectorRMatrix

open QuantumGroup QuantumGroup.OqSL QuantumSchurWeyl

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- The exchange relation of the entries of a quantum matrix: exchanging the columns of a product
of two entries has the same effect as exchanging the rows, with the same correction terms. -/
theorem exchange_eq {B : Type*} [Ring B] [Algebra k B] {X : Fin n → Fin n → B}
    (h : IsQMatrix q X) (r s a b : Fin n) :
    (if a = b then (q : k) • (X r a * X s b)
      else X r b * X s a +
        if b < a then ((q : k) - ((q⁻¹ : kˣ) : k)) • (X r a * X s b) else 0) =
    if r = s then (q : k) • (X r a * X s b)
      else X s a * X r b +
        if s < r then ((q : k) - ((q⁻¹ : kˣ) : k)) • (X r a * X s b) else 0 := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
  rcases lt_trichotomy a b with hab | rfl | hab <;> rcases lt_trichotomy r s with hrs | rfl | hrs
  · rw [if_neg hab.ne, if_neg hab.not_gt, if_neg hrs.ne, if_neg hrs.not_gt, add_zero, add_zero,
      h.anti hrs hab]
  · rw [if_neg hab.ne, if_neg hab.not_gt, if_pos rfl, add_zero, h.row r hab]
  · rw [if_neg hab.ne, if_neg hab.not_gt, if_neg hrs.ne', if_pos hrs, add_zero, h.diag hrs hab,
      h.anti hrs hab]
    module
  · rw [if_pos rfl, if_neg hrs.ne, if_neg hrs.not_gt, add_zero, h.col hrs a]
  · rw [if_pos rfl, if_pos rfl]
  · rw [if_pos rfl, if_neg hrs.ne', if_pos hrs, h.col hrs a]
    linear_combination (norm := module) hq • (X s a * X r a)
  · rw [if_neg hab.ne', if_pos hab, if_neg hrs.ne, if_neg hrs.not_gt, add_zero, h.diag hrs hab]
    module
  · rw [if_neg hab.ne', if_pos hab, if_pos rfl, h.row r hab]
    linear_combination (norm := module) (-hq) • (X r b * X r a)
  · rw [if_neg hab.ne', if_pos hab, if_neg hrs.ne', if_pos hrs, h.anti hrs hab]

/-- The coaction on a product of two basis vectors of the square of the vector comodule. -/
theorem coact_basis (a b : Fin n) :
    (FDComod.tensorObj (vectorComodule q n) (vectorComodule q n)).coact
        (Pi.basisFun k (Fin n) a ⊗ₜ[k] Pi.basisFun k (Fin n) b) =
      ∑ r, ∑ s, (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k]
        ((x r a : (OqSL k q n).1) * x s b) := by
  have h := FDComod.tensorCoact_tmul (vectorComodule q n) (vectorComodule q n)
    (Pi.single a (1 : k)) (Pi.single b (1 : k))
  rw [vectorComodule_coact, vectorCoact_single, vectorCoact_single] at h
  simp only [Pi.basisFun_apply]
  refine h.trans ?_
  simp only [TensorProduct.sum_tmul, TensorProduct.tmul_sum, map_sum, FDComod.mulTensor_tmul]
  exact Finset.sum_comm

/-- Jimbo's R-matrix on the first factor of a combination of products of two basis vectors with
coefficients in an algebra. -/
theorem rTensor_sum {B : Type*} [AddCommGroup B] [Module k B] (y : Fin n → Fin n → B) :
    (jimboRMatrix q n).rTensor B
        (∑ r, ∑ s, (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k] y r s) =
      ∑ r, ∑ s, (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k]
        (if r = s then (q : k) • y r s
          else y s r + if s < r then ((q : k) - ((q⁻¹ : kˣ) : k)) • y r s else 0) := by
  have h1 : ∀ r s : Fin n, jimboRMatrix q n
      (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k] y r s =
      (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k]
        (if r = s then (q : k) • y r s
          else if s < r then ((q : k) - ((q⁻¹ : kˣ) : k)) • y r s else 0) +
      if r = s then 0 else (Pi.basisFun k (Fin n) s ⊗ₜ[k] Pi.basisFun k (Fin n) r) ⊗ₜ[k] y r s := by
    intro r s
    rw [jimboRMatrix_basis]
    split_ifs
    · rw [TensorProduct.smul_tmul, add_zero]
    · rw [TensorProduct.add_tmul, TensorProduct.smul_tmul, add_comm]
    · rw [add_zero, TensorProduct.tmul_zero, zero_add]
  have h2 : ∀ r s : Fin n, (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k]
        (if r = s then (q : k) • y r s
          else y s r + if s < r then ((q : k) - ((q⁻¹ : kˣ) : k)) • y r s else 0) =
      (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k]
        (if r = s then (q : k) • y r s
          else if s < r then ((q : k) - ((q⁻¹ : kˣ) : k)) • y r s else 0) +
      if s = r then 0 else (Pi.basisFun k (Fin n) r ⊗ₜ[k] Pi.basisFun k (Fin n) s) ⊗ₜ[k] y s r := by
    intro r s
    by_cases h : r = s
    · rw [if_pos h, if_pos h, if_pos h.symm, add_zero]
    · rw [if_neg h, if_neg h, if_neg (Ne.symm h), TensorProduct.tmul_add, add_comm]
  simp only [map_sum, LinearMap.rTensor_tmul, h1, h2, Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_comm

/-- **Jimbo's R-matrix is a map of comodules** from the square of the vector comodule of `O_q(SL_n)`
to itself. -/
theorem comm_coact (q : kˣ) (n : ℕ) :
    (FDComod.tensorObj (vectorComodule q n) (vectorComodule q n)).coact ∘ₗ jimboRMatrix q n =
      (jimboRMatrix q n).rTensor (OqSL k q n).1 ∘ₗ
        (FDComod.tensorObj (vectorComodule q n) (vectorComodule q n)).coact := by
  refine ((Pi.basisFun k (Fin n)).tensorProduct (Pi.basisFun k (Fin n))).ext ?_
  rintro ⟨a, b⟩
  simp only [Module.Basis.tensorProduct_apply, LinearMap.comp_apply]
  have h : ∀ r s : Fin n, _ := fun r s => exchange_eq (isQMatrix_x (R := k) (q := q)) r s a b
  have hR := (congrArg ((jimboRMatrix q n).rTensor (OqSL k q n).1) (coact_basis a b)).trans
    (rTensor_sum fun r s => (x r a : (OqSL k q n).1) * x s b)
  simp only [← h] at hR
  refine Eq.trans ?_ hR.symm
  rw [jimboRMatrix_basis]
  by_cases hab : a = b
  · simp only [if_pos hab, TensorProduct.tmul_smul, ← Finset.smul_sum]
    exact (map_smul _ _ _).trans (congrArg _ (coact_basis a b))
  · by_cases hba : b < a
    · simp only [if_neg hab, if_pos hba, TensorProduct.tmul_add, TensorProduct.tmul_smul,
        Finset.sum_add_distrib, ← Finset.smul_sum]
      refine (map_add _ _ _).trans (congrArg₂ _ (coact_basis b a) ?_)
      exact (map_smul _ _ _).trans (congrArg _ (coact_basis a b))
    · simp only [if_neg hab, if_neg hba, add_zero]
      exact coact_basis b a

section Braid

variable {Y : Type*} [AddCommGroup Y] [Module k Y]

/-- The diagonal coefficient of the multiple `q • Ř` of Jimbo's R-matrix. -/
def diagCoeff (q : kˣ) (a b : Fin n) : k :=
  if a = b then (q : k) ^ 2 else if b < a then (q : k) ^ 2 - 1 else 0

/-- The exchange coefficient of the multiple `q • Ř` of Jimbo's R-matrix. -/
def swapCoeff (q : kˣ) (a b : Fin n) : k := if a = b then 0 else (q : k)

theorem diagCoeff_of_eq {a b : Fin n} (h : a = b) : diagCoeff q a b = (q : k) ^ 2 := if_pos h

theorem diagCoeff_of_gt {a b : Fin n} (h : b < a) : diagCoeff q a b = (q : k) ^ 2 - 1 := by
  rw [diagCoeff, if_neg h.ne', if_pos h]

theorem diagCoeff_of_lt {a b : Fin n} (h : a < b) : diagCoeff q a b = (0 : k) := by
  rw [diagCoeff, if_neg h.ne, if_neg h.not_gt]

theorem swapCoeff_of_eq {a b : Fin n} (h : a = b) : swapCoeff q a b = (0 : k) := if_pos h

theorem swapCoeff_of_ne {a b : Fin n} (h : a ≠ b) : swapCoeff q a b = (q : k) := if_neg h

/-- The multiple `q • Ř` of Jimbo's R-matrix on two basis vectors. -/
theorem smul_jimboRMatrix_basis (a b : Fin n) :
    ((q : k) • jimboRMatrix q n) (Pi.basisFun k (Fin n) a ⊗ₜ[k] Pi.basisFun k (Fin n) b) =
      diagCoeff q a b • (Pi.basisFun k (Fin n) a ⊗ₜ[k] Pi.basisFun k (Fin n) b) +
        swapCoeff q a b • (Pi.basisFun k (Fin n) b ⊗ₜ[k] Pi.basisFun k (Fin n) a) := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
  rw [LinearMap.smul_apply, jimboRMatrix_basis, diagCoeff, swapCoeff]
  split_ifs with h1 h2
  · module
  · linear_combination (norm := module)
      (-hq) • (Pi.basisFun k (Fin n) a ⊗ₜ[k] Pi.basisFun k (Fin n) b)
  · module

/-- The coefficients satisfy the identities behind the braid relation. -/
theorem braid_coeff {M : Type*} [AddCommGroup M] [Module k M] (q : kˣ)
    (A B : M →ₗ[k] M) (e : Fin n → Fin n → Fin n → M)
    (hA : ∀ a b c, A (e a b c) = diagCoeff q a b • e a b c + swapCoeff q a b • e b a c)
    (hB : ∀ a b c, B (e a b c) = diagCoeff q b c • e a b c + swapCoeff q b c • e a c b)
    (a b c : Fin n) : A (B (A (e a b c))) = B (A (B (e a b c))) := by
  simp only [hA, hB, map_add, map_smul]
  rcases lt_trichotomy a b with hab | hab | hab <;>
    rcases lt_trichotomy b c with hbc | hbc | hbc <;>
    rcases lt_trichotomy a c with hac | hac | hac <;>
    first
    | (exfalso; omega)
    | (simp (discharger := omega) only [diagCoeff_of_eq, diagCoeff_of_gt, diagCoeff_of_lt,
        swapCoeff_of_eq, swapCoeff_of_ne]
       module)

/-- The multiple `q • Ř` of Jimbo's R-matrix satisfies the quadratic relation with the eigenvalues
`q ^ 2` and `-1`. -/
theorem smul_jimboRMatrix_mul_self (q : kˣ) (n : ℕ) :
    ((q : k) • jimboRMatrix q n) * ((q : k) • jimboRMatrix q n) =
      ((q : k) ^ 2 - 1) • ((q : k) • jimboRMatrix q n) +
        (q : k) ^ 2 • (1 : Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) := by
  have hq : (q : k) * ((q⁻¹ : kˣ) : k) = 1 := by simp
  rw [StandardForms.JimboHecke.scaled_mul_self q q n, mul_sub, hq, sq]

/-- The multiple `q • Ř` of Jimbo's R-matrix is bijective. -/
theorem bijective (q : kˣ) (n : ℕ) :
    Function.Bijective ((q : k) • jimboRMatrix q n) := by
  have h : ((q : k) • jimboRMatrix q n) * ((q : k) • jimboRMatrix q n) =
      ((q : k) ^ 2 - 1) • ((q : k) • jimboRMatrix q n) +
        ((q : k) * q) • (1 : Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) := by
    rw [smul_jimboRMatrix_mul_self, ← sq (q : k)]
  have hu := (StandardForms.JimboHecke.isUnit_and_skein
    (A := Module.End k ((Fin n → k) ⊗[k] (Fin n → k))) _ q h).1
  exact (Module.End.isUnit_iff _).1 hu

/-- The multiple `q • Ř` of Jimbo's R-matrix is a map of comodules. -/
theorem smul_comm_coact (q : kˣ) (n : ℕ) :
    (FDComod.tensorObj (vectorComodule q n) (vectorComodule q n)).coact ∘ₗ
        ((q : k) • jimboRMatrix q n) =
      ((q : k) • jimboRMatrix q n).rTensor (OqSL k q n).1 ∘ₗ
        (FDComod.tensorObj (vectorComodule q n) (vectorComodule q n)).coact := by
  rw [LinearMap.rTensor_smul, LinearMap.smul_comp]
  exact (LinearMap.comp_smul _ _ _).trans (congrArg _ (comm_coact q n))

end Braid

/-- Two linear maps on a fourfold tensor product agree when they agree on the products of three
basis vectors and any fourth vector. -/
theorem hom_ext_basis {Y Z : Type*} [AddCommGroup Y] [Module k Y] [AddCommGroup Z] [Module k Z]
    {f g : (Fin n → k) ⊗[k] ((Fin n → k) ⊗[k] ((Fin n → k) ⊗[k] Y)) →ₗ[k] Z}
    (h : ∀ a b c y, f (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k]
        (Pi.basisFun k (Fin n) c ⊗ₜ[k] y))) =
      g (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k]
        (Pi.basisFun k (Fin n) c ⊗ₜ[k] y)))) : f = g := by
  refine TensorProduct.ext ((Pi.basisFun k (Fin n)).ext fun a => ?_)
  refine TensorProduct.ext ((Pi.basisFun k (Fin n)).ext fun b => ?_)
  refine TensorProduct.ext ((Pi.basisFun k (Fin n)).ext fun c => ?_)
  exact LinearMap.ext fun y => h a b c y

section First

variable (J : vectorComodule q n ⊗ vectorComodule q n ≅ vectorComodule q n ⊗ vectorComodule q n)
  (hJ : FDComod.Hom.toLinearMap J.hom = (q : k) • jimboRMatrix q n)

include hJ in
/-- The operator `q • Ř` on the first two factors of `V ⊗ (V ⊗ Z)`. -/
theorem first_apply (Z : FDComod k (OqSL k q n).1) (a b : Fin n) (z : Z) :
    FDComod.Hom.toLinearMap (Pair.first J Z)
        (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k] z)) =
      diagCoeff q a b • (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k] z)) +
        swapCoeff q a b • (Pi.basisFun k (Fin n) b ⊗ₜ[k] (Pi.basisFun k (Fin n) a ⊗ₜ[k] z)) := by
  have h : FDComod.Hom.toLinearMap (Pair.first J Z)
      (Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k] z)) =
      TensorProduct.assoc k (Fin n → k) (Fin n → k) Z (FDComod.Hom.toLinearMap J.hom
        (Pi.basisFun k (Fin n) a ⊗ₜ[k] Pi.basisFun k (Fin n) b) ⊗ₜ[k] z) := rfl
  rw [h, hJ, smul_jimboRMatrix_basis]
  simp only [TensorProduct.add_tmul, map_add, ← TensorProduct.smul_tmul', map_smul,
    TensorProduct.assoc_tmul]

include hJ in
/-- **The braid relation.** The operators `q • Ř` on the first two and on the next two factors of
`V ⊗ (V ⊗ (V ⊗ Y))` satisfy the braid relation. -/
theorem first_braid (Y : FDComod k (OqSL k q n).1) :
    Pair.first J (vectorComodule q n ⊗ Y) ≫ vectorComodule q n ◁ Pair.first J Y ≫
        Pair.first J (vectorComodule q n ⊗ Y) =
      vectorComodule q n ◁ Pair.first J Y ≫ Pair.first J (vectorComodule q n ⊗ Y) ≫
        vectorComodule q n ◁ Pair.first J Y := by
  refine FDComod.hom_ext (hom_ext_basis fun a b c y => ?_)
  refine braid_coeff q (FDComod.Hom.toLinearMap (Pair.first J (vectorComodule q n ⊗ Y)))
    (FDComod.Hom.toLinearMap (vectorComodule q n ◁ Pair.first J Y))
    (fun a b c => Pi.basisFun k (Fin n) a ⊗ₜ[k] (Pi.basisFun k (Fin n) b ⊗ₜ[k]
      (Pi.basisFun k (Fin n) c ⊗ₜ[k] y))) (fun a b c => ?_) (fun a b c => ?_) a b c
  · exact first_apply J hJ (vectorComodule q n ⊗ Y) a b (Pi.basisFun k (Fin n) c ⊗ₜ[k] y)
  · have h := congrArg (fun v => Pi.basisFun k (Fin n) a ⊗ₜ[k] v) (first_apply J hJ Y b c y)
    simp only [TensorProduct.tmul_add, TensorProduct.tmul_smul] at h
    exact h

end First

end VectorRMatrix

end Published5
