/-
The two-dimensional representation of quantum `𝔰𝔩₂` with the torus of the weight lattice, and
its matrix coefficients.
-/
import Canon.Lemmas.QuantumGroup.Presentation
import Canon.Lemmas.QuantumGroup.CartanDatum
import Canon.Lemmas.QuantumGroup.RankOne
import Canon.QuantumInvariant.WeightForm
import Canon.RingTheory.HopfAlgebra.Quantized.CoordinateRing
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The vector representation of quantum `𝔰𝔩₂` with the weight lattice

Let `C = CartanDatum.rankOneFin (2 * m + 1)` be the Cartan datum of rank one with the symmetrizer
`d = 2 (m + 1)`, so that the form with `(α | α) = 2 d` takes the integer value
`(x | y) = (m + 1) x y` on the weights `x ω`, `y ω`.  The quantum group
`Uq k q (LatticeDatum.weightLattice C)` has the generators `E`, `F` and `K x` (`x` a weight).

* `QuantumGroup.Uq.vectorRep`: its representation on `k²` with `K x ↦ diag (q ^ ((m + 1) x),
  q ^ (-(m + 1) x))`, `E ↦ e₀₁`, `F ↦ e₁₀`, for `q ^ (4 (m + 1)) ≠ 1`.
* `QuantumGroup.Uq.vectorCoeff`: the matrix coefficients `u ↦ (vectorRep u) i j`, linear forms
  on the quantum group, with their values and their behaviour under the `K x`.
* `Algebra.comp_mem_restrictedDual`: a linear form on a finite-dimensional algebra, composed with
  an algebra map into it, lies in the restricted dual.
-/

namespace Algebra

/-- A linear form on a finite-dimensional algebra `B`, composed with an algebra map `A → B`,
lies in the restricted dual of `A`: it vanishes on the kernel of the map, a two-sided ideal of
finite codimension. -/
theorem comp_mem_restrictedDual {k A B : Type*} [Field k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [FiniteDimensional k B] (ρ : A →ₐ[k] B) (φ : Module.Dual k B) :
    φ ∘ₗ ρ.toLinearMap ∈ Algebra.restrictedDual k A := by
  refine ⟨RingHom.ker ρ.toRingHom, inferInstance, ?_, fun a ha => ?_⟩
  · have hker : (RingHom.ker ρ.toRingHom).restrictScalars k = LinearMap.ker ρ.toLinearMap := by
      ext a
      simp [RingHom.mem_ker]
    exact LinearEquiv.finiteDimensional
      ((Submodule.quotEquivOfEq _ _ hker).trans ρ.toLinearMap.quotKerEquivRange).symm
  · have h0 : ρ a = 0 := ha
    simp [h0]

end Algebra

namespace QuantumGroup

namespace CartanDatum

/-- The determinant of the Cartan matrix of a Cartan datum of rank one is `2`. -/
theorem index_rankOneFin (n : ℕ) : (rankOneFin n).index = 2 := by
  rw [index, Matrix.det_unique]
  rfl

/-- The scaled form of the Cartan datum of rank one with symmetrizer `n + 1`:
`(n + 1) x y` on the weights with coordinates `x`, `y`. -/
theorem scaledWeightForm_rankOneFin (n : ℕ) (x y : Fin 1 → ℤ) :
    (rankOneFin n).scaledWeightForm x y = (n + 1) * (x 0 * y 0) := by
  rw [scaledWeightForm, Matrix.adjugate_subsingleton]
  simp [rankOneFin, dotProduct, Matrix.mulVec]
  ring

/-- The form of the Cartan datum of rank one with symmetrizer `d = 2 (m + 1)` is integral on the
weight lattice: the quotient of the scaled form by the determinant `2` of the Cartan matrix is
`(x | y) = (m + 1) x y`. -/
theorem scaledWeightForm_rankOneFin_ediv (m : ℕ) (x y : Fin 1 → ℤ) :
    (rankOneFin (2 * m + 1)).scaledWeightForm x y / (rankOneFin (2 * m + 1)).index =
      ((m : ℤ) + 1) * (x 0 * y 0) := by
  rw [scaledWeightForm_rankOneFin, index_rankOneFin]
  have h : ((2 * m + 1 : ℕ) : ℤ) + 1 = 2 * ((m : ℤ) + 1) := by
    push_cast
    ring
  rw [h, mul_assoc, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]

end CartanDatum

namespace Uq

variable (k : Type*) [Field k] (q : kˣ) (m : ℕ)

/-- The weights `ω` and `-ω` of the two basis vectors of the vector representation, in the
coordinate of the fundamental weight. -/
def vectorWeight : Fin 2 → Fin 1 → ℤ :=
  ![fun _ => 1, fun _ => -1]

/-- The matrix of `K x` in the vector representation: the diagonal matrix with entries
`q ^ ((m + 1) x)` and `q ^ (-(m + 1) x)`. -/
def vectorK (x : Fin 1 → ℤ) : Matrix (Fin 2) (Fin 2) k :=
  !![((q ^ ((m + 1 : ℤ) * x 0) : kˣ) : k), 0; 0, ((q ^ (-((m + 1 : ℤ) * x 0)) : kˣ) : k)]

/-- `K 0 = 1` in the vector representation. -/
theorem vectorK_zero : vectorK k q m 0 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [vectorK]

/-- `K x K y = K (x + y)` in the vector representation. -/
theorem vectorK_mul (x y : Fin 1 → ℤ) :
    vectorK k q m x * vectorK k q m y = vectorK k q m (x + y) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [vectorK, Matrix.mul_apply, Fin.sum_univ_two, mul_add, zpow_add, mul_comm]

/-- `q ^ (d x) = q ^ ((m + 1) x) * q ^ ((m + 1) x)` for the symmetrizer `d = 2 (m + 1)`. -/
theorem zpow_symmetrizer_mul (x : Fin 1 → ℤ) (i : Fin 1) :
    (q : k) ^ ((2 * (m : ℤ) + 1 + 1) * x i) =
      (q : k) ^ (((m : ℤ) + 1) * x 0) * (q : k) ^ (((m : ℤ) + 1) * x 0) := by
  rw [Subsingleton.elim i 0, ← zpow_add₀ q.ne_zero]
  congr 1
  ring

/-- `q ^ d - q ^ (-d)` is not zero when `q ^ (2 d) ≠ 1`, for the symmetrizer `d = 2 (m + 1)`. -/
theorem pow_symmetrizer_sub_inv_ne_zero (hq : (q : k) ^ (4 * (m + 1)) ≠ 1) :
    (q : k) ^ (2 * m + 1 + 1) - ((q : k) ^ (2 * m + 1 + 1))⁻¹ ≠ 0 := by
  have h0 : (q : k) ^ (2 * m + 1 + 1) ≠ 0 := pow_ne_zero _ q.ne_zero
  intro h
  apply hq
  have h1 : (q : k) ^ (2 * m + 1 + 1) * (q : k) ^ (2 * m + 1 + 1) = 1 := by
    field_simp at h
    linear_combination h
  rw [← h1, ← pow_add]
  congr 1
  ring

/-- The two-dimensional representation of the quantum group of rank one with symmetrizer
`d = 2 (m + 1)` and the torus of the weight lattice, for `q ^ (2 d) ≠ 1`: on the basis `v₀`, `v₁`
of weights `ω`, `-ω` one has `K x v₀ = q ^ ((m + 1) x) v₀`, `K x v₁ = q ^ (-(m + 1) x) v₁`,
`E v₁ = v₀`, `F v₀ = v₁` and `E v₀ = 0 = F v₁`. -/
noncomputable def vectorRep (hq : (q : k) ^ (4 * (m + 1)) ≠ 1) :
    Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1))) →ₐ[k]
      Matrix (Fin 2) (Fin 2) k :=
  lift (fun _ => !![0, 1; 0, 0]) (fun _ => !![0, 0; 1, 0]) (vectorK k q m) (vectorK_zero k q m)
    (vectorK_mul k q m)
    (fun x i => by
      have h0 : (q : k) ^ (((m : ℤ) + 1) * x 0) ≠ 0 := zpow_ne_zero _ q.ne_zero
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [vectorK, Matrix.mul_apply, Fin.sum_univ_two]
      rw [zpow_symmetrizer_mul, mul_assoc, mul_inv_cancel₀ h0, mul_one])
    (fun x i => by
      have h0 : (q : k) ^ (((m : ℤ) + 1) * x 0) ≠ 0 := zpow_ne_zero _ q.ne_zero
      ext a b
      fin_cases a <;> fin_cases b <;>
        simp [vectorK, Matrix.mul_apply, Fin.sum_univ_two]
      rw [zpow_symmetrizer_mul, mul_inv, mul_assoc, inv_mul_cancel₀ h0, mul_one])
    (fun i => by
      have h0 := pow_symmetrizer_sub_inv_ne_zero k q m hq
      have h1 : (q : k) ^ (((m : ℤ) + 1) * (CartanDatum.rankOneFin (2 * m + 1)).cartan 0 i) =
          (q : k) ^ (2 * m + 1 + 1) := by
        rw [← zpow_natCast]
        congr 1
        change ((m : ℤ) + 1) * 2 = _
        push_cast
        ring
      ext a b
      fin_cases a <;> fin_cases b <;> simp [vectorK]
      · rw [h1, inv_mul_cancel₀ h0]
      · rw [h1, ← neg_sub ((q : k) ^ (2 * m + 1 + 1)), mul_neg, inv_mul_cancel₀ h0])
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)
    (fun i j hij => absurd (Subsingleton.elim i j) hij)

variable (hq : (q : k) ^ (4 * (m + 1)) ≠ 1)

/-- The vector representation sends `K x` to the diagonal matrix `vectorK x`. -/
@[simp]
theorem vectorRep_K (x : Fin 1 → ℤ) :
    vectorRep k q m hq (K k q _ x) = vectorK k q m x :=
  lift_K ..

/-- The vector representation sends `E` to the matrix unit `e₀₁`. -/
@[simp]
theorem vectorRep_E (i : Fin 1) : vectorRep k q m hq (E k q _ i) = !![0, 1; 0, 0] :=
  lift_E ..

/-- The vector representation sends `F` to the matrix unit `e₁₀`. -/
@[simp]
theorem vectorRep_F (i : Fin 1) : vectorRep k q m hq (F k q _ i) = !![0, 0; 1, 0] :=
  lift_F ..

/-- The matrix of `K x` is diagonal, with the entry `q ^ ((m + 1) (x | wt a))` at the basis
vector `a` of weight `wt a = ± ω`. -/
theorem vectorK_eq_diagonal (x : Fin 1 → ℤ) :
    vectorK k q m x = Matrix.diagonal fun a =>
      ((q ^ (((m : ℤ) + 1) * (x 0 * vectorWeight a 0)) : kˣ) : k) := by
  ext a b
  fin_cases a <;> fin_cases b <;> simp [vectorK, vectorWeight]

/-- The matrix coefficient `u ↦ (vectorRep u) i j` of the vector representation, a linear form on
the quantum group. -/
noncomputable def vectorCoeff (i j : Fin 2) :
    Module.Dual k (Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1)))) :=
  Matrix.entryLinearMap k k i j ∘ₗ (vectorRep k q m hq).toLinearMap

/-- The value of a matrix coefficient is the entry of the representing matrix. -/
theorem vectorCoeff_apply (i j : Fin 2)
    (u : Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1)))) :
    vectorCoeff k q m hq i j u = vectorRep k q m hq u i j :=
  rfl

/-- The matrix coefficients of the vector representation lie in the restricted dual: they vanish
on the kernel of the representation. -/
theorem vectorCoeff_mem_restrictedDual (i j : Fin 2) :
    vectorCoeff k q m hq i j ∈ Algebra.restrictedDual k
      (Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1)))) :=
  Algebra.comp_mem_restrictedDual _ _

/-- The matrix coefficient `c i j` is a weight vector for the two actions of the torus:
`c i j (K x u K y) = q ^ ((m + 1) (x wt(i) + y wt(j))) c i j (u)`, where the basis vectors have
the weights `wt 0 = ω` and `wt 1 = -ω`. -/
theorem vectorCoeff_K_mul_mul_K (i j : Fin 2) (x y : Fin 1 → ℤ)
    (u : Uq k q (LatticeDatum.weightLattice (CartanDatum.rankOneFin (2 * m + 1)))) :
    vectorCoeff k q m hq i j (K k q _ x * (u * K k q _ y)) =
      ((q ^ (((m : ℤ) + 1) * (x 0 * vectorWeight i 0) +
        ((m : ℤ) + 1) * (y 0 * vectorWeight j 0)) : kˣ) : k) * vectorCoeff k q m hq i j u := by
  simp only [vectorCoeff_apply, map_mul, vectorRep_K, vectorK_eq_diagonal, Matrix.diagonal_mul,
    Matrix.mul_diagonal, zpow_add, Units.val_mul]
  ring

/-- `c 0 0 (1) = 1`. -/
theorem vectorCoeff_zero_zero_one : vectorCoeff k q m hq 0 0 1 = 1 := by
  simp [vectorCoeff_apply]

/-- `c 0 1 (E) = 1`. -/
theorem vectorCoeff_zero_one_E (i : Fin 1) : vectorCoeff k q m hq 0 1 (E k q _ i) = 1 := by
  simp [vectorCoeff_apply]

/-- `c 1 0 (F) = 1`. -/
theorem vectorCoeff_one_zero_F (i : Fin 1) : vectorCoeff k q m hq 1 0 (F k q _ i) = 1 := by
  simp [vectorCoeff_apply]

end Uq

end QuantumGroup
