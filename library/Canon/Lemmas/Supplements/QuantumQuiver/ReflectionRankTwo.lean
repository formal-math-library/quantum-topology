/-
The reflection equation algebra and the quantum plane written out in two coordinates.
-/
import Canon.Lemmas.QuantumGroup.QuiverFrobenius.ReflectionIndependence
import Canon.QuantumGroup.QuantumQuiver.FrobeniusEmbedding
import Mathlib.Tactic.Module

/-!
# The reflection equation in two coordinates

For a matrix with the entries `a b` and `c d` the reflection equation is a list of six exchange
relations (`isReflection_two_iff`).  The monodromy of the vector representation is a solution in
`2 × 2` matrices (`monodromyTwo`).  So the reflection equation algebra is not commutative if `q² ≠ 1`
(`not_commute_reflGen`), and at a root of unity of odd order `ℓ` the power `a ^ ℓ` is not central:
the powers of the entries are not the matrix of `ℓ`-th powers (`not_isPowerMatrix_map_pow`).
-/

noncomputable section

open Matrix QuantumGroup QuantumGroup.QuiverFrobenius

namespace Supplements

section Relations

variable {k : Type*} [CommRing k] {q : kˣ} {B : Type*} [Ring B] [Algebra k B]

/-- **The reflection equation for `2 × 2` matrices** consists of six exchange relations. -/
theorem isReflection_two_iff (A : Matrix (Fin 2) (Fin 2) B) : IsReflection q A ↔
    A 1 1 * A 0 1 = ((q : k) ^ 2) • (A 0 1 * A 1 1) ∧
    A 1 0 * A 1 1 = ((q : k) ^ 2) • (A 1 1 * A 1 0) ∧
    A 0 0 * A 1 1 = A 1 1 * A 0 0 ∧
    (q : k) • (A 0 1 * A 0 0 - A 0 0 * A 0 1) = ((q : k) - ↑q⁻¹) • (A 0 1 * A 1 1) ∧
    (q : k) • (A 0 0 * A 1 0 - A 1 0 * A 0 0) = ((q : k) - ↑q⁻¹) • (A 1 1 * A 1 0) ∧
    (q : k) • (A 0 1 * A 1 0 - A 1 0 * A 0 1) =
      ((q : k) - ↑q⁻¹) • (A 1 1 * A 1 1 - A 1 1 * A 0 0) := by
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  unfold IsReflection
  rw [← Matrix.ext_iff]
  simp only [Prod.forall, Fin.forall_fin_two]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, glRMatrix, Matrix.one_apply,
    Algebra.algebraMap_eq_smul_one, add_mul]
  generalize (q : k) = t at *
  generalize (↑q⁻¹ : k) = s at *
  generalize A 1 1 * A 0 1 = db
  generalize A 0 1 * A 1 1 = bd
  generalize A 1 0 * A 1 1 = cd
  generalize A 1 1 * A 1 0 = dc
  generalize A 0 0 * A 1 1 = ad
  generalize A 1 1 * A 0 0 = da
  generalize A 0 1 * A 0 0 = ba
  generalize A 0 0 * A 0 1 = ab
  generalize A 0 0 * A 1 0 = ac
  generalize A 1 0 * A 0 0 = ca
  generalize A 0 1 * A 1 0 = bc
  generalize A 1 0 * A 0 1 = cb
  generalize A 1 1 * A 1 1 = dd
  constructor
  · rintro ⟨⟨⟨⟨-, -⟩, e1⟩, ⟨-, -⟩, e2, -⟩, ⟨⟨e3, -⟩, e4, e5⟩, -, e6⟩
    refine ⟨?_, ?_, e4.symm, ?_, ?_, ?_⟩
    · linear_combination (norm := module) e5
    · linear_combination (norm := module) -e6
    · linear_combination (norm := module) e1
    · linear_combination (norm := module) -e3
    · linear_combination (norm := module) e2
  · rintro ⟨rfl, rfl, rfl, e1, e2, e3⟩
    refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · module
    · linear_combination (norm := skip) (-s) • e1
      match_scalars <;> first | ring1 | linear_combination hq
    · linear_combination (norm := module) e1
    · linear_combination (norm := skip) s • e2
      match_scalars <;> first | ring1 | linear_combination -hq
    · module
    · linear_combination (norm := module) e3
    · match_scalars; linear_combination -t * hq
    · linear_combination (norm := module) -e2
    · linear_combination (norm := module) -e3
    · rfl
    · module
    · match_scalars; linear_combination t * hq
    · module

/-- The relation of the quantum plane in two coordinates. -/
theorem isPlane_two_iff (z : Matrix (Fin 1) (Fin 2) B) :
    IsPlane q z ↔ z 0 0 * z 0 1 = (q : k) • (z 0 1 * z 0 0) :=
  ⟨fun h => h 0 1 (by decide), fun h i j hij => by
    obtain ⟨rfl, rfl⟩ : i = 0 ∧ j = 1 := by omega
    exact h⟩

end Relations

section Monodromy

variable {k : Type*} [CommRing k] (q : kˣ)

/-- The monodromy `R₂₁ R` of the vector representation, as a matrix of matrices. -/
def monodromyTwo : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) k) :=
  let c : k := (q : k) - ↑q⁻¹
  !![!![(q : k) ^ 2, 0; 0, 1 + c ^ 2], !![0, 0; c, 0]; !![0, c; 0, 0], !![1, 0; 0, (q : k) ^ 2]]

/-- Its inverse. -/
def monodromyTwoInv : Matrix (Fin 2) (Fin 2) (Matrix (Fin 2) (Fin 2) k) :=
  let c : k := (q : k) - ↑q⁻¹
  !![!![(↑q⁻¹ : k) ^ 2, 0; 0, 1], !![0, 0; -c, 0];
    !![0, -c; 0, 0], !![1 + c ^ 2, 0; 0, (↑q⁻¹ : k) ^ 2]]

/-- The monodromy solves the reflection equation. -/
theorem isReflection_monodromyTwo : IsReflection q (monodromyTwo q) := by
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  rw [isReflection_two_iff]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [monodromyTwo, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The two matrices are inverse to each other. -/
theorem monodromyTwo_mul_inv : monodromyTwo q * monodromyTwoInv q = 1 ∧
    monodromyTwoInv q * monodromyTwo q = 1 := by
  have hq : (q : k) * ↑q⁻¹ = 1 := q.mul_inv
  constructor <;> ext a b i j <;> fin_cases a <;> fin_cases b <;> fin_cases i <;> fin_cases j <;>
    simp [monodromyTwo, monodromyTwoInv, Matrix.mul_apply, Fin.sum_univ_two] <;> grind

/-- The representation of the reflection equation algebra on the plane. -/
def monodromyTwoHom : ReflectionAlgebra q 2 →ₐ[k] Matrix (Fin 2) (Fin 2) k :=
  reflectionLift _ _ (isReflection_monodromyTwo q) (monodromyTwo_mul_inv q).1
    (monodromyTwo_mul_inv q).2

/-- A generator acts as the entry of the monodromy. -/
theorem monodromyTwoHom_reflGen (i j : Fin 2) :
    monodromyTwoHom q (reflGen q 2 i j) = monodromyTwo q i j := reflectionLift_gen _ _ _ i j

end Monodromy

/-- The reflection equation algebra of rank two is not commutative if `q² ≠ 1`. -/
theorem not_commute_reflGen {k : Type*} [Field k] {q : kˣ} (hq : (q : k) ^ 2 ≠ 1) :
    ¬ Commute (reflGen q 2 0 1) (reflGen q 2 1 1) := fun h => by
  have e := congrFun (congrFun (h.map (monodromyTwoHom q)).eq 1) 0
  simp only [monodromyTwoHom_reflGen] at e
  simp [monodromyTwo, Matrix.mul_apply, Fin.sum_univ_two] at e
  have hi := q.mul_inv
  grind

/-- At a primitive root of unity of odd order `ℓ` the power `a ^ ℓ` of the first entry is not
central. -/
theorem not_commute_pow_reflGen {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    ¬ Commute (reflGen q 2 0 0 ^ ℓ) (reflGen q 2 0 1) := fun h => by
  have e := congrFun (congrFun (h.map (monodromyTwoHom q)).eq 1) 0
  have hc : (q : ℂ) - (q : ℂ)⁻¹ ≠ 0 := by simpa using sub_inv_ne_zero_of_odd hℓ hℓ1 hq
  have hd : monodromyTwo q 0 0 = Matrix.diagonal ![(q : ℂ) ^ 2, 1 + ((q : ℂ) - ↑q⁻¹) ^ 2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [monodromyTwo]
  rw [map_pow, monodromyTwoHom_reflGen, monodromyTwoHom_reflGen, hd, Matrix.diagonal_pow,
    Matrix.diagonal_mul, Matrix.mul_diagonal] at e
  simp only [monodromyTwo, cons_val_one, cons_val_zero, cons_val', of_apply, cons_val_fin_one,
    Units.val_inv_eq_inv_val, Pi.pow_apply] at e
  rw [← pow_mul, mul_comm 2, pow_mul, hq.pow_eq_one, one_pow, mul_one, mul_eq_right₀ hc] at e
  have hi : (q : ℂ)⁻¹ = star (q : ℂ) := Complex.inv_eq_conj (hq.norm'_eq_one (by omega))
  obtain ⟨r, hr⟩ := Complex.conj_eq_iff_real.1 (show star (1 + ((q : ℂ) - (q : ℂ)⁻¹) ^ 2) = _ by
    rw [hi, star_add, star_one, star_pow, star_sub, star_star]; ring)
  rw [hr] at e
  have h1 : r = 1 := hℓ.strictMono_pow.injective (by simpa using mod_cast e)
  rw [h1, Complex.ofReal_one, add_eq_left] at hr
  exact hc (pow_eq_zero_iff (by norm_num) |>.1 hr)

/-- The matrix of the powers `A_ij ^ ℓ` is not the matrix of `ℓ`-th powers. -/
theorem not_isPowerMatrix_map_pow {q : ℂˣ} {ℓ : ℕ} (hℓ : Odd ℓ) (hℓ1 : 1 < ℓ)
    (hq : IsPrimitiveRoot (q : ℂ) ℓ) : ¬ IsPowerMatrix q ℓ ((reflGen q 2).map (· ^ ℓ)) := fun h =>
  not_commute_pow_reflGen hℓ hℓ1 hq <| (Subalgebra.mem_center_iff.1
    ((congrFun (congrFun (h.eq_reflectionCoeff hℓ1) 0) 0) ▸
      reflectionCoeff_mem_center hq hℓ hℓ1 0 0 : reflGen q 2 0 0 ^ ℓ ∈ _) _).symm

end Supplements
