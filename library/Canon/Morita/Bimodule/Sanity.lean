/-
Tests for bimodules over algebras: the regular bimodule, column vectors over a matrix algebra,
a pair of actions that is not a bimodule, and the maps of the regular bimodule.
-/
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Canon.Morita.Bimodule

namespace Morita.BimoduleSanity

open MulOpposite Matrix

/-- The left action of a bimodule is an action: `(a * a') · x = a · (a' · x)`. -/
theorem lsmul_mul_apply (k A B X : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) (a a' : A) (x : X) :
    s.lsmul (a * a') x = s.lsmul a (s.lsmul a' x) := by
  rw [map_mul, Module.End.mul_apply]

/-- The right action of a bimodule is a right action: `x · (b * b') = (x · b) · b'`. -/
theorem rsmul_mul_apply (k A B X : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) (b b' : B) (x : X) :
    s.rsmul (op (b * b')) x = s.rsmul (op b') (s.rsmul (op b) x) := by
  rw [op_mul, map_mul, Module.End.mul_apply]

/-- The units act as the identity. -/
theorem lsmul_one_rsmul_one_apply (k A B X : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) (x : X) :
    s.lsmul 1 x = x ∧ s.rsmul (op 1) x = x := by
  rw [map_one, op_one, map_one]
  exact ⟨rfl, rfl⟩

/-- The ground ring acts the same through `A`, through `B` and directly. -/
theorem lsmul_algebraMap_rsmul_algebraMap_apply (k A B X : Type) [CommRing k] [Ring A]
    [Algebra k A] [Ring B] [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X)
    (r : k) (x : X) :
    s.lsmul (algebraMap k A r) x = r • x ∧ s.rsmul (op (algebraMap k B r)) x = r • x := by
  constructor
  · rw [AlgHom.commutes]
    rfl
  · rw [← MulOpposite.algebraMap_apply, AlgHom.commutes]
    rfl

/-- In a bimodule, `(a · x) · b = a · (x · b)`. -/
theorem rsmul_lsmul_apply (k A B X : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup X] [Module k X] (s : Bimodule k A B X) (a : A) (b : B) (x : X) :
    s.rsmul (op b) (s.lsmul a x) = s.lsmul a (s.rsmul (op b) x) :=
  (s.lsmul_rsmul a (op b) x).symm

/-- Mathlib's form of an `(A, B)`-bimodule over `k`: on a `k`-module, module structures over `A`
and over `Bᵐᵒᵖ` that are compatible with that over `k` and whose actions commute. They are the
two actions of a bimodule structure. -/
theorem exists_bimodule_of_module (k A B X : Type) [CommRing k] [Ring A] [Algebra k A] [Ring B]
    [Algebra k B] [AddCommGroup X] [Module k X] [Module A X] [Module Bᵐᵒᵖ X]
    [IsScalarTower k A X] [IsScalarTower k Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X] :
    ∃ s : Bimodule k A B X, (∀ a x, s.lsmul a x = a • x) ∧ ∀ b x, s.rsmul b x = b • x :=
  ⟨⟨Algebra.lsmul k k X, Algebra.lsmul k k X, fun a b x => smul_comm a b x⟩,
    fun _ _ => rfl, fun _ _ => rfl⟩

/-- Over `k = ℤ` the notion is that of a bimodule over two rings: on an abelian group, a left
module structure over `A` and a right module structure over `B` (a module structure over
`Bᵐᵒᵖ`) whose actions commute are the two actions of a bimodule structure over `ℤ`. -/
theorem exists_bimodule_int (A B X : Type) [Ring A] [Ring B] [AddCommGroup X] [Module A X]
    [Module Bᵐᵒᵖ X] [SMulCommClass A Bᵐᵒᵖ X] :
    ∃ s : Bimodule ℤ A B X, (∀ a x, s.lsmul a x = a • x) ∧ ∀ b x, s.rsmul b x = b • x :=
  exists_bimodule_of_module ℤ A B X

/-- In the regular bimodule of the `2 × 2` rational matrices, `a · x · b` is the product
`a * x * b`. -/
theorem regular_matrix_apply (a x b : Matrix (Fin 2) (Fin 2) ℚ) :
    (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).rsmul (op b)
        ((Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)).lsmul a x) = a * x * b :=
  rfl

/-- The column vectors of length two, as a bimodule over the `2 × 2` rational matrices on the
left and over the rationals on the right. -/
def columns : Bimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) ℚ (Fin 2 → ℚ) where
  lsmul := (Matrix.toLinAlgEquiv' : Matrix (Fin 2) (Fin 2) ℚ ≃ₐ[ℚ] _).toAlgHom
  rsmul := (Algebra.lsmul ℚ ℚ (Fin 2 → ℚ)).comp (AlgEquiv.toOpposite ℚ ℚ).symm.toAlgHom
  lsmul_rsmul a b x := by
    simp

/-- The matrices act on the column vectors by the product of a matrix and a vector, and the
rationals by scaling. -/
theorem columns_apply (a : Matrix (Fin 2) (Fin 2) ℚ) (r : ℚ) (v : Fin 2 → ℚ) :
    columns.lsmul a v = a *ᵥ v ∧ columns.rsmul (op r) v = r • v :=
  ⟨rfl, rfl⟩

/-- Left multiplication and left multiplication by the transpose are two actions of the
`2 × 2` rational matrices on themselves that do not commute: they are not the two actions of
a bimodule. -/
theorem not_exists_bimodule_mul_transpose :
    ¬ ∃ s : Bimodule ℚ (Matrix (Fin 2) (Fin 2) ℚ) (Matrix (Fin 2) (Fin 2) ℚ)
        (Matrix (Fin 2) (Fin 2) ℚ),
      (∀ a x, s.lsmul a x = a * x) ∧ ∀ b x, s.rsmul (op b) x = bᵀ * x := by
  rintro ⟨s, hl, hr⟩
  have h := s.lsmul_rsmul !![0, 1; 0, 0] (op !![0, 1; 0, 0]) 1
  rw [hr, hl, hl, hr] at h
  have h' := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- The identity is a map of bimodules, and so is the composite of two such maps. -/
theorem isHom_id_comp (f g : Matrix (Fin 2) (Fin 2) ℚ →ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ)
    (hf : Bimodule.IsHom (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)) f)
    (hg : Bimodule.IsHom (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)) g) :
    Bimodule.IsHom (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)) LinearMap.id ∧
      Bimodule.IsHom (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
        (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ)) (g ∘ₗ f) :=
  ⟨Bimodule.IsHom.id _, hf.comp hg⟩

/-- The maps of the regular bimodule of `A` to itself are the multiplications by the central
elements of `A`. -/
theorem isHom_regular_iff (k A : Type) [CommRing k] [Ring A] [Algebra k A] (f : A →ₗ[k] A) :
    Bimodule.IsHom (Bimodule.regular k A) (Bimodule.regular k A) f ↔
      ∃ z ∈ Subalgebra.center k A, ∀ x, f x = z * x := by
  constructor
  · rintro ⟨hl, hr⟩
    refine ⟨f 1, Subalgebra.mem_center_iff.2 fun b => ?_, fun x => ?_⟩
    · have h₁ := hl b 1
      have h₂ := hr (op b) 1
      simp only [Bimodule.regular_lsmul_apply, Bimodule.regular_rsmul_apply, mul_one, one_mul,
        unop_op] at h₁ h₂
      rw [← h₁, h₂]
    · have h₂ := hr (op x) 1
      simpa only [Bimodule.regular_rsmul_apply, one_mul, unop_op] using h₂
  · rintro ⟨z, hz, hf⟩
    rw [Subalgebra.mem_center_iff] at hz
    refine ⟨fun a x => ?_, fun b x => ?_⟩
    · simp only [Bimodule.regular_lsmul_apply, hf, ← mul_assoc, hz a]
    · simp only [Bimodule.regular_rsmul_apply, hf, mul_assoc]

/-- Left multiplication by a matrix unit is not a map of the regular bimodule of the `2 × 2`
rational matrices: it does not commute with the left action. -/
theorem not_isHom_mulLeft :
    ¬ Bimodule.IsHom (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (LinearMap.mulLeft ℚ (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℚ)) := by
  rintro ⟨hl, -⟩
  have h := hl !![0, 0; 1, 0] 1
  simp only [Bimodule.regular_lsmul_apply, LinearMap.mulLeft_apply, mul_one] at h
  have h' := congrFun (congrFun h 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at h'

/-- The inverse of a bijective map of bimodules is a map of bimodules: the inverse of the
multiplication by an invertible central element. -/
theorem isHom_symm_smul (r : ℚˣ) :
    Bimodule.IsHom (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (Bimodule.regular ℚ (Matrix (Fin 2) (Fin 2) ℚ))
      (LinearEquiv.smulOfUnit r :
        Matrix (Fin 2) (Fin 2) ℚ ≃ₗ[ℚ] Matrix (Fin 2) (Fin 2) ℚ).symm.toLinearMap :=
  Bimodule.IsHom.symm ⟨fun a x => by simp [LinearEquiv.smulOfUnit, Units.smul_def],
    fun b x => by simp [LinearEquiv.smulOfUnit, Units.smul_def]⟩

end Morita.BimoduleSanity
