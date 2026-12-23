/-
Nilpotent elements of symmetric algebras.
-/
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basis
import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Fibres of symmetric algebras

The fibres of a symmetric algebra at maximal ideals are polynomial rings over fields.  So nilpotent
elements of the algebra vanish there.

## Main result

* `SymmetricAlgebra.nilradical_le_map`
-/

/-- Nilpotent elements of a symmetric algebra vanish on fibres. -/
theorem SymmetricAlgebra.nilradical_le_map {A N : Type*} [CommRing A] [AddCommGroup N] [Module A N]
    (m : Ideal A) [m.IsMaximal] :
    nilradical (SymmetricAlgebra A N) ≤ m.map (algebraMap A (SymmetricAlgebra A N)) := by
  set J := m.map (algebraMap A (SymmetricAlgebra A N))
  let : Algebra (A ⧸ m) (SymmetricAlgebra A N ⧸ J) :=
    (Ideal.quotientMap J (algebraMap A _) Ideal.le_comap_map).toAlgebra
  have : IsScalarTower A (A ⧸ m) (SymmetricAlgebra A N ⧸ J) := .of_algebraMap_eq fun _ => rfl
  let φ : SymmetricAlgebra A N →ₐ[A] SymmetricAlgebra (A ⧸ m) (N ⧸ (m • ⊤ : Submodule A N)) :=
    lift ((ι (A ⧸ m) _).restrictScalars A ∘ₗ (m • ⊤ : Submodule A N).mkQ)
  let g : (N ⧸ (m • ⊤ : Submodule A N)) →ₗ[A] SymmetricAlgebra A N ⧸ J :=
    Submodule.liftQ _ ((Ideal.Quotient.mkₐ A J).toLinearMap ∘ₗ ι A N) <|
      Submodule.smul_le.2 fun a ha n _ => by
        have h := J.mul_mem_right (ι A N n) (Ideal.mem_map_of_mem _ ha)
        rw [← Algebra.smul_def, ← map_smul] at h
        exact Ideal.Quotient.eq_zero_iff_mem.2 h
  let ψ : SymmetricAlgebra (A ⧸ m) (N ⧸ (m • ⊤ : Submodule A N)) →ₐ[A ⧸ m]
      SymmetricAlgebra A N ⧸ J := lift (g.extendScalarsOfSurjective Ideal.Quotient.mk_surjective)
  have h : (ψ.restrictScalars A).comp φ = Ideal.Quotient.mkₐ A J := by
    ext x
    simp [φ, ψ, g]
  have : Module.Free (A ⧸ m) (N ⧸ (m • ⊤ : Submodule A N)) :=
    let := Ideal.Quotient.field m
    .of_basis (.ofVectorSpace _ _)
  intro x hx
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk A, ← h, AlgHom.comp_apply,
    ((mem_nilradical.1 hx).map φ).eq_zero, map_zero]
