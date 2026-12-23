import Canon.Other.Proofs.Category.Pivotal
import Canon.Other.Proofs.Category.ScalarEnd

/-!
# The product of the two quantum traces at a simple object
-/

open CategoryTheory MonoidalCategory

namespace Canon

universe w v u

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Abelian C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [IsFusionCategory k C]

/-- At an object with scalar endomorphisms the product of the left trace of an isomorphism with the
double dual and the right trace of its inverse does not depend on the isomorphism. -/
theorem endScalar_quantumTraces_eq {X : C} [HasScalarEnd_o k X] (ψ a : X ≅ (Xᘁ)ᘁ) :
    endScalar k (leftQuantumTrace ψ.hom) * endScalar k (rightQuantumTrace ψ.inv) =
      endScalar k (leftQuantumTrace a.hom) * endScalar k (rightQuantumTrace a.inv) := by
  set c := endScalar k (a.hom ≫ ψ.inv) with hc
  set d := endScalar k (ψ.hom ≫ a.inv) with hd
  have hdc : d * c = 1 := by
    rw [hd, hc, ← endScalar_comp]
    simp
  have ha : a.hom = c • ψ.hom := by
    rw [← Category.comp_id a.hom, ← ψ.inv_hom_id, ← Category.assoc,
      ← endScalar_smul_id (k := k) (a.hom ≫ ψ.inv), Linear.smul_comp, Category.id_comp]
  have ha' : a.inv = d • ψ.inv := by
    rw [← Category.id_comp a.inv, ← ψ.inv_hom_id, Category.assoc,
      ← endScalar_smul_id (k := k) (ψ.hom ≫ a.inv), Linear.comp_smul, Category.comp_id]
  have hl : leftQuantumTrace a.hom = c • leftQuantumTrace ψ.hom := by
    simp [leftQuantumTrace, ha]
  have hr : rightQuantumTrace a.inv = d • rightQuantumTrace ψ.inv := by
    simp [rightQuantumTrace, ha']
  rw [hl, hr, endScalar_smul, endScalar_smul, mul_mul_mul_comm, mul_comm c, hdc, one_mul]

end Canon
