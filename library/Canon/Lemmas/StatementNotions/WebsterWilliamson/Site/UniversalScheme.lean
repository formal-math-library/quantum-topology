import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.BraidAtlas
import Canon.StatementNotions.WebsterWilliamson.LisseEtale
import Mathlib.RingTheory.RingHom.FiniteType

/-!
# The universal scheme over the stack of a closed braid

The space of a closed braid is an irreducible scheme over the quotient stack, and all schemes over
the quotient stack have maps to it.

## Main definitions

* `WebsterWilliamson.braidStack.universalScheme w k F`: the space over an algebraic extension `F` of
  the base field.
-/

open CategoryTheory Matrix

noncomputable section

namespace WebsterWilliamson.braidStack

open QuotientStack QuotientStack.LisseEtale

variable {n : ℕ} (w : List (Fin (n - 1) × Bool)) (k F : Type) [Field k] [Field F] [Algebra k F]

/-- The identity matrices are invertible. -/
theorem determinant_ne_zero : determinant w F ≠ 0 := fun h ↦ by
  let v (i : Place w) : F := (1 : Matrix (Fin n) (Fin n) F) i.1.2.1 i.1.2.2
  have h' : IsUnit (MvPolynomial.eval v (determinant w F)) := by
    refine (isUnit_map_determinant _).2 fun a ↦ ?_
    have h₁ : blockMatrix v a = 1 := blockMatrix_entries (fun _ ↦ 1) a
    simp [h₁]
  simp [h] at h'

instance : IsDomain (CoordinateRing w F) :=
  IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors (determinant_ne_zero w F))

variable [Algebra.IsAlgebraic k F] [PerfectField k]

/-- The universal point over an algebraic extension is smooth. -/
theorem isSmooth_universalPoint : IsSmooth (S := braidStack w k) (universalPoint w F) := by
  intro B _ _ I hI y f g h
  have : Algebra.FormallyEtale k F := .of_isSeparable k F
  obtain ⟨e, he⟩ := Algebra.FormallySmooth.comp_surjective k F I hI
    (f.comp (IsScalarTower.toAlgHom k F (CoordinateRing w F)))
  let : Algebra F B := e.toRingHom.toAlgebra
  let f₁ : CoordinateRing w F →ₐ[F] B ⧸ I := ⟨f.toRingHom, fun c ↦ congr($he c).symm⟩
  obtain ⟨f', g', h₁, h₂, h₃⟩ := (isAtlas_universalPoint w F).1 B I hI y f₁ g h
  refine ⟨⟨f'.toRingHom, fun c ↦ ?_⟩, g', AlgHom.ext fun x ↦ congr($h₁ x), h₂, h₃⟩
  rw [IsScalarTower.algebraMap_apply k F (CoordinateRing w F)]
  exact (f'.commutes _).trans (e.commutes c)

/-- The universal point over an algebraic extension, as a scheme over the quotient stack. -/
def universalScheme : LisseEtale (braidStack w k) F :=
  ⟨⟨.of k (CoordinateRing w F), IsScalarTower.toAlgHom k F (CoordinateRing w F),
    universalPoint w F⟩, RingHom.finiteType_algebraMap.2 inferInstance,
      isSmooth_universalPoint w k F⟩

instance : IsDomain (universalScheme w k F).ring := inferInstanceAs (IsDomain (CoordinateRing w F))

/-- All schemes over the quotient stack have maps to the universal scheme. -/
theorem nonempty_hom_universalScheme (p : LisseEtale (braidStack w k) F) :
    Nonempty (p ⟶ universalScheme w k F) := by
  let : Algebra F p.ring := p.structureMap.toRingHom.toAlgebra
  have : IsScalarTower k F p.ring := .of_algebraMap_eq fun c ↦ (p.structureMap.commutes c).symm
  obtain ⟨f, hf, -⟩ := existsUnique_mapPoint (k := F) (w := w) (B := p.ring) p.point
  exact ⟨.mk (q := universalScheme w k F) (f.restrictScalars k) (AlgHom.ext f.commutes) 1
    ((one_smul _ _).trans hf.symm)⟩

end WebsterWilliamson.braidStack
