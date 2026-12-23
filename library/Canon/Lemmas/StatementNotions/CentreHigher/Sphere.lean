/-
The quantised character variety of a sphere consists of scalars.
-/
import Canon.ChainFactorization.HamiltonianReduction

/-!
# The quantised character variety of a sphere

* `StatementNotions.CentreHigher.mem_range_zero`: its elements are scalars, so they are values of
  every algebra map into it, for example of the quantum Frobenius.
-/

open ChainFactorization QuantumGroup

noncomputable section

namespace StatementNotions.CentreHigher

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q}

/-- The moduli algebra of a disc consists of scalars. -/
theorem exists_algebraMap_eq (a : moduliAlgebra D 0) : ∃ c, algebraMap ℂ _ c = a := by
  obtain ⟨t, rfl⟩ : ∃ t, moduliAlgebra.mk D 0 t = a := RingQuot.mkAlgHom_surjective ℂ _ a
  induction t using TensorAlgebra.induction with
  | algebraMap c => exact ⟨c, (AlgHom.commutes _ c).symm⟩
  | ι x =>
    have : IsEmpty (SurfaceLoop 0) := ⟨fun l => l.handle.elim0⟩
    have : Subsingleton (ModuliGenerators.Space G q 0) := inferInstance
    exact ⟨0, by rw [Subsingleton.elim x 0, map_zero, map_zero, map_zero]⟩
  | mul s t hs ht =>
    obtain ⟨c, hc⟩ := hs
    obtain ⟨d, hd⟩ := ht
    exact ⟨c * d, by rw [map_mul, map_mul, hc, hd]⟩
  | add s t hs ht =>
    obtain ⟨c, hc⟩ := hs
    obtain ⟨d, hd⟩ := ht
    exact ⟨c + d, by rw [map_add, map_add, hc, hd]⟩

/-- **The quantised character variety of a sphere** consists of the values of every algebra map into
it. -/
theorem mem_range_zero {S : Type*} [CommRing S] [Algebra ℂ S]
    (F : S →ₐ[ℂ] quantumCharacterVariety D 0) (z : quantumCharacterVariety D 0) : z ∈ F.range := by
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective _ z.1
  obtain ⟨c, rfl⟩ := exists_algebraMap_eq a
  refine ⟨algebraMap ℂ S c, (AlgHom.commutes F c).trans (Subtype.ext (Eq.trans ?_ ha))⟩
  rw [Algebra.algebraMap_eq_smul_one (A := moduliAlgebra D 0)]
  rfl

end StatementNotions.CentreHigher
