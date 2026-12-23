/-
Quantum Frobenius for quivers without arrows.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusPoints
import Canon.Lemmas.Supplements.QuantumQuiver.FrobeniusLocus
import Canon.Lemmas.QuantumGroup.FullForm.Coproduct
import Canon.Lemmas.ShortProofs.QuiverReduction.MomentSquare

/-!
# Quivers without arrows

Without arrows the algebras of a quiver consist of scalars, on which all quantum groups act by the
counit.

* `Supplements.isFrobeniusEquivariant_of_surjective`: homomorphisms from such algebras are
  equivariant.
* `Supplements.intertwinesMomentMaps_of_isEmpty`: quantum Frobenius takes the classical moment map
  to the quantum one.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver ShortProofs.QuiverReduction

namespace Supplements

/-- A module algebra acts on scalars by the counit. -/
theorem act_algebraMap {H A : Type*} [Semiring H] [Bialgebra ℂ H] [Ring A] [Algebra ℂ A]
    (σ : Bialgebra.ModuleAlgebra ℂ H A) (h : H) (c : ℂ) :
    σ.act h (algebraMap ℂ A c) = Coalgebra.counit (R := ℂ) h • algebraMap ℂ A c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, σ.act_one, smul_comm]

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} [DecidableEq Q.I₀] [IsEmpty Q.I₁] {q : ℂˣ}

omit [DecidableEq Q.I₀] [IsEmpty Q.I₁] in
/-- **Homomorphisms from an algebra of scalars are equivariant** through quantum Frobenius. -/
theorem isFrobeniusEquivariant_of_surjective {Z A : Type*} [Ring Z] [Algebra ℂ Z] [Ring A]
    [Algebra ℂ A] (hZ : Function.Surjective (algebraMap ℂ Z)) (σ : GlModuleAlgebra d Z)
    (ρ : QuantumGlModuleAlgebra q d A) (φ : Z →ₐ[ℂ] A) : IsFrobeniusEquivariant σ ρ φ := by
  intro v h z
  obtain ⟨c, rfl⟩ := hZ z
  rw [act_algebraMap, map_smul, AlgHom.commutes, act_algebraMap, CoalgHomClass.counit_comp_apply]

omit [DecidableEq Q.I₀] in
variable (d) in
/-- The functions of the open locus are scalars. -/
theorem algebraMap_locus_surjective [Fintype Q.I₁] :
    Function.Surjective (algebraMap ℂ (FramedLocusRing ℂ Q d)) := fun z => by
  obtain ⟨x, -⟩ := QuiverFrobenius.exists_locusPoint (k := ℂ) (B := ℂ) (d := d)
    (fun a : Q.I₁ ⊕ Q.I₁ => isEmptyElim a) fun e => isEmptyElim e
  exact ⟨x z, AlgHom.congr_fun (φ₁ := (Algebra.ofId ℂ _).comp x) (φ₂ := AlgHom.id ℂ _)
    (Localization.algHom_ext (A := MvPolynomial (Q.Entry d) ℂ) (Submonoid.powers _)
      (MvPolynomial.algHom_ext fun e => isEmptyElim e.1)) z⟩

variable (d) in
/-- The quantum algebra consists of scalars. -/
theorem algebraMap_quantum_surjective [LinearOrder Q.I₁] (q : ℂˣ) :
    Function.Surjective (algebraMap ℂ (DetLocalizedQuantumQuiverAlgebra q Q d)) := fun z => by
  let φ : DetLocalizedQuantumQuiverAlgebra q Q d →ₐ[ℂ] ℂ := DetLocalizedQuantumQuiverAlgebra.lift
    (fun a : Q.I₁ ⊕ Q.I₁ => isEmptyElim a)
    ⟨fun e => isEmptyElim e, fun e => isEmptyElim e, fun a => isEmptyElim a⟩
    fun a => isEmptyElim a
  exact ⟨φ z, AlgHom.congr_fun (φ₁ := (Algebra.ofId ℂ _).comp φ) (φ₂ := AlgHom.id ℂ _)
    (DetLocalizedQuantumQuiverAlgebra.algHom_ext fun a => isEmptyElim a) z⟩

/-- **Quantum Frobenius takes the classical moment map to the quantum one.** -/
theorem intertwinesMomentMaps_of_isEmpty [Fintype Q.I₁] [LinearOrder Q.I₁] {ℓ : ℕ} (hℓ : Odd ℓ)
    (hℓ1 : 1 < ℓ) (hq : IsPrimitiveRoot (q : ℂ) ℓ) :
    IntertwinesMomentMaps hℓ hℓ1 hq (locusFrobenius_comm (Q := Q) (d := d) hℓ hℓ1 hq)
      (locusFrobenius_injective hℓ hℓ1 hq) :=
  intertwinesMomentMaps_iff.2
    ⟨isFrobeniusEquivariant_of_surjective (algebraMap_locus_surjective d) _ _ _, fun v =>
      ⟨_, isPowerMatrix_reflectionFrobenius hℓ hℓ1 hq (d v),
        exists_momentMap_locusFrobenius hℓ hℓ1 hq v⟩⟩

end Supplements
