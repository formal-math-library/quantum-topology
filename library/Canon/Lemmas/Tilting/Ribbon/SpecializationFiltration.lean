/-
Specialization of a filtration of a module over Lusztig's form.
-/
import Canon.Lemmas.Tilting.FiltrationBaseChange
import Canon.Lemmas.Tilting.Ribbon.Specialization

/-!
# Specialization of a filtration

Let `U_A'` be Lusztig's form of the generic quantum group over `A' = ℚ[q, q⁻¹]`, and let `ζ` be a
unit of a commutative `ℚ`-algebra `B`.

* `Tilting.HasFiltration.specialization`: a filtration of a module over `U_A'` whose
  subquotients are projective over `A'` specializes to a filtration, by submodules over the
  restricted quantum group at `ζ`, whose subquotients are the specializations of the
  subquotients.
-/

namespace Tilting

open QuantumGroup TensorProduct

variable {I : Type*} (C : CartanDatum I) (B : Type*) [CommRing B] [Algebra ℚ B] (ζ : Bˣ)

/-- **Specialization of a filtration.**  Let `L` be a module over Lusztig's form `U_A'`,
`A' = ℚ[q, q⁻¹]`, with a filtration whose subquotients belong to a family `W` of modules that
are projective over `A'`.  Then the specialization `B ⊗_A' L` has a filtration by submodules
over the restricted quantum group whose subquotients are the specializations `B ⊗_A' W i`: the
steps of the filtration split over `A'`, so they stay exact after base change
(`Tilting.HasFiltration.baseChange`), and the restricted quantum group acts through
`B ⊗_A' U_A'` (`Tilting.HasFiltration.of_ringHom`). -/
theorem HasFiltration.specialization {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (W i)]
    (hW : ∀ i, letI := lusztigFormLaurentModule C (W i)
      Module.Projective (laurentSubalgebra ℚ ℚ) (W i))
    {L : Type*} [AddCommGroup L] [Module (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) L]
    (h : HasFiltration (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) W L) :
    HasFiltration (RestrictedUq (RootDatum.rootLattice C) B ζ)
      (fun i => Specialization C B ζ (W i)) (Specialization C B ζ L) := by
  let _ := fieldSpecializationAlgebra ℚ B ζ
  let _ : ∀ i, Module (laurentSubalgebra ℚ ℚ) (W i) := fun i => lusztigFormLaurentModule C (W i)
  let _ := lusztigFormLaurentModule C L
  have : ∀ i, IsScalarTower (laurentSubalgebra ℚ ℚ)
      (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (W i) :=
    fun i => IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : IsScalarTower (laurentSubalgebra ℚ ℚ)
      (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) L :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have : ∀ i, Module.Projective (laurentSubalgebra ℚ ℚ) (W i) := hW
  have h1 := h.baseChange (laurentSubalgebra ℚ ℚ) B
    (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C))
  exact @HasFiltration.of_ringHom (RestrictedUq (RootDatum.rootLattice C) B ζ)
    (B ⊗[laurentSubalgebra ℚ ℚ] Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) _ _
    (RestrictedUq.rationalEquiv (RootDatum.rootLattice C) B ζ).toAlgHom.toRingHom ι
    (fun i => Specialization C B ζ (W i)) _ _
    (fun i => baseChangeModule (laurentSubalgebra ℚ ℚ) B
      (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) (W i))
    (Specialization C B ζ L) _ _
    (baseChangeModule (laurentSubalgebra ℚ ℚ) B
      (Uq.lusztigForm ℚ ℚ (RootDatum.rootLattice C)) L)
    (fun _ _ => rfl) (fun _ _ _ => rfl) h1

end Tilting
