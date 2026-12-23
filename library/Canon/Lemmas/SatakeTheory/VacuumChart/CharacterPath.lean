import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Localization.AsSubring
import Mathlib.RingTheory.Polynomial.RationalRoot

/-!
# Paths of characters

The points of a split torus over a field are joined to the unit by families over a localisation of
the line.

## Main results

* `SatakeTheory.CoarseFunctor.exists_characterPath`.
-/

noncomputable section

open Polynomial

universe u

/-- Homomorphisms from a free abelian group have prescribed values at a basis. -/
theorem Module.Basis.exists_monoidHom {ι Λ N : Type*} [AddCommGroup Λ] [CommGroup N]
    (b : Module.Basis ι ℤ Λ) (u : ι → N) :
    ∃ ε : Multiplicative Λ →* N, ∀ i, ε (.ofAdd (b i)) = u i := by
  refine ⟨AddMonoidHom.toMultiplicativeLeft
    (b.constr ℤ fun i ↦ Additive.ofMul (u i)).toAddMonoidHom, fun i ↦ ?_⟩
  exact congrArg Additive.toMul (b.constr_basis ℤ (fun i ↦ Additive.ofMul (u i)) i)

/-- Homomorphisms from a free abelian group that agree at a basis are equal. -/
theorem Module.Basis.monoidHom_ext {ι Λ N : Type*} [AddCommGroup Λ] [CommGroup N]
    (b : Module.Basis ι ℤ Λ) {ε ε' : Multiplicative Λ →* N}
    (h : ∀ i, ε (.ofAdd (b i)) = ε' (.ofAdd (b i))) : ε = ε' := by
  refine AddMonoidHom.toMultiplicativeLeft.symm.injective (AddMonoidHom.toIntLinearMap_injective ?_)
  exact b.ext h

namespace SatakeTheory.CoarseFunctor

/-- **Points of a split torus over a field are joined to the unit** over a localisation of the
line. -/
theorem exists_characterPath {F Λ : Type u} [Field F] [AddCommGroup Λ] [Module.Free ℤ Λ]
    (c : Multiplicative Λ →* F) :
    ∃ (R : Type u) (_ : CommRing R) (_ : Algebra F R) (e₀ e₁ : R →ₐ[F] F) (t : R)
      (ε : Multiplicative Λ →* R), IsDomain R ∧ IsIntegrallyClosed R ∧ e₀ t = 0 ∧ e₁ t = 1 ∧
        (∀ χ, e₀ (ε χ) = c χ) ∧ ∀ χ, e₁ (ε χ) = 1 := by
  let M : Submonoid F[X] :=
    (nonZeroDivisors F).comap (aeval (R := F) (0 : F)) ⊓
      (nonZeroDivisors F).comap (aeval (R := F) (1 : F))
  have hM : M ≤ nonZeroDivisors F[X] := fun p hp ↦ mem_nonZeroDivisors_of_ne_zero fun h ↦ by
    rw [h] at hp
    exact nonZeroDivisors.ne_zero hp.1 (map_zero _)
  have h₀ (y : M) : IsUnit (aeval (R := F) (0 : F) (y : F[X])) :=
    isUnit_iff_ne_zero.2 (nonZeroDivisors.ne_zero y.2.1)
  have h₁ (y : M) : IsUnit (aeval (R := F) (1 : F) (y : F[X])) :=
    isUnit_iff_ne_zero.2 (nonZeroDivisors.ne_zero y.2.2)
  let R := Localization M
  let e₀ : R →ₐ[F] F := IsLocalization.liftAlgHom h₀
  let e₁ : R →ₐ[F] F := IsLocalization.liftAlgHom h₁
  have he₀ (p : F[X]) : e₀ (algebraMap F[X] R p) = aeval 0 p := IsLocalization.lift_eq h₀ p
  have he₁ (p : F[X]) : e₁ (algebraMap F[X] R p) = aeval 1 p := IsLocalization.lift_eq h₁ p
  let b := Module.Free.chooseBasis ℤ Λ
  let p (i) : F[X] := C (c (.ofAdd (b i))) * (1 - X) + X
  have hp (i) : p i ∈ M := ⟨mem_nonZeroDivisors_of_ne_zero (by
    simpa [p] using (c.toHomUnits (.ofAdd (b i))).ne_zero), mem_nonZeroDivisors_of_ne_zero (by
    simp [p])⟩
  obtain ⟨ε, hε⟩ := b.exists_monoidHom fun i ↦ (IsLocalization.map_units R ⟨p i, hp i⟩).unit
  have hε₀ : (Units.map (e₀ : R →* F)).comp ε = c.toHomUnits := b.monoidHom_ext fun i ↦
    Units.ext ((congrArg (fun u : Rˣ ↦ e₀ u) (hε i)).trans ((he₀ _).trans (by simp [p])))
  have hε₁ : (Units.map (e₁ : R →* F)).comp ε = 1 := b.monoidHom_ext fun i ↦
    Units.ext ((congrArg (fun u : Rˣ ↦ e₁ u) (hε i)).trans ((he₁ _).trans (by simp [p])))
  exact ⟨R, inferInstance, inferInstance, e₀, e₁, algebraMap F[X] R X, (Units.coeHom R).comp ε,
    IsLocalization.isDomain_localization hM, isIntegrallyClosed_of_isLocalization _ M hM,
    by simp [he₀], by simp [he₁], fun χ ↦ congrArg Units.val (DFunLike.congr_fun hε₀ χ),
    fun χ ↦ congrArg Units.val (DFunLike.congr_fun hε₁ χ)⟩

end SatakeTheory.CoarseFunctor
