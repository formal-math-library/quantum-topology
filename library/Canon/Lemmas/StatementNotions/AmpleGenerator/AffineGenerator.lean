import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.TensorSection
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Bridge.InvertibleCriterion
import Mathlib.RingTheory.PicardGroup

/-!
# Generators of line bundles on affine open sets

A line bundle has a generator on every affine open set whose functions have no Picard group.

## Main results

* `StatementNotions.exists_isGenerator`.
* `StatementNotions.exists_isGenerator_of_factorial`: the spectra of factorial rings.
-/

universe u

noncomputable section

open AlgebraicGeometry Scheme Scheme.Modules

namespace StatementNotions

variable {X : Scheme.{u}} {M : X.Modules} {U : X.Opens}

/-- A line bundle has a generator on every affine open set whose functions have no Picard group. -/
theorem exists_isGenerator (hM : M.IsInvertible) (hU : IsAffineOpen U)
    [Subsingleton (CommRing.Pic Γ(X, U))] : ∃ e : Γ(M, U), IsGenerator M e := by
  have := hM.invertible_sections hU
  have := hM.isQuasicoherent
  obtain ⟨φ⟩ := Module.Invertible.free_iff_linearEquiv.1
    (inferInstance : Module.Free Γ(X, U) Γ(M, U))
  refine ⟨φ.symm 1, isGenerator_of_basicOpen hU le_rfl fun f hf => ?_⟩
  have h := (isBaseChangeMap_res_basicOpen M hU f).bijective_sum_smul (ι := Fin 1)
    (e := fun _ => φ.symm 1) (by
      convert φ.symm.bijective.comp (Equiv.funUnique (Fin 1) Γ(X, U)).bijective using 1
      funext a
      simpa using (map_smul φ.symm (a 0) 1).symm)
  convert h.comp (Equiv.funUnique (Fin 1) Γ(X, X.basicOpen f)).symm.bijective using 1
  funext a
  exact (Fin.sum_univ_one fun _ => a • M.res hf (φ.symm 1)).symm

/-- A line bundle on the spectrum of a factorial ring has a generator. -/
theorem exists_isGenerator_of_factorial {R : Type u} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {M : (Spec (CommRingCat.of R)).Modules} (hM : M.IsInvertible) :
    ∃ e : Γ(M, ⊤), IsGenerator M e := by
  let φ : R ≃+* Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  have := φ.symm.toMulEquiv.isDomain R
  have := φ.toMulEquiv.uniqueFactorizationMonoid inferInstance
  exact exists_isGenerator hM (isAffineOpen_top _)

end StatementNotions
