/-
For the trivial character the projective spectrum of the semi-invariants is the affine quotient.
-/
import Canon.Lemmas.ShortProofs.QuiverReduction.SemiInvariantProj
import Canon.Lemmas.ShortProofs.QuiverSections.DegreeFractions
import Canon.Lemmas.ShortProofs.QuiverSheaf.FunctionsOnBasicLocus

/-!
# The affine quotient

For `θ = 0` the element one of degree one generates the algebra of semi-invariants over its part of
degree zero, so its projective spectrum is affine and its functions are the classes of invariants.

## Main results

* `ShortProofs.QuiverReductionTests.variety_zero_eq_affineQuotient`: that statement.
-/

noncomputable section

open QuantumGroup AlgebraicGeometry Opposite ReductiveDatum
open scoped Polynomial

namespace ShortProofs.QuiverReductionTests

open QuiverReduction

variable {Q : SourceTargetQuiver.{0, 0}} {d : Q.I₀ → ℕ} {Z : Type} [CommRing Z] [Algebra ℂ Z]
  (σ : GlModuleAlgebra d Z) (I : Ideal Z)

/-- **For `θ = 0` the variety is the affine quotient**: it is affine and its functions map
isomorphically onto the invariant classes of the fibre ring. -/
theorem variety_zero_eq_affineQuotient :
    IsAffineOpen (⊤ : (Proj (σ.semiInvariantGrading I (0 : Q.I₀ → ℤ))).Opens) ∧
      ∃ τ : Γ(Proj (σ.semiInvariantGrading I (0 : Q.I₀ → ℤ)), ⊤) →+* Z ⧸ I,
        Function.Injective τ ∧ Set.range τ = Ideal.Quotient.mk I '' σ.semiInvariants I 0 0 := by
  have htop := basicOpen_oneClass σ I
  refine ⟨htop ▸ Proj.isAffineOpen_basicOpen _ _ (σ.homogeneous_mem I 0 1 _) one_pos, ?_⟩
  obtain ⟨e, -⟩ := QuiverSheaf.exists_functionsEquiv (oneClass σ I) one_pos
  let u := (IsLocalization.atUnit (Z ⧸ I) (Localization.Away (Ideal.Quotient.mk I (1 : Z)))
    (Ideal.Quotient.mk I 1) (by simp)).symm.toRingEquiv
  let r := ((Proj (σ.semiInvariantGrading I (0 : Q.I₀ → ℤ))).presheaf.mapIso
    (CategoryTheory.eqToIso (congrArg op htop.symm))).commRingCatIsoToRingEquiv
  refine ⟨u.toRingHom.comp ((σ.sections I 0 (oneClass σ I)).val.toRingHom.comp (e.toRingHom.comp
    r.toRingHom)), u.injective.comp (Subtype.val_injective.comp (e.injective.comp r.injective)),
    Set.ext fun w => ⟨?_, ?_⟩⟩
  · rintro ⟨a, rfl⟩
    obtain ⟨k, z, hz, hk⟩ :=
      QuiverSections.exists_fraction_of_mem_sections σ (0 : Q.I₀ → ℤ) I (oneClass σ I) (e (r a)).2
    refine ⟨z, semiInvariants_zero_eq σ I _ 0 ▸ hz, ?_⟩
    have hf : algebraMap _ (Localization.Away (Ideal.Quotient.mk I (1 : Z)))
        (Ideal.Quotient.mk I 1) = 1 := (congrArg _ (map_one _)).trans (map_one _)
    rw [hf, one_pow, mul_one] at hk
    exact ((congrArg u hk).trans (u.apply_symm_apply _)).symm
  · rintro ⟨z, hz, rfl⟩
    have hmem : algebraMap _ _ (Ideal.Quotient.mk I z) ∈ σ.sections I 0 (oneClass σ I) :=
      Algebra.subset_adjoin ⟨0, z, semiInvariants_zero_eq σ I 0 _ ▸ hz, by simp⟩
    refine ⟨r.symm (e.symm ⟨_, hmem⟩), ?_⟩
    simp only [RingHom.coe_comp, Function.comp_apply, RingEquiv.toRingHom_eq_coe,
      RingEquiv.coe_toRingHom, RingEquiv.apply_symm_apply]
    exact u.apply_symm_apply _

end ShortProofs.QuiverReductionTests

end
