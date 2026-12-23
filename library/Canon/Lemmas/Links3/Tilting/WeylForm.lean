/-
The polarization and the hermitian form of the Weyl modules: existence and uniqueness.
-/
import Canon.Lemmas.Links3.QuantumGroup.SpecialisedPolarAdjoint
import Canon.Lemmas.Links3.Tilting.ContravariantForm
import Canon.Published3.QuantumGroup.SpecialisedPolarAdjoint
import Canon.Published3.QuantumGroup.StarStructure

/-!
# The polarization and the hermitian form of the Weyl modules

On a Weyl module with highest weight vector `v` there is exactly one bilinear form with `(v, v) = 1`
for which the antiinvolution of the polarization gives the adjoints, and exactly one sesquilinear
form with `⟨v, v⟩ = 1` for which the star structure does.
-/

noncomputable section

namespace Published3.ContravariantForm

open _root_.QuantumGroup QuantumGroup Tilting

variable {I : Type*} (C : CartanDatum I) (x : I → ℤ)

/-- The antiinvolution of the polarization is compatible with every weight. -/
theorem isAdjunction_polarAdjoint : IsAdjunction (genericParameter ℚ) (RootDatum.rootLattice C)
    (C.weight x) (RingHom.id _) (polarAdjoint _ _ (RootDatum.rootLattice C)).toAddMonoidHom where
  one := PolarAdjoint.polarAdjoint_one
  mul := PolarAdjoint.polarAdjoint_mul
  smul := map_smul (polarAdjoint _ _ (RootDatum.rootLattice C))
  E i := ⟨_, (PolarAdjoint.polarAdjoint_E i).trans (mul_smul_comm _ _ _).symm⟩
  F i := ⟨_, (PolarAdjoint.polarAdjoint_F' i).trans (smul_mul_assoc _ _ _).symm⟩
  K μ := ⟨μ, PolarAdjoint.polarAdjoint_K μ, rfl⟩

/-- The star structure of the generic quantum group is compatible with every weight. -/
theorem isAdjunction_starMap : IsAdjunction (genericParameter ℚ) (RootDatum.rootLattice C)
    (C.weight x) ratFuncBar
    (StarStructure.starMap _ ratFuncBar StarStructure.units_map_ratFuncBar) where
  one := StarStructure.starMap_one _ _ _
  mul := StarStructure.starMap_mul _ _ _
  smul := StarStructure.starMap_smul _ _ _
  E i := ⟨1, (StarStructure.starMap_E _ _ _ i).trans (mul_one _).symm⟩
  F i := ⟨1, (StarStructure.starMap_F _ _ _ i).trans (one_mul _).symm⟩
  K μ := ⟨-μ, StarStructure.starMap_K _ _ _ μ, by
    have h := congrArg Units.val (map_zpow (Units.map (ratFuncBar : RatFunc ℚ →* RatFunc ℚ))
      (genericParameter ℚ) (C.weight x μ))
    rw [StarStructure.units_map_ratFuncBar, inv_zpow, ← zpow_neg, ← map_neg] at h
    exact h⟩

variable (B : Type*) [CommRing B] (ζ : Bˣ)

/-- There is exactly one bilinear form on the Weyl module with `(v, v) = 1` for which the
antiinvolution of the polarization gives the adjoints. -/
theorem existsUnique_weylPolarization : ∃! β : LinearMap.BilinForm B (WeylModule C B ζ x),
    β (WeylModule.highestWeightVector C B ζ x) (WeylModule.highestWeightVector C B ζ x) = 1 ∧
      ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (a b : WeylModule C B ζ x),
        β (u • a) b = β a (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ u • b) := by
  have hK (μ : I →₀ ℤ) (r : ℕ) : ∃ b : B, RestrictedUq.K (RootDatum.rootLattice C) B ζ μ ^ r •
      WeylModule.highestWeightVector C B ζ x = b • WeylModule.highestWeightVector C B ζ x := by
    induction r with
    | zero => exact ⟨1, by rw [pow_zero, one_smul, one_smul]⟩
    | succ r ih =>
      obtain ⟨b, hb⟩ := ih
      refine ⟨b * ((ζ ^ C.weight x μ : Bˣ) : B), ?_⟩
      rw [pow_succ', ← smul_smul, hb, smul_comm, WeylModule.K_smul_highestWeightVector, smul_smul]
  refine existsUnique_form (c := RingHom.id B)
    (s := (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ).toAddMonoidHom)
    PolarAdjoint.specialisedPolarAdjoint_one PolarAdjoint.specialisedPolarAdjoint_mul
    (map_smul (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ))
    PolarAdjoint.specialisedPolarAdjoint_specialisedPolarAdjoint (fun i r hr => ?_)
    (weylFun_smul_highestWeightVector (isAdjunction_polarAdjoint C x)
      (fun a a' h => congrArg _ (Subtype.ext h))
      (map_smul (specialisedPolarAdjoint (RootDatum.rootLattice C) B ζ)) fun u =>
      ⟨lusztigPolarAdjoint _ u, rfl, PolarAdjoint.specialisedPolarAdjoint_of u⟩)
  obtain ⟨b, hb⟩ := hK ((RootDatum.rootLattice C).root i) r
  change specialisedPolarAdjoint _ B ζ (RestrictedUq.F _ B ζ i r) • _ = _
  rw [PolarAdjoint.specialisedPolarAdjoint_F, smul_assoc, ← smul_smul, hb,
    smul_comm (RestrictedUq.E _ B ζ i r) b, WeylModule.E_smul_highestWeightVector C B ζ x i hr,
    smul_zero, smul_zero]

variable {B ζ}

/-- There is exactly one sesquilinear form on the Weyl module with `⟨v, v⟩ = 1` for which the star
structure gives the adjoints. -/
theorem existsUnique_weylHermitianForm (σ : B →+* B) (hσ : ∀ b, σ (σ b) = b)
    (hζ : Units.map (σ : B →* B) ζ = ζ⁻¹) :
    ∃! β : WeylModule C B ζ x →ₛₗ[σ] WeylModule C B ζ x →ₗ[B] B,
      β (WeylModule.highestWeightVector C B ζ x) (WeylModule.highestWeightVector C B ζ x) = 1 ∧
        ∀ (u : RestrictedUq (RootDatum.rootLattice C) B ζ) (a b : WeylModule C B ζ x),
          β (u • a) b =
            β a ((specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star u • b) := by
  have h := (StarStructure.existsUnique_specialisation_starRing (RootDatum.rootLattice C) ζ σ hζ
    hσ).choose_spec.1
  let s := StarStructure.specialisationStarMap (RootDatum.rootLattice C) ζ σ hζ
  have hs (u) : (specialisedStarStructure (RootDatum.rootLattice C) σ hσ hζ).star u = s u :=
    StarStructure.star_eq_specialisationStarMap (RootDatum.rootLattice C) ζ σ hζ h u
  simp only [hs]
  refine existsUnique_form (s := s)
    (by
      have h := StarStructure.specialisationStarMap_of (RootDatum.rootLattice C) ζ σ hζ 1
      rwa [StarStructure.integralStarMap_one, map_one] at h)
    (StarStructure.specialisationStarMap_mul _ ζ σ hζ)
    (StarStructure.specialisationStarMap_smul _ ζ σ hζ)
    (StarStructure.specialisationStarMap_specialisationStarMap _ ζ σ hζ hσ) (fun i r hr => ?_)
    (weylFun_smul_highestWeightVector (isAdjunction_starMap C x) (fun a a' h => ?_)
      (StarStructure.specialisationStarMap_smul _ ζ σ hζ) fun u =>
      ⟨StarStructure.integralStarMap _ u, rfl, StarStructure.specialisationStarMap_of _ ζ σ hζ u⟩)
  · rw [StarStructure.specialisationStarMap_F, WeylModule.E_smul_highestWeightVector C B ζ x i hr]
  · rw [StarStructure.apply_specializationHom ζ σ hζ]
    exact congrArg _ (Subtype.ext h)

end Published3.ContravariantForm

end
