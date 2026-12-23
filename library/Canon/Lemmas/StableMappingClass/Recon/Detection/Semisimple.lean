/-
Detection for a semisimple theory.
-/
import Canon.Lemmas.StableMappingClass.Recon.Detection.Tangent
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.Induction

/-!
# Detection at the values in degree zero

The values in degree zero of a semisimple theory can be capped in every positive genus, so the
tangent families at them are detected on the smooth curves of large genus.

## Main results

* `StableMappingClass.Recon.isCappingNondegenerate_tqftValue`: the capping.
* `StableMappingClass.Recon.detectsTangentFamilies_of_hasStarEulerClasses`: the detection.
-/

open DirectSum AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {V : Type} [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V] {F : UnitalCohFT M V} (f : Frame F)

/-- **The values in degree zero can be capped.** -/
theorem isCappingNondegenerate_tqftValue :
    IsCappingNondegenerate F.pairing F.pairing_nondegenerate fun g _ => f.tqftValue g := by
  intro G z r b _
  refine ⟨f.coord.symm fun a => f.theta a ^ (G : ℤ) * f.coord z a, ?_⟩
  have hval : ∀ x, f.tqftValue G ![f.coord.symm fun a => f.theta a ^ (G : ℤ) * f.coord z a, x] =
      F.pairing x z := fun x => by
    simp only [Frame.tqftValue, Fin.prod_univ_two, f.pairing_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [LinearEquiv.apply_symm_apply, sub_eq_add_neg, zpow_add₀ (f.theta_ne_zero a), zpow_one,
      zpow_neg]
    field_simp [f.theta_ne_zero a]
  conv_rhs => rw [← b.sum_repr z]
  refine Finset.sum_congr rfl fun i _ => ?_
  show f.tqftValue G ![_, _] • b i = _
  rw [hval]
  congr 1
  conv_lhs => rw [← b.sum_repr z]
  rw [map_sum]
  simp only [map_smul, LinearMap.BilinForm.apply_dualBasis_left, smul_eq_mul, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- **Detection**, from Euler classes of the star strata. -/
theorem detectsTangentFamilies_of_hasStarEulerClasses (hM : M.IsDeligneMumford)
    (hE : HasStarEulerClasses M) : DetectsTangentFamilies f :=
  fun _ _ hD hst g n hn h v =>
    hD.eq_zero_of_vanishesStably hM hE (isCappingNondegenerate_tqftValue f) hst g n hn h v

end StableMappingClass.Recon
