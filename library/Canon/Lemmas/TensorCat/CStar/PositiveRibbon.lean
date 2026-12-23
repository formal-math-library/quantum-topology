/-
Twists and dimensions of modular categories with positive daggers.
-/
import Canon.Lemmas.TensorCat.CStar.FPTrace
import Canon.Lemmas.TensorCat.CStar.StandardPairing
import Canon.Lemmas.TensorCat.FPdimValues
import Canon.Lemmas.TensorCat.ModularUnitary
import Canon.Lemmas.TensorCat.PositiveTwistFPdim
import Canon.Lemmas.TensorCat.RibbonScalarDim
import Canon.Lemmas.TensorCat.UnitaryIso

/-!
# Twists and dimensions of modular categories with positive daggers

In a modular category which is a C*-fusion category the twist is unitary, as the twists of the
simple objects are roots of unity; if moreover the dimensions are positive, they are the unitary
dimensions, the norms of solutions of the conjugate equations.

## Main results

* `TensorCat.IsModular.dagger_twist`: the twist is unitary.
* `TensorCat.IsPositiveTwist.exists_exactPairing_ribbonDim`: positive dimensions are the unitary
  dimensions.
-/

universe v u

namespace TensorCat

open CategoryTheory MonoidalCategory DaggerCategory
open scoped ComplexOrder

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C] [IsFusion ℂ C] [DaggerCategory C] [IsCStarFusion C]
  {θ : 𝟭 C ≅ 𝟭 C}

omit [BraidedCategory C] [RightRigidCategory C] in
/-- An endomorphism of the identity functor that is a scalar of modulus one on each chosen simple
object is unitary. -/
theorem comp_dagger_of_natural (t : ∀ X : C, X ⟶ X)
    (hnat : ∀ {X Y : C} (f : X ⟶ Y), f ≫ t Y = t X ≫ f)
    (hS : ∀ a : SimpleClass C, ∃ c : ℂ, ‖c‖ = 1 ∧ t a.out = c • 𝟙 a.out) (X : C) :
    t X ≫ dagger (t X) = 𝟙 X := by
  obtain ⟨d⟩ := nonempty_isometricDecomposition X
  refine d.hom_ext fun a => ?_
  obtain ⟨c, hc, hca⟩ := hS (d.cls a)
  have h1 : d.v a ≫ t X = c • d.v a := by rw [hnat, hca, Linear.smul_comp, Category.id_comp]
  have h2 : d.v a ≫ dagger (t X) = starRingEnd ℂ c • d.v a := by
    refine d.hom_ext' fun b => ?_
    obtain ⟨c', -, hcb⟩ := hS (d.cls b)
    rw [Category.assoc, ← dagger_comp, hnat, hcb, Linear.smul_comp, Category.id_comp, dagger_smul,
      Linear.comp_smul, Linear.smul_comp]
    by_cases hab : a = b
    · subst hab
      rw [smul_id_injective ℂ (id_nonzero _) (hca.symm.trans hcb)]
    · rw [d.comp_dagger_of_ne a b hab, smul_zero, smul_zero]
  rw [Category.comp_id, ← Category.assoc, h1, Linear.smul_comp, h2, smul_smul, Complex.mul_conj,
    Complex.normSq_eq_norm_sq, hc]
  simp

/-- In a modular category which is a C*-fusion category the twist is unitary. -/
theorem IsModular.dagger_twist (h : IsModular ℂ θ) (X : C) :
    dagger (θ.hom.app X) = θ.inv.app X := by
  classical
  have := finite_simpleClass_of_isFusion (C := C)
  have := Fintype.ofFinite (SimpleClass C)
  refine ((θ.app X).hom_comp_eq_id.1 ?_)
  refine comp_dagger_of_natural (fun X => θ.hom.app X) (fun f => θ.hom.naturality f)
    (fun a => ?_) X
  obtain ⟨n, hn, ha⟩ := h.exists_twistScalar_pow_eq_one ℂ a
  exact ⟨_, Complex.norm_eq_one_of_pow_eq_one ha hn.ne',
    (twistScalar_smul_id ℂ θ (IsLocallyFinite.bijective_algebraMap_end ℂ a.out)).symm⟩

/-- When the dimensions of a modular category which is a C*-fusion category are positive, the
dimension of a simple object is the norm of a solution of the conjugate equations with its chosen
dual. -/
theorem IsPositiveTwist.exists_exactPairing_ribbonDim
    (h : IsPositiveTwist (RingHom.id ℂ) θ) (X : C) [Simple X] :
    ∃ (P : ExactPairing X (Xᘁ : C)) (d : ℝ), 0 < d ∧
      P.coevaluation' ≫ dagger P.coevaluation' = (d : ℂ) • 𝟙 (𝟙_ C) ∧
      dagger P.evaluation' ≫ P.evaluation' = (d : ℂ) • 𝟙 (𝟙_ C) ∧
      ribbonDim θ X = (d : ℂ) • 𝟙 (𝟙_ C) := by
  obtain ⟨X', p, hp, hp'⟩ := exists_exactPairing_fpTrace X
  obtain ⟨u, hu⟩ := exists_unitary_iso_of_isCStarPositive IsCStarFusion.cstarPositive
    (rightDualIso (HasRightDual.exact : ExactPairing X (Xᘁ : C)) p)
  let _ := p
  have hu' : dagger u.inv = u.hom := dagger_inv_of_dagger_hom u hu
  have h1 := hp (𝟙 X)
  have h2 := hp' (𝟙 X)
  rw [id_whiskerRight, Category.id_comp, fpTrace_id] at h1
  rw [whiskerLeft_id, Category.id_comp, fpTrace_id] at h2
  refine ⟨exactPairingCongrRight u, FPdim X, FPdim_pos_of_not_isZero (Simple.not_isZero X),
    ?_, ?_, ?_⟩
  · change (p.coevaluation' ≫ X ◁ u.inv) ≫ dagger (p.coevaluation' ≫ X ◁ u.inv) = _
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerLeft, hu', Category.assoc,
      ← Category.assoc (X ◁ u.inv), ← whiskerLeft_comp, u.inv_hom_id, whiskerLeft_id,
      Category.id_comp, h1]
  · change dagger (u.hom ▷ X ≫ p.evaluation') ≫ u.hom ▷ X ≫ p.evaluation' = _
    rw [dagger_comp, IsUnitaryFusion.dagger_whiskerRight, hu, Category.assoc,
      ← Category.assoc (u.inv ▷ X), ← comp_whiskerRight, u.inv_hom_id, id_whiskerRight,
      Category.id_comp, h2]
  · have he : ribbonScalarDim ℂ θ X = (FPdim X : ℂ) := by
      obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
      rw [← ribbonScalarDim_eq_of_iso ℂ θ e, ← FrobeniusPerron.FPdim_eq_of_iso e]
      exact h.map_ribbonScalarDim_eq_FPdim _
    rw [← he, ribbonScalarDim]
    exact (endScalar_smul_id_eq IsTensor.unit_end (ribbonDim θ X)).symm

end TensorCat
