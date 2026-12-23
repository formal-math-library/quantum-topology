import Canon.Lemmas.Center.ForgetMultiplicity
import Canon.Lemmas.DrinfeldCenter.EmbeddingClass
import Canon.Lemmas.ModularData.FormalCodegree
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.TwistFiniteOrder

/-!
# The orders of the twists of a pre-modular category, through the centre

For a pre-modular category `C` over an algebraically closed field of characteristic zero, with
twist `θ` and `D = ∑ dim(X)^2`, the square of the order of the twist of a simple object divides
`D ^ 5` in the ring of algebraic integers
(`TensorCat.IsPremodular.isIntegral_pow_five_div_sq_orderOf_twistScalar`).  This is part (i) of
Corollary 8.18.2 of Etingof–Gelaki–Nikshych–Ostrik, squared.

The proof feeds the numerical theorem `ModularData.isIntegral_pow_five_div_sq_orderOf_of_center`
with the data of `C` and of its Drinfeld centre `Z(C)`: the Anderson–Moore–Vafa equations of the
twists (`TensorCat.amv_equation`), the modular data of `Z(C)` for the twist of its pivotal
structure (`TensorCat.DrinfeldCenter.isModular_pivotalTwist`), whose dimension is `D ^ 2`
(`TensorCat.DrinfeldCenter.categoryDim_eq_sq`), the multiplicities of the forgetful functor
`Z(C) ⥤ C` (`CenterInduction.forgetMult`) and the embedding of the classes of simple
objects of `C` in those of `Z(C)` given by the braiding (`TensorCat.DrinfeldCenter.ofBraidedClass`).
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- In a pre-modular category over an algebraically closed field of characteristic zero, the
square of the order of the twist of a simple object divides the fifth power of
`D = ∑ dim(X)^2` in the ring of algebraic integers. -/
theorem IsPremodular.isIntegral_pow_five_div_sq_orderOf_twistScalar [Fintype (SimpleClass C)]
    {θ : 𝟭 C ≅ 𝟭 C} (h : IsPremodular k θ) (m : SimpleClass C) :
    IsIntegral ℤ ((∑ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2) ^ 5 /
      (orderOf (twistScalar k θ m.out) : k) ^ 2) := by
  classical
  have hC : IsFusion k C := h.1
  have hR : IsRibbon θ := h.2
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  let _ : RigidCategory C := BraidedCategory.rigidCategoryOfRightRigidCategory
  let _ : PivotalCategoryB C := twistPivotal θ hR.1
  have hsph : IsSpherical C := hR.isSpherical_twistPivotal
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  have hRZ : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := hmod.1.2
  -- the twists as units, and the Anderson–Moore–Vafa equations
  have hb := fun z : SimpleClass C => IsLocallyFinite.bijective_algebraMap_end k z.out
  let T : SimpleClass C → kˣ := fun x => Units.mk0 _ (twistScalar_out_ne_zero k θ x)
  have hamv : ∀ i j m r : SimpleClass C,
      (T i * T j * T m * T r) ^ (∑ p : SimpleClass C,
          fusionCoeff k i.out j.out p.out * fusionCoeff k p.out m.out r.out)
        = ∏ p : SimpleClass C, T p ^ (fusionCoeff k i.out j.out p.out
              * fusionCoeff k p.out m.out r.out
            + fusionCoeff k i.out m.out p.out * fusionCoeff k j.out p.out r.out
            + fusionCoeff k j.out m.out p.out * fusionCoeff k i.out p.out r.out) := by
    intro i j m r
    apply Units.ext
    have := amv_equation k θ hR.1 (fun x => twistScalar k θ x.out)
      (fun x => (twistScalar_smul_id k θ (hb x)).symm) i j m r
    simpa [T, Units.coe_prod] using this
  -- the dimension of the centre
  have hD : ∑ z : SimpleClass (DrinfeldCenter C),
      ribbonScalarDim k (pivotalTwist (DrinfeldCenter C)
        pivotalIso pivotalIso_naturality) z.out ^ 2 =
        (∑ a : SimpleClass C, ribbonScalarDim k θ a.out ^ 2) ^ 2 := by
    have h1 := DrinfeldCenter.categoryDim_eq_sq k hC hdim
    unfold PivotalCategoryB.categoryDim at h1
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h1
    have h2 : ∀ a : SimpleClass C, ribbonScalarDim k θ a.out = PivotalCategoryB.scalarDim k a.out :=
      fun a => by rw [← ribbonScalarDim_pivotalTwist, hR.1.pivotalTwist_twistPivotal]
    simp only [ribbonScalarDim_pivotalTwist, h2]
    exact h1
  -- the embedding
  have hgmul' : ∀ (x y : SimpleClass C) (w : SimpleClass (DrinfeldCenter C)),
      w ∉ Set.range (DrinfeldCenter.ofBraidedClass k (C := C)) →
      fusionCoeff k (DrinfeldCenter.ofBraidedClass k x).out
        (DrinfeldCenter.ofBraidedClass k y).out w.out = 0 := by
    intro x y w hw
    rw [DrinfeldCenter.fusionCoeff_out_ofBraidedClass]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg fun hc => hw ⟨c, hc⟩, mul_zero]
  have key := ModularData.isIntegral_pow_five_div_sq_orderOf_of_center
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (dual := SimpleClass.dual k) (one := SimpleClass.unit k C) (T := T)
    (M := fun x y z : SimpleClass (DrinfeldCenter C) => fusionCoeff k x.out y.out z.out)
    (dualJ := SimpleClass.dual k) (oneJ := SimpleClass.unit k (DrinfeldCenter C))
    (S := sMatrix k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality))
    (dJ := fun z => ribbonScalarDim k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) z.out)
    (Fm := CenterInduction.forgetMult k) (g := DrinfeldCenter.ofBraidedClass k)
    (SimpleClass.dual_involutive k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out) hamv
    (hmod.isUnit_det_sMatrix k) (SimpleClass.dual_involutive k)
    (SimpleClass.fusionCoeff_dual_unit k) (SimpleClass.fusionCoeff_dual_frobenius k)
    (fun x y z => fusionCoeff_comm k x.out y.out z.out)
    (sMatrix_mul_sMatrix k _ hRZ.1) (sMatrix_symm k _) (sMatrix_unit_right k _)
    (hRZ.sMatrix_dual_dual k) (fun x => ribbonScalarDim_ne_zero k _ x.out)
    (hRZ.ribbonScalarDim_dual_out k) (ribbonScalarDim_unit_out k _ hRZ.1)
    (by rw [CenterInduction.forgetMult_unit, if_pos rfl])
    (fun x hx => by rw [CenterInduction.forgetMult_unit, if_neg hx])
    (CenterInduction.forgetMult_dual k) (CenterInduction.sum_fusionCoeff_mul_forgetMult k)
    (CenterInduction.sum_forgetMult_mul_forgetMult' k)
    (DrinfeldCenter.ofBraidedClass_injective k) (DrinfeldCenter.ofBraidedClass_unit k)
    (DrinfeldCenter.ofBraidedClass_dual k)
    (DrinfeldCenter.fusionCoeff_out_ofBraidedClass_ofBraidedClass k) hgmul' hD m
  have hord : orderOf (T m) = orderOf (twistScalar k θ m.out) := (orderOf_units (y := T m)).symm
  rw [hord] at key
  exact key

end TensorCat
