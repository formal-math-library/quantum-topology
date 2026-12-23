import Canon.Lemmas.TensorCat.TwistOrderCenter
import Canon.Lemmas.ModularData.CenterData

/-!
# The numerical data of a pre-modular category and of its centre

A pre-modular category `C` over an algebraically closed field of characteristic zero, with its
Drinfeld centre, gives centre data in the sense of `ModularData.IsCenterData`: the fusion rule
and the dimensions of `C`, the modular data of the centre for the twist of its pivotal
structure, the multiplicities of the forgetful functor and the embedding of the classes of
simple objects of `C` given by the braiding.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [RightRigidCategory C]

/-- **The centre data of a pre-modular category.** The fusion rule of a pre-modular category (a
braided fusion category with a ribbon structure `θ`), with the dimensions of its simple objects,
is part of centre data: those of its Drinfeld centre. -/
theorem IsRibbon.exists_isCenterData [IsFusion k C] [Fintype (SimpleClass C)]
    [DecidableEq (SimpleClass C)] {θ : 𝟭 C ≅ 𝟭 C} (hR : IsRibbon θ) :
    ∃ (J : Type (max u v)) (_ : Fintype J) (_ : DecidableEq J) (M : J → J → J → ℕ)
      (dualJ : J → J) (oneJ : J) (S : Matrix J J k) (dJ : J → k) (Fm : J → SimpleClass C → ℕ)
      (g : SimpleClass C → J),
      ModularData.IsCenterData
        (fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
        (SimpleClass.dual k) (SimpleClass.unit k C) (fun x => ribbonScalarDim k θ x.out)
        M dualJ oneJ S dJ Fm g := by
  have hC : IsFusion k C := inferInstance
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
  have hgmul' : ∀ (x y : SimpleClass C) (w : SimpleClass (DrinfeldCenter C)),
      w ∉ Set.range (DrinfeldCenter.ofBraidedClass k (C := C)) →
      fusionCoeff k (DrinfeldCenter.ofBraidedClass k x).out
        (DrinfeldCenter.ofBraidedClass k y).out w.out = 0 := by
    intro x y w hw
    classical
    rw [DrinfeldCenter.fusionCoeff_out_ofBraidedClass]
    refine Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg fun hc => hw ⟨c, hc⟩, mul_zero]
  -- the underlying object of the image of a class is its representative
  have hF1 : ∀ x y : SimpleClass C,
      CenterInduction.forgetMult k (DrinfeldCenter.ofBraidedClass k x) y =
        if x = y then 1 else 0 := by
    intro x y
    have := DrinfeldCenter.faithful_ofBraided (C := C)
    have := DrinfeldCenter.full_ofBraided (C := C)
    have := DrinfeldCenter.additive_ofBraided (C := C)
    have := DrinfeldCenter.linear_ofBraided (C := C) k
    have h := isSplitSemisimple_out k hC
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mapOfFull_iso k (DrinfeldCenter.ofBraided C) x
    have e₁ : (DrinfeldCenter.forget C).obj (DrinfeldCenter.ofBraidedClass k x).out ≅ x.out :=
      (DrinfeldCenter.forget C).mapIso e
    unfold CenterInduction.forgetMult
    rw [(Linear.homCongr k (Iso.refl y.out) e₁).finrank_eq,
      CategoryTheory.Semisimple.finrank_hom_family h.orth h.scalar
        (fun i => SimpleClass.id_out_ne_zero i) y x]
    by_cases hxy : x = y
    · rw [if_pos hxy, if_pos hxy.symm]
    · rw [if_neg hxy, if_neg (Ne.symm hxy)]
  -- the forgetful functor preserves dimensions
  have hF2 : ∀ z : SimpleClass (DrinfeldCenter C),
      ribbonScalarDim k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) z.out =
        ∑ x : SimpleClass C, (CenterInduction.forgetMult k z x : k) *
          ribbonScalarDim k θ x.out := by
    intro z
    rw [ribbonScalarDim_pivotalTwist, DrinfeldCenter.scalarDim_eq_forget,
      ← ribbonScalarDim_pivotalTwist, hR.1.pivotalTwist_twistPivotal, ribbonScalarDim_eq_sum]
    rfl
  let _ : DecidableEq (SimpleClass (DrinfeldCenter C)) := Classical.decEq _
  refine ⟨SimpleClass (DrinfeldCenter C), inferInstance, inferInstance,
    fun x y z => fusionCoeff k x.out y.out z.out, SimpleClass.dual k,
    SimpleClass.unit k (DrinfeldCenter C), sMatrix k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality),
    fun z => ribbonScalarDim k (pivotalTwist (DrinfeldCenter C)
      pivotalIso pivotalIso_naturality) z.out,
    CenterInduction.forgetMult k, DrinfeldCenter.ofBraidedClass k, ?_⟩
  exact
    { hdual := SimpleClass.dual_involutive k
      hN1 := SimpleClass.fusionCoeff_dual_unit k
      hfrob := SimpleClass.fusionCoeff_dual_frobenius k
      hcomm := fun x y z => fusionCoeff_comm k x.out y.out z.out
      hd := fun x y => by
        have h := sMatrix_mul_sMatrix k θ hR.1 (SimpleClass.unit k C) x y
        simp only [sMatrix_unit_left, ribbonScalarDim_unit_out k θ hR.1, one_mul] at h
        exact h
      hd1 := ribbonScalarDim_unit_out k θ hR.1
      hddual := hR.ribbonScalarDim_dual_out k
      hdet := hmod.isUnit_det_sMatrix k
      hdualJ := SimpleClass.dual_involutive k
      hM1 := SimpleClass.fusionCoeff_dual_unit k
      hfrobJ := SimpleClass.fusionCoeff_dual_frobenius k
      hcommJ := fun x y z => fusionCoeff_comm k x.out y.out z.out
      hS := sMatrix_mul_sMatrix k _ hRZ.1
      hsymm := sMatrix_symm k _
      hone := sMatrix_unit_right k _
      hSdual := hRZ.sMatrix_dual_dual k
      hdJ := fun x => ribbonScalarDim_ne_zero k _ x.out
      hdJdual := hRZ.ribbonScalarDim_dual_out k
      hdJ1 := ribbonScalarDim_unit_out k _ hRZ.1
      hFone := by rw [CenterInduction.forgetMult_unit, if_pos rfl]
      hFone' := fun x hx => by rw [CenterInduction.forgetMult_unit, if_neg hx]
      hFdual := CenterInduction.forgetMult_dual k
      hFmul := CenterInduction.sum_fusionCoeff_mul_forgetMult k
      hFind := CenterInduction.sum_forgetMult_mul_forgetMult' k
      hg := DrinfeldCenter.ofBraidedClass_injective k
      hg1 := DrinfeldCenter.ofBraidedClass_unit k
      hgdual := DrinfeldCenter.ofBraidedClass_dual k
      hgmul := DrinfeldCenter.fusionCoeff_out_ofBraidedClass_ofBraidedClass k
      hgmul' := hgmul'
      hFg := hF1
      hdJF := hF2 }

end TensorCat
