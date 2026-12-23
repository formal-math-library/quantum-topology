/-
Indicators and integrality facts for pivotal fusion categories of rank three.
-/
import Canon.Lemmas.DrinfeldCenter.FPdimCatSq
import Canon.Lemmas.FrobeniusSchur.GenExponent
import Canon.Lemmas.FrobeniusSchur.RotationOrder
import Canon.Lemmas.TensorCat.FPdimCatIntegral
import Canon.Lemmas.TensorCat.PositiveSpherical
import Canon.Lemmas.TensorCat.SphericalOfDim

/-!
# Facts used for pivotal fusion categories of rank three

* `TensorCat.exists_int_FPdimCat_eq_of_rank_three_of_dual_ne`: with a class that is not
  self-dual, a fusion category of rank three is integral.
* `TensorCat.isSpherical_of_forall_dual_eq`: self-duality makes a pivotal structure spherical.
* `TensorCat.indicator_one_out`, `TensorCat.exists_int_indicator_two_out`: the first two
  Frobenius–Schur indicators of a simple object.
* `TensorCat.exists_int_FPdimCat_eq_of_scalarDim_eq_intCast`: integer dimensions force an
  integer Frobenius–Perron dimension.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace TensorCat

/-- A real number that is integral over the integers and rational is an integer. -/
theorem exists_eq_intCast_of_isIntegral_of_eq_ratCast {x : ℝ} {q : ℚ} (hx : IsIntegral ℤ x)
    (hq : x = q) : ∃ n : ℤ, x = n := by
  subst hq
  have h : IsIntegral ℤ q := by
    rwa [← isIntegral_algebraMap_iff (algebraMap ℚ ℝ).injective, eq_ratCast]
  obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.1 h
  exact ⟨n, by rw [← hn]; simp⟩

section General

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- A fusion category of rank three with a class that is not self-dual has integer
Frobenius–Perron dimension: the square of that class has no unit summand. -/
theorem exists_int_FPdimCat_eq_of_rank_three_of_dual_ne (hC : rank C = 3) (a : SimpleClass C)
    (ha : SimpleClass.dual k a ≠ a) : ∃ n : ℤ, FPdimCat k C = n := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k _
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : k, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end k X).2 f
  set e := SimpleClass.unit k C
  set b := SimpleClass.dual k a
  have hea : a ≠ e := fun h => ha (by rw [show b = SimpleClass.dual k a from rfl, h]
                                      exact SimpleClass.dual_unit k)
  have heb : b ≠ e := fun h => hea ((SimpleClass.dual_involutive k).injective
    (h.trans (SimpleClass.dual_unit k).symm))
  have huniv : (Finset.univ : Finset (SimpleClass C)) = {e, a, b} :=
    (Finset.eq_univ_of_card _ (by
      rw [Finset.card_insert_of_notMem (by simp [hea.symm, heb.symm]),
        Finset.card_pair (Ne.symm ha), ← Nat.card_eq_fintype_card]; exact hC.symm)).symm
  have hsum : ∀ f : SimpleClass C → ℝ, ∑ y, f y = f e + (f a + f b) := fun f => by
    rw [huniv, Finset.sum_insert (by simp [hea.symm, heb.symm]), Finset.sum_pair (Ne.symm ha)]
  have h1 := FrobeniusPerron.FPdim_out_mul_out k a a
  rw [hsum, SimpleClass.fusionCoeff_unit_of_split k hsplit, if_neg (Ne.symm ha), Nat.cast_zero,
    zero_mul, zero_add, FrobeniusPerron.FPdim_dual_out k, ← add_mul] at h1
  have h2 := mul_right_cancel₀ (zero_lt_one.trans_le
    (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))).ne' h1
  refine ⟨1 + 2 * ((fusionCoeff k a.out a.out a.out + fusionCoeff k a.out a.out b.out : ℕ) :
    ℤ) ^ 2, ?_⟩
  rw [FPdimCat, finsum_eq_sum_of_fintype, hsum, FrobeniusPerron.FPdim_dual_out k,
    FrobeniusPerron.FPdim_unit_out k, h2]
  push_cast
  ring

variable [RightRigidCategory C] [PivotalCategoryB C]

/-- A pivotal fusion category all whose simple objects are self-dual is spherical. -/
theorem isSpherical_of_forall_dual_eq (h : ∀ a : SimpleClass C, SimpleClass.dual k a = a) :
    IsSpherical C := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  refine isSpherical_of_forall_simple_leftTrace_id_eq k inferInstance fun X hX => ?_
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have := IsMultitensor.simple_of_exactPairing k X (Xᘁ : C)
  obtain ⟨e'⟩ := SimpleClass.nonempty_out_mk_iso (Xᘁ : C)
  have hd : SimpleClass.mk (Xᘁ : C) = SimpleClass.mk X :=
    (SimpleClass.dual_mk k X (Xᘁ : C)).symm.trans (h _)
  rw [hd] at e'
  have := PivotalCategoryB.scalarDim_eq_of_iso k (e'.symm ≪≫ e)
  rw [PivotalCategoryB.scalarDim_rightDual k hunit] at this
  rw [← endScalar_smul_id_eq hunit (PivotalCategoryB.rightTrace (𝟙 X)), this]
  exact (endScalar_smul_id_eq hunit _).symm

/-- In a pivotal fusion category the dimensions of the classes of simple objects multiply by
the fusion rules. -/
theorem scalarDim_out_mul_out [Fintype (SimpleClass C)] (x y : SimpleClass C) :
    PivotalCategoryB.scalarDim k x.out * PivotalCategoryB.scalarDim k y.out =
      ∑ w : SimpleClass C,
        (fusionCoeff k x.out y.out w.out : k) * PivotalCategoryB.scalarDim k w.out := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hU : Function.Bijective (algebraMap k (End (𝟙_ C))) := IsTensor.unit_end
  rw [← PivotalCategoryB.scalarDim_tensor k hU]
  have key := cyclic_id_eq_sum_simpleClass k
    (fun (A : C) (f : A ⟶ A) => PivotalCategoryB.scalarTrace k f)
    (fun A => PivotalCategoryB.scalarTrace_zero k A)
    (fun A f g => PivotalCategoryB.scalarTrace_add k hU f g)
    (fun A B f g => PivotalCategoryB.scalarTrace_comp_comm k f g) (x.out ⊗ y.out)
  simp only [nsmul_eq_mul] at key
  exact key

end General

section Complex

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [IsFusion ℂ C]

/-- The first Frobenius–Schur indicator of a simple object is `1` for the class of the unit and
`0` otherwise. -/
theorem indicator_one_out [RightRigidCategory C] [PivotalCategoryB C] (x : SimpleClass C)
    [Decidable (x = SimpleClass.unit ℂ C)] :
    FrobeniusSchur.indicator ℂ 1 x.out = if x = SimpleClass.unit ℂ C then 1 else 0 := by
  classical
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  have hfin : Module.finrank ℂ (𝟙_ C ⟶ BraidRep.tensorPow x.out 1) =
      if x = SimpleClass.unit ℂ C then 1 else 0 := by
    refine (Linear.homCongr ℂ e.symm (ρ_ x.out)).finrank_eq.trans ?_
    rw [SimpleClass.finrank_hom_out ℂ hsplit]
    exact if_congr eq_comm rfl rfl
  have := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) (BraidRep.tensorPow x.out 1)
  have h1 := FrobeniusSchur.rotation_pow_eq_one ℂ x.out 1
  rw [pow_one] at h1
  rw [FrobeniusSchur.indicator, h1, LinearMap.trace_one, hfin]
  split_ifs <;> simp

/-- The second Frobenius–Schur indicator of a self-dual simple object is an integer of absolute
value at most one. -/
theorem exists_int_indicator_two_out [RightRigidCategory C] [PivotalCategoryB C]
    (x : SimpleClass C) (hx : SimpleClass.dual ℂ x = x) :
    ∃ n : ℤ, |(n : ℝ)| ≤ 1 ∧ FrobeniusSchur.indicator ℂ 2 x.out = n := by
  classical
  have hsplit : ∀ X : C, Simple X → ∀ f : X ⟶ X, ∃ c : ℂ, f = c • 𝟙 X := fun X _ f =>
    exists_eq_smul_id_of_surjective_algebraMap (IsLocallyFinite.bijective_algebraMap_end ℂ X).2 f
  obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso ℂ (C := C)
  have hfin : Module.finrank ℂ (𝟙_ C ⟶ BraidRep.tensorPow x.out 2) = 1 := by
    refine (Linear.homCongr ℂ e.symm (whiskerLeftIso x.out (ρ_ x.out))).finrank_eq.trans ?_
    have h := SimpleClass.fusionCoeff_dual_unit ℂ x
    rwa [hx] at h
  have := IsLocallyFinite.finite_hom (k := ℂ) (𝟙_ C) (BraidRep.tensorPow x.out 2)
  set E := FrobeniusSchur.rotation ℂ x.out 2
  obtain ⟨v, hv, hspan⟩ := finrank_eq_one_iff'.1 hfin
  obtain ⟨c, hc⟩ := hspan (E v)
  have hE : E = c • 1 := LinearMap.ext fun f => by
    obtain ⟨a, rfl⟩ := hspan f
    rw [map_smul, ← hc, LinearMap.smul_apply, Module.End.one_apply, smul_comm]
  have hc2 : c ^ 2 = 1 := by
    have h := congrArg (fun f : Module.End ℂ _ => f v)
      (FrobeniusSchur.rotation_pow_eq_one ℂ x.out 2)
    simp only [show FrobeniusSchur.rotation ℂ x.out 2 = c • 1 from hE, smul_pow, one_pow,
      LinearMap.smul_apply, Module.End.one_apply] at h
    exact smul_left_injective ℂ hv (h.trans (one_smul ℂ v).symm)
  have hind : FrobeniusSchur.indicator ℂ 2 x.out = c := by
    rw [FrobeniusSchur.indicator, show FrobeniusSchur.rotation ℂ x.out 2 = c • 1 from hE,
      map_smul, LinearMap.trace_one, hfin]
    simp
  rcases sq_eq_one_iff.1 hc2 with rfl | rfl
  · exact ⟨1, by simp, by simp [hind]⟩
  · exact ⟨-1, by simp, by simp [hind]⟩

variable [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- A spherical fusion category over `ℂ` whose dimensions are integers has integer
Frobenius–Perron dimension: the Frobenius–Perron dimension of the centre is a column of its
`S`-matrix divided by an integer. -/
theorem exists_int_FPdimCat_eq_of_scalarDim_eq_intCast
    (hint : ∀ x : SimpleClass C, ∃ n : ℤ, PivotalCategoryB.scalarDim ℂ x.out = n) :
    ∃ n : ℤ, FPdimCat ℂ C = n := by
  classical
  have hC : IsFusion ℂ C := inferInstance
  have hdim : PivotalCategoryB.categoryDim ℂ (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero ℂ
  have hZ : IsFusion ℂ (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion ℂ hC hdim
  have hmod := DrinfeldCenter.isModular_pivotalTwist ℂ hC hdim
  have hR : IsRibbon (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) := hmod.1.2
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    SimpleClass.finite_of_isFiniteAbelian ℂ _
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  set θ := pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality with hθ
  choose n hn using hint
  -- the Frobenius–Perron dimension of the centre is a column of its `S`-matrix
  have hψ : ∀ x y : SimpleClass (DrinfeldCenter C), ((FPdim x.out : ℝ) : ℂ) * (FPdim y.out : ℝ) =
      ∑ z : SimpleClass (DrinfeldCenter C),
        (fusionCoeff ℂ x.out y.out z.out : ℂ) * ((FPdim z.out : ℝ) : ℂ) := fun x y => by
    exact_mod_cast FrobeniusPerron.FPdim_out_mul_out ℂ x y
  obtain ⟨j, hj⟩ := ModularData.exists_eq_S_div_of_mul_eq_sum (hmod.isUnit_det_sMatrix ℂ)
    (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_frobenius ℂ)
    (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hR.1) (fun x => ribbonScalarDim_ne_zero ℂ _ x.out)
    (ψ := fun z => ((FPdim z.out : ℝ) : ℂ)) hψ (fun h => by
      have := congrFun h (SimpleClass.unit ℂ (DrinfeldCenter C))
      simp [FrobeniusPerron.FPdim_unit_out ℂ] at this)
  have hrow := ModularData.sum_S_div_mul_S_dual_div (hmod.isUnit_det_sMatrix ℂ)
    (SimpleClass.dual_involutive ℂ) (SimpleClass.fusionCoeff_dual_unit ℂ)
    (SimpleClass.fusionCoeff_dual_frobenius ℂ)
    (fun x y z => fusionCoeff_comm ℂ x.out y.out z.out)
    (sMatrix_mul_sMatrix ℂ θ hR.1) (sMatrix_symm ℂ θ) (sMatrix_unit_right ℂ θ)
    (hR.sMatrix_dual_dual ℂ) (fun x => ribbonScalarDim_ne_zero ℂ _ x.out)
    (hR.ribbonScalarDim_dual_out ℂ) (ribbonScalarDim_unit_out ℂ θ hR.1) j
  have hD : (∑ z : SimpleClass (DrinfeldCenter C), ribbonScalarDim ℂ θ z.out ^ 2) =
      (((∑ x, n x ^ 2 : ℤ) : ℂ)) ^ 2 := by
    have h := DrinfeldCenter.categoryDim_eq_sq ℂ hC hdim
    unfold PivotalCategoryB.categoryDim at h
    rw [finsum_eq_sum_of_fintype, finsum_eq_sum_of_fintype] at h
    simp only [hθ, ribbonScalarDim_pivotalTwist]
    rw [h]
    push_cast
    simp [hn]
  have hdj : ∃ m : ℤ, ribbonScalarDim ℂ θ j.out = m := by
    refine ⟨∑ x, (Module.finrank ℂ ((DrinfeldCenter.forget C).obj j.out ⟶ x.out) : ℤ) * n x, ?_⟩
    rw [hθ, ribbonScalarDim_pivotalTwist,
      DrinfeldCenter.scalarDim_out_eq_sum_finrank_forget_hom ℂ hC]
    push_cast
    simp [hn]
  obtain ⟨m, hm⟩ := hdj
  rw [hD, hm] at hrow
  have hF : ((FPdimCat ℂ C : ℝ) : ℂ) ^ 2 = ((∑ x, n x ^ 2 : ℤ) : ℂ) ^ 2 / (m : ℂ) ^ 2 := by
    rw [← hrow, ← Complex.ofReal_pow, ← DrinfeldCenter.FPdimCat_eq_sq ℂ, FPdimCat,
      finsum_eq_sum_of_fintype, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [← hm, ← hj z, ← hj (SimpleClass.dual ℂ z), FrobeniusPerron.FPdim_dual_out ℂ, ← sq,
      Complex.ofReal_pow]
  have hF' : FPdimCat ℂ C ^ 2 = (((∑ x, n x ^ 2 : ℤ) / m : ℚ) : ℝ) ^ 2 := by
    apply Complex.ofReal_injective
    push_cast
    rw [hF, div_pow]
    simp
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hF' with h | h
  · exact exists_eq_intCast_of_isIntegral_of_eq_ratCast (isIntegral_FPdimCat ℂ) h
  · exact exists_eq_intCast_of_isIntegral_of_eq_ratCast (q := -((∑ x, n x ^ 2 : ℤ) / m : ℚ))
      (isIntegral_FPdimCat ℂ) (by rw [h, Rat.cast_neg])

end Complex

end TensorCat
