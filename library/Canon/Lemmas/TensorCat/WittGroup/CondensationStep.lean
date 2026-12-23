import Canon.Lemmas.TensorCat.Condensation.CenterFactorization
import Canon.Lemmas.TensorCat.WittGroup.DeligneFPdim
import Canon.Lemmas.TensorCat.WittGroup.LagrangianCenter
import Canon.Lemmas.TensorCat.FPdimCatLowerBound
import Canon.Lemmas.TensorCat.FusionRules
import Canon.TensorCat.WittGroup

/-!
# Condensing a connected étale algebra in a Witt class

* `TensorCat.exists_isMonHom_iso_unit_of_FPdim_lt_two`: a connected algebra of dimension less
  than `2` is the unit algebra; so every other has dimension at least `2`.
* `TensorCat.NondegenerateBraidedFusionCat.exists_isProduct_isCenter_of_isCondensable`: for a
  condensable algebra `A` of a non-degenerate `C` the centralizer `K` of `C` in the centre of
  the `A`-modules is non-degenerate, `C ⊠ K` is a centre, and
  `FPdim K * FPdim A ^ 2 = FPdim C`; `exists_isProduct_isCenter_centralizer_central` also
  records which category `K` is.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple MonObj

universe w v u

namespace TensorCat

/-- An algebra of a fusion category with a line of morphisms from the unit object and of
Frobenius–Perron dimension less than `2` is isomorphic to the unit algebra. -/
theorem exists_isMonHom_iso_unit_of_FPdim_lt_two (k : Type w) [Field k] [IsAlgClosed k]
    {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
    [MonoidalPreadditive C] [IsFusion k C] {A : C} [MonObj A]
    (hA : Module.finrank k (𝟙_ C ⟶ A) = 1) (h2 : FPdim A < 2) :
    ∃ e : A ≅ 𝟙_ C, IsMonHom e.hom := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have hker := IsLocallyFinite.hasKernels k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  obtain ⟨i⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
  -- every summand is a copy of the unit object
  have hone : ∀ a : SimpleClass C, a ≠ SimpleClass.unit k C →
      Module.finrank k (a.out ⟶ A) = 0 := by
    intro a ha
    by_contra h0
    have hsum : ∑ x ∈ ({SimpleClass.unit k C, a} : Finset (SimpleClass C)),
        (Module.finrank k (x.out ⟶ A) : ℝ) * FPdim x.out ≤ FPdim A := by
      rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k A]
      exact Finset.sum_le_univ_sum_of_nonneg fun x => mul_nonneg (Nat.cast_nonneg _)
        (zero_le_one.trans (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero _)))
    rw [Finset.sum_pair (Ne.symm ha), (Linear.homCongr k i (Iso.refl A)).finrank_eq, hA,
      FrobeniusPerron.FPdim_unit_out] at hsum
    have h1 : (1 : ℝ) ≤ (Module.finrank k (a.out ⟶ A) : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.2 h0
    have h3 := one_le_mul_of_one_le_of_one_le h1
      (FrobeniusPerron.one_le_FPdim k a.out (Simple.not_isZero _))
    push_cast at hsum
    linarith
  -- so the retraction of the unit of the algebra is inverse to it
  have := simple_unit_of_isSemisimple k (C := C)
  obtain ⟨e, he⟩ := IsSemisimpleObject.exists_comp_eq_id (exists_bicone_simple k A)
    (one_ne_zero_of_finrank_eq_one k hA)
  obtain ⟨E⟩ := nonempty_decomposition_out k A
  have hd : e ≫ η[A] = 𝟙 A := by
    have hj : ∀ j, E.ι j ≫ e ≫ η[A] = E.ι j := fun j => by
      by_cases ha : E.idx j = SimpleClass.unit k C
      · obtain ⟨u⟩ : Nonempty ((E.idx j).out ≅ 𝟙_ C) := ⟨eqToIso (congrArg _ ha) ≪≫ i⟩
        obtain ⟨c, hc⟩ := exists_eq_smul_one_of_finrank_eq_one k hA (u.inv ≫ E.ι j)
        rw [← cancel_epi u.inv, ← Category.assoc, hc, Linear.smul_comp, reassoc_of% he]
      · have : Subsingleton ((E.idx j).out ⟶ A) :=
          Module.finrank_zero_iff.1 (hone _ ha)
        exact Subsingleton.elim _ _
    rw [← Category.id_comp (e ≫ η[A]), ← E.total, Preadditive.sum_comp]
    exact Finset.sum_congr rfl fun j _ => by rw [Category.assoc, hj j]
  refine ⟨⟨e, η[A], hd, he⟩, ⟨he, ?_⟩⟩
  have : IsIso η[A] := ⟨⟨e, he, hd⟩⟩
  rw [← cancel_epi (η[A] ⊗ₘ η[A]), tensorHom_comp_tensorHom_assoc, he, id_tensorHom_id,
    Category.id_comp]
  have h : (η[A] ⊗ₘ η[A]) ≫ μ[A] = (λ_ (𝟙_ C)).hom ≫ η[A] := by
    rw [tensorHom_def', Category.assoc, MonObj.one_mul, leftUnitor_naturality]
  rw [← Category.assoc, h, Category.assoc, he, Category.comp_id]
  rfl

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory

/-- Condensing a condensable algebra `A` of a non-degenerate braided fusion category `C` gives a
non-degenerate `K` of dimension `FPdim C / FPdim A ^ 2` such that `C ⊠ K` is a Drinfeld centre:
`K` is, up to braided equivalence, the centralizer of `C` in the centre of the category of
`A`-modules. -/
theorem exists_isProduct_isCenter_centralizer_central {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (C : NondegenerateBraidedFusionCat.{w, v} k) [IsFusion k C.Obj] {A : C.Obj}
    [MonObj A] [IsCommMonObj A] [MonoidalPreadditive C.Obj] [MonoidalLinear k C.Obj]
    (hA : IsCondensable k A) :
    ∃ (K P : NondegenerateBraidedFusionCat.{w, v} k), IsProduct C K P ∧ IsCenter P ∧
      IsBraidedEquivalent k K.Obj (centralizer (ProjMod.central A).essImage).FullSubcategory ∧
      ∃ _ : IsFusion k K.Obj, FPdimCat k K.Obj * FPdim A ^ 2 = FPdimCat k C.Obj := by
  have hM : HasTrivialMugerCenter C.Obj := C.2.2.2.2.2.2.2
  have hP : IsFusion k (ProjMod A) := ProjMod.isFusion k hA
  obtain ⟨hZ, hZM⟩ := ProjMod.isFusion_drinfeldCenter k hA
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := DrinfeldCenter (ProjMod A))
  obtain ⟨hT, hK, hKM⟩ := ProjMod.factorization_central k hM hA
  let T := ((ProjMod.central A).prod (centralizer (ProjMod.central A).essImage).ι) ⋙
    tensor (DrinfeldCenter (ProjMod A))
  have hb : IsProdBraided T :=
    isProdBraided_prod_comp_tensor _ _ fun X Y =>
      (Y.property _ ((ProjMod.central A).obj_mem_essImage X)).symm
  refine ⟨⟨(centralizer (ProjMod.central A).essImage).FullSubcategory, inferInstance,
      inferInstance, inferInstance, inferInstance, inferInstance, hK, hKM⟩,
    ⟨DrinfeldCenter (ProjMod A), inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hZ, hZM⟩, ⟨T, inferInstance, hT, hb⟩, ?_,
    IsBraidedEquivalent.refl k _, hK, ?_⟩
  · exact ⟨ProjMod A, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      inferInstance, hP, inferInstance, inferInstance, DrinfeldCenter.isInherited k _,
      IsBraidedEquivalent.refl k (DrinfeldCenter (ProjMod A))⟩
  · have hC1 : 1 ≤ FPdimCat k C.Obj := one_le_FPdimCat_of_isFusion k C.Obj
    refine mul_left_cancel₀ (show FPdimCat k C.Obj ≠ 0 by linarith) ?_
    rw [← _root_.mul_assoc, ← hT.FPdimCat_eq_mul,
      ProjMod.FPdimCat_drinfeldCenter_mul_FPdim_sq k (C := C.Obj) (A := A), sq]

/-- Condensing a condensable algebra `A` of a non-degenerate braided fusion category `C` gives a
non-degenerate `K` of dimension `FPdim C / FPdim A ^ 2` such that `C ⊠ K` is a Drinfeld centre:
`K` is the centralizer of `C` in the centre of the category of `A`-modules. -/
theorem exists_isProduct_isCenter_of_isCondensable {k : Type w} [Field k] [IsAlgClosed k]
    [CharZero k] (C : NondegenerateBraidedFusionCat.{w, v} k) [IsFusion k C.Obj] {A : C.Obj}
    [MonObj A] (hA : IsCondensable k A) :
    ∃ (K P : NondegenerateBraidedFusionCat.{w, v} k), IsProduct C K P ∧ IsCenter P ∧
      ∃ _ : IsFusion k K.Obj, FPdimCat k K.Obj * FPdim A ^ 2 = FPdimCat k C.Obj := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C.Obj)
  have := IsMultitensor.monoidalLinear (k := k) (C := C.Obj)
  have : IsCommMonObj A := hA.1
  obtain ⟨K, P, hP, hZ, -, hd⟩ := exists_isProduct_isCenter_centralizer_central C hA
  exact ⟨K, P, hP, hZ, hd⟩

end NondegenerateBraidedFusionCat

end TensorCat
