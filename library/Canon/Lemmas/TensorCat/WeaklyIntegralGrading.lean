/-
Weakly integral fusion categories that are not integral are graded by a group with two
elements.
-/
import Canon.Lemmas.ModularData.SignCharacter
import Canon.Lemmas.TensorCat.FPdimCatIntegral
import Canon.Lemmas.TensorCat.FPdimNat
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.RankBound
import Canon.Lemmas.TensorCat.SemisimpleDirectSum
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.TensorCat.Integral

/-!
# The grading of a weakly integral fusion category that is not integral

* `TensorCat.Grading.ofSimpleClassDegree`: a function `deg` from the classes of simple objects
  of a fusion category to a group that is multiplicative on the fusion rule (`deg z = deg x *
  deg y` whenever `z` occurs in the product of `x` and `y`) gives a grading: the objects of
  degree `g` are those all of whose simple constituents have degree `g`.
* `TensorCat.exists_grading_card_two_of_not_isIntegral`: a fusion category whose
  Frobenius–Perron dimension is a natural number and in which the Frobenius–Perron dimension
  of some object is not an integer has a faithful grading by a group with two elements: the
  sign character of the Frobenius–Perron dimension
  (`ModularData.exists_sign_of_forall_ne_intCast`) is such a function.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w w' v u

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

/-- The grading of a fusion category by a function on the classes of simple objects that is
multiplicative on the fusion rule: the objects of degree `g` are those all of whose simple
constituents have degree `g`. -/
noncomputable def Grading.ofSimpleClassDegree {G : Type w'} [Group G] (deg : SimpleClass C → G)
    (hdeg : ∀ x y z : SimpleClass C, fusionCoeff k x.out y.out z.out ≠ 0 →
      deg z = deg x * deg y) : Grading G C :=
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  Grading.ofTensorAdditive (fun g => ofSimpleClasses {a | deg a = g})
    (by
      rintro g h Z W hZ hW a ⟨f, hf⟩
      have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
      obtain ⟨DZ⟩ := nonempty_decomposition_out k Z
      obtain ⟨DW⟩ := nonempty_decomposition_out k W
      have hid : 𝟙 (Z ⊗ W) = ∑ i, ∑ j, (DZ.π i ⊗ₘ DW.π j) ≫ (DZ.ι i ⊗ₘ DW.ι j) := by
        rw [← id_tensorHom_id, ← DZ.total, sum_tensor]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← DW.total, tensor_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [tensorHom_comp_tensorHom]
      have hex : ∃ i j, f ≫ (DZ.π i ⊗ₘ DW.π j) ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hf
        rw [← Category.comp_id f, hid, Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [Preadditive.comp_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Category.assoc, hcon i j, zero_comp]
      obtain ⟨i, j, hij⟩ := hex
      have hi : deg (DZ.idx i) = g := hZ _ ⟨DZ.ι i, fun h0 => by
        apply SimpleClass.id_out_ne_zero (DZ.idx i)
        rw [← DZ.ι_π i, h0, zero_comp]⟩
      have hj : deg (DW.idx j) = h := hW _ ⟨DW.ι j, fun h0 => by
        apply SimpleClass.id_out_ne_zero (DW.idx j)
        rw [← DW.ι_π j, h0, zero_comp]⟩
      change deg a = g * h
      rw [← hi, ← hj]
      exact hdeg _ _ a (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hij⟩).ne')
    (by
      intro g h hgh X Y hX hY f
      obtain ⟨DX⟩ := nonempty_decomposition_out k X
      have h0 : ∀ i, DX.ι i ≫ f = 0 := fun i => by
        by_contra hne
        have hi : deg (DX.idx i) = g := hX _ ⟨DX.ι i, fun h0 => by
          apply SimpleClass.id_out_ne_zero (DX.idx i)
          rw [← DX.ι_π i, h0, zero_comp]⟩
        exact hgh (hi.symm.trans (hY _ ⟨DX.ι i ≫ f, hne⟩))
      rw [← Category.id_comp f, ← DX.total, Preadditive.sum_comp]
      exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, h0 i, comp_zero])
    (by
      intro X
      have := IsLocallyFinite.hasKernels k C
      obtain ⟨n, S, b, hS, hb, hX⟩ := exists_bicone_simple k X
      have hex : ∀ i, ∃ a : SimpleClass C, Nonempty (S i ≅ a.out) := fun i =>
        SimpleClass.exists_nonempty_iso_out (S i) (hS i)
      choose a ha using hex
      refine ⟨n, fun i => deg (a i), S, b, fun i c hc => ?_, hb, hX⟩
      obtain ⟨f, hf⟩ := hc
      obtain ⟨e⟩ := ha i
      have hca : c = a i := by
        by_contra hne
        have h1 := SimpleClass.homOrthogonal_out.eq_zero hne (f ≫ e.hom)
        exact hf (by rw [← Category.comp_id f, ← e.hom_inv_id, ← Category.assoc, h1, zero_comp])
      change deg c = deg (a i)
      rw [hca])
    (by
      intro g n Y b hb hY a ha
      obtain ⟨f, hf⟩ := ha
      have hex : ∃ i, f ≫ b.π i ≠ 0 := by
        by_contra hcon
        push Not at hcon
        apply hf
        rw [← Category.comp_id f, ← IsBilimit.total hb, Preadditive.comp_sum]
        exact Finset.sum_eq_zero fun i _ => by rw [← Category.assoc, hcon i, zero_comp]
      obtain ⟨i, hi⟩ := hex
      exact hY i a ⟨f ≫ b.π i, hi⟩)

/-- **Weakly integral, not integral.** A fusion category whose Frobenius–Perron dimension is a
natural number and which is not integral has a faithful grading by a group with two
elements. -/
theorem exists_grading_card_two_of_not_isIntegral [IsAlgClosed k]
    (hw : ∃ n : ℕ, FPdimCat k C = n) (hC : ¬ IsIntegral k C) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (γ : Grading G C),
      γ.IsFaithful ∧ Nat.card G = 2 := by
  classical
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  obtain ⟨n, hn⟩ := hw
  -- a class of simple objects whose dimension is not an integer
  obtain ⟨x₀, hx₀⟩ : ∃ x₀ : SimpleClass C, ∀ m : ℤ, FPdim x₀.out ≠ m := by
    by_contra hcon
    push Not at hcon
    choose m hm using hcon
    refine hC ⟨inferInstance, fun X =>
      ⟨∑ x : SimpleClass C, (Module.finrank k (x.out ⟶ X) : ℤ) * m x, ?_⟩⟩
    rw [FrobeniusPerron.FPdim_eq_sum_finrank_mul k X]
    push_cast
    exact Finset.sum_congr rfl fun x _ => by rw [hm x]
  obtain ⟨ε, hε0, hε⟩ := ModularData.exists_sign_of_forall_ne_intCast
    (N := fun x y z : SimpleClass C => fusionCoeff k x.out y.out z.out)
    (d := fun x => FPdim x.out) (FrobeniusPerron.FPdim_out_mul_out k)
    (fun x => lt_of_lt_of_le one_pos
      (FrobeniusPerron.one_le_FPdim k x.out (Simple.not_isZero x.out)))
    (fun x => isIntegral_FPdim k x.out) (n := n)
    (by rw [← hn, FPdimCat, finsum_eq_sum_of_fintype]) hx₀
  refine ⟨ℤˣ, inferInstance, inferInstance, Grading.ofSimpleClassDegree k ε hε, fun g => ?_, ?_⟩
  · rcases Int.units_eq_one_or g with rfl | rfl
    · have := IsFusion.simple_unit k C
      exact ⟨𝟙_ C, (Grading.ofSimpleClassDegree k ε hε).unit_mem, Simple.not_isZero (𝟙_ C)⟩
    · exact ⟨x₀.out, (ofSimpleClasses_out_iff k _ x₀).mpr hε0, Simple.not_isZero x₀.out⟩
  · rw [Nat.card_eq_fintype_card]
    exact Fintype.card_units_int

end TensorCat
