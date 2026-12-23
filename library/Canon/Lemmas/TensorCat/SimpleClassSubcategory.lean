/-
The fusion subcategory spanned by a set of classes of simple objects closed under fusion.
-/
import Canon.Lemmas.TensorCat.FusionSubcategory

/-!
# The fusion subcategory of a set of classes of simple objects

Let `C` be a fusion category over a field `k` and `S` a set of classes of simple objects of
`C`. The objects all of whose simple constituents have their class in `S` form the class
`TensorCat.ofSimpleClasses S`.

* `TensorCat.ofSimpleClasses_out_iff`: the chosen representative of a class lies in
  `TensorCat.ofSimpleClasses S` exactly when the class lies in `S`.
* `TensorCat.isThickMonoidal_ofSimpleClasses`: if `S` contains the class of the unit object
  and every class with a non-zero fusion multiplicity in the product of two classes of `S`,
  then `TensorCat.ofSimpleClasses S` is a thick monoidal class, that is a fusion subcategory
  of `C`.

This is the converse of `TensorCat.IsThickMonoidal.prop_iff_forall_out`: fusion subcategories
are the same as sets of classes of simple objects closed under the fusion rules.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CategoryTheory.Semisimple Module

universe w v u

namespace TensorCat

section Def

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]

/-- The objects all of whose simple constituents have their class in `S`: every class of
simple objects whose chosen representative has a non-zero morphism to the object belongs to
`S`. -/
def ofSimpleClasses (S : Set (SimpleClass C)) : ObjectProperty C :=
  fun Z => ∀ a : SimpleClass C, (∃ f : a.out ⟶ Z, f ≠ 0) → a ∈ S

end Def

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [IsFusion k C]

include k in
/-- The chosen representative of a class of simple objects lies in the class of objects spanned
by a set `S` of classes exactly when its class lies in `S`. -/
theorem ofSimpleClasses_out_iff (S : Set (SimpleClass C)) (a : SimpleClass C) :
    ofSimpleClasses S a.out ↔ a ∈ S := by
  let := IsLocallyFinite.toAbelian k C
  constructor
  · intro h
    exact h a ⟨𝟙 a.out, SimpleClass.id_out_ne_zero a⟩
  · rintro ha b ⟨f, hf⟩
    by_cases hab : b = a
    · rw [hab]
      exact ha
    · exact absurd (SimpleClass.homOrthogonal_out.eq_zero hab f) hf

/-- **A set of classes of simple objects closed under fusion spans a fusion subcategory.** Let
`S` be a set of classes of simple objects of a fusion category that contains the class of the
unit object and, with two classes, every class whose fusion multiplicity in their product is
not zero. Then the objects all of whose simple constituents have their class in `S` contain
the unit object and are closed under tensor products, direct sums and retracts. -/
theorem isThickMonoidal_ofSimpleClasses (S : Set (SimpleClass C))
    (h1 : SimpleClass.unit k C ∈ S)
    (hS : ∀ i j l : SimpleClass C, i ∈ S → j ∈ S → fusionCoeff k i.out j.out l.out ≠ 0 →
      l ∈ S) :
    IsThickMonoidal (ofSimpleClasses S) := by
  let := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hfin := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  refine
    { prop_unit := ?_
      prop_tensor := ?_
      of_retract := ?_
      prop_biprod := ?_ }
  · rintro a ⟨f, hf⟩
    have hu : Simple (𝟙_ C) := IsFusion.simple_unit k C
    have := isIso_of_hom_simple hf
    obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
    have ha : a = SimpleClass.unit k C :=
      SimpleClass.eq_of_nonempty_out_iso ⟨asIso f ≪≫ e.symm⟩
    rw [ha]
    exact h1
  · rintro Z W hZ hW a ⟨f, hf⟩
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
    have hi : DZ.idx i ∈ S := hZ _ ⟨DZ.ι i, fun h0 => by
      apply SimpleClass.id_out_ne_zero (DZ.idx i)
      rw [← DZ.ι_π i, h0, zero_comp]⟩
    have hj : DW.idx j ∈ S := hW _ ⟨DW.ι j, fun h0 => by
      apply SimpleClass.id_out_ne_zero (DW.idx j)
      rw [← DW.ι_π j, h0, zero_comp]⟩
    exact hS _ _ a hi hj (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hij⟩).ne'
  · rintro X Y r hY a ⟨f, hf⟩
    refine hY a ⟨f ≫ r.i, fun h0 => hf ?_⟩
    have h := congrArg (· ≫ r.r) h0
    simpa using h
  · rintro X Y b hb hX hY a ⟨f, hf⟩
    by_cases h0 : f ≫ b.fst = 0
    · refine hY a ⟨f ≫ b.snd, fun h0' => hf ?_⟩
      rw [← Category.comp_id f, ← IsBilimit.binary_total hb, Preadditive.comp_add, ← Category.assoc,
        ← Category.assoc, h0, h0', zero_comp, zero_comp, add_zero]
    · exact hX a ⟨f ≫ b.fst, h0⟩

end TensorCat
