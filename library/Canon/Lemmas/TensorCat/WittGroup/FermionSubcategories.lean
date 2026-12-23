import Canon.Lemmas.ModularExtension.Sixteen.CentralizerCriterion
import Canon.Lemmas.TensorCat.InvertibleSimple
import Canon.Lemmas.TensorCat.SimpleClassSubcategory
import Canon.Lemmas.TensorCat.Subcategory
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Lemmas.TensorCat.WittGroup.FermionEmbedding

/-!
# Fusion subcategories around embedded super vector spaces

* `TensorCat.exists_simple_obj_not_iso_unit`: a full and faithful monoidal functor from super
  vector spaces into a fusion category has a simple object other than the unit in its image.
* `TensorCat.exists_isFusionSubcategory_unit`: the sums of copies of the unit form a fusion
  subcategory, contained in every other.
* `TensorCat.IsIsingBraided.eq_essImage_or_eq_top`: an Ising category has no fusion subcategory
  strictly between an embedded `sVec` and itself.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

variable {k : Type v} [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [IsFusion k C]

/-- The image of the odd line under a full and faithful monoidal functor into a fusion category
is an invertible simple object other than the unit. -/
theorem exists_simple_obj_not_iso_unit (e : (SuperVec k).1 ⥤ C) [e.Monoidal] [e.Full]
    [e.Faithful] :
    ∃ Z : C, e.essImage Z ∧ Simple Z ∧ IsInvertible Z ∧ IsEmpty (Z ≅ 𝟙_ C) := by
  let _ : RigidCategory C := IsMultitensor.rigidCategory k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  let f : (SuperVec k).1 := VecG.single k
    (groupCohomology.mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle k)) (Multiplicative.ofAdd 1)
  have hf : IsInvertible (e.obj f) :=
    IsInvertible.map e (VecG.isPointed k _ f (VecG.single_simple _))
  have := hf.simple_tensor_left k (𝟙_ C)
  refine ⟨e.obj f, ⟨f, ⟨Iso.refl _⟩⟩, Simple.of_iso (ρ_ (e.obj f)).symm, hf, ⟨fun i => ?_⟩⟩
  have h : Nonempty (f ≅ VecG.single k _ 1) :=
    ⟨e.preimageIso (i ≪≫ Functor.Monoidal.εIso e)⟩
  exact absurd (congrArg Multiplicative.toAdd (VecG.single_iso_iff.1 h)) (by decide)

omit [IsAlgClosed k] in
variable (k) (C) in
/-- In a fusion category there is a fusion subcategory contained in every fusion subcategory and
whose only simple object is the unit. -/
theorem exists_isFusionSubcategory_unit :
    ∃ K : ObjectProperty C, IsFusionSubcategory k K ∧
      (∀ L : ObjectProperty C, IsFusionSubcategory k L → K ≤ L) ∧
      ∀ Z : C, Simple Z → K Z → Nonempty (Z ≅ 𝟙_ C) := by
  let _ := IsLocallyFinite.toAbelian k C
  have := fun X Y : C => IsLocallyFinite.finite_hom (k := k) X Y
  have : Simple (𝟙_ C) := IsFusion.simple_unit k C
  let S : Set (SimpleClass C) := {a | Nonempty (a.out ≅ 𝟙_ C)}
  have hS : IsThickMonoidal (ofSimpleClasses S) := by
    refine isThickMonoidal_ofSimpleClasses k _ ?_ fun i j l hi hj hl => ?_
    · obtain ⟨e⟩ := SimpleClass.nonempty_unit_out_iso k (C := C)
      exact ⟨e⟩
    · obtain ⟨a⟩ := hi
      obtain ⟨b⟩ := hj
      let t : i.out ⊗ j.out ≅ 𝟙_ C := (a ⊗ᵢ b) ≪≫ λ_ _
      have : Simple (i.out ⊗ j.out) := Simple.of_iso t
      obtain ⟨g, hg⟩ := Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero hl)
      have := isIso_of_hom_simple hg
      exact ⟨asIso g ≪≫ t⟩
  refine ⟨ofSimpleClasses S, IsThickMonoidal.isFusionSubcategory k _, fun L hL Z hZ => ?_,
    fun Z hZ h => ?_⟩
  · have := IsFusionSubcategory.isThickMonoidal k L
    refine IsThickMonoidal.prop_of_forall_out k L fun a ha => ?_
    obtain ⟨i⟩ := hZ a (Module.finrank_pos_iff_exists_ne_zero.mp (Nat.pos_of_ne_zero ha))
    exact L.prop_of_iso i.symm L.prop_unit
  · obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso Z
    obtain ⟨i⟩ := h (SimpleClass.mk Z) ⟨e.hom, fun h0 => id_nonzero Z (by
      rw [← e.inv_hom_id, h0, comp_zero])⟩
    exact ⟨e.symm ≪≫ i⟩

/-- An Ising category has no fusion subcategory strictly between embedded super vector spaces
and itself. -/
theorem IsIsingBraided.eq_essImage_or_eq_top [BraidedCategory C] (hI : IsIsingBraided k C)
    (e : (SuperVec k).1 ⥤ C) [e.Monoidal] [e.Additive] [e.Full] [e.Faithful]
    (K : ObjectProperty C) [IsFusionSubcategory k K] (hle : e.essImage ≤ K) :
    K = e.essImage ∨ K = ⊤ := by
  obtain ⟨-, δ, X, -, -, -, hall, ⟨hδδ⟩, -, -, -⟩ := (isIsing_iff_FPdimCat_eq_four k).2 hI
  have : IsFusion k (SuperVec k).1 := VecG.isFusion
  have := IsLocallyFinite.hasFiniteBiproducts k (SuperVec k).1
  have := IsFusionSubcategory.isThickMonoidal k K
  have hX' : ¬ IsInvertible X := fun h => hI.2 fun Y hY => by
    rcases hall Y hY with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact IsInvertible.unit.of_iso i.symm
    · exact (IsInvertible.of_tensorIso hδδ hδδ).of_iso i.symm
    · exact h.of_iso i.symm
  have h1 : e.essImage (𝟙_ C) := ⟨_, ⟨(Functor.Monoidal.εIso e).symm⟩⟩
  have hδ : e.essImage δ := by
    obtain ⟨Z, hZ, hs, hi, hne⟩ := exists_simple_obj_not_iso_unit e
    rcases hall Z hs with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact hne.elim i
    · exact e.essImage.prop_of_iso i hZ
    · exact absurd (hi.of_iso i) hX'
  by_cases hKX : K X
  · right
    refine top_le_iff.1 fun Z _ => IsThickMonoidal.prop_of_forall_out k K fun a _ => ?_
    rcases hall a.out inferInstance with ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩ | ⟨⟨i⟩⟩
    · exact K.prop_of_iso i.symm (hle _ h1)
    · exact K.prop_of_iso i.symm (hle _ hδ)
    · exact K.prop_of_iso i.symm hKX
  · left
    refine le_antisymm (fun Z hZ => ?_) hle
    obtain ⟨n, S, b, hS, ⟨hb⟩, ⟨i⟩⟩ := exists_bicone_simple k Z
    suffices h : e.essImage b.pt from e.essImage.prop_of_iso i.symm h
    refine essImage_of_isBilimit e hb fun j => ?_
    have hSj : K (S j) := K.prop_of_retract ⟨b.ι j ≫ i.inv, i.hom ≫ b.π j, by simp⟩ hZ
    rcases hall (S j) (hS j) with ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩ | ⟨⟨t⟩⟩
    · exact e.essImage.prop_of_iso t.symm h1
    · exact e.essImage.prop_of_iso t.symm hδ
    · exact absurd (K.prop_of_iso t hSj) hKX

end TensorCat
