import Canon.Lemmas.TensorCat.VecG.ToricModular
import Canon.Lemmas.TensorCat.SimpleClassDual
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.EndScalar

/-!
# The toric code as a quantum double, and its classes of simple objects

The toric code is the Drinfeld centre of the category of vector spaces graded by the group with
two elements.  Over the complex numbers its classes of simple objects are labelled by
`ℤ/2 × ℤ/2`, and this file reads its modular data on the chosen representatives of the classes:
the twists are `1, 1, 1, -1` and the trace of the double braiding of the dual of the object of
label `s` with the object of label `t` is the sign `(-1) ^ (s₁ t₂ + s₂ t₁)`.

* `TensorCat.nonempty_rightDual_iso_of_tensor_iso_unit`: in a fusion category a simple object
  `Y` with `X ⊗ Y ≅ 𝟙` is isomorphic to the right dual of the simple object `X`.
* `TensorCat.VecG.ToricDouble`: the toric code, as the Drinfeld centre of the complex vector
  spaces graded by the group with two elements.
* `TensorCat.VecG.exists_toricDouble_simpleClass_equiv`: the labelling of the classes of the toric
  code and its modular data.

No declaration of this file is a notion of a source: `TensorCat.VecG.ToricDouble` abbreviates
the Drinfeld centre of `TensorCat.VecG`.
-/

open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

open CategoryTheory MonoidalCategory

namespace TensorCat

section Dual

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C]

/-- In a fusion category a simple object `Y` with `X ⊗ Y ≅ 𝟙` is isomorphic to the right dual
of the simple object `X`. -/
theorem nonempty_rightDual_iso_of_tensor_iso_unit [IsFusion k C] (X Y : C) [Simple X]
    [Simple Y] (e : X ⊗ Y ≅ 𝟙_ C) : Nonempty ((Xᘁ : C) ≅ Y) := by
  let := IsLocallyFinite.toAbelian k C
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have hX' : Simple (Xᘁ : C) := IsMultitensor.simple_of_exactPairing k X Xᘁ
  have h1 : Simple (𝟙_ C) := IsFusion.simple_unit k C
  have hf : (tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y).symm e.inv ≠ 0 := by
    intro h0
    have h2 : e.inv = 0 := by
      have h3 := congrArg (tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y) h0
      rw [Equiv.apply_symm_apply] at h3
      rw [h3]
      simp [tensorLeftHomEquiv]
    exact id_nonzero (𝟙_ C) (by rw [← e.inv_hom_id, h2, Limits.zero_comp])
  have : Simple ((Xᘁ : C) ⊗ 𝟙_ C) := Simple.of_iso (ρ_ (Xᘁ : C))
  have := isIso_of_hom_simple hf
  exact ⟨(ρ_ (Xᘁ : C)).symm ≪≫ asIso ((tensorLeftHomEquiv (𝟙_ C) X Xᘁ Y).symm e.inv)⟩

end Dual

namespace VecG

open groupCohomology

/-- The toric code as a quantum double: the Drinfeld centre of the category of finite
dimensional complex vector spaces graded by the group with two elements, with the trivial
associativity constraint. -/
abbrev ToricDouble : Type 1 :=
  DrinfeldCenter (VecG ℂ (1 : mulCocycles₃ (Multiplicative (ZMod 2)) ℂˣ))

/-- The order of the group with two elements is not zero in the complex numbers. -/
theorem card_zmod_two_ne_zero : ((Nat.card (Multiplicative (ZMod 2)) : ℕ) : ℂ) ≠ 0 := by
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [hc]
  norm_num

/-- The toric code, the Drinfeld centre of the complex vector spaces graded by the group with
two elements, is a modular category for the twist of its pivotal structure. -/
theorem isModular_toricDouble : IsModular ℂ (pivotalTwist ToricDouble
    pivotalIso pivotalIso_naturality) :=
  isModular_pivotalTwist_drinfeldCenter ℂ _ card_zmod_two_ne_zero

/-- The dimension of the toric code is `4`. -/
theorem premodularDim_toricDouble : premodularDim ℂ (pivotalTwist ToricDouble
    pivotalIso pivotalIso_naturality) = 4 := by
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [premodularDim_pivotalTwist_drinfeldCenter ℂ _ card_zmod_two_ne_zero, hc]
  norm_num

/-- The Gauss sum of the toric code is `2`. -/
theorem gaussSum_toricDouble : gaussSum ℂ (pivotalTwist ToricDouble
    pivotalIso pivotalIso_naturality) 1 = 2 := by
  have hc : Nat.card (Multiplicative (ZMod 2)) = 2 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  rw [gaussSum_pivotalTwist_drinfeldCenter ℂ _ card_zmod_two_ne_zero, hc]
  norm_num

/-- **The modular data of the toric code on its classes of simple objects.** The classes of
simple objects of the Drinfeld centre of the complex vector spaces graded by the group with two
elements are labelled by `ℤ/2 × ℤ/2`: the label `0` is the class of the unit object, the tensor
product of the representatives of two classes is the representative of the class whose label is
the sum, the twist of the class of label `t` is `(-1) ^ (t₁ t₂)`, and the trace of the double
braiding of the dual of the representative of the class of label `s` with the representative of
the class of label `t` is the sign `(-1) ^ (s₁ t₂ + s₂ t₁)`. -/
theorem exists_toricDouble_simpleClass_equiv :
    ∃ e : ZMod 2 × ZMod 2 ≃ SimpleClass ToricDouble,
      Nonempty ((e 0).out ≅ 𝟙_ ToricDouble) ∧
      (∀ s t, Nonempty ((e (s + t)).out ≅ (e s).out ⊗ (e t).out)) ∧
      (∀ t, twistScalar ℂ (pivotalTwist ToricDouble
        pivotalIso pivotalIso_naturality) (e t).out = (-1) ^ (t.1.val * t.2.val)) ∧
      ∀ s t, endScalar ℂ (sPairing (pivotalTwist ToricDouble
        pivotalIso pivotalIso_naturality) ((e s).out)ᘁ (e t).out) =
        (-1) ^ (s.1.val * t.2.val + s.2.val * t.1.val) := by
  obtain ⟨X, h1, h2, h3, h4, h5, -, -, h8⟩ := exists_toric_modular_data ℂ two_ne_zero
  have hF : IsFusion ℂ ToricDouble := isModular_toricDouble.1.1
  have hunit : Simple (𝟙_ ToricDouble) := IsFusion.simple_unit ℂ _
  have hout : ∀ t, Nonempty ((SimpleClass.mk (X t)).out ≅ X t) := fun t =>
    SimpleClass.nonempty_out_mk_iso (X t)
  have hinj : Function.Injective fun t => SimpleClass.mk (X t) := by
    intro s t hst
    obtain ⟨u, -, hu⟩ := h2 (X s) (h1 s)
    exact (hu s ⟨Iso.refl _⟩).trans (hu t ((SimpleClass.mk_eq_mk_iff _ _).mp hst)).symm
  have hsurj : Function.Surjective fun t => SimpleClass.mk (X t) := by
    intro a
    obtain ⟨t, ⟨i⟩, -⟩ := h2 a.out inferInstance
    refine ⟨t, ?_⟩
    rw [← SimpleClass.mk_out a]
    exact (SimpleClass.mk_eq_mk_iff _ _).mpr ⟨i.symm⟩
  have hadd : ∀ s : ZMod 2 × ZMod 2, s + s = 0 := by decide
  have hself : ∀ s, Nonempty ((((SimpleClass.mk (X s)).out)ᘁ : ToricDouble) ≅ X s) := by
    intro s
    obtain ⟨i⟩ := hout s
    obtain ⟨j⟩ := h3 s s
    obtain ⟨j0⟩ := h4
    rw [hadd s] at j
    exact nonempty_rightDual_iso_of_tensor_iso_unit ℂ _ _
      (whiskerRightIso i (X s) ≪≫ j.symm ≪≫ j0)
  obtain ⟨e, he⟩ : ∃ e : ZMod 2 × ZMod 2 ≃ SimpleClass ToricDouble,
      ∀ t, e t = SimpleClass.mk (X t) :=
    ⟨Equiv.ofBijective _ ⟨hinj, hsurj⟩, fun _ => rfl⟩
  refine ⟨e, ?_, fun s t => ?_, fun t => ?_, fun s t => ?_⟩
  · obtain ⟨i⟩ := hout 0
    obtain ⟨j0⟩ := h4
    rw [he]
    exact ⟨i ≪≫ j0⟩
  · obtain ⟨i⟩ := hout (s + t)
    obtain ⟨is⟩ := hout s
    obtain ⟨it⟩ := hout t
    obtain ⟨j⟩ := h3 s t
    rw [he, he, he]
    exact ⟨i ≪≫ j ≪≫ (is ⊗ᵢ it).symm⟩
  · obtain ⟨i⟩ := hout t
    rw [he, twistScalar_eq_of_iso ℂ _ i, twistScalar, h5]
    exact endScalar_smul_id ℂ (id_nonzero (X t)) _
  · obtain ⟨i⟩ := hself s
    obtain ⟨it⟩ := hout t
    rw [he, he, sPairing_congr _ i it, h8]
    exact endScalar_smul_id ℂ (id_nonzero _) _

end VecG

end TensorCat
