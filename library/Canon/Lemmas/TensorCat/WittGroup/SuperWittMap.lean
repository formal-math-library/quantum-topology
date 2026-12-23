/-
The map from Witt classes to super Witt classes.
-/
import Canon.Lemmas.TensorCat.Condensation.Transport
import Canon.Lemmas.TensorCat.WittGroup.ProductAssoc
import Canon.Lemmas.TensorCat.WittGroup.RelativeCenters
import Canon.Lemmas.TensorCat.WittGroup.SuperProduct
import Canon.TensorCat.SuperWittGroup
import Canon.TensorCat.Witt

/-!
# Superizations respect Witt equivalence and products

Let `C` and `C'` be non-degenerate braided fusion categories over an algebraically closed field
of characteristic zero, and `e`, `e'` the embeddings of `sVec` in `C ⊠ sVec` and `C' ⊠ sVec`.

* `TensorCat.isSuperWittEquivalent_of_isWittEquivalent`: if `C` and `C'` are Witt equivalent,
  then their superizations are Witt equivalent over `sVec`.  A braided equivalence
  `C ⊠ Z(A₁) ≅ C' ⊠ Z(A₂)` multiplied by `sVec` identifies `C ⊠ (Z(A₁) ⊠ sVec)` with
  `C' ⊠ (Z(A₂) ⊠ sVec)`, and these are tensor products over `sVec` with relative centres.
* `TensorCat.isSuperTensorProduct_of_isSuperization`: the superization of `C ⊠ C'` is a tensor
  product over `sVec` of those of `C` and `C'`.
-/

universe v

open CategoryTheory MonoidalCategory

namespace TensorCat

variable (k : Type v) [Field k] [IsAlgClosed k] [CharZero k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]
  (e : (SuperVec k).1 ⥤ P) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  {C' : Type (v + 1)} [Category.{v} C'] [Preadditive C'] [Linear k C'] [MonoidalCategory C']
  [BraidedCategory C'] [IsFusion k C']
  {P' : Type (v + 1)} [Category.{v} P'] [Preadditive P'] [Linear k P'] [MonoidalCategory P']
  [BraidedCategory P'] [IsFusion k P']
  (e' : (SuperVec k).1 ⥤ P') [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

/-- A product of `C` and a Drinfeld centre, multiplied by `sVec`, is a tensor product over
`sVec` of the superization of `C` and a relative centre. -/
theorem exists_isRelativeCenter_isSuperTensorProduct (hC : HasTrivialMugerCenter C)
    (hs : IsSuperization k C e) {X : Type (v + 1)} [Category.{v} X] [Preadditive X] [Linear k X]
    [MonoidalCategory X] [BraidedCategory X] [IsFusion k X] {A : Type (v + 1)} [Category.{v} A]
    [Preadditive A] [Linear k A] [MonoidalCategory A] [MonoidalPreadditive A] [MonoidalLinear k A]
    [IsFusion k A] {S : C × DrinfeldCenter A ⥤ X} [S.Monoidal] (hS : IsDeligneProduct k S)
    (hSb : IsProdBraided S) {W : Type (v + 1)} [Category.{v} W] [Preadditive W] [Linear k W]
    [MonoidalCategory W] [BraidedCategory W] [IsFusion k W] {U : X × (SuperVec k).1 ⥤ W}
    [U.Monoidal] (hU : IsDeligneProduct k U) (hUb : IsProdBraided U) :
    ∃ (Z : Type (v + 1)) (_ : Category.{v} Z) (_ : Preadditive Z) (_ : Linear k Z)
      (_ : MonoidalCategory Z) (_ : BraidedCategory Z) (_ : IsFusion k Z)
      (f : (SuperVec k).1 ⥤ Z) (_ : f.Braided) (_ : f.Additive) (_ : f.Linear k) (_ : f.Full)
      (_ : f.Faithful),
      IsSuperWittEquivalent.IsRelativeCenter k f ∧ IsSuperTensorProduct k e f W := by
  obtain ⟨Z, _, _, _, _, _, _, f, _, _, _, _, _, hfm, ⟨T, _, hT, hb, -⟩, hrel⟩ :=
    exists_relativeCenter_drinfeldCenter k A
  let _ : RigidCategory A := IsMultitensor.rigidCategory k A
  have : IsFusion k (DrinfeldCenter A) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  obtain ⟨T', _, hT', hb'⟩ := exists_isDeligneProduct_assoc k hC
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k inferInstance) hS hSb hU hUb hT hb
  obtain ⟨T₀, _, hT₀, hb₀, he⟩ := hs
  exact ⟨Z, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, f, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hrel, isSuperTensorProduct_of_isDeligneProduct k e f hC hT₀ hb₀ he hfm hT' hb'⟩

/-- **The map to super Witt classes is well defined**: superizations of Witt equivalent
non-degenerate braided fusion categories are Witt equivalent over `sVec`. -/
theorem isSuperWittEquivalent_of_isWittEquivalent (hC : HasTrivialMugerCenter C)
    (hC' : HasTrivialMugerCenter C') (hs : IsSuperization k C e) (hs' : IsSuperization k C' e')
    (h : IsWittEquivalent k C C') : IsSuperWittEquivalent k e e' := by
  obtain ⟨-, -, P₁, _, _, _, _, _, _, _, P₂, _, _, _, _, _, _, _,
    ⟨A₁, _, _, _, _, _, _, hA₁, pA₁, lA₁, hI₁, T₁, _, hT₁, hb₁⟩,
    ⟨A₂, _, _, _, _, _, _, hA₂, pA₂, lA₂, hI₂, T₂, _, hT₂, hb₂⟩, hE⟩ := h
  obtain rfl := hI₁.preadditive_eq
  obtain rfl := hI₁.linear_eq
  obtain rfl := hI₂.preadditive_eq
  obtain rfl := hI₂.linear_eq
  let _ : RigidCategory A₁ := IsMultitensor.rigidCategory k A₁
  have : IsFusion k (DrinfeldCenter A₁) := DrinfeldCenter.isFusion_of_isFusion_of_charZero k
  have hP₁ : IsFusion k P₁ := hT₁.isFusion
  let _ : RigidCategory P₁ := IsMultitensor.rigidCategory k P₁
  have hM₁ : HasTrivialMugerCenter P₁ := hasTrivialMugerCenter_of_isDeligneProduct hT₁ hb₁ hC
    (DrinfeldCenter.hasTrivialMugerCenter_of_isFusion k hA₁)
  obtain ⟨T₂', _, hT₂', hb₂'⟩ := exists_isDeligneProduct_isProdBraided_of_isBraidedEquivalent k
    hT₂ hb₂ (IsBraidedEquivalent.refl k C') (IsBraidedEquivalent.refl k (DrinfeldCenter A₂))
    hE.symm
  obtain ⟨W, _, _, _, _, _, _, g, _, -, -, -, -, -, U, _, hU, hUb, -⟩ :=
    exists_superization k P₁ hM₁
  obtain ⟨Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, hZ₁, h₁⟩ :=
    exists_isRelativeCenter_isSuperTensorProduct k e hC hs hT₁ hb₁ hU hUb
  obtain ⟨Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _, hZ₂, h₂⟩ :=
    exists_isRelativeCenter_isSuperTensorProduct k e' hC' hs' hT₂' hb₂' hU hUb
  obtain ⟨T, _, hT, hb, he⟩ := hs
  obtain ⟨T', _, hT', hb', he'⟩ := hs'
  exact ⟨essImage_eq_mugerCenter_of_iso_sectR k hC hT hb he,
    essImage_eq_mugerCenter_of_iso_sectR k hC' hT' hb' he',
    Z₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f₁, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    Z₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    f₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hZ₁, hZ₂, h₁, h₂, IsBraidedEquivalent.refl k W⟩

/-- **The map to super Witt classes is multiplicative**: the superization of a Deligne product of
`C` and `C'` is a tensor product over `sVec` of their superizations. -/
theorem isSuperTensorProduct_of_isSuperization {X : Type (v + 1)} [Category.{v} X]
    [Preadditive X] [Linear k X] [MonoidalCategory X] [BraidedCategory X] [IsFusion k X]
    {Q : Type (v + 1)} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
    [BraidedCategory Q] [IsFusion k Q] {f : (SuperVec k).1 ⥤ Q}
    (hC : HasTrivialMugerCenter C) (hC' : HasTrivialMugerCenter C') {S : C × C' ⥤ X}
    [S.Monoidal] (hS : IsDeligneProduct k S) (hSb : IsProdBraided S) (hs : IsSuperization k C e)
    (hs' : IsSuperization k C' e') (hX : IsSuperization k X f) :
    IsSuperTensorProduct k e e' Q := by
  have : IsFusion k (SuperVec k).1 := SuperVec.isFusion k
  obtain ⟨T, _, hT, hb, he⟩ := hs
  obtain ⟨T', _, hT', hb', he'⟩ := hs'
  obtain ⟨U, _, hU, hUb, -⟩ := hX
  obtain ⟨R, _, hR, hRb⟩ := exists_isDeligneProduct_assoc k hC hC' hS hSb hU hUb hT' hb'
  exact isSuperTensorProduct_of_isDeligneProduct k e e' hC hT hb he
    (essImage_eq_mugerCenter_of_iso_sectR k hC' hT' hb' he').le hR hRb

end TensorCat
