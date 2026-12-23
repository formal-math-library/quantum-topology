/-
A class in the kernel of the map to super Witt classes, from relative centres.
-/
import Canon.Lemmas.TensorCat.WittGroup.FermionFour
import Canon.Lemmas.TensorCat.WittGroup.KernelFour
import Canon.Lemmas.TensorCat.WittGroup.SuperProduct
import Canon.TensorCat.SuperWittGroup

/-!
# From relative centres to dimension four

Let `C` be non-degenerate with superization `P`, and let a tensor product over super vector
spaces of `P` and a relative centre `Z₁` be braided equivalent to a relative centre `Z₂`.  The
tensor product is a braided Deligne product of `C` and `Z₁`, so `C` and `Z₁` map to `Z₂` with
centralizing images and multiplying dimensions, the second fully faithfully, and `C` has the
class of a category of dimension four with a fermion.

* `TensorCat.NondegenerateBraidedFusionCat.exists_isFermionFour_of_isSuperTensorProduct`.
-/

open CategoryTheory MonoidalCategory

universe v

noncomputable section

namespace TensorCat

namespace NondegenerateBraidedFusionCat

attribute [local instance] category preadditive linear monoidalCategory braidedCategory
  isFusion_obj monoidalPreadditive_obj monoidalLinear_obj
attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive
  SuperBraidedFusionCat.embLinear SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

variable {k : Type v} [Field k] [IsAlgClosed k] [CharZero k]

/-- If a tensor product over super vector spaces of the superization of `C` and a relative
centre is braided equivalent to a relative centre, some category of dimension four with a
fermion has the class of `C`. -/
theorem exists_isFermionFour_of_isSuperTensorProduct (C : NondegenerateBraidedFusionCat.{v, v} k)
    (P Z₁ Z₂ Q : SuperBraidedFusionCat.{v, v} k) (hP : IsSuperization k C.Obj P.emb)
    (h₁ : IsSuperWittEquivalent.IsRelativeCenter k Z₁.emb)
    (h₂ : IsSuperWittEquivalent.IsRelativeCenter k Z₂.emb)
    (hQ : IsSuperTensorProduct k P.emb Z₁.emb Q.Obj) (e : IsBraidedEquivalent k Q.Obj Z₂.Obj) :
    ∃ M : NondegenerateBraidedFusionCat.{v, v} k, IsFermionFour M ∧
      wittClass M = wittClass C := by
  obtain ⟨T, _, hT, hb, he⟩ := hP
  obtain ⟨T', _, hT', hb'⟩ := exists_isDeligneProduct_of_isSuperTensorProduct k P.emb Z₁.emb
    (hasTrivialMugerCenter_obj C) hT hb he hQ
  obtain ⟨A₁, _, _, _, _, _, _, s₁, _, F₁, hF₁b, hA₁, _, _, _, _, hF₁, -⟩ := h₁
  obtain ⟨A₂, _, _, _, _, _, _, s₂, _, F₂, hF₂b, hA₂, _, _, _, _, hF₂, -⟩ := h₂
  let K₁ := (centralizer s₁.essImage).FullSubcategory
  let K₂ := (centralizer s₂.essImage).FullSubcategory
  have e₁ : IsBraidedEquivalent k Z₁.Obj K₁ := ⟨F₁, hF₁b, hF₁.1, hF₁.2⟩
  have e₂ : IsBraidedEquivalent k Q.Obj K₂ := e.trans ⟨F₂, hF₂b, hF₂.1, hF₂.2⟩
  have hK₁ : IsFusion k K₁ := e₁.isTensorEquivalent.isFusion_iff.1 inferInstance
  have hK₂ : IsFusion k K₂ := e₂.isTensorEquivalent.isFusion_iff.1 inferInstance
  have hdQ : FPdimCat k K₂ = FPdimCat k C.Obj * FPdimCat k K₁ := by
    rw [← FPdimCat_eq_of_isTensorEquivalent k e₁.isTensorEquivalent,
      ← FPdimCat_eq_of_isTensorEquivalent k e₂.isTensorEquivalent]
    exact hT'.FPdimCat_eq_mul
  obtain ⟨G, _, hG, _⟩ := e₁.symm
  obtain ⟨H, _, hH, _⟩ := e₂
  have := hG.additive
  have := hG.linear
  have := hH.additive
  have := hH.linear
  have : Fact (IsProdBraided T') := ⟨hb'⟩
  have := hT'.additive_fstFunctor
  have := hT'.linear_fstFunctor
  have := hT'.additive_sndFunctor
  have := hT'.linear_sndFunctor
  have := hT'.full_sndFunctor
  have := hT'.faithful_sndFunctor
  obtain ⟨M, hM, h4, f, hff, hβ, -⟩ := exists_dim_four_fermion_wittClass_eq C s₁ s₂
    (fstFunctor T' ⋙ H) (G ⋙ sndFunctor T' ⋙ H)
    (fun X Y => Centralize.map H (PrTensorLemmas.centralize_sectL_sectR hb' X (G.obj Y))) hdQ
  exact ⟨M, ⟨h4, f, hff, hβ⟩, hM⟩

end NondegenerateBraidedFusionCat

end TensorCat
