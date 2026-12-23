import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GeneratingSections
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSection
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.AsTensor

/-!
# The sections `m ⊠ n` generate the external product

On a smooth scheme over a field of characteristic zero the stalks of the tensor product of two
D-modules are the tensor products of the stalks, so the tensors `m ⊗ n` of sections generate it.
With generators `1 ⊗ m` of the inverse images the sections `m ⊠ n` generate the external product.

## Main results

* `LanglandsSatake.isGeneratedBy_externalPairing`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  HomologicalComplex ClassicalLanglands

open scoped TensorProduct

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra stalkFunctionModule

set_option backward.isDefEq.respectTransparency false

variable {k : Type u} [Field k] [CharZero k]

section Tensor

variable {Z : Over (Spec (CommRingCat.of k))} [Smooth Z.hom]
  {M N : SheafOfModules.{u} (differentialOperatorSheaf Z)}

/-- The pairing `(m, n) ↦ m ⊗ n` of modules on one scheme. -/
abbrev tensorPairing (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    DModulePairing (𝟙 Z) (𝟙 Z) M N
      ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj (externalModuleOfPair M N)) :=
  pairingOfMaps (DModuleMap.id M) (DModuleMap.id N)

/-- The tensors of sections generate the tensor product over the functions. -/
theorem isGeneratedBy_tensorPairing (M N : SheafOfModules.{u} (differentialOperatorSheaf Z)) :
    IsGeneratedBy ((bidifferentialBimodule Z).sheafTensorOnSheaves.obj (externalModuleOfPair M N))
      (pairingSections (tensorPairing M N) Set.univ Set.univ) := fun x => by
  refine Submodule.eq_top_iff'.2 fun y => ?_
  obtain ⟨t, rfl⟩ := (bijective_tensorStalkMap M N x).2 y
  induction t using TensorProduct.induction_on with
  | zero =>
    rw [map_zero]
    exact zero_mem _
  | add a b ha hb =>
    rw [map_add]
    exact add_mem ha hb
  | tmul a b =>
    obtain ⟨U₁, h₁, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq M.val.presheaf a
    obtain ⟨U₂, h₂, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq N.val.presheaf b
    have h : x ∈ U₁ ⊓ U₂ := ⟨h₁, h₂⟩
    rw [← TopCat.Presheaf.germ_res_apply M.val.presheaf (homOfLE (inf_le_left : U₁ ⊓ U₂ ≤ U₁))
        x h m,
      ← TopCat.Presheaf.germ_res_apply N.val.presheaf (homOfLE (inf_le_right : U₁ ⊓ U₂ ≤ U₂))
        x h n]
    exact Submodule.subset_span ⟨⟨U₁ ⊓ U₂, _⟩, h, ⟨⟨U₁, m⟩, trivial, ⟨U₂, n⟩, trivial, rfl⟩,
      (tensorStalkMap_germ M N h _ _).symm⟩

end Tensor

omit [CharZero k] in
/-- Generation by the sections of a pairing only depends on the pairing up to an equation of the
modules it has its values in. -/
theorem IsGeneratedBy.congr_pairing {Z X Y : Over (Spec (CommRingCat.of k))} {p : Z ⟶ X}
    {q : Z ⟶ Y} {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {E E' : SheafOfModules.{u} (differentialOperatorSheaf Z)} {π : DModulePairing p q M N E}
    {π' : DModulePairing p q M N E'} (hE : E = E') (hπ : π ≍ π')
    (h : IsGeneratedBy E' (pairingSections π' Set.univ Set.univ)) :
    IsGeneratedBy E (pairingSections π Set.univ Set.univ) := by
  subst hE
  cases hπ
  exact h

/-- **The sections `m ⊠ n` generate the external product.** -/
theorem isGeneratedBy_externalPairing (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [Smooth Y.hom] [Smooth (X ⨯ Y).hom] (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) :
    IsGeneratedBy (((externalProduct X Y).obj M).obj N)
      (pairingSections (externalPairing X Y M N) Set.univ Set.univ) := by
  have h := IsGeneratedBy.pairing
    (tensorPairing (transferPullback (prod.fst : X ⨯ Y ⟶ X) M)
      (transferPullback (prod.snd : X ⨯ Y ⟶ Y) N))
    ((isGeneratedBy_univ M).transferPullback (prod.fst : X ⨯ Y ⟶ X))
    ((isGeneratedBy_univ N).transferPullback (prod.snd : X ⨯ Y ⟶ Y))
    (isGeneratedBy_tensorPairing _ _)
  refine IsGeneratedBy.congr_pairing (externalProduct_obj_obj_eq M N) (externalPairing_heq M N) ?_
  intro z
  rw [eq_top_iff, ← h z]
  refine Submodule.span_mono ?_
  rintro _ ⟨_, hz, ⟨_, ⟨⟨U, m⟩, -, rfl⟩, _, ⟨⟨V, n⟩, -, rfl⟩, rfl⟩, rfl⟩
  exact ⟨_, hz, ⟨⟨U, m⟩, trivial, ⟨V, n⟩, trivial, rfl⟩, rfl⟩

end SatakePackage.LanglandsSatake

end
