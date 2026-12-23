/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.LanglandsSatake.ExternalProduct.StructureUnit
import Canon.Lemmas.SatakeTheory.LoopCoproduct.ClosedDetection
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportKunneth

/-!
# Classes on a product of closed subsets detected by external products

Let `Z ⊆ Z'` and `W ⊆ W'` be closed in smooth proper varieties `X` and `Y`, and let modules on `Z'`
and on `W'` detect classes in the sense that extensions with supports factor through them. Then the
external products of these modules detect the restrictions to `Z × W` of the classes on `Z' × W'`.

## Main results

* `SatakeTheory.IsRestrictedOn.externalProduct`: restrictions multiply.
* `SatakeTheory.ExtensionsFactor.externalProduct`: the classes detected by external products.
-/

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsSatake TopologicalSpace SheafOfModules
open ExtExternal (through)

noncomputable section

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard smooth_prod
  SheafOfModules.isGrothendieckAbelian

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom]

/-- The functions on a product are the external product of the functions. -/
def structureProductIso : structureModule (X ⨯ Y) ≅
    ((externalProduct X Y).obj (structureModule X)).obj (structureModule Y) :=
  (transferPullbackEvalIso (prod.fst : X ⨯ Y ⟶ X)).symm ≪≫
    (externalProductStructureIso X Y (structureModule X)).symm

variable {Z : Set X.left} {W : Set Y.left}
  {M E : SheafOfModules.{u} (differentialOperatorSheaf X)} {π : M ⟶ E}
  {N F : SheafOfModules.{u} (differentialOperatorSheaf Y)} {σ : N ⟶ F}

/-- The external product of two restrictions is the restriction to the product. -/
theorem IsRestrictedOn.externalProduct (hπ : IsRestrictedOn Z π) (hσ : IsRestrictedOn W σ) :
    IsRestrictedOn ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹' Z ∩ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' W)
      (((LanglandsSatake.externalProduct X Y).map π).app N ≫
        ((LanglandsSatake.externalProduct X Y).obj E).map σ) := by
  refine ⟨fun x hx => isIso_stalkAb_externalProduct_map π σ (hπ.1 _ hx.1) (hσ.1 _ hx.2), fun x hx =>
    isZero_stalkAb_externalProduct_apply E F ?_⟩
  rcases not_and_or.1 hx with h | h
  · exact .inl (hπ.2 _ h)
  · exact .inr (hσ.2 _ h)

omit [CharZero k] [Smooth X.hom] in
/-- A restriction after an isomorphism is a restriction. -/
theorem IsRestrictedOn.iso_comp {M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (e : M' ≅ M) (hπ : IsRestrictedOn Z π) : IsRestrictedOn Z (e.hom ≫ π) := by
  refine ⟨fun x hx => ?_, hπ.2⟩
  have := hπ.1 x hx
  rw [Functor.map_comp]
  infer_instance

omit [CharZero k] [Smooth X.hom] in
/-- A restriction followed by an isomorphism is a restriction. -/
theorem IsRestrictedOn.comp_iso {E' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hπ : IsRestrictedOn Z π) (e : E ≅ E') : IsRestrictedOn Z (π ≫ e.hom) := by
  refine ⟨fun x hx => ?_, fun x hx => (hπ.2 x hx).of_iso ((stalkAb _ x).mapIso e.symm)⟩
  have := hπ.1 x hx
  rw [Functor.map_comp]
  infer_instance

variable [QuasiCompact X.hom] [QuasiCompact Y.hom] {Z' : Set X.left} {W' : Set Y.left}
  {P : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf X))}
  {Q : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf Y))}
  {R : ObjectProperty (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))}

omit [CharZero k] [Smooth X.hom] [QuasiCompact X.hom] in
/-- The extension by zero of the functions represents the extensions with supports that factor. -/
theorem ExtensionsFactor.exists_extendByZero (hZ : IsClosed Z) (h : ExtensionsFactor P Z Z') :
    ∃ (E' : SheafOfModules.{u} (differentialOperatorSheaf X)) (π' : structureModule X ⟶ E')
      (f : E' ⟶ (extendByZero hZ.isLocallyClosed).obj (structureModule X)), IsRestrictedOn Z' π' ∧
      IsRestrictedOn Z (π' ≫ f) ∧ ∀ (n : ℕ) (y : Ext.{u} _ (structureModule X) n),
        (Ext.mk₀ f).comp y (zero_add n) ∈ through P E' (structureModule X) n := by
  obtain ⟨E', E, π', f, hπ', hf, h⟩ := h
  obtain ⟨e, he⟩ := hf.exists_iso hZ
  refine ⟨E', π', f ≫ e.inv, hπ', ?_, fun n y => ?_⟩
  · exact (Category.assoc π' f e.inv) ▸ hf.comp_iso e.symm
  · rw [← Ext.mk₀_comp_mk₀, Ext.comp_assoc _ _ _ (zero_add 0) (zero_add n) (by omega)]
    exact h n _

/-- **Products of closed subsets**: if extensions with supports factor on two varieties, they do on
the product, through the external products. -/
theorem ExtensionsFactor.externalProduct (hR : ∀ A B, P A → Q B →
      R (((LanglandsSatake.externalProduct X Y).obj A).obj B)) (hZ : IsClosed Z)
    (hW : IsClosed W) (hX : ExtensionsFactor P Z Z') (hY : ExtensionsFactor Q W W') :
    ExtensionsFactor R
      ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹' Z ∩ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' W)
      ((prod.fst : X ⨯ Y ⟶ X).left ⁻¹' Z' ∩ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹' W') := by
  obtain ⟨E', π', f, hπ', hf, h⟩ := hX.exists_extendByZero hZ
  obtain ⟨F', σ', g, hσ', hg, h₁⟩ := hY.exists_extendByZero hW
  let B := LanglandsSatake.externalProduct X Y
  refine ⟨_, _, structureProductIso.hom ≫ (B.map π').app _ ≫ (B.obj _).map σ',
    (B.map f).app _ ≫ (B.obj _).map g, (hπ'.externalProduct hσ').iso_comp _, ?_, fun n y => ?_⟩
  · convert (hf.externalProduct hg).iso_comp structureProductIso using 1
    simp [B]
  · have hO : isQuasicoherentDModule X (structureModule X) := isHolonomicDModule_structureModule.1.1
    have hO' : isQuasicoherentDModule Y (structureModule Y) :=
      isHolonomicDModule_structureModule.1.1
    have key := ExtExternal.comp_mem_through_of_product B f g hR h h₁
      (bijective_product_extendByZero hO hO' isHolonomicDModule_structureModule.1
        isHolonomicDModule_structureModule.1 hZ.isLocallyClosed hW.isLocallyClosed n).2
      (y.comp (Ext.mk₀ structureProductIso.hom) (add_zero n))
    have := ExtExternal.postcomp_mem_through (add_zero n) key (Ext.mk₀ structureProductIso.inv)
    convert this using 1
    rw [Ext.comp_assoc _ _ _ (zero_add n) (add_zero n) (by omega),
      Ext.comp_assoc _ _ _ (add_zero n) (add_zero 0) (by omega), Ext.mk₀_comp_mk₀, Iso.hom_inv_id,
      Ext.comp_mk₀_id]

end SatakeTheory

end
