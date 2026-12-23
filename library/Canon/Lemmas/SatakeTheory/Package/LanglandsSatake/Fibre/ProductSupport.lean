import Canon.Lemmas.LanglandsStatement.Semipurity.PartVanishing
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExteriorProduct.TensorSupport
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.ExternalProduct.Exact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SupportedProducts

/-!
# Supports of products of classes

An external product has zero stalks over the points where one factor has. So the product of classes
outside two opens is outside the union of their preimages.

## Main results

* `LanglandsSatake.isZero_stalkAb_externalProduct`
* `LanglandsSatake.pairing_mem_classesOutside`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands LanglandsStatement

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

attribute [local instance] SheafOfModules.hasExt HasDerivedCategory.standard

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom]

section Spaces

variable {X₀ X₁ X₂ : Scheme.{u}} {R : Sheaf (Opens.grothendieckTopology X₀) RingCat.{u}}
  {R₁ : Sheaf (Opens.grothendieckTopology X₁) RingCat.{u}}
  {R₂ : Sheaf (Opens.grothendieckTopology X₂) RingCat.{u}}

/-- `factorsOutside_pairing` for the groups of supported classes. -/
theorem pairing_mem_classesOutside_of_isZero {k : Type u} [Field k]
    [Linear k (SheafOfModules.{u} R)] [Linear k (SheafOfModules.{u} R₁)]
    [Linear k (SheafOfModules.{u} R₂)]
    (B : SheafOfModules.{u} R₁ ⥤ SheafOfModules.{u} R₂ ⥤ SheafOfModules.{u} R)
    [∀ M, (B.obj M).Additive] [∀ M, (B.obj M).Linear k] [∀ M, PreservesFiniteLimits (B.obj M)]
    [∀ M, PreservesFiniteColimits (B.obj M)] [∀ N, (B.flip.obj N).Additive]
    [∀ N, (B.flip.obj N).Linear k] [∀ N, PreservesFiniteLimits (B.flip.obj N)]
    [∀ N, PreservesFiniteColimits (B.flip.obj N)] {V₁ : X₁.Opens} {V₂ : X₂.Opens}
    {U₁ U₂ U : X₀.Opens}
    (hB₁ : ∀ M N, (∀ x ∈ V₁, IsZero ((SheafOfModules.stalkAb R₁ x).obj M)) →
      ∀ y ∈ U₁, IsZero ((SheafOfModules.stalkAb R y).obj ((B.obj M).obj N)))
    (hB₂ : ∀ M N, (∀ x ∈ V₂, IsZero ((SheafOfModules.stalkAb R₂ x).obj N)) →
      ∀ y ∈ U₂, IsZero ((SheafOfModules.stalkAb R y).obj ((B.obj M).obj N)))
    {M M' : SheafOfModules.{u} R₁} {N N' : SheafOfModules.{u} R₂} {p q n : ℕ} (h : p + q = n)
    {a : Ext M M' p} {b : Ext N N' q} (ha : a ∈ classesOutside V₁ M M' p)
    (hb : b ∈ classesOutside V₂ N N' q) (hU : U ≤ U₁ ⊔ U₂) :
    ExtExternal.pairing (k := k) B h a b ∈
      classesOutside U ((B.obj M).obj N) ((B.obj M').obj N') n :=
  zeta% reduceProj% clean% factorsOutside_pairing B hB₁ hB₂ h ha hb hU

end Spaces

omit [CharZero k] [Smooth X.hom] in
/-- A module with zero stalks on an open is zero on it. -/
theorem isZeroOn_of_isZero_stalkAb {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {V : X.left.Opens}
    (h : ∀ x ∈ V, IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M)) :
    IsZeroOn M V :=
  isZeroOn_of_subsingleton_stalk M fun x hx => AddCommGrpCat.subsingleton_of_isZero (h x hx)

/-- **An external product has zero stalks where one factor has.** -/
theorem isZero_stalkAb_externalProduct [Smooth (X ⨯ Y).hom] {U₁ : X.left.Opens}
    {U₂ : Y.left.Opens} (M : SheafOfModules.{u} (differentialOperatorSheaf X))
    (N : SheafOfModules.{u} (differentialOperatorSheaf Y)) {z : (X ⨯ Y).left}
    (h : ((∀ x ∈ U₁, IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf X) x).obj M)) ∧
        (prod.fst : X ⨯ Y ⟶ X).left z ∈ U₁) ∨
      ((∀ y ∈ U₂, IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf Y) y).obj N)) ∧
        (prod.snd : X ⨯ Y ⟶ Y).left z ∈ U₂)) :
    IsZero ((SheafOfModules.stalkAb (differentialOperatorSheaf (X ⨯ Y)) z).obj
      (((externalProduct X Y).obj M).obj N)) := by
  rcases h with ⟨hM, hz⟩ | ⟨hN, hz⟩
  · refine Semipurity.isZero_stalkAb_of_isZeroOn
      (V := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U₁) ?_ hz
    rw [externalProduct_obj_obj]
    exact isZeroOn_tensor _ _ fun w hw => .inl (subsingleton_stalk_transferPullback _ M
      (AddCommGrpCat.subsingleton_of_isZero (hM _ hw)))
  · refine Semipurity.isZero_stalkAb_of_isZeroOn
      (V := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ U₂) ?_ hz
    rw [externalProduct_obj_obj]
    exact isZeroOn_tensor _ _ fun w hw => .inr (subsingleton_stalk_transferPullback _ N
      (AddCommGrpCat.subsingleton_of_isZero (hN _ hw)))

/-- **Products of classes outside opens.** -/
theorem pairing_mem_classesOutside [Smooth (X ⨯ Y).hom] {U₁ : X.left.Opens} {U₂ : Y.left.Opens}
    {U : (X ⨯ Y).left.Opens}
    (hU : U ≤ (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U₁ ⊔ (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ U₂)
    {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)} {p q n : ℕ} (h : p + q = n)
    {a : Ext M M' p} {b : Ext N N' q} (ha : a ∈ classesOutside U₁ M M' p)
    (hb : b ∈ classesOutside U₂ N N' q) :
    ExtExternal.pairing (k := k) (externalProduct X Y) h a b ∈
      classesOutside U (((externalProduct X Y).obj M).obj N)
        (((externalProduct X Y).obj M').obj N') n :=
  pairing_mem_classesOutside_of_isZero (k := k) (externalProduct X Y)
    (U₁ := (prod.fst : X ⨯ Y ⟶ X).left ⁻¹ᵁ U₁) (U₂ := (prod.snd : X ⨯ Y ⟶ Y).left ⁻¹ᵁ U₂)
    (fun L L' hL _ hy => isZero_stalkAb_externalProduct (U₂ := U₂) L L' (.inl ⟨hL, hy⟩))
    (fun L L' hL _ hy => isZero_stalkAb_externalProduct (U₁ := U₁) L L' (.inr ⟨hL, hy⟩))
    h ha hb hU

end SatakePackage.LanglandsSatake

end
