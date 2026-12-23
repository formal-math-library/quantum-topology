import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.SatakeTheory.PinningPart2.Fibre.SupportKunneth

/-!
# Maps between external products

For coherent D-modules `M` and `N` and quasi-coherent ones `M'` and `N'` the maps from `M ⊠ N` to
`M' ⊠ N'` are the tensor product over the field of the maps `M ⟶ M'` and `N ⟶ N'`. This is the
Künneth formula for extensions in degree zero.

## Main results

* `SatakeTheory.bijective_product_coherent`: the Künneth formula for extensions.
* `SatakeTheory.exists_linearEquiv_externalProduct_hom`: its part in degree zero.
-/

noncomputable section

universe w₁ w₂ w₃ t v₁ v₂ v₃ u u₁ u₂ u₃

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  LanglandsStatement LanglandsSatake SheafOfModules

open scoped TensorProduct

namespace SatakeTheory

section General

variable {k : Type t} [Field k] {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [Linear k C₁]
  [HasExt.{w₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [Linear k C₂] [HasExt.{w₂} C₂]
  {D : Type u₃} [Category.{v₃} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : C₁ ⥤ C₂ ⥤ D) [∀ X, (B.obj X).Additive] [∀ X, (B.obj X).Linear k]
  [∀ X, PreservesFiniteLimits (B.obj X)] [∀ X, PreservesFiniteColimits (B.obj X)]
  [∀ Y, (B.flip.obj Y).Additive] [∀ Y, (B.flip.obj Y).Linear k]
  [∀ Y, PreservesFiniteLimits (B.flip.obj Y)] [∀ Y, PreservesFiniteColimits (B.flip.obj Y)]

/-- The degree zero part of a Künneth formula for extensions is one for maps. -/
theorem exists_linearEquiv_hom_of_product {X X' : C₁} {Y Y' : C₂}
    (h : Function.Bijective (ExtExternal.product (k := k) B X' Y Y' X 0)) :
    ∃ e : (X ⟶ X') ⊗[k] (Y ⟶ Y') ≃ₗ[k] ((B.obj X).obj Y ⟶ (B.obj X').obj Y'),
      ∀ f g, e (f ⊗ₜ g) = (B.map f).app Y ≫ (B.obj X').map g := by
  have : Subsingleton {pq : ℕ × ℕ // pq.1 + pq.2 = 0} := ⟨fun ⟨⟨a, b⟩, h⟩ ⟨⟨c, d⟩, h'⟩ => by
    simp only [Nat.add_eq_zero_iff] at h h'
    simp [h, h']⟩
  let i : {pq : ℕ × ℕ // pq.1 + pq.2 = 0} := ⟨(0, 0), rfl⟩
  let e : (X ⟶ X') ⊗[k] (Y ⟶ Y') ≃ₗ[k] ((B.obj X).obj Y ⟶ (B.obj X').obj Y') :=
    (TensorProduct.congr (Ext.linearEquiv₀ (R := k)).symm (Ext.linearEquiv₀ (R := k)).symm).trans
      ((LinearEquiv.ofBijective _ (ExtExternal.bijective_lof_of_subsingleton (R := k) i)).trans
        ((LinearEquiv.ofBijective _ h).trans (Ext.linearEquiv₀ (R := k))))
  refine ⟨e, fun f g => ?_⟩
  have h₁ : ExtExternal.product (k := k) B X' Y Y' X 0 (DirectSum.lof k _ _ i
      ((Ext.mk₀ f : Ext.{w₁} X X' 0) ⊗ₜ (Ext.mk₀ g : Ext.{w₂} Y Y' 0))) =
        (Ext.mk₀ ((B.map f).app Y ≫ (B.obj X').map g) : Ext.{w₃} _ _ 0) := by
    refine (DirectSum.toModule_lof _ _ _).trans ?_
    rw [TensorProduct.lift.tmul, ExtExternal.pairing_apply, Ext.mapExactFunctor_mk₀,
      Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀]
    rfl
  exact (congrArg (Ext.linearEquiv₀ (R := k)) h₁).trans
    ((Ext.linearEquiv₀ (R := k)).apply_symm_apply _)

end General

section Flip

variable {C₁ : Type u₁} [Category.{v₁} C₁] {C₂ : Type u₂} [Category.{v₂} C₂] {D : Type u₃}
  [Category.{v₃} D] (B : C₁ ⥤ C₂ ⥤ D)

/-- The functors of a bifunctor are left exact after two flips. -/
private theorem preservesFiniteLimits_flip_flip [∀ X, PreservesFiniteLimits (B.obj X)] (X : C₁) :
    PreservesFiniteLimits (B.flip.flip.obj X) := inferInstanceAs (PreservesFiniteLimits (B.obj X))

/-- The functors of a bifunctor are right exact after two flips. -/
private theorem preservesFiniteColimits_flip_flip [∀ X, PreservesFiniteColimits (B.obj X)]
    (X : C₁) : PreservesFiniteColimits (B.flip.flip.obj X) :=
  inferInstanceAs (PreservesFiniteColimits (B.obj X))

variable [Preadditive C₂] [Preadditive D]

/-- The functors of a bifunctor are additive after two flips. -/
private theorem additive_flip_flip [∀ X, (B.obj X).Additive] (X : C₁) :
    (B.flip.flip.obj X).Additive := inferInstanceAs (B.obj X).Additive

/-- The functors of a bifunctor are linear after two flips. -/
private theorem linear_flip_flip {k : Type t} [Field k] [Linear k C₂] [Linear k D]
    [∀ X, (B.obj X).Linear k] (X : C₁) : (B.flip.flip.obj X).Linear k :=
  inferInstanceAs ((B.obj X).Linear k)

end Flip

attribute [local instance] sectionsAlgebra smooth_prod enoughInjectives_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom]
  {M M' : SheafOfModules.{u} (differentialOperatorSheaf X)}
  {N N' : SheafOfModules.{u} (differentialOperatorSheaf Y)}

/-- A module is the sections of it supported in the whole space. -/
def supportedTopIso (M : SheafOfModules.{u} (differentialOperatorSheaf X)) :
    sectionsSupportedIn M ⊤ ≅ M :=
  haveI : IsIso (sectionsSupportedInι M ⊤) := isIso_of_stalkAb _ fun _ =>
    isIso_stalkAb_sectionsSupportedInι M trivial
  asIso (sectionsSupportedInι M ⊤)

section Extensions

variable [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [HasExt.{w₃} (SheafOfModules.{u} (differentialOperatorSheaf (X ⨯ Y)))]

/-- **The Künneth formula**: products of extensions of coherent modules by quasi-coherent ones are
the extensions of the external products. -/
theorem bijective_product_coherent (hM : IsCoherentDModule M) (hN : IsCoherentDModule N)
    (hM' : isQuasicoherentDModule X M') (hN' : isQuasicoherentDModule Y N') (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) (externalProduct X Y) M' N N' M n) := by
  have h₁ : ∀ {V : Y.left.Opens}, IsAffineOpen V → ∀ {s : ℕ},
      CoordinateSystem k Γ(Y.left, V) (Fin s) →
        ExtExternal.kunneth k (externalProduct X Y).flip N' M M'
          (freeOn (differentialOperatorSheaf Y) V) := fun {V} hV {s} e l =>
    (ExtExternal.bijective_product_flip (externalProduct X Y) _ _ _ _ l).2
      ((ExtExternal.kunneth k (externalProduct X Y) M' _ N').prop_of_iso (supportedTopIso M)
        (kunneth_sectionsSupportedIn (externalProduct X Y)
          (fun hU _ c => kunneth_freeOn_charts hM' hN' hU c hV e) hM ⊤) l)
  have hadd := additive_flip_flip (externalProduct X Y)
  have hlin := linear_flip_flip (k := k) (externalProduct X Y)
  have hfl := preservesFiniteLimits_flip_flip (externalProduct X Y)
  have hfc := preservesFiniteColimits_flip_flip (externalProduct X Y)
  exact (ExtExternal.bijective_product_flip (externalProduct X Y) _ _ _ _ n).1
    ((ExtExternal.kunneth k (externalProduct X Y).flip N' M M').prop_of_iso (supportedTopIso N)
      (kunneth_sectionsSupportedIn (externalProduct X Y).flip h₁ hN ⊤) n)

end Extensions

attribute [local instance] SheafOfModules.hasExt in
/-- **Maps between external products**: for coherent `M`, `N` and quasi-coherent `M'`, `N'` the maps
`M ⊠ N ⟶ M' ⊠ N'` are the tensor product of the maps `M ⟶ M'` and `N ⟶ N'`. -/
theorem exists_linearEquiv_externalProduct_hom (hM : IsCoherentDModule M) (hN : IsCoherentDModule N)
    (hM' : isQuasicoherentDModule X M') (hN' : isQuasicoherentDModule Y N') :
    ∃ e : (M ⟶ M') ⊗[k] (N ⟶ N') ≃ₗ[k]
        (((externalProduct X Y).obj M).obj N ⟶ ((externalProduct X Y).obj M').obj N'),
      ∀ f g, e (f ⊗ₜ g) =
        ((externalProduct X Y).map f).app N ≫ ((externalProduct X Y).obj M').map g :=
  exists_linearEquiv_hom_of_product (externalProduct X Y)
    (bijective_product_coherent hM hN hM' hN' 0)

end SatakeTheory

end
