import Mathlib.CategoryTheory.Sites.Sheafification
import Canon.Lemmas.Homology.ExtExternalDevissage
import Canon.Lemmas.Homology.ExtExternalSymmetry
import Canon.Lemmas.LanglandsStatement.Semipurity.OpenAcyclic
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.StructureModuleGeneration

/-!
# The Künneth formula from charts

For an exact bifunctor `B` on the left D-modules of two smooth quasi-compact separated schemes and
quasi-coherent `A`, `A'` the products of de Rham classes of `A` and `A'` are the classes of
`B(A, A')` as soon as, for free sheaves on affine charts, `B` of the two has no higher extensions
by `B(A, A')` and maps to it are the tensor product of the sections.

## Main results

* `LanglandsSatake.kunneth_structureModule`: the external product of de Rham classes is bijective.
-/

universe w₁ w₂ w₃ v u u'

open CategoryTheory Limits Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands
  SheafOfModules

noncomputable section

namespace SatakePackage.LanglandsSatake

attribute [local instance] sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k] {X Y : Over (Spec (CommRingCat.of k))}
  [Smooth X.hom] [Smooth Y.hom] [QuasiCompact X.hom] [QuasiCompact Y.hom] [IsSeparated X.hom]
  [IsSeparated Y.hom] [HasExt.{w₁} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [HasExt.{w₂} (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X))]
  [EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf Y))]
  {D : Type u'} [Category.{v} D] [Abelian D] [Linear k D] [HasExt.{w₃} D]
  (B : SheafOfModules.{u} (differentialOperatorSheaf X) ⥤
    SheafOfModules.{u} (differentialOperatorSheaf Y) ⥤ D)
  [∀ M, (B.obj M).Additive] [∀ M, (B.obj M).Linear k] [∀ M, PreservesFiniteLimits (B.obj M)]
  [∀ M, PreservesFiniteColimits (B.obj M)] [∀ N, (B.flip.obj N).Additive]
  [∀ N, (B.flip.obj N).Linear k] [∀ N, PreservesFiniteLimits (B.flip.obj N)]
  [∀ N, PreservesFiniteColimits (B.flip.obj N)]

/-- **The Künneth formula.** The external product of the de Rham classes of two quasi-coherent
D-modules is bijective, given the formula for free sheaves on affine charts. -/
theorem kunneth_structureModule {A : SheafOfModules.{u} (differentialOperatorSheaf X)}
    (hA : isQuasicoherentDModule X A) {A' : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hA' : isQuasicoherentDModule Y A')
    (hB : ∀ {U : X.left.Opens}, IsAffineOpen U → ∀ {m : ℕ},
      CoordinateSystem k Γ(X.left, U) (Fin m) → ∀ {V : Y.left.Opens}, IsAffineOpen V → ∀ {n : ℕ},
        CoordinateSystem k Γ(Y.left, V) (Fin n) →
        (∀ p, Subsingleton (Ext.{w₃}
          ((B.obj (freeOn (differentialOperatorSheaf X) U)).obj
            (freeOn (differentialOperatorSheaf Y) V)) ((B.obj A).obj A') (p + 1))) ∧
        Function.Bijective (TensorProduct.lift
          (ExtExternal.pairing (k := k) B (zero_add 0) :
            Ext.{w₁} (freeOn (differentialOperatorSheaf X) U) A 0 →ₗ[k]
              Ext.{w₂} (freeOn (differentialOperatorSheaf Y) V) A' 0 →ₗ[k] _))) (n : ℕ) :
    Function.Bijective (ExtExternal.product (k := k) B A (structureModule Y) A'
      (structureModule X) n) := by
  have hX : ∀ {V : Y.left.Opens}, IsAffineOpen V → ∀ {n : ℕ},
      CoordinateSystem k Γ(Y.left, V) (Fin n) →
        ExtExternal.kunneth k B A (freeOn (differentialOperatorSheaf Y) V) A'
          (structureModule X) := fun {V} hV {n} c' =>
    prop_structureModule_of_free
        (ExtExternal.kunneth k B A (freeOn (differentialOperatorSheaf Y) V) A')
      (fun _ hS => ExtExternal.kunneth_X₃_of_shortExact B _ _ _ hS)
      (fun {U} hU {m} c => ExtExternal.kunneth_of_subsingleton B _ _ _
        (Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
          (structureToDifferentialOperatorSheaf X) hU A hA)
        (Semipurity.subsingleton_ext_freeOn_of_isAffineOpen
          (structureToDifferentialOperatorSheaf Y) hV A' hA')
        (hB hU c hV c').1 (hB hU c hV c').2)
      (fun _ hS h₁ h₃ => ObjectProperty.prop_X₂_of_shortExact _ hS h₁ h₃)
  have h := prop_structureModule_of_free
    (ExtExternal.kunneth k B.flip A' (structureModule X) A)
    (fun _ hS => ExtExternal.kunneth_X₃_of_shortExact B.flip _ _ _ hS)
    (fun {V} hV {m} c' l => (ExtExternal.bijective_product_flip B _ _ _ _ l).2 (hX hV c' l))
    (fun _ hS h₁ h₃ => ObjectProperty.prop_X₂_of_shortExact _ hS h₁ h₃)
  exact (ExtExternal.bijective_product_flip B _ _ _ _ n).1 (h n)

end SatakePackage.LanglandsSatake

end
