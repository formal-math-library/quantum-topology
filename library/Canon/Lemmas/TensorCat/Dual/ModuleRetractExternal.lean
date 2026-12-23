/-
Module retracts pass to external products with an identity bimodule category.
-/
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.ModuleRetractDense
import Canon.Lemmas.TensorCat.Dual.ModuleRetractProd
import Canon.Lemmas.TensorCat.Dual.ProductAssociativeEquivalence

/-!
# Module retracts of external products

Let `M` be a finite bimodule category from `A₁` to `B₁` whose underlying left module
category is a retract of `A₁` (`TensorCat.LeftModuleRetract`), by a right exact linear
functor `F : M ⥤ A₁` and a point `p₀`. Then every external product `M ⊠ A₂` of `M` with the
identity bimodule category of a finite tensor category `A₂` is a retract of `A₁ ⊠ A₂`, by a
right exact linear functor and the point `p₀ ⊠ 𝟙`
(`FinBimodCat.ExternalProduct.exists_leftModuleRetract`).

The functor is the extension of `(m, c) ↦ F m ⊠ c`; on the generators `m ⊠ c` the
retraction data are those of the product of the module retract of `M` with the regular
module retract of `A₂`, and they extend to all objects because the generators are dense.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

namespace FinBimodCat

attribute [local instance] prodLeftAction

/-- Let the left module category underlying a finite bimodule category `M` from `A₁` to `B₁`
be a retract of `A₁` by a right exact linear functor, with point `p₀`. Then the left module
category underlying an external product of `M` and the identity bimodule category of `A₂`
is a retract of the product `A₁ ⊠ A₂` by a right exact linear functor, with point
isomorphic to `p₀ ⊠ 𝟙`. -/
theorem ExternalProduct.exists_leftModuleRetract {A₁ A₂ A B₁ B : FinTensorCat.{w, w, w + 1} k}
    {M : FinBimodCat k A₁ B₁} {TA : FinTensorCat.Product A₁ A₂ A}
    {TB : FinTensorCat.Product B₁ A₂ B} {P : FinBimodCat k A B}
    (e : ExternalProduct M (regular A₂) TA TB P) (R : LeftModuleRetract A₁.carrier M.carrier)
    (hR : IsRightExactLinear k R.functor) :
    ∃ R' : LeftModuleRetract A.carrier P.carrier, IsRightExactLinear k R'.functor ∧
      Nonempty (R'.point ≅ (e.functor.obj R.point).obj (𝟙_ A₂.carrier)) := by
  have hTA := TA.isDeligneTensorProduct
  have hE := e.isDeligneTensorProduct
  let R₂ : LeftModuleRetract A₂.carrier (regular A₂).carrier :=
    LeftModuleRetract.regular A₂.carrier
  let R₀ : LeftModuleRetract (A₁.carrier × A₂.carrier) (M.carrier × (regular A₂).carrier) :=
    R.prod R₂
  let G : M.carrier ⥤ (regular A₂).carrier ⥤ A.carrier :=
    R.functor ⋙ Functor.curry.obj TA.functor
  have hG : IsRightExactBilinear k G :=
    ⟨fun m => hTA.isRightExactBilinear.1 (R.functor.obj m),
      fun c => hR.comp (hTA.isRightExactBilinear.2 c)⟩
  obtain ⟨Φ, hΦ, ⟨ι₀⟩⟩ := hE.exists_comp_iso hTA.abelian hG
  have hU : IsRexDense k TA.functor := by
    have h := hTA.isRexDense
    rwa [Functor.uncurry_obj_curry_obj] at h
  have hV : IsRexDense k (Functor.uncurry.obj e.functor) := hE.isRexDense
  let ι : Functor.uncurry.obj e.functor ⋙ Φ ≅ R₀.functor ⋙ TA.functor :=
    NatIso.ofComponents (fun y => (ι₀.app y.1).app y.2) (fun {y y'} f => by
      have h₁ : Φ.map ((e.functor.map f.1).app y.2) ≫ (ι₀.hom.app y'.1).app y.2 =
          (ι₀.hom.app y.1).app y.2 ≫
            TA.functor.map (Prod.mkHom (R.functor.map f.1) (𝟙 y.2)) :=
        congrArg (fun t => t.app y.2) (ι₀.hom.naturality f.1)
      have h₂ : Φ.map ((e.functor.obj y'.1).map f.2) ≫ (ι₀.hom.app y'.1).app y'.2 =
          (ι₀.hom.app y'.1).app y.2 ≫
            TA.functor.map (Prod.mkHom (𝟙 (R.functor.obj y'.1)) f.2) :=
        (ι₀.hom.app y'.1).naturality f.2
      change Φ.map ((e.functor.map f.1).app y.2 ≫ (e.functor.obj y'.1).map f.2) ≫
          (ι₀.hom.app y'.1).app y'.2 =
        (ι₀.hom.app y.1).app y.2 ≫ TA.functor.map (Prod.mkHom (R.functor.map f.1) f.2)
      rw [Φ.map_comp, Category.assoc, h₂, reassoc_of% h₁]
      exact congrArg (fun t => (ι₀.hom.app y.1).app y.2 ≫ t)
        ((TA.functor.map_comp _ _).symm.trans
          (congrArg TA.functor.map (Prod.ext (Category.comp_id _) (Category.id_comp _)))))
  obtain ⟨R', hfun, hpt⟩ := R₀.exists_of_isRexDense hU hV hTA.abelian hE.abelian
    A.tensor_bilinear P.leftAction_bilinear hΦ e.leftLinearOver ι
  refine ⟨R', ?_, ⟨eqToIso hpt⟩⟩
  rw [hfun]
  exact hΦ

end FinBimodCat

end TensorCat
