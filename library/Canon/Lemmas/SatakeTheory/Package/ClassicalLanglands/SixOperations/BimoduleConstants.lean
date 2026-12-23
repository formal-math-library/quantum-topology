import Canon.Lemmas.ClassicalLanglands.DerivedTensor.EilenbergWattsIso
import Canon.Lemmas.ClassicalLanglands.DerivedTensor.SheafTensorOnSheaves
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.ConstantScalars

/-!
# Bimodules on which the constants act alike from the two sides

Tensor products with such a bimodule and homomorphisms out of it are local and take the
multiplications by constants to one another, so they lift to modules with a second action.

## Main results

* `ClassicalLanglands.RelativeBimodule.HasConstants`: the condition.
* `ClassicalLanglands.RelativeBimodule.isLocalAlong_sheafHom`
* `ClassicalLanglands.RelativeBimodule.HasConstants.preserved_sheafTensor`
-/

noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace SatakePackage.ClassicalLanglands.RelativeBimodule

open _root_.ClassicalLanglands _root_.ClassicalLanglands.RelativeBimodule

open SatakePackage

variable {X : TopCat.{u}} {S R : Sheaf (Opens.grothendieckTopology X) RingCat.{u}}
  (T : RelativeBimodule (𝟙 X) S.obj R.obj)

/-- Tensor products with a bimodule are local. -/
theorem isLocalAlong_sheafTensorOnSheaves : IsLocalAlong (𝟙 X) T.sheafTensorOnSheaves :=
  (isStalkLocalAlong_sheafTensor T).isLocalAlong

/-- Homomorphisms out of a bimodule are local. -/
theorem isLocalAlong_sheafHom : IsLocalAlong (𝟙 X) T.sheafHom := fun M N φ V h U hU =>
  ⟨fun ψ ψ' e => T.homSections_ext fun W t => (h W.1 (W.2.trans hU)).1
    (congrArg (fun χ : T.homSections N.val U => χ.1 W t) e),
  fun χ => by
    let e : ∀ W : Inside (𝟙 X) U, M.val.obj (op W.1) ≃ₗ[S.obj.obj (op W.1)] N.val.obj (op W.1) :=
      fun W => LinearEquiv.ofBijective (φ.val.app (op W.1)).hom (h W.1 (W.2.trans hU))
    refine ⟨(⟨fun W => (e W).symm.toLinearMap ∘ₗ (χ : T.homSections N.val U).1 W,
      fun W W' i t => ?_⟩ : T.homSections M.val U), ?_⟩
    · refine (e W').injective ?_
      refine ((e W').apply_symm_apply _).trans ?_
      refine ((χ : T.homSections N.val U).2 W W' i t).trans ?_
      refine Eq.trans ?_ (PresheafOfModules.naturality_apply φ.val i.op _).symm
      exact congrArg _ ((e W).apply_symm_apply _).symm
    · exact T.homSections_ext fun W t => (e W).apply_symm_apply _⟩

variable {K : Type u} [CommRing K] (α : CentralConstants K S) (β : CentralConstants K R)

/-- The constants act on the bimodule in the same way from the two sides. -/
def HasConstants : Prop :=
  ∀ {U V : Opens X} (h : U ≤ (Opens.map (𝟙 X)).obj V) (c : K) (t : T.carrier.obj (op U)),
    T.act h (MulOpposite.op (β.toRingHom V c)) t = α.toRingHom U c • t

variable {T α β}

/-- Homomorphisms out of it take constants to constants. -/
theorem HasConstants.preserved_sheafHom (hT : T.HasConstants α β) :
    α.Preserved β T.sheafHom := fun c N =>
  SheafOfModules.hom_ext <| PresheafOfModules.hom_ext fun V => ModuleCat.hom_ext <|
    LinearMap.ext fun (ψ : T.homSections N.val V.unop) => T.homSections_ext fun U t =>
      ((ψ.1 U).map_smul (α.toRingHom U.1 c) t).symm.trans
        (congrArg (ψ.1 U) (hT U.2 c t).symm)

/-- Tensor products with it take constants to constants. -/
theorem HasConstants.preserved_sheafTensor (hT : T.HasConstants α β) :
    β.Preserved α T.sheafTensorOnSheaves :=
  hT.preserved_sheafHom.leftAdjoint T.sheafTensorAdjunction

end SatakePackage.ClassicalLanglands.RelativeBimodule

end
