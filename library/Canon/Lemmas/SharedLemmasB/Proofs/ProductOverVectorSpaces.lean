/-
Relative Deligne–Kelly products over the category of vector spaces.
-/
import Canon.Lemmas.SharedLemmasB.Proofs.FinitelyPresentableProduct
import Canon.Lemmas.BraidedDualizability.VectRelativeProduct

/-!
# Relative products over the category of vector spaces

`PrTensor.IsRelativeDeligneKellyProduct` describes the product `M ⊠_C N` over a tensor category `C`,
`PrTensor.IsKellyDeligneProduct` the product `M ⊠ N` of locally finitely presentable categories.
When `C` is the category of vector spaces, acting cocontinuously on both factors, the two agree.

## Main results

* `SharedLemmasB.isRelativeDeligneKellyProduct_iff`: a balanced functor over vector spaces is a
  relative product exactly when its underlying functor is a product of locally presentable
  categories.
* `SharedLemmasB.isRelativeDeligneKellyProduct_iff_isKellyDeligneProduct`: for locally finitely
  presentable factors it is enough to test the product on locally finitely presentable categories.
-/

namespace SharedLemmasB

open CategoryTheory CategoryTheory.Limits MonoidalCategory PrTensor TensorCat BraidedDualizability

universe u

variable {k : Type u} [Field k]

/-- A balanced functor over vector spaces is a relative Deligne–Kelly product exactly when its
underlying functor is a Deligne–Kelly product. -/
theorem isRelativeDeligneKellyProduct_iff
    {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction (ModuleCat.{u} k) M]
    {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction (ModuleCat.{u} k) N]
    {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
    (hM : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction (ModuleCat.{u} k) M))
    (hN : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) N))
    (F : BalancedFunctor k (ModuleCat.{u} k) M N Q) :
    IsRelativeDeligneKellyProduct k F ↔ IsDeligneKellyProduct k F.functor := by
  refine ⟨fun h => isDeligneKellyProduct_of_isRelativeDeligneKellyProduct h hM.2 hN.2, fun h => ?_⟩
  refine ⟨h.isLocallyPresentable, h.isCocontinuousBilinear, fun L _ _ _ _ => ?_⟩
  have hP := h.isEquivalence L
  let Φ := postcompBalanced k L F h.isCocontinuousBilinear
  let Ψ := postcompBilinear k L F.functor h.isCocontinuousBilinear
  exact
    { faithful := ⟨fun e => Ψ.map_injective (ObjectProperty.hom_ext _
        (congrArg (fun θ => θ.hom.natTrans) e))⟩
      full := ⟨fun {G G'} θ => by
        let θ' : Ψ.obj G ⟶ Ψ.obj G' := ObjectProperty.homMk θ.hom.natTrans
        refine ⟨Ψ.preimage θ', ObjectProperty.hom_ext _ (BalancedFunctor.Hom.ext ?_)⟩
        exact congrArg (fun η => η.hom) (Ψ.map_preimage θ')⟩
      essSurj := ⟨fun G => by
        let e := (cocontinuousBilinear k M N L).ι.mapIso
          (Ψ.objObjPreimageIso ⟨G.obj.functor, G.property⟩)
        exact ⟨Ψ.objPreimage ⟨G.obj.functor, G.property⟩, ⟨ObjectProperty.isoMk _
          (BalancedFunctor.isoMk e (balancing_comm (fun hG _ _ => natTrans_ext_at_tensorUnit hG)
            hM.2 (Φ.obj _).property e.hom))⟩⟩⟩ }

/-- **Relative and Kelly–Deligne products.** For locally finitely presentable factors, a balanced
functor over vector spaces is a relative Deligne–Kelly product exactly when its underlying functor
is a Kelly–Deligne product. -/
theorem isRelativeDeligneKellyProduct_iff_isKellyDeligneProduct {A B : Pr.{u, u, u + 1} k}
    [IsLocallyFinitelyPresentable.{u} A] [IsLocallyFinitelyPresentable.{u} B]
    [MonoidalRightAction (ModuleCat.{u} k) A] [MonoidalLeftAction (ModuleCat.{u} k) B]
    {Q : Type (u + 1)} [Category.{u} Q] [Preadditive Q] [Linear k Q]
    (hA : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction (ModuleCat.{u} k) A))
    (hB : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction (ModuleCat.{u} k) B))
    (F : BalancedFunctor k (ModuleCat.{u} k) A B Q) :
    IsRelativeDeligneKellyProduct k F ↔ IsKellyDeligneProduct k F.functor :=
  (isRelativeDeligneKellyProduct_iff hA hB F).trans isKellyDeligneProduct_iff.symm

end SharedLemmasB
