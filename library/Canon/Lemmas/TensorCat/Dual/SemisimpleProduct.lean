/-
Composites of semisimple finite bimodule categories over a Deligne tensor product of separable
tensor categories are semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.Averaging
import Canon.Lemmas.TensorCat.Dual.AveragingRestrict
import Canon.Lemmas.TensorCat.Dual.BilinearLifting
import Canon.Lemmas.TensorCat.Dual.CenterCoendProd
import Canon.Lemmas.TensorCat.Dual.CenterCoendSection
import Canon.Lemmas.TensorCat.Dual.SemisimpleDense
import Canon.TensorCat.TC.Composite

/-!
# Composites over a product of separable tensor categories

Let the finite tensor category `E` be presented as a Deligne tensor product of two separable
tensor categories `C₁` and `C₂`, and let `M` and `N` be finite semisimple categories on which
`E` acts from the right and from the left. Then a relative Deligne tensor product of `M` and
`N` over `E` is semisimple.

By `TensorCat.IsRelativeDeligneProduct.isSemisimple_of_lifting` it is enough to lift balanced
transformations of balanced functors `M × N → Vect` through a balanced transformation whose
components are epimorphisms. Forgetting the balancings, a lift exists by
`TensorCat.exists_natTrans_lift_of_isSemisimple`. Each of `C₁` and `C₂` has an averaging datum
(`TensorCat.IsSeparable.exists_averagingDatum`), so `C₁ × C₂` has one that is universal after
the functors additive in each variable (`TensorCat.AveragingDatum.exists_prod`). The balanced
functors are balanced over `C₁ × C₂` through the functor `(c₁, c₂) ↦ c₁ ⊠ c₂`
(`TensorCat.BalancedFunctor.restrict`), and the average of the lift over `C₁ × C₂` is a lift
that commutes with the balancings at the objects `c₁ ⊠ c₂`
(`TensorCat.AveragingDatum.exists_balanced_lift`), hence at all objects of `E`
(`TensorCat.FinTensorCat.Product.balancing_comm_of_generators`).

* `TensorCat.IsRelativeDeligneProduct.isSemisimple_of_isSeparable`: the statement for module
  categories.
* `TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable`: the same for composites of
  finite bimodule categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- **Relative Deligne tensor products of semisimple categories over a product of separable
tensor categories are semisimple.** Let the finite tensor category `E` be a Deligne tensor
product of the separable tensor categories `C₁` and `C₂`, acting on the finite semisimple
linear categories `M`, from the right, and `N`, from the left, by actions that are right exact
and linear in each variable. Then a locally finite category `P` that is a relative Deligne
tensor product of `M` and `N` over `E` is semisimple. -/
theorem IsRelativeDeligneProduct.isSemisimple_of_isSeparable
    {C₁ C₂ E : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C₁ C₂ E)
    (h₁ : IsSeparable k C₁.carrier) (h₂ : IsSeparable k C₂.carrier)
    {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction E.carrier M] [IsFiniteAbelian k M] [IsSemisimple M]
    {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction E.carrier N] [IsFiniteAbelian k N] [IsSemisimple N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P] [IsLocallyFinite k P]
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction E.carrier M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction E.carrier N))
    {Tb : BalancedFunctor k E.carrier M N P} (hT : IsRelativeDeligneProduct k Tb) :
    IsSemisimple P := by
  have : PerfectField k := h₁.1
  refine IsRelativeDeligneProduct.isSemisimple_of_lifting k hT fun F G H θ φ hθ => ?_
  -- a lift that need not commute with the balancings
  obtain ⟨ψ₀, hψ₀⟩ := exists_natTrans_lift_of_isSemisimple k F.isRightExactBilinear
    G.isRightExactBilinear H.isRightExactBilinear θ.natTrans φ.natTrans hθ
  -- the averaging datum of `C₁ × C₂`
  obtain ⟨D₁, hD₁⟩ := h₁.exists_averagingDatum
  obtain ⟨D₂, hD₂⟩ := h₂.exists_averagingDatum
  obtain ⟨D, hD⟩ := AveragingDatum.exists_prod D₁ hD₁ D₂ hD₂
  have hdual : ∀ U : C₁.carrier × C₂.carrier, ∃ U', Nonempty (ExactPairing U U') := by
    obtain ⟨r₁⟩ := C₁.rigid
    obtain ⟨r₂⟩ := C₂.rigid
    intro U
    exact ⟨(U.1ᘁ, U.2ᘁ), ⟨exactPairingProd U.1 U.1ᘁ U.2 U.2ᘁ⟩⟩
  -- its coend is universal after the functors `x ↦ H (m, (x.1 ⊠ x.2) ⊙ₗ n)`
  have hH : ∀ (m : RestrictAlong T.functor M) (n : RestrictAlong T.functor N),
      D.IsUniversalFor (MonoidalLeftAction.actionRight (C₁.carrier × C₂.carrier) n ⋙
        (H.restrict T.functor).functor.obj m) := by
    intro m n
    have a₂ : ((MonoidalLeftAction.curriedAction E.carrier N).flip.obj n).Additive :=
      (hN.2 n).1
    have a₃ : (H.functor.obj m).Additive := (H.isRightExactBilinear.1 m).1
    refine hD _ _ (fun c₂ => ?_) (fun c₁ => ?_)
    · have a₁ : ((Functor.curry.obj T.functor).flip.obj c₂).Additive :=
        (T.isDeligneTensorProduct.isRightExactBilinear.2 c₂).1
      exact (inferInstance : (((Functor.curry.obj T.functor).flip.obj c₂) ⋙
        ((MonoidalLeftAction.curriedAction E.carrier N).flip.obj n) ⋙
          H.functor.obj m).Additive)
    · have a₁ : ((Functor.curry.obj T.functor).obj c₁).Additive :=
        (T.isDeligneTensorProduct.isRightExactBilinear.1 c₁).1
      exact (inferInstance : (((Functor.curry.obj T.functor).obj c₁) ⋙
        ((MonoidalLeftAction.curriedAction E.carrier N).flip.obj n) ⋙
          H.functor.obj m).Additive)
  -- the average of the lift commutes with the balancings at the objects `c₁ ⊠ c₂`
  obtain ⟨ψ, hψ⟩ := D.exists_balanced_lift hdual (F := H.restrict T.functor)
    (G := F.restrict T.functor) (H := G.restrict T.functor) hH
    (BalancedFunctor.restrictHom T.functor θ) (BalancedFunctor.restrictHom T.functor φ) ψ₀ hψ₀
  exact ⟨⟨ψ.natTrans, fun m b n => T.balancing_comm_of_generators hM H F ψ.natTrans
    (fun m x n => ψ.comm m x n) m b n⟩,
    BalancedFunctor.Hom.ext (show ψ.natTrans ≫ θ.natTrans = φ.natTrans from
      congrArg BalancedFunctor.Hom.natTrans hψ)⟩

/-- **Composites of semisimple bimodule categories over a product of separable tensor
categories are semisimple.** Let the finite tensor category `E` be a Deligne tensor product of
the separable tensor categories `C₁` and `C₂`, let `M` be a finite bimodule category from `A`
to `E` and `N` one from `E` to `B`, both semisimple. Then every composite `P` of `M` and `N`,
a relative Deligne tensor product of the two over `E`, is semisimple. -/
theorem FinBimodCat.Composite.isSemisimple_of_isSeparable
    {C₁ C₂ E A B : FinTensorCat.{w, w, w + 1} k} (T : FinTensorCat.Product C₁ C₂ E)
    (h₁ : IsSeparable k C₁.carrier) (h₂ : IsSeparable k C₂.carrier) {M : FinBimodCat k A E}
    {N : FinBimodCat k E B} {P : FinBimodCat k A B} (c : FinBimodCat.Composite M N P)
    [IsSemisimple M.carrier] [IsSemisimple N.carrier] : IsSemisimple P.carrier :=
  IsRelativeDeligneProduct.isSemisimple_of_isSeparable T h₁ h₂ M.rightAction_bilinear
    N.leftAction_bilinear c.isRelativeDeligneProduct

end TensorCat
