/-
Composites of semisimple finite bimodule categories over a separable tensor category are
semisimple.
-/
import Canon.Lemmas.TensorCat.Dual.SemisimpleProduct

/-!
# Composites over a separable tensor category

Let `B` be a separable tensor category, and let `M` and `N` be finite semisimple categories
on which `B` acts from the right and from the left. Then a relative Deligne tensor product of
`M` and `N` over `B` is semisimple (Douglas, Schommer-Pries and Snyder, Corollary 2.5.11).

As for a product of two separable tensor categories
(`TensorCat.IsRelativeDeligneProduct.isSemisimple_of_isSeparable`), it is enough to lift
balanced transformations of balanced functors `M × N → Vect` through a balanced transformation
whose components are epimorphisms (`TensorCat.IsRelativeDeligneProduct.isSemisimple_of_lifting`).
A lift of the underlying functors exists by semisimplicity
(`TensorCat.exists_natTrans_lift_of_isSemisimple`), and its average over an averaging datum of
`B` (`TensorCat.IsSeparable.exists_averagingDatum`) is a balanced lift
(`TensorCat.AveragingDatum.exists_balanced_lift`).

* `TensorCat.IsRelativeDeligneProduct.isSemisimple_of_isSeparable_middle`: the statement for
  module categories.
* `TensorCat.FinBimodCat.Composite.isSemisimple_of_isSeparable_middle`: the same for composites
  of finite bimodule categories.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w

variable {k : Type w} [Field k]

/-- **Relative Deligne tensor products of semisimple categories over a separable tensor
category are semisimple.** Let the separable tensor category `B` act on the finite semisimple
linear categories `M`, from the right, and `N`, from the left, the action on `N` being right
exact and linear in each variable. Then a locally finite category `P` that is a relative
Deligne tensor product of `M` and `N` over `B` is semisimple. -/
theorem IsRelativeDeligneProduct.isSemisimple_of_isSeparable_middle
    {B : FinTensorCat.{w, w, w + 1} k} (h : IsSeparable k B.carrier)
    {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M]
    [MonoidalRightAction B.carrier M] [IsFiniteAbelian k M] [IsSemisimple M]
    {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N]
    [MonoidalLeftAction B.carrier N] [IsFiniteAbelian k N] [IsSemisimple N]
    {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P] [IsLocallyFinite k P]
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B.carrier N))
    {Tb : BalancedFunctor k B.carrier M N P} (hT : IsRelativeDeligneProduct k Tb) :
    IsSemisimple P := by
  have : PerfectField k := h.1
  have : MonoidalPreadditive B.carrier := h.2.1.monoidalPreadditiveB
  refine IsRelativeDeligneProduct.isSemisimple_of_lifting k hT fun F G H θ φ hθ => ?_
  -- a lift that need not commute with the balancings
  obtain ⟨ψ₀, hψ₀⟩ := exists_natTrans_lift_of_isSemisimple k F.isRightExactBilinear
    G.isRightExactBilinear H.isRightExactBilinear θ.natTrans φ.natTrans hθ
  -- its average over an averaging datum of `B`
  obtain ⟨D, hD⟩ := h.exists_averagingDatum
  have hdual : ∀ U : B.carrier, ∃ U', Nonempty (ExactPairing U U') := by
    obtain ⟨r⟩ := B.rigid
    exact fun U => ⟨Uᘁ, ⟨inferInstance⟩⟩
  have hH : ∀ (m : M) (n : N),
      D.IsUniversalFor (MonoidalLeftAction.actionRight B.carrier n ⋙ H.functor.obj m) := by
    intro m n
    have a₁ : ((MonoidalLeftAction.curriedAction B.carrier N).flip.obj n).Additive :=
      (hN.2 n).1
    have a₂ : (H.functor.obj m).Additive := (H.isRightExactBilinear.1 m).1
    exact hD.isUniversalFor
      (((MonoidalLeftAction.curriedAction B.carrier N).flip.obj n) ⋙ H.functor.obj m)
  exact D.exists_balanced_lift hdual hH θ φ ψ₀ hψ₀

/-- **Composites of semisimple bimodule categories over a separable tensor category are
semisimple.** Let `B` be a separable tensor category, let `M` be a finite bimodule category
from `A` to `B` and `N` one from `B` to `C`, both semisimple. Then every composite `P` of `M`
and `N`, a relative Deligne tensor product of the two over `B`, is semisimple. -/
theorem FinBimodCat.Composite.isSemisimple_of_isSeparable_middle
    {A B C : FinTensorCat.{w, w, w + 1} k} (h : IsSeparable k B.carrier)
    {M : FinBimodCat k A B} {N : FinBimodCat k B C} {P : FinBimodCat k A C}
    (c : FinBimodCat.Composite M N P) [IsSemisimple M.carrier] [IsSemisimple N.carrier] :
    IsSemisimple P.carrier :=
  IsRelativeDeligneProduct.isSemisimple_of_isSeparable_middle h N.leftAction_bilinear
    c.isRelativeDeligneProduct

end TensorCat
