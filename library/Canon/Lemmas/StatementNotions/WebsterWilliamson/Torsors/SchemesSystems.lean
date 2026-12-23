import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.SheafSystems
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Torsors.SchemesDense

/-!
# Weil sheaves on the lisse-étale site of a quotient stack

Let `F` be an algebraic extension of a finite field `k`, for example an algebraic closure. Let the
quotient stack `S` over `k` be the quotient of a scheme `X` by a smooth group scheme `G`. The Weil
sheaves on `S` are the projective systems of sheaves on the lisse-étale site of the base change to
`F` of the quotient stack of `G` acting on `X`, with an isomorphism with the inverse image under the
Frobenius map.

## Main results

* `WebsterWilliamson.QuotientStack.SchemeAction.exists_weilSheaf_equivalence`: the equivalence.
-/

open AlgebraicGeometry CategoryTheory Bicategory Opposite
open Pseudofunctor.CoGrothendieck

noncomputable section

universe w

namespace WebsterWilliamson.QuotientStack.SchemeAction

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {G X : Over (Spec (.of k))}
  [GrpObj G] [ModObj G X] [IsAffineHom G.hom] [LocallyOfFiniteType X.hom] [IsSeparated X.hom]
  (P : S.SchemeAction G X) {M : LocallyDiscrete (Over (Spec (.of k)))ᵒᵖ ⥤ᵖ Cat.{0, w}}
  {φ : Pseudofunctor.StrongTrans (actionPrestack.{w} G X) M} (hφ : IsQuotientStack φ)
  (F : Type) [Field F] [Algebra k F] [Algebra.IsAlgebraic k F] (R : Type) [CommRing R]

/-- **Weil sheaves on a quotient stack.** Let `S` be the quotient of `X` by `G` over a finite field
`k`, and let `M` be the stack over `k` that is the quotient of `X` by `G`. The Weil sheaves on `S`
are equivalent to the projective systems of sheaves on the lisse-étale site of the base change of
`M` to `F`, each with an isomorphism with its inverse image under the Frobenius map. The restriction
of the system to the affine schemes whose map to `M` lifts to `X` is `toSystem`: the sheaf of level
`m` has as its sections those of the Weil sheaf on the charts of level `m`. -/
theorem exists_weilSheaf_equivalence :
    have := hφ.isFiberedInGroupoids_forget
    ∃ e : Charts.WeilSheaf S F R ≌ SheafSystem
        (SmoothOver.topology ((forget M).baseProjection (spec k F)))
        (SmoothOver.map (forget M) (specAut (Chart.frobenius k F).symm)) R,
      Nonempty (e.functor ⋙ SheafSystem.restrict (lisseEtaleTopology S F) (SmoothOver.topology _) R
        (P.toSmoothOverConj hφ (Chart.frobenius k F).symm) ≅ toSystem S F R) := by
  have := hφ.isFiberedInGroupoids_forget
  let r : SheafSystem (SmoothOver.topology ((forget M).baseProjection (spec k F)))
      (SmoothOver.map (forget M) (specAut (Chart.frobenius k F).symm)) R ⥤ WeilSystem S F R :=
    SheafSystem.restrict (lisseEtaleTopology S F) (SmoothOver.topology _) R
      (P.toSmoothOverConj hφ (Chart.frobenius k F).symm)
  have : r.IsEquivalence := SheafSystem.isEquivalence_restrict _ _ R _
  exact ⟨(toSystem S F R).asEquivalence.trans r.asEquivalence.symm,
    ⟨Functor.isoWhiskerLeft (toSystem S F R) r.asEquivalence.counitIso⟩⟩

end WebsterWilliamson.QuotientStack.SchemeAction
