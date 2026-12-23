/-
Relative Deligne tensor products of finite module categories are universal for all finitely
cocomplete targets.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.RelativeDeligneKellyGenerated
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.Lemmas.TensorCat.RelativeDeligneUnit

/-!
# Two universal properties of a relative product of finite module categories

`TensorCat.IsRelativeDeligneProduct` tests a balanced functor on abelian targets,
`TensorCat.IsRelativeDeligneKellyProduct` on finitely cocomplete ones.

* `isRelativeDeligneKellyProduct_iff`: for finite module categories over a finite rigid monoidal
  category the two notions agree.
-/

universe w

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

namespace SharedLemmasB.IndCompletions

variable {k : Type w} [Field k]
variable {B : Type (w + 1)} [Category.{w} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  [IsFiniteAbelian k B]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  [IsFiniteAbelian k M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [IsFiniteAbelian k N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- For finite module categories over a finite rigid monoidal category the relative products of
finitely cocomplete categories are the relative Deligne tensor products. -/
theorem isRelativeDeligneKellyProduct_iff (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} :
    IsRelativeDeligneKellyProduct k T ↔ IsRelativeDeligneProduct k T := by
  refine ⟨fun h => ?_, fun h => HigherFusion.isRelativeDeligneKellyProduct_of_finite hB hM hN h⟩
  obtain ⟨Q, _, _, _, S, -, hS, -⟩ :=
    exists_isRelativeDeligneProduct.{w, w, w + 1} hB hM hN
  have hS' := HigherFusion.isRelativeDeligneKellyProduct_of_finite hB hM hN hS
  have := h.hasFiniteColimits
  have := hS'.hasFiniteColimits
  have := hS'.isEquivalence P
  let G := (S.postcompFunctor P).objPreimage T
  let φ : S.postcomp G.obj G.property ≅ T := (S.postcompFunctor P).objObjPreimageIso T
  have key (L : Type (w + 1)) [Category.{w} L] [Preadditive L] [Linear k L] [HasFiniteColimits L] :
      (precompRightExactLinear G.obj G.property L).IsEquivalence := by
    have := hS'.isEquivalence L
    have := h.isEquivalence L
    have := Functor.isEquivalence_of_iso (BalancedFunctor.postcompFunctorIsoOfIso φ.symm L)
    have := Functor.isEquivalence_of_iso (S.postcompPostcompFunctorIso G.obj G.property L)
    exact Functor.isEquivalence_of_comp_right _ (S.postcompFunctor L)
  have := key P
  have := key Q
  have := isEquivalence_of_precompRightExactLinear G.obj G.property inferInstance inferInstance
    inferInstance
  exact (hS.postcomp_of_isEquivalence G.obj G.property).of_iso φ

end SharedLemmasB.IndCompletions
