/-
For finite module categories over a finite rigid monoidal category, the relative Deligne tensor
product and the relative Deligne–Kelly tensor product are the same notion.
-/
import Canon.Lemmas.HigherFusion.GappedBoundary.RelativeDeligneKellyGenerated
import Canon.Lemmas.TensorCat.Dual.RelativeProductExistence
import Canon.Lemmas.TensorCat.DeligneUnique
import Canon.Lemmas.TensorCat.RelativeDeligneUnit
import Canon.TensorCat.RelativeDeligneTensorProduct
import Mathlib.CategoryTheory.Abelian.Transfer

/-!
# Two universal properties of a product of finite module categories

`TensorCat.IsRelativeDeligneTensorProduct` tests a balanced functor on abelian targets,
`TensorCat.IsRelativeDeligneKellyProduct` on all targets with finite colimits. A balanced functor
with the second property has the first as soon as its target is abelian. Over a finite rigid
monoidal category with right exact actions on finite linear abelian categories the two agree.

* `exists_isEquivalence`: two relative Deligne–Kelly products of the same module categories have
  equivalent targets.
* `exists_abelian`: the relative Deligne–Kelly product of finite module categories is abelian.
* `isRelativeDeligneTensorProduct_iff`: for finite module categories the two notions agree.
-/

namespace SharedLemmasB.RelativeKellyProduct

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat

universe w v u

section Unique

variable {k : Type w} [Field k]
variable {B : Type u} [Category.{v} B] [MonoidalCategory B]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Two relative Deligne–Kelly products of the same module categories have equivalent targets, by
a right exact linear functor. -/
theorem exists_isEquivalence {T : BalancedFunctor k B M N P} {T' : BalancedFunctor k B M N P'}
    (h : IsRelativeDeligneKellyProduct k T) (h' : IsRelativeDeligneKellyProduct k T') :
    ∃ G : P ⥤ P', IsRightExactLinear k G ∧ G.IsEquivalence := by
  have := h.hasFiniteColimits
  have := h'.hasFiniteColimits
  have := h.isEquivalence P'
  obtain ⟨⟨G, hG⟩, ⟨φ⟩⟩ := Functor.EssSurj.mem_essImage (F := T.postcompFunctor P') T'
  have key (L : Type u) [Category.{v} L] [Preadditive L] [Linear k L] [HasFiniteColimits L] :
      (precompRightExactLinear G hG L).IsEquivalence := by
    have := h.isEquivalence L
    have := h'.isEquivalence L
    have := Functor.isEquivalence_of_iso
      ((BalancedFunctor.postcompFunctorIsoOfIso φ L).symm ≪≫ T.postcompPostcompFunctorIso G hG L)
    exact Functor.isEquivalence_of_comp_right _ (T.postcompFunctor L)
  have := key P
  have := key P'
  exact ⟨G, hG, isEquivalence_of_precompRightExactLinear G hG inferInstance inferInstance
    inferInstance⟩

end Unique

variable {k : Type w} [Field k]
variable {B : Type (w + 1)} [Category.{w} B] [MonoidalCategory B] [Preadditive B] [Linear k B]
  [IsFiniteAbelian k B]
variable {M : Type (w + 1)} [Category.{w} M] [Preadditive M] [Linear k M] [MonoidalRightAction B M]
  [IsFiniteAbelian k M]
variable {N : Type (w + 1)} [Category.{w} N] [Preadditive N] [Linear k N] [MonoidalLeftAction B N]
  [IsFiniteAbelian k N]
variable {P : Type (w + 1)} [Category.{w} P] [Preadditive P] [Linear k P]

/-- The relative Deligne–Kelly tensor product of finite module categories over a finite rigid
monoidal category is abelian. -/
theorem exists_abelian (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    {T : BalancedFunctor k B M N P} (h : IsRelativeDeligneKellyProduct k T) :
    ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P› := by
  obtain ⟨Q, _, _, _, S, -, hS, -⟩ := exists_isRelativeDeligneProduct.{w, w, w + 1} hB hM hN
  obtain ⟨a, rfl⟩ := hS.abelian
  obtain ⟨G, hG, _⟩ := exists_isEquivalence h
    (HigherFusion.isRelativeDeligneKellyProduct_of_finite hB hM hN hS)
  have := hG.1
  have := h.hasFiniteColimits
  have := HasFiniteBiproducts.of_hasFiniteCoproducts (C := P)
  exact ⟨abelianOfEquivalence G, rfl⟩

/-- For finite module categories over a finite rigid monoidal category, with right exact actions, a
balanced functor is universal among abelian targets exactly when it is universal among all targets
with finite colimits. -/
theorem isRelativeDeligneTensorProduct_iff (hB : Nonempty (RigidCategory B))
    (hM : IsRightExactBilinear k (MonoidalRightAction.curriedAction B M))
    (hN : IsRightExactBilinear k (MonoidalLeftAction.curriedAction B N))
    (T : BalancedFunctor k B M N P) :
    IsRelativeDeligneTensorProduct k T ↔ IsRelativeDeligneKellyProduct k T :=
  ⟨fun h => HigherFusion.isRelativeDeligneKellyProduct_of_finite hB hM hN ⟨h.1, h.2⟩,
    fun h => ⟨exists_abelian hB hM hN h, fun L _ _ _ => h.isEquivalence L⟩⟩

end SharedLemmasB.RelativeKellyProduct
