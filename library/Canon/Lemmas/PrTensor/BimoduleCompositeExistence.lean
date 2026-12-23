/-
Composites of bimodule categories exist wherever the relative Deligne–Kelly tensor product
does, and are unique up to equivalence of bimodule categories.
-/
import Canon.Lemmas.PrTensor.InducedFunctorExistence
import Canon.Lemmas.PrTensor.InheritedActions

/-!
# Existence and uniqueness of composites of bimodule categories

* `PrTensor.BimodCatB.exists_composite_of_isRelativeDeligneKellyProduct`: a universal balanced
  functor `U : M × N → Q` over the middle tensor category is the functor of a composite of the
  bimodule categories `M` and `N`, for a bimodule category structure on `Q`.
* `PrTensor.BimodCatB.Composite.exists_hom_isEquivalence`: two composites of `M` and `N` are
  related by a bimodule functor whose underlying functor is an equivalence and which carries
  one universal balanced functor, with its lineators, to the other.
-/

namespace PrTensor

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B C : TensCat k} {M : BimodCatB A B} {N : BimodCatB B C}

/-- A relative Deligne–Kelly tensor product of bimodule categories is a composite of them:
the underlying category carries a bimodule category structure for which the universal
balanced functor commutes with the outer actions. -/
theorem BimodCatB.exists_composite_of_isRelativeDeligneKellyProduct {Q : Type (u + 1)}
    [Category.{u} Q] [Preadditive Q] [Linear k Q]
    {U : TensorCat.BalancedFunctor k B.carrier M.carrier N.carrier Q}
    (hU : IsRelativeDeligneKellyProduct k U) :
    ∃ (_ : MonoidalLeftAction A.carrier Q) (_ : MonoidalRightAction C.carrier Q)
      (_ : TensorCat.BimoduleCategory A.carrier C.carrier Q)
      (hl : IsCocontinuousBilinear k (MonoidalLeftAction.curriedAction A.carrier Q))
      (hr : IsCocontinuousBilinear k (MonoidalRightAction.curriedAction C.carrier Q)),
      ∃ T : BimodCatB.Composite M N ⟨Q, hU.isLocallyPresentable, hl, hr⟩,
        T.functor = U := by
  obtain ⟨l, r, b, hl, hr, ⟨s⟩⟩ := PrTensorLemmas.exists_bimoduleStructure hU
    M.leftAction_bilinear N.rightAction_bilinear
  exact ⟨l, r, b, hl, hr, ⟨U, s, hU⟩, rfl⟩

/-- The composite of two bimodule categories is unique up to equivalence of bimodule
categories: between two composites there is a bimodule functor induced by the identities,
and its underlying functor is an equivalence. -/
theorem BimodCatB.Composite.exists_hom_isEquivalence {Q Q' : BimodCatB A C}
    (T : BimodCatB.Composite M N Q) (T' : BimodCatB.Composite M N Q') :
    ∃ H : Q ⟶ Q',
      TensorCat.IsInducedFunctor T.functor T'.functor (𝟙 M : M ⟶ M).toBimoduleFunctor
        (𝟙 N : N ⟶ N).toBimoduleFunctor H.toBimoduleFunctor ∧
      H.toBimoduleFunctor.toFunctor.IsEquivalence := by
  obtain ⟨H, hH⟩ := PrTensorLemmas.exists_bimodCatHom_isInducedFunctor T T' (𝟙 M) (𝟙 N)
  refine ⟨H, hH, ?_⟩
  obtain ⟨e, he₁, he₂, -⟩ := hH
  have := Q'.isLocallyPresentable
  obtain ⟨E, hE, ⟨φ⟩⟩ :=
    T.isRelativeDeligneKellyProduct.exists_equivalence T'.isRelativeDeligneKellyProduct
  have hHc : IsCocontinuousLinear k H.toBimoduleFunctor.toFunctor :=
    ⟨H.toBimoduleFunctor.isRightExactLinear.1, H.toBimoduleFunctor.isRightExactLinear.2.1,
      H.preservesColimits⟩
  let ψ : T.functor.postcomp H.toBimoduleFunctor.toFunctor hHc.isRightExactLinear ≅ T'.functor :=
    TensorCat.BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => e m n) fun {n n'} g => by
          have h := he₁ (𝟙 m) g
          simpa [TensorCat.BalancedFunctor.postcomp, TensorCat.BimoduleFunctor.id] using h)
        fun {m m'} f => by
          ext n
          have h := he₁ f (𝟙 n)
          change H.toBimoduleFunctor.toFunctor.map ((T.functor.functor.map f).app n) ≫ (e m' n).hom =
            (e m n).hom ≫ (T'.functor.functor.map f).app n
          simpa [TensorCat.BimoduleFunctor.id] using h)
      fun m b n => by
        have h := he₂ m b n
        change _ ≫ _ ≫ (T'.functor.functor.obj m).map (𝟙 (b ⊙ₗ n)) =
          _ ≫ (T'.functor.functor.map (𝟙 (m ⊙ᵣ b))).app n ≫ _ at h
        simp only [CategoryTheory.Functor.map_id, NatTrans.id_app] at h
        erw [Category.comp_id, Category.id_comp] at h
        exact h
  obtain ⟨η⟩ := T.isRelativeDeligneKellyProduct.factorization_unique hE hHc (φ ≪≫ ψ.symm)
  exact Functor.isEquivalence_of_iso η

end PrTensor
