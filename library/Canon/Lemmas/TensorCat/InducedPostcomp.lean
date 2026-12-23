/-
An equivalence carries a composite to the composite followed by it.
-/
import Canon.Lemmas.TensorCat.CompositePostcomp

/-!
# The functor induced on a composite followed by an equivalence

* `TensorCat.FinBimodCat.Composite.isInduced_postcomp`: `K` carries `c` to `c.postcomp K`.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k] {C : FinTensorCat.{w, v, u} k} {M N L L' : FinBimodCat k C C}

/-- An equivalence carries a composite to the composite followed by it. -/
theorem Composite.isInduced_postcomp (c : Composite M N L) (K : L ⟶ L')
    (hK : K.toFunctor.IsEquivalence) :
    c.IsInduced (c.postcomp K hK) (𝟙 M) (𝟙 N) K := by
  refine ⟨fun u v => Iso.refl _, fun {u u' v v'} f f' => ?_, fun u β v => ?_, fun d u v => ?_,
    fun u v d => ?_⟩
  · exact (Category.comp_id _).trans ((K.toFunctor.map_comp _ _).trans (Category.id_comp _).symm)
  · refine Eq.trans ?_ (Category.id_comp _).symm
    change K.toFunctor.map _ ≫ 𝟙 _ ≫
        K.toFunctor.map ((c.functor.functor.obj u).map (𝟙 _)) =
      K.toFunctor.map ((c.functor.functor.map (𝟙 _)).app v) ≫
        K.toFunctor.map (c.functor.balancing u β v).hom
    simp
  · refine Eq.trans ?_ (Category.id_comp _).symm
    change K.toFunctor.map _ ≫ _ ≫ d ⊴ₗ 𝟙 _ =
      K.toFunctor.map ((c.functor.functor.map (𝟙 _)).app v) ≫
        K.toFunctor.map _ ≫ δₗ K.toFunctor d _
    simp
    rfl
  · refine Eq.trans ?_ (Category.id_comp _).symm
    change K.toFunctor.map _ ≫ _ ≫ 𝟙 _ ⊵ᵣ d =
      K.toFunctor.map ((c.functor.functor.obj u).map (𝟙 _)) ≫
        K.toFunctor.map _ ≫ δᵣ K.toFunctor _ d
    simp
    rfl

end TensorCat.FinBimodCat
