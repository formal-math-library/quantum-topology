import Canon.Lemmas.LanglandsTheory.Tori.PointId
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.LinearSheaves

/-!
# Crystals on the final prestack in groupoids

The de Rham prestack of the final prestack in groupoids has one point.  Crystals on it are sheaves
on this point, and the constant crystals on other prestacks are their pullbacks.

## Main results

* `SatakeTheory.MainEquivalence.isEquivalence_hoPull_basePoint`: crystals on the final prestack.
* `SatakeTheory.MainEquivalence.hoPull_basePoint_comp`: constant crystals.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory
open DerivedGeometry.Prestack (point toPoint toPoint_ext underlyingPullback underlyingPullback_comp
  underlyingPullback_id)
open SatakeTheory.CoarseFunctor (hoPull)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] (s : point k ⟶ (ClassicalPrestack.base k).deRham)

/-- **Crystals on the final prestack in groupoids** are sheaves on the point. -/
theorem isEquivalence_hoPull_basePoint : (hoPull s).IsEquivalence := by
  have h {A B : Prestack k} {f : A ⟶ B} {g : B ⟶ A} (w : f ≫ g = 𝟙 A) :
      𝟭 _ = hoPull g ⋙ hoPull f := by
    refine Eq.trans ?_ (StableHomotopy.map_comp _ _)
    rw [← underlyingPullback_comp, w, underlyingPullback_id]
    exact (congrArg Cat.Hom.toFunctor (SSet.hoFunctor.map_id _)).symm
  exact .mk' (hoPull (toPoint _)) (eqToIso (h (hom_deRham_base_ext (toPoint _ ≫ s) (𝟙 _))))
    (eqToIso (h (toPoint_ext (s ≫ toPoint _) (𝟙 _))).symm)

/-- **Constant crystals** are pullbacks along the map to the final prestack in groupoids. -/
theorem hoPull_basePoint_comp {Z : ClassicalPrestack k}
    (F : Z.toBasedCategory ⥤ᵇ (ClassicalPrestack.base k).toBasedCategory) :
    hoPull s ⋙ hoPull (toPoint Z.deRham) = hoPull (deRhamMap F) :=
  (StableHomotopy.map_comp _ _).symm.trans (congrArg (StableHomotopy.map _ _)
    ((underlyingPullback_comp _ _).symm.trans
      (congrArg underlyingPullback (hom_deRham_base_ext _ _))))

end SatakeTheory.MainEquivalence

end
