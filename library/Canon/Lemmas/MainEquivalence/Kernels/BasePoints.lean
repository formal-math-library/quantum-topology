import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.MainEquivalence.CasselmanShalika.LoopFamily
import Canon.Lemmas.MainEquivalence.Kernels.FramedProducts
import Canon.Lemmas.MainEquivalence.Kernels.Products

/-!
# The base point of the affine Grassmannian

Pairs of points of the affine Grassmannian with second point the base point are a fibre of the
second projection.

## Main definitions and results

* `SatakeTheory.OneLabel.baseSection`: the base point, over a prestack of parameters.
* `SatakeTheory.OneLabel.pairWithBase`: the pairs of a point and the base point.
* `SatakeTheory.OneLabel.isPullback_pairWithBase`: the square.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry
open DerivedGeometry.ClassicalPrestack (deRhamMap pointsMap prodLift)
open SatakeTheory.MainEquivalence

namespace SatakeTheory.OneLabel

variable (k H : Type u) [CommRing k] [CommRing H] [HopfAlgebra k H]

/-- The base point of the affine Grassmannian. -/
def trivialLoop :
    (ClassicalPrestack.base k).toBasedCategory ⥤ᵇ (framedChains k H 1).toBasedCategory :=
  (⟨fun _ => 1, fun _ => map_one _⟩ : LoopFamily H (ClassicalPrestack.base k)).point

/-- **The base point with parameters.** -/
def baseSection (Z : ClassicalPrestack k) :
    Z.toBasedCategory ⥤ᵇ ((framedChains k H 1).prod Z).toBasedCategory :=
  prodLift (Z.toFinal.comp (trivialLoop k H)) (BasedFunctor.id _)

/-- A point of the affine Grassmannian, and the base point. -/
def pairWithBase :
    (framedChains k H 1).toBasedCategory ⥤ᵇ (framedChains k H 2).toBasedCategory where
  toFunctor :=
    { obj := fun P : FramedChain k H 1 => (⟨P.base, ![P.loop 0, 1]⟩ : FramedChain k H 2)
      map := fun {P Q} (f : FramedChain.Hom P Q) => (⟨f.base, Fin.forall_fin_two.2 ⟨f.isArc 0, by
        change (1 : LoopGroup k H Q.base)⁻¹ * (DiscChange.ofUnit f.base 1).loops H 1 ∈ _
        rw [map_one, mul_one, inv_one]
        exact one_mem _⟩⟩ : FramedChain.Hom ⟨P.base, ![P.loop 0, 1]⟩ ⟨Q.base, ![Q.loop 0, 1]⟩) }
  w := rfl

variable {k H}

/-- The second point of a pair with the base point. -/
theorem pairWithBase_comp : (pairWithBase k H).comp (framedRestrict k H ![(1 : Fin 2)]) =
    (framedChains k H 1).toFinal.comp (trivialLoop k H) :=
  have w {R : CommAlgCat.{u} k} (g : LoopGroup k H R) :
      ![g, 1] ∘ ![(1 : Fin 2)] = fun _ : Fin 1 => (1 : LoopGroup k H R) := by
    funext i
    obtain rfl := Subsingleton.elim i 0
    rfl
  based_ext <| CategoryTheory.Functor.hext
    (fun P : FramedChain k H 1 => congrArg (FramedChain.mk P.base) (w (P.loop 0)))
    fun (P Q : FramedChain k H 1) _ => FramedChain.hom_heq (w (P.loop 0)) (w (Q.loop 0)) rfl

/-- **The pairs with the base point** are the fibre of the second projection. -/
theorem isPullback_pairWithBase : IsPullback (pointsMap (pairWithBase k H))
    (framedChains k H 1).pointsProjection (pointsMap (framedRestrict k H ![(1 : Fin 2)]))
      (pointsMap (trivialLoop k H)) := by
  refine isPullback_nerveMap_of_existsUnique (P := (framedRestrict k H ![(1 : Fin 2)]).toFunctor)
    (G := (trivialLoop k H).toFunctor) (L := (pairWithBase k H).toFunctor)
    (M := (framedChains k H 1).p) (congrArg BasedFunctor.toFunctor pairWithBase_comp)
    (fun (e : FramedChain k H 2) (a : CommAlgCat.{u} k) h => ?_)
    fun {x y : FramedChain k H 1}
      (f : FramedChain.Hom ⟨x.base, ![x.loop 0, 1]⟩ ⟨y.base, ![y.loop 0, 1]⟩)
      (g : x.base ⟶ y.base) h => ?_
  · obtain ⟨R, l⟩ := e
    obtain ⟨rfl, h⟩ := FramedChain.mk.inj h
    replace h : l 1 = 1 := congrFun (eq_of_heq h) 0
    refine ⟨(⟨R, fun _ => l 0⟩ : FramedChain k H 1), ⟨congrArg (FramedChain.mk R)
      (funext fun i => by fin_cases i <;> [rfl; exact h.symm]), rfl⟩,
        fun (d : FramedChain k H 1) hd => ?_⟩
    obtain ⟨R', l'⟩ := d
    obtain ⟨rfl, h'⟩ := FramedChain.mk.inj hd.1
    exact congrArg (FramedChain.mk R') (funext fun i => by
      obtain rfl := Subsingleton.elim i 0
      exact congrFun (eq_of_heq h') 0)
  · exact ⟨(⟨f.base, fun i => by
        obtain rfl := Subsingleton.elim i 0
        exact f.isArc 0⟩ : FramedChain.Hom x y), ⟨rfl, FramedChain.base_eq _ _ h⟩,
      fun t ht => FramedChain.Hom.ext (congrArg (FramedChain.Hom.base
        (P := ⟨x.base, ![x.loop 0, 1]⟩) (Q := ⟨y.base, ![y.loop 0, 1]⟩)) ht.1)⟩

/-- **The pairs with the base point**, with parameters. -/
theorem isPullback_timesMap_pairWithBase (Z : ClassicalPrestack k) :
    IsPullback (pointsMap (timesMap (pairWithBase k H) Z)) (pointsMap (prodSnd _ Z))
      (pointsMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z))
      (pointsMap (baseSection k H Z)) := by
  have s := (LanglandsTheory.isPullback_pointsMap_prod (framedChains k H 1) Z).paste_horiz
    isPullback_pairWithBase
  exact IsPullback.of_right (h₁₂ := pointsMap (prodFst _ Z)) (h₂₂ := pointsMap (prodFst _ Z)) s
    ((LanglandsTheory.isPullback_pointsMap_prod _ Z).hom_ext s.w rfl) (isPullback_timesMap _ Z)

/-- Maps of prestacks that agree on points are equal. -/
theorem deRhamMap_eq_of_pointsMap {A B : ClassicalPrestack k}
    {F G : A.toBasedCategory ⥤ᵇ B.toBasedCategory} (h : pointsMap F = pointsMap G) :
    deRhamMap F = deRhamMap G :=
  congrArg deRhamMap (based_ext (InfinityCat.NerveCone.nerveMap_injective h))

/-- The pairs with the base point, on de Rham prestacks. -/
theorem isPullback_deRhamMap_pairWithBase (Z : ClassicalPrestack k) :
    IsPullback (Prestack.Hom.points (deRhamMap (timesMap (pairWithBase k H) Z)))
      (Prestack.Hom.points (deRhamMap (prodSnd _ Z)))
      (Prestack.Hom.points (deRhamMap (timesMap (framedRestrict k H ![(1 : Fin 2)]) Z)))
      (Prestack.Hom.points (deRhamMap (baseSection k H Z))) :=
  ClassicalPrestack.isPullback_points_deRhamMap (isPullback_timesMap_pairWithBase Z) <| by
    rw [LanglandsTheory.deRhamMap_comp_eq, LanglandsTheory.deRhamMap_comp_eq]
    exact deRhamMap_eq_of_pointsMap (isPullback_timesMap_pairWithBase Z).w

/-- The first point of a pair with the base point. -/
theorem deRhamMap_pairWithBase_first (Z : ClassicalPrestack k) :
    deRhamMap (timesMap (pairWithBase k H) Z) ≫
      deRhamMap (timesMap (framedRestrict k H ![(0 : Fin 2)]) Z) = 𝟙 _ := by
  have h : (pairWithBase k H).comp (framedRestrict k H ![(0 : Fin 2)]) = BasedFunctor.id _ :=
    have w {R : CommAlgCat.{u} k} (l : Fin 1 → LoopGroup k H R) :
        ![l 0, 1] ∘ ![(0 : Fin 2)] = l := by
      funext i
      obtain rfl := Subsingleton.elim i 0
      rfl
    based_ext <| CategoryTheory.Functor.hext
      (fun P : FramedChain k H 1 => congrArg (FramedChain.mk P.base) (w P.loop))
      fun (P Q : FramedChain k H 1) _ => FramedChain.hom_heq (w P.loop) (w Q.loop) rfl
  refine (deRhamMap_timesMap_comp _ _ Z).trans (deRhamMap_eq_of_pointsMap
    (G := BasedFunctor.id ((framedChains k H 1).prod Z).toBasedCategory)
      ((LanglandsTheory.isPullback_pointsMap_prod _ Z).hom_ext ?_ rfl))
  exact congrArg (fun F => pointsMap (prodFst (framedChains k H 1) Z) ≫ pointsMap F) h

end SatakeTheory.OneLabel

end
