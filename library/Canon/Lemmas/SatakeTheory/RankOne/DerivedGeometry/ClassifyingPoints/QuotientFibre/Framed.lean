import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.ClassifyingPoints.QuotientFibre

/-!
# Framed points in the fibre of a quotient stack

A framed point of `[F/G]` is a point of `F` with a point of `G`, moved together by `G`.  In a
fibred model of the quotient stack it gives a point of the fibre over the trivial torsor, and it
is carried to the point of `F` translated by the inverse frame, which has the identity frame.

## Main definitions and results

* `DerivedGeometry.ActedFunctor.framed`: the framed functor.
* `DerivedGeometry.framedFibreMap`: its points in the fibre.
* `DerivedGeometry.framedFibreMap_unit`: with the identity frame they are those of `F`.
* `DerivedGeometry.ActedFunctor.framePoint`: the morphism from the identity frame.
-/

universe u

open CategoryTheory Limits Simplicial Opposite
open SSet InfinityCat InfinityCat.LeftLocalization

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open SatakeTheory.RankOne _root_.DerivedGeometry

variable {k : Type u} [CommRing k] {H : Type u} [CommRing H] [HopfAlgebra k H]

namespace ActedFunctor

variable (A : ActedFunctor (affineGroupFunctor k H))

/-- The functor with a point of the group, both moved by the group. -/
def framed : ActedFunctor (affineGroupFunctor k H) where
  space :=
    { obj := fun R => A.space.obj R × (affineGroupFunctor k H).obj R
      map := fun f => TypeCat.ofHom fun x =>
        (A.space.map f x.1, (affineGroupFunctor k H).map f x.2)
      map_id := fun R => by ext x <;> simp
      map_comp := fun f g => by ext x <;> simp }
  act R :=
    { toFun := fun g x => (A.act R g x.1, g * x.2)
      map_one' := funext fun x => Prod.ext (congrFun (map_one (A.act R)) x.1) (one_mul x.2)
      map_mul' := fun g h => funext fun x =>
        Prod.ext (congrFun (map_mul (A.act R) g h) x.1) (mul_assoc g h x.2) }
  natural f g x := Prod.ext (A.natural f g x.1) (map_mul ((affineGroupFunctor k H).map f).hom g x.2)

/-- Forgetting the frame. -/
def framedFst : A.framed.Hom A where
  toNatTrans := { app := fun _ => TypeCat.ofHom Prod.fst }
  equivariant _ _ _ := rfl

/-- Forgetting the point. -/
def framedSnd : A.framed.Hom (translationAction k H) where
  toNatTrans := { app := fun _ => TypeCat.ofHom Prod.snd }
  equivariant _ _ _ := rfl

/-- The frame carries the translated point with the identity frame to the point. -/
def framePoint (t : A.QuotientPoint) (g : (affineGroupFunctor k H).obj t.base) :
    (⟨t.base, (A.act t.base g⁻¹ t.point, 1)⟩ : A.framed.QuotientPoint) ⟶
    ⟨t.base, (t.point, g)⟩ where
  base := 𝟙 t.base
  elem := g
  act_map := by
    refine Prod.ext ?_ ?_
    · change A.act t.base g (A.space.map (𝟙 t.base) (A.act t.base g⁻¹ t.point)) = t.point
      rw [Functor.map_id_apply]
      refine (congrFun (map_mul (A.act t.base) g g⁻¹) t.point).symm.trans ?_
      rw [mul_inv_cancel, map_one]
      rfl
    · change g * (affineGroupFunctor k H).map (𝟙 t.base) 1 = g
      rw [map_one, mul_one]

end ActedFunctor

variable {S W : Over (animatedAlgebras k)} (η : classifyingPoints k H ⟶ S)
  {A : ActedFunctor (affineGroupFunctor k H)}
  (η' : (ClassicalPrestack.quotient A).animatedPoints ⟶ W) (φ : W ⟶ S)
  (hfac : η'.left ≫ φ.left = nerveMap A.torsorFunctor ≫ η.left)

/-- The framed points in the fibre over the trivial torsor. -/
def framedFibreMap : (ClassicalPrestack.quotient A.framed).animatedPoints ⟶
    Over.mk (pullback.snd φ.left (sliceEnd (torsorVertex H η)) ≫
      sliceEnd (torsorVertex H η) ≫ S.hom) :=
  Over.homMk
    (pullback.lift (nerveMap (ClassicalPrestack.quotientMap A.framedFst).toFunctor ≫ η'.left)
      (nerveMap (ClassicalPrestack.quotientMap A.framedSnd).toFunctor ≫ torsorSlice H η)
      (((Category.assoc _ _ _).trans (congrArg
        (nerveMap (ClassicalPrestack.quotientMap A.framedFst).toFunctor ≫ ·) hfac)).trans
        (((Category.assoc _ _ _).trans (congrArg
          (nerveMap (ClassicalPrestack.quotientMap A.framedSnd).toFunctor ≫ ·)
          (torsorSlice_sliceEnd H η))).trans rfl).symm))
    (((pullback.lift_snd_assoc _ _ _ _).trans ((Category.assoc _ _ _).trans
      (congrArg (nerveMap (ClassicalPrestack.quotientMap A.framedSnd).toFunctor ≫ ·)
        (((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ S.hom) (torsorSlice_sliceEnd H η))).trans
        ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (Over.w η))))))).trans rfl)

/-- Framed by the identity, they are the points of the functor. -/
theorem framedFibreMap_unit (y : A.space.Elements) :
    (framedFibreMap η η' φ hfac).left.app (op ⦋0⦌) (ComposableArrows.mk₀
        (⟨y.1, (y.2, 1)⟩ : A.framed.QuotientPoint)) =
      (quotientFibreMap η η' φ hfac).left.app (op ⦋0⦌) (ComposableArrows.mk₀ y) := by
  refine SSet.yonedaEquiv.symm.injective (pullback.hom_ext ?_ ?_)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    refine (congrArg (fun f : (ClassicalPrestack.quotient A.framed).animatedPoints.left ⟶ W.left =>
      f.app (op ⦋0⦌) _) (pullback.lift_fst _ _ _)).trans (Eq.trans ?_
        (congrArg (fun f : (ClassicalPrestack.ofFunctor A.space).animatedPoints.left ⟶ W.left =>
          f.app (op ⦋0⦌) _) (pullback.lift_fst _ _ _)).symm)
    exact congrArg (η'.left.app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)
  · rw [SSet.yonedaEquiv_symm_comp, SSet.yonedaEquiv_symm_comp]
    refine congrArg SSet.yonedaEquiv.symm ?_
    refine (congrArg (fun f : (ClassicalPrestack.quotient A.framed).animatedPoints.left ⟶
      LeftLocalization.slice (torsorVertex H η) => f.app (op ⦋0⦌) _)
        (pullback.lift_snd _ _ _)).trans (Eq.trans ?_
        (congrArg (fun f : (ClassicalPrestack.ofFunctor A.space).animatedPoints.left ⟶
          LeftLocalization.slice (torsorVertex H η) => f.app (op ⦋0⦌) _)
            (pullback.lift_snd _ _ _)).symm)
    exact congrArg ((torsorSlice H η).app (op ⦋0⦌)) (ComposableArrows.ext₀ rfl)

end SatakeTheory.RankOne.DerivedGeometry
