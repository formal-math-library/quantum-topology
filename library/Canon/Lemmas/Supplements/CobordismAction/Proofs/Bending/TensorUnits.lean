import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.PictureTheories
import Canon.Lemmas.Supplements.CobordismAction.Proofs.Bending.TensorCube
import Canon.Lemmas.Supplements.CobordismAction.Proofs.HalfTurn
import Canon.TangleGeneral.Values.Proofs.Classes

/-!
# Coevaluations in the cube

With an edge in the second direction and a chain in the last one, the cube of a target is the plane
of its tensor factors and morphisms.  So in the cube, too, theories of framed bordisms take the left
arcs of the annulus, with the two sides at their end, to a coevaluation, and each side to something
invertible.

## Main definitions

* `Supplements.tensorToCube q C`: the plane of tensor factors and morphisms in the cube.

## Main results

* `Supplements.isUnitSquare_tensorCube`
* `Supplements.isIso_tensorCube`
-/

open CategoryTheory Simplicial Opposite HigherBord HigherFusion HigherCat.Bridge
open HigherCat (SegalGamma NUpleSimplicialSpace IsSymmetricMonoidalComplete HasDuals HoArrow
  sliceFunctor cellIndexFunctor cutIndex)
open CobordismLow.DimensionTwo.DualPart (cellIndex IsUnitSquare)
open CobordismLow.Local (Diagram model)
open CobordismGeneral.Values (consIndex)
open CobordismSingularities (tensorPlane)
open Canon (mapSpace)

noncomputable section

namespace Supplements

section Reindex

variable {l n : ℕ} {k k' : Fin 3 → ℕ} {g : ∀ i, Fin (k i + 1) →o Fin (roundLength n i + 1)}
  {g' : ∀ i, Fin (k' i + 1) →o Fin (roundLength n i + 1)} (e : ∀ i, Fin (k' i + 1) →o Fin (k i + 1))

/-- The framed plane at fewer cuts. -/
theorem roundPlane_reindex (hg : IsRoundSelection g) (hg' : IsRoundSelection g')
    (h : (fun i => (g i).comp (e i)) = g') :
    (roundPlane l hg).reindex e = roundPlane l hg' := by
  subst h
  exact (congrArg (fun p : FramedTuple 1 k l => p.reindex e)
    (framed_slabTuple_eq_roundPlane hg).symm).trans ((framed_slabTuple_reindex _ _ _ e).trans
      (framed_slabTuple_eq_roundPlane hg'))

/-- The two sides of the annulus at fewer cuts. -/
theorem roundHalves_reindex (hg : IsInnerSelection g) (hg' : IsInnerSelection g')
    (h : (fun i => (g i).comp (e i)) = g') :
    (roundHalves l hg).reindex e = roundHalves l hg' := by
  subst h
  exact framed_slabTuple_reindex _ _ _ e

end Reindex

variable (q : SimplexCategory)

/-- The entries in the cube over two indices, with an edge in the second direction. -/
abbrev cubeLevel (K : Fin 2 → SimplexCategory) : Fin 3 → SimplexCategory :=
  (cubeEntries q).obj ((consIndex ⦋1⦌ 2).obj K)

/-- The index with the first direction free, as entries of the cube. -/
def sliceToCube (n a : SimplexCategory) : cubeLevel q ((cellIndexFunctor 1 2).obj (n, a)) ⟶
    (sliceFunctor 0 ![⦋0⦌, ⦋1⦌, q]).obj a := fun i => match i with
  | 0 => 𝟙 a
  | 1 => 𝟙 ⦋1⦌
  | 2 => 𝟙 q

/-- The plane of tensor factors and morphisms in the cube of a diagram. -/
def tensorPlaneToCube (M : Diagram 3) : (tensorPlane ![⦋0⦌, ⦋1⦌, q]).obj (Functor.curry.obj M) ⟶
    NUpleSimplicialSpace.cells 1 ((consIndex ⦋1⦌ 2).op ⋙ tensorCube q ⋙ M) where
  app n :=
    { app := fun a => M.map
        (X := (SegalGamma.ofSimplex.obj n, op ((sliceFunctor 0 ![⦋0⦌, ⦋1⦌, q]).obj a.unop)))
        (Y := (tensorCube q).obj
          (op ((consIndex ⦋1⦌ 2).obj ((cellIndexFunctor 1 2).obj (n.unop, a.unop)))))
        (𝟙 _, (sliceToCube q n.unop a.unop).op)
      naturality := fun a a' f => by
        change M.map _ ≫ M.map _ = M.map _ ≫ M.map _
        rw [← M.map_comp, ← M.map_comp]
        refine congrArg M.map (Prod.ext (congrArg (𝟙 _ ≫ ·) (SegalGamma.ofSimplex.map_id n).symm)
          (Quiver.Hom.unop_inj (funext fun i => ?_)))
        match i with
        | 0 => exact (Category.id_comp f.unop).trans (Category.comp_id f.unop).symm
        | 1 => rfl
        | 2 => rfl }
  naturality n n' f := by
    refine NatTrans.ext (funext fun a => ?_)
    change M.map _ ≫ M.map _ = M.map _ ≫ M.map _
    rw [← M.map_comp, ← M.map_comp]
    refine congrArg M.map (Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (Quiver.Hom.unop_inj (funext fun i => ?_)))
    match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

/-- The plane of tensor factors and morphisms of a target in its cube. -/
def tensorToCube (C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3) :
    (tensorPlane ![⦋0⦌, ⦋1⦌, q]).obj (Functor.curry.obj (model C)) ⟶
      NUpleSimplicialSpace.cells 1 ((consIndex ⦋1⦌ 2).op ⋙ cubeTarget C q) :=
  tensorPlaneToCube q (model C) ≫
    cellsMap 1 (Functor.whiskerLeft (consIndex ⦋1⦌ 2).op (cubeTargetUnit C q))

variable {q} {C : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}

/-- The values of a theory in the cube. -/
theorem tensorToCube_app {n a : SimplexCategory} {T : SegalGamma ⥤ NUpleSimplicialSpace.{0} 3}
    (f : T ⟶ Functor.curry.obj (model C)) (x : ((T.obj (SegalGamma.ofSimplex.obj (op n))).obj
      (op ((sliceFunctor 0 ![⦋0⦌, ⦋1⦌, q]).obj a))) _⦋0⦌) :
    (((tensorToCube q C).app (op n)).app (op a)).app (op ⦋0⦌) (((f.app _).app _).app (op ⦋0⦌) x) =
      ((cubeTargetUnit C q).app (op ((consIndex ⦋1⦌ 2).obj
        ((cellIndexFunctor 1 2).obj (n, a))))).app (op ⦋0⦌)
          (((f.app (SegalGamma.ofSimplex.obj (op n))).app (op (cubeLevel q _))).app (op ⦋0⦌)
            (((T.obj (SegalGamma.ofSimplex.obj (op n))).map (sliceToCube q n a).op).app (op ⦋0⦌)
              x)) :=
  congrArg (((cubeTargetUnit C q).app _).app (op ⦋0⦌)) (congrArg (fun g => g.app (op ⦋0⦌) x)
    ((f.app (SegalGamma.ofSimplex.obj (op n))).naturality (sliceToCube q n a).op)).symm

section Round

variable {n : ℕ}

/-- The selected intervals, for the index with the first direction free. -/
def sliceSelection {m a : SimplexCategory}
    (g : ∀ i, Fin ((cubeLevel q ((cellIndexFunctor 1 2).obj (m, a)) i).len + 1) →o
      Fin (roundLength n i + 1)) : ∀ i, Fin (((sliceFunctor 0 ![⦋0⦌, ⦋1⦌, q]).obj a i).len + 1) →o
        Fin (roundLength n i + 1) := fun i => match i with
  | 0 => g 0
  | 1 => g 1
  | 2 => g 2

/-- They are the given ones in the cube. -/
theorem sliceSelection_comp {m a : SimplexCategory}
    (g : ∀ i, Fin ((cubeLevel q ((cellIndexFunctor 1 2).obj (m, a)) i).len + 1) →o
      Fin (roundLength n i + 1)) :
    (fun i => (sliceSelection g i).comp (sliceToCube q m a i).toOrderHom) = g :=
  funext fun i => match i with
    | 0 => rfl
    | 1 => rfl
    | 2 => rfl

variable {J : PictureCell} {g : ∀ i, Fin ((cubeLevel q (cellIndex 1 1) i).len + 1) →o
    Fin (roundLength n i + 1)}
  {g' : ∀ i, Fin ((cubeLevel q (cellIndex 2 0) i).len + 1) →o Fin (roundLength n i + 1)}

/-- **In the cube the half turn is a coevaluation.** -/
theorem isUnitSquare_tensorCube (hC : IsSymmetricMonoidalComplete C) (hD : HasDuals C)
    (z : (mapSpace (Functor.uncurry.obj (baseBord.obj J)) (model C)) _⦋0⦌)
    (hr : IsRoundSelection g) (hr' : IsInnerSelection g') (hg : g 1 0 ≠ (0 : Fin 3))
    (h₀ : ∀ j, (g 0 j : ℕ) = j) (h₀' : (g' 0 0 : ℕ) = 1) (h₁ : g' 1 = g 1) (h₂ : g' 2 = g 2) :
    IsUnitSquare (isPlane_cubeTarget q hC ⦋1⦌).isSegalSpace_row
      (isPlane_cubeTarget q hC ⦋1⦌).isSegalSpace_column
      (((cubeTargetUnit C q).app (op ((consIndex ⦋1⦌ 2).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (pointValue z ((((constantFamily J).app (1 : ℕ)).app
          (op (cubeLevel q (cellIndex 1 1)))).app (op ⦋0⦌) (roundPlane 0 hr))))
      (((cubeTargetUnit C q).app (op ((consIndex ⦋1⦌ 2).obj (cellIndex 2 0)))).app (op ⦋0⦌)
        (pointValue z ((((constantFamily J).app (2 : ℕ)).app
          (op (cubeLevel q (cellIndex 2 0)))).app (op ⦋0⦌) (roundHalves 0 hr')))) := by
  obtain ⟨f, hf⟩ := exists_theory_pointValue_eq z
  refine (congrArg₂ (IsUnitSquare _ _) ((tensorToCube_app f (roundPlane 0 _)).trans
    (congrArg _ ((congrArg _ ?_).trans (hf _ _ _)))) ((tensorToCube_app f (roundHalves 0 _)).trans
      (congrArg _ ((congrArg _ ?_).trans (hf _ _ _))))).mp
        ((isUnitSquare_roundPlane (κ := ![⦋0⦌, ⦋1⦌, q]) hC hD f (g := sliceSelection (m := ⦋1⦌) g)
          (g' := sliceSelection (m := ⦋2⦌) g') hr hr' hg h₀ h₀' h₁ h₂).map (tensorToCube q C)
            (isPlane_cubeTarget q hC ⦋1⦌).isSegalSpace_row
              (isPlane_cubeTarget q hC ⦋1⦌).isSegalSpace_column)
  · exact roundPlane_reindex _ _ hr (sliceSelection_comp g)
  · exact roundHalves_reindex _ _ hr' (sliceSelection_comp g')

/-- **In the cube the sides of the annulus are invertible.** -/
theorem isIso_tensorCube (hC : IsSymmetricMonoidalComplete C)
    (z : (mapSpace (Functor.uncurry.obj (baseBord.obj J)) (model C)) _⦋0⦌)
    (hg : IsInnerSelection g) (θ : ⦋1⦌ ⟶ ⦋2⦌) :
    (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1
      ((consIndex ⦋1⦌ 2).op ⋙ cubeTarget C q)) _⦋1⦌)
      (((cubeTargetUnit C q).app (op ((consIndex ⦋1⦌ 2).obj (cellIndex 1 1)))).app (op ⦋0⦌)
        (pointValue z ((((constantFamily J).app (1 : ℕ)).app
          (op (cubeLevel q (cellIndex 1 1)))).app (op ⦋0⦌)
            ((roundHalves 0 hg).gamma (cutIndex θ.toOrderHom)))))).IsIso := by
  obtain ⟨f, hf⟩ := exists_theory_pointValue_eq z
  have key := (((isIdle_roundHalves (κ := ![⦋0⦌, ⦋1⦌, q]) (g := sliceSelection (m := ⦋1⦌) g)
    hg).map ((bordPlane ![⦋0⦌, ⦋1⦌, q]).map θ.op)).map
      (((tensorPlane ![⦋0⦌, ⦋1⦌, q]).map f).app (op ⦋1⦌))).map ((tensorToCube q C).app (op ⦋1⦌))
  refine (congrArg (fun x => (HoArrow.ofEdge (X := (NUpleSimplicialSpace.cells 1
    ((consIndex ⦋1⦌ 2).op ⋙ cubeTarget C q)) _⦋1⦌) x).IsIso)
      ((tensorToCube_app f ((roundHalves 0 _).gamma _)).trans
        (congrArg _ ((congrArg _ ?_).trans (hf _ _ _))))).mp
          (key.isIso ((isPlane_cubeTarget q hC ⦋1⦌).isSegalSpace_row (op ⦋1⦌)))
  refine (StableStrTuple.gamma_reindex _ _ _).symm.trans ?_
  exact congrArg (fun p : FramedTuple 2 _ 0 => p.gamma (cutIndex θ.toOrderHom))
    (roundHalves_reindex (g := sliceSelection (m := ⦋1⦌) g) _ hg hg (sliceSelection_comp g))

end Round

end Supplements
