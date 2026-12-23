/-
Equivariant maps of bundles of point actions.
-/
import Canon.Lemmas.FundamentalGroup.BasePoint
import Canon.Lemmas.StableMappingClass.Recon.Bundle.Classifying

/-!
# Equivariant maps of bundles

An equivariant map of two point actions, with a path from the base point to the image of the
other base point whose translates differ from it by loops depending only on the class, gives a
map of the total spaces and a homomorphism of the semidirect products; the classifying maps
commute with them up to homotopy.

## Main definitions

* `StableMappingClass.Recon.PointAction.Morphism P' P`: the data.
* `StableMappingClass.Recon.PointAction.Morphism.totalMap`: the map of total spaces.

## Main results

* `StableMappingClass.Recon.PointAction.Morphism.nonempty_homotopy`: naturality.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open StableMappingClass.Classifying
open FundamentalGroup (fundamentalGroupMulEquivOfPath)

noncomputable section

namespace StableMappingClass.Recon.PointAction

variable {E Q E' Q' : SSet.{0}} {G G' : Type} [Group G] [Group G'] {A : SimplicialAction E Q G}
  {A' : SimplicialAction E' Q' G'} {Y Y' : Type} [TopologicalSpace Y] [TopologicalSpace Y']
  {y₀ : Y} {y₀' : Y'}

/-- An equivariant map of point actions with a path between the base points. -/
structure Morphism (P' : PointAction A' y₀') (P : PointAction A y₀) where
  /-- The map of the simplicial sets acted on. -/
  onBase : E' ⟶ E
  /-- The map of the acting groups, one degree at a time. -/
  onSym : ∀ d, A'.sym.obj d → A.sym.obj d
  onBase_act : ∀ d a x, onBase.app d (A'.act d a x) = A.act d (onSym d a) (onBase.app d x)
  /-- The map of the spaces. -/
  map : C(Y', Y)
  map_move : ∀ d a s y, map (P'.move d a (s, y)) = P.move d (onSym d a) (s, map y)
  /-- The path between the base points. -/
  path : Path y₀ (map y₀')
  /-- The loop by which the translates of the path differ from it. -/
  twist : G' → FundamentalGroup Y y₀
  path_moved : ∀ d a s,
    ((Path.Homotopic.Quotient.mk path).map (P.moveAt d (onSym d a) s)).cast
        (P.move_base d (onSym d a) s).symm
        ((congrArg map (P'.move_base d a s)).symm.trans (map_move d a s y₀')) =
      (FundamentalGroup.toPath (twist (A'.component d a))).trans (Path.Homotopic.Quotient.mk path)
  /-- The map of the groups. -/
  hom : P'.bundleGroup →* P.bundleGroup
  hom_inl : ∀ w, hom (SemidirectProduct.inl w) = SemidirectProduct.inl
    (fundamentalGroupMulEquivOfPath path.symm (FundamentalGroup.map map y₀' w))
  hom_inr : ∀ d a, hom (SemidirectProduct.inr (A'.component d a)) =
    ⟨twist (A'.component d a), A.component d (onSym d a)⟩

namespace Morphism

variable {P' : PointAction A' y₀'} {P : PointAction A y₀} (M : Morphism P' P)
  {d d' : SimplexCategoryᵒᵖ}

/-- The map of the pairs. -/
def pairMap (d : SimplexCategoryᵒᵖ) (z : E'.obj d × C(Simp d, Y')) : E.obj d × C(Simp d, Y) :=
  (M.onBase.app d z.1, M.map.comp z.2)

/-- The map of the total spaces. -/
def totalMap : P'.total ⟶ P.total where
  app d := ↾(Quotient.map (M.pairMap d) fun z w ⟨a, h₁, h₂⟩ =>
    ⟨M.onSym d a, (M.onBase_act d a z.1).symm.trans (congrArg (M.onBase.app d) h₁),
      ContinuousMap.ext fun s => (M.map_move d a s (z.2 s)).symm.trans
        (congrArg M.map (DFunLike.congr_fun h₂ s))⟩)
  naturality d d' θ := by
    ext z
    induction z using Quotient.inductionOn with
    | h z =>
      exact congrArg (fun e => P.orbit e ((M.map.comp z.2).comp (simpMap θ)))
        (NatTrans.naturality_apply M.onBase θ z.1)

/-- The map of lifted simplices. -/
def liftMap (L : LiftedSimplex y₀' d) : LiftedSimplex y₀ d where
  toFun s := ⟨M.map (L.point s),
    (Path.Homotopic.Quotient.mk M.path).trans ((L.cls s).map M.map)⟩
  continuous_point := M.map.continuous.comp L.point.continuous
  compat s t := by
    show (Path.Homotopic.Quotient.mk M.path).trans ((L.cls t).map M.map) =
      ((Path.Homotopic.Quotient.mk M.path).trans ((L.cls s).map M.map)).trans
        ((segClass s t).map (M.map.comp L.point))
    refine Eq.trans ?_ (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
    refine congrArg _ ((congrArg (fun q => Path.Homotopic.Quotient.map q M.map)
      (L.compat s t)).trans ?_)
    show _ = ((L.toFun s).2.map M.map).trans _
    generalize (L.toFun s).2 = τ
    generalize segClass s t = p
    induction τ, p using Path.Homotopic.Quotient.ind₂ with
    | mk τ p => exact congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ M.map.continuous)

/-- The map turns the action of a loop into that of its image. -/
theorem liftMap_deck (w : FundamentalGroup Y' y₀') (L : LiftedSimplex y₀' d) :
    M.liftMap (PathCover.deck w L) = PathCover.deck
      (fundamentalGroupMulEquivOfPath M.path.symm (FundamentalGroup.map M.map y₀' w))
      (M.liftMap L) :=
  LiftedSimplex.ext (funext fun s => Sigma.ext rfl (heq_of_eq (by
    show (Path.Homotopic.Quotient.mk M.path).trans
        ((Path.Homotopic.Quotient.trans (w⁻¹ : FundamentalGroup Y' y₀') (L.cls s)).map M.map) =
      Path.Homotopic.Quotient.trans
        ((fundamentalGroupMulEquivOfPath M.path.symm (FundamentalGroup.map M.map y₀' w))⁻¹ :
          FundamentalGroup Y y₀)
        ((Path.Homotopic.Quotient.mk M.path).trans ((L.cls s).map M.map))
    rw [← map_inv, ← map_inv, FundamentalGroup.fundamentalGroupMulEquivOfPath_apply, Path.symm_symm]
    generalize (w⁻¹ : FundamentalGroup Y' y₀') = δ
    generalize L.cls s = τ
    induction δ, τ using Path.Homotopic.Quotient.ind₂ with
    | mk δ τ =>
      show _ = ((Path.Homotopic.Quotient.mk M.path).trans ((Path.Homotopic.Quotient.mk
        (δ.map M.map.continuous)).trans (Path.Homotopic.Quotient.mk M.path.symm))).trans
          ((Path.Homotopic.Quotient.mk M.path).trans
            (Path.Homotopic.Quotient.mk (τ.map M.map.continuous)))
      rw [Path.Homotopic.Quotient.trans_assoc, Path.Homotopic.Quotient.trans_assoc,
        ← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk M.path.symm),
        Path.Homotopic.Quotient.mk_symm, Path.Homotopic.Quotient.symm_trans,
        Path.Homotopic.Quotient.refl_trans]
      exact congrArg ((Path.Homotopic.Quotient.mk M.path).trans ·)
        (congrArg Path.Homotopic.Quotient.mk (Path.map_trans _ _ M.map.continuous)))))

/-- Moving the image is moving, then the loop. -/
theorem moveLift_liftMap (a : A'.sym.obj d) (L : LiftedSimplex y₀' d) :
    M.liftMap (P'.moveLift d a L) = PathCover.deck (M.twist (A'.component d a))
      (P.moveLift d (M.onSym d a) (M.liftMap L)) := by
  refine LiftedSimplex.ext (funext fun s => ?_)
  refine Sigma.ext (M.map_move d a s (L.point s)) ?_
  have hp := M.path_moved d a s
  show HEq ((Path.Homotopic.Quotient.mk M.path).trans
      ((((L.cls s).map (P'.moveAt d a s)).cast (P'.move_base d a s).symm rfl).map M.map))
    (Path.Homotopic.Quotient.trans ((M.twist (A'.component d a))⁻¹ : FundamentalGroup Y y₀)
      ((((Path.Homotopic.Quotient.mk M.path).trans ((L.cls s).map M.map)).map
        (P.moveAt d (M.onSym d a) s)).cast (P.move_base d _ s).symm rfl))
  generalize L.cls s = τ
  induction τ using Path.Homotopic.Quotient.ind with
  | mk τ =>
    let e := M.map_move d a s (L.point s)
    let c := M.twist (A'.component d a)
    refine (Path.Homotopic.Quotient.cast_heq rfl e.symm).symm.trans (heq_of_eq ?_)
    -- move the path, which is the loop followed by it, then the moved class
    have hsplit : (((Path.Homotopic.Quotient.mk M.path).trans
        ((Path.Homotopic.Quotient.mk τ).map M.map)).map (P.moveAt d (M.onSym d a) s)).cast
          (P.move_base d _ s).symm rfl =
        (((Path.Homotopic.Quotient.mk M.path).map (P.moveAt d (M.onSym d a) s)).cast
          (P.move_base d (M.onSym d a) s).symm
          ((congrArg M.map (P'.move_base d a s)).symm.trans (M.map_move d a s y₀'))).trans
          (((((Path.Homotopic.Quotient.mk τ).map (P'.moveAt d a s)).cast
            (P'.move_base d a s).symm rfl).map M.map).cast rfl e.symm) := by
      refine congrArg Path.Homotopic.Quotient.mk ((congrArg
        (fun r : Path _ (P.moveAt d (M.onSym d a) s (M.map _)) =>
          r.cast (P.move_base d (M.onSym d a) s).symm rfl)
        (Path.map_trans M.path (τ.map M.map.continuous)
          (P.moveAt d (M.onSym d a) s).continuous)).trans
        ((Path.cast_trans _ _ _ _ _).trans (congrArg₂ Path.trans rfl
          (Path.ext (funext fun u => (M.map_move d a s (τ u)).symm)))))
    rw [hsplit, hp]
    generalize ((((Path.Homotopic.Quotient.mk τ).map (P'.moveAt d a s)).cast
      (P'.move_base d a s).symm rfl).map M.map) = X
    have hc : ∀ (q : Path.Homotopic.Quotient y₀ (P.move d (M.onSym d a) (s, M.map (L.point s)))),
        Path.Homotopic.Quotient.trans (c⁻¹ : FundamentalGroup Y y₀)
          ((FundamentalGroup.toPath c).trans q) = q := fun q =>
      ((Path.Homotopic.Quotient.trans_assoc _ _ _).symm.trans (congrArg (·.trans q)
        (Path.Homotopic.Quotient.symm_trans _))).trans (Path.Homotopic.Quotient.refl_trans q)
    refine Eq.trans ?_ (((congrArg (Path.Homotopic.Quotient.trans (c⁻¹ : FundamentalGroup Y y₀))
      (Path.Homotopic.Quotient.trans_assoc _ _ _)).trans (hc _)).symm)
    induction X using Path.Homotopic.Quotient.ind with
    | mk X => exact congrArg Path.Homotopic.Quotient.mk (Path.cast_trans _ _ _ rfl _)

variable [PathConnectedSpace Y] [PathConnectedSpace Y']

/-- **Naturality of the classifying maps.** -/
theorem nonempty_homotopy {f' : P'.total ⟶ barSSet P'.bundleGroup}
    (hf' : P'.lifted.freeQuotient.IsClassifying f') {f : P.total ⟶ barSSet P.bundleGroup}
    (hf : P.lifted.freeQuotient.IsClassifying f) :
    Nonempty (SSet.Homotopy (f' ≫ barMap M.hom) (M.totalMap ≫ f)) := by
  let u : E' ⊗ PathCover y₀' ⟶ E ⊗ PathCover y₀ :=
    { app := fun d => ↾fun z : E'.obj d × LiftedSimplex y₀' d =>
        (M.onBase.app d z.1, M.liftMap z.2)
      naturality := fun d d' θ => by
        refine ConcreteCategory.hom_ext _ _ fun (z : E'.obj d × LiftedSimplex y₀' d) => ?_
        show ((M.onBase.app d' (E'.map θ z.1), M.liftMap (z.2.comp θ)) :
            E.obj d' × LiftedSimplex y₀ d') = (E.map θ (M.onBase.app d z.1), (M.liftMap z.2).comp θ)
        exact Prod.ext (NatTrans.naturality_apply M.onBase θ z.1) (LiftedSimplex.ext rfl) }
  refine P'.lifted.nonempty_homotopy_natural P.lifted M.hom
    (fun d v => (⟨fundamentalGroupMulEquivOfPath M.path.symm
        (FundamentalGroup.map M.map y₀' v.left) *
      M.twist (A'.component d v.right), M.onSym d v.right⟩ : P.liftedSym d))
    (fun d v => ?_) u M.totalMap ?_ (fun d v z => Prod.ext (M.onBase_act d v.right z.1) ?_) hf' hf
  · show _ = M.hom (SemidirectProduct.map (MonoidHom.id _) (A'.component d) (fun _ => rfl) v)
    rw [← SemidirectProduct.inl_left_mul_inr_right
      (SemidirectProduct.map (MonoidHom.id _) (A'.component d) (fun _ => rfl) v), map_mul]
    erw [M.hom_inl, M.hom_inr]
    refine SemidirectProduct.ext ?_ ?_
    · show _ = _ * P.hom 1 _
      rw [map_one]
      rfl
    · exact (one_mul _).symm
  · ext d z
    rfl
  · show M.liftMap (PathCover.deck v.left (P'.moveLift d v.right z.2)) = PathCover.deck
      (_ * M.twist (A'.component d v.right)) (P.moveLift d (M.onSym d v.right) (M.liftMap z.2))
    exact (M.liftMap_deck _ _).trans ((congrArg (PathCover.deck _)
      (M.moveLift_liftMap _ _)).trans (PathCover.deck_mul _ _ _).symm)

end Morphism

end StableMappingClass.Recon.PointAction
