import Canon.Lemmas.HigherCat.ArrowOfVertex
import Canon.Lemmas.HigherFusion.Condensation.ShapeObjects

/-!
# The condensation in the presentation

A map out of a suspension gives arrows between the images of the two objects.  So the triangle of
the presentation of the walking condensation and, by recursion, the presentation glued along its
long side form a condensation of `X` onto `Y`.

## Main results

* `HigherFusion.ShapeCondensation.suspensionArrows`: the arrows given by a map out of a
  suspension.
* `HigherFusion.ShapeCondensation.objMap_compComposite_triangleWitness`: the composite of a
  triangle is its long side.
-/

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
open HigherCat HigherCat.NUpleSimplicialSpace

namespace HigherFusion.ShapeCondensation

variable {n : ℕ} {X : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map to a level `0` followed by a vertex is the constant map in the first entry. -/
theorem toZero_comp_firstVertex {a : SimplexCategory} (v : Fin (a.len + 1)) :
    toZero (firstIndex n ⦋0⦌) ≫ firstVertex n v =
      firstHom n (SimplexCategory.const ⦋0⦌ a v) := by
  funext i
  induction i using Fin.cases with
  | zero => exact SimplexCategory.Hom.ext _ _ (OrderHom.ext _ _ (funext fun _ => rfl))
  | succ j => exact Subsingleton.elim (α := ⦋0⦌ ⟶ ⦋0⦌) _ _

/-- A vertex of a point of a level `(a, 0, …, 0)`, as a point of the level `(0, 0, …, 0)`. -/
theorem point_comp_vertex {a : SimplexCategory} (v : Fin (a.len + 1))
    (σ : (X.obj (op (firstIndex n a))) _⦋0⦌) {x : X.Obj}
    (h : (X.map (firstVertex n v).op).app (op ⦋0⦌) σ = x) :
    (SSet.yonedaEquiv.symm σ : Δ[0] ⟶ (X.curry.obj (op a)).obj (op (zeroIndex n))) ≫
        (X.curry.map (SimplexCategory.const ⦋0⦌ a v).op).app (op (zeroIndex n)) =
      (X.objPoint x).app (op (zeroIndex n)) := by
  refine (SSet.yonedaEquiv_symm_comp _ _).trans ?_
  refine (SSet.yonedaEquiv_symm_zero _).trans (congrArg SSet.const ?_)
  change (X.map (firstHom n (SimplexCategory.const ⦋0⦌ a v)).op).app (op ⦋0⦌) σ =
    (X.map (toZero (firstIndex n ⦋0⦌)).op).app (op ⦋0⦌) x
  rw [← toZero_comp_firstVertex, op_comp, X.map_comp, ← h]
  rfl

/-- The ends of a point of the level `(1, 0, …, 0)`. -/
theorem point_comp_ends {x y : X.Obj} (σ : (X.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌)
    (h₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ = x)
    (h₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ = y) :
    (SSet.yonedaEquiv.symm σ : Δ[0] ⟶ (X.curry _⦋1⦌).obj (op (zeroIndex n))) ≫
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op)).app (op (zeroIndex n)) =
      𝟙 Δ[0] ≫ (lift (X.objPoint x) (X.objPoint y)).app (op (zeroIndex n)) :=
  CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (point_comp_vertex (a := ⦋1⦌) 0 σ h₀))
    ((Category.assoc _ _ _).trans (point_comp_vertex (a := ⦋1⦌) 1 σ h₁))

/-- A vertex of a face of a triangle. -/
theorem map_firstVertex_face (τ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌) {x : X.Obj} (i : Fin 3)
    (v : Fin 2) {w : Fin 3} (hw : i.succAbove v = w)
    (h : (X.map (firstVertex n (a := ⦋2⦌) w).op).app (op ⦋0⦌) τ = x) :
    (X.map (firstVertex n (a := ⦋1⦌) v).op).app (op ⦋0⦌)
      ((X.map (firstHom n (SimplexCategory.δ i)).op).app (op ⦋0⦌) τ) = x := by
  refine Eq.trans ?_ h
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) τ = _
  rw [← X.map_comp, ← op_comp, firstVertex_comp_firstHom, ← hw]
  rfl

/-- The three vertices of a point of the level `(2, 0, …, 0)`. -/
theorem point_comp_vertices {x y z : X.Obj} (τ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌)
    (h₀ : (X.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ = x)
    (h₁ : (X.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) τ = y)
    (h₂ : (X.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) τ = z) :
    (SSet.yonedaEquiv.symm τ : Δ[0] ⟶ (X.curry _⦋2⦌).obj (op (zeroIndex n))) ≫
        (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op)
          (lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op)
            (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op))).app (op (zeroIndex n)) =
      𝟙 Δ[0] ≫ (lift (X.objPoint x) (lift (X.objPoint y) (X.objPoint z))).app
        (op (zeroIndex n)) :=
  CartesianMonoidalCategory.hom_ext _ _
    ((Category.assoc _ _ _).trans (point_comp_vertex (a := ⦋2⦌) 0 τ h₀))
    (CartesianMonoidalCategory.hom_ext _ _
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (point_comp_vertex (a := ⦋2⦌) 1 τ h₁)))
      ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
        (point_comp_vertex (a := ⦋2⦌) 2 τ h₂))))

/-- A triangle with vertices `x`, `y`, `z` as a composition witness with constant paths. -/
noncomputable def triangleWitness {x y z : X.Obj} (τ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌)
    (h₀ : (X.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ = x)
    (h₁ : (X.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) τ = y)
    (h₂ : (X.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) τ = z) :
    (X.compSpace x y z).Obj :=
  SSet.yonedaEquiv (hoPullback.lift (point_comp_vertices τ h₀ h₁ h₂))

/-- The composite of the witness of a triangle is the long side. -/
theorem objMap_compComposite_triangleWitness {x y z : X.Obj}
    (τ : (X.obj (op (firstIndex n ⦋2⦌))) _⦋0⦌)
    (h₀ : (X.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ = x)
    (h₁ : (X.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) τ = y)
    (h₂ : (X.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) τ = z) :
    objMap (X.compComposite x y z) (triangleWitness τ h₀ h₁ h₂) =
      arrowOfVertex ((X.map (firstHom n (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) τ)
        (point_comp_ends _ (map_firstVertex_face τ 1 0 rfl h₀)
          (map_firstVertex_face τ 1 1 rfl h₂)) := by
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [compComposite, hoPullbackFunctor.map]
  erw [hoPullback.lift_map]
  exact hoPullback.lift_congr _ (SSet.yonedaEquiv_symm_comp _ _) (Category.comp_id _)

/-- The identity arrow of an object is its degenerate point with constant paths. -/
theorem idHom_eq_arrowOfVertex (x : X.Obj)
    (h₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌)
      ((X.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) x) = x)
    (h₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌)
      ((X.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) x) = x) :
    X.idHom x = arrowOfVertex ((X.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌) x)
      (point_comp_ends _ h₀ h₁) := by
  refine congrArg SSet.yonedaEquiv (hoPullback.lift_congr _ ?_ rfl)
  refine (SSet.const_comp _ _).trans
    (((congrArg SSet.const ?_)).trans (SSet.yonedaEquiv_symm_zero _).symm)
  change (X.map _ ≫ X.map _).app (op ⦋0⦌) x = _
  rw [← X.map_comp]
  exact congrArg (fun φ => (X.map φ).app (op ⦋0⦌) x) (Quiver.Hom.unop_inj (hom_zeroIndex_ext _ _))

variable {P : NUpleSimplicialSpace.{u} n}

/-- A map out of a suspension carries the arrows from `0` to `1` to points over the images of the
two objects. -/
theorem suspensionEdge_comp_ends (g : suspension.obj P ⟶ X) {x y : X.Obj}
    (h₀ : objMap g (suspensionPt P 0) = x) (h₁ : objMap g (suspensionPt P 1) = y) :
    (suspensionEdge P ≫ (curryMap g).app (op ⦋1⦌)) ≫
        lift (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 0).op)
          (X.curry.map (SimplexCategory.const ⦋0⦌ ⦋1⦌ 1).op) =
      toTerminal P ≫ lift (X.objPoint x) (X.objPoint y) := by
  have w := congrArg (· ≫ ((curryMap g).app (op ⦋0⦌) ⊗ₘ (curryMap g).app (op ⦋0⦌)))
    (suspensionEdge_ends P)
  simp only [Category.assoc, lift_map, objPoint_comp_curryMap, h₀, h₁] at w
  refine Eq.trans ?_ w
  rw [Category.assoc]
  congr 1
  ext : 1 <;> simp

/-- The arrows between the images of the two objects that a map out of a suspension gives. -/
noncomputable def suspensionArrows (g : suspension.obj P ⟶ X) {x y : X.Obj}
    (h₀ : objMap g (suspensionPt P 0) = x) (h₁ : objMap g (suspensionPt P 1) = y) :
    P ⟶ X.homSpace x y :=
  hoPullbackFunctor.lift (suspensionEdge_comp_ends g h₀ h₁)

/-- The arrow given for an object of `P` is the image of its suspended point. -/
theorem objMap_suspensionArrows (g : suspension.obj P ⟶ X) {x y : X.Obj}
    (h₀ : objMap g (suspensionPt P 0) = x) (h₁ : objMap g (suspensionPt P 1) = y) (p : P.Obj)
    (σ : (X.obj (op (firstIndex n ⦋1⦌))) _⦋0⦌)
    (hσ : (g.app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌) (suspendedPoint p) = σ)
    (e₀ : (X.map (firstVertex n (a := ⦋1⦌) 0).op).app (op ⦋0⦌) σ = x)
    (e₁ : (X.map (firstVertex n (a := ⦋1⦌) 1).op).app (op ⦋0⦌) σ = y) :
    objMap (suspensionArrows g h₀ h₁) p = arrowOfVertex σ (point_comp_ends σ e₀ e₁) := by
  refine (congrArg (((suspensionArrows g h₀ h₁).app (op (zeroIndex n))).app (op ⦋0⦌))
    (SSet.yonedaEquiv.apply_symm_apply p).symm).trans ?_
  refine (SSet.yonedaEquiv_comp _ _).symm.trans (congrArg SSet.yonedaEquiv ?_)
  dsimp only [suspensionArrows, hoPullbackFunctor.lift]
  erw [hoPullback.comp_lift]
  refine hoPullback.lift_congr _ ?_ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  refine (SSet.yonedaEquiv_symm_comp _ _).trans (congrArg SSet.yonedaEquiv.symm ?_)
  exact hσ

/-- A map out of the presentation gives a map from the presentation one level down to the arrows
from the image `y` of `Y` to itself, with `X` at the long side of the triangle and `Y` at the
identity arrow. -/
theorem exists_shapeArrows {C : NUpleSimplicialSpace.{u} (n + 1)}
    (φ : condensationPresentation.{u} (n + 1) ⟶ C) :
    ∃ (t : (C.compSpace (objMap φ (condensationPresentationY (n + 1)))
        (objMap φ (condensationPresentationX (n + 1))) (objMap φ (condensationPresentationY (n +
            1)))).Obj)
      (Φ : condensationPresentation.{u} n ⟶
        C.homSpace (objMap φ (condensationPresentationY (n + 1))) (objMap φ
            (condensationPresentationY (n + 1)))),
      objMap Φ (condensationPresentationX n) = objMap (C.compComposite _ _ _) t ∧
        objMap Φ (condensationPresentationY n) = C.idHom (objMap φ (condensationPresentationY (n +
            1))) ∧
        arrowVertex (objMap Φ (condensationPresentationX n)) = (φ.app (op (firstIndex n ⦋1⦌))).app
            (op ⦋0⦌)
          (((condensationPresentation.{u} (n + 1)).map (firstHom n (SimplexCategory.δ (1 : Fin
              3))).op).app
            (op ⦋0⦌) (Condensation.shapeTriangle n)) := by
  let τ := (φ.app (op (firstIndex n ⦋2⦌))).app (op ⦋0⦌) (Condensation.shapeTriangle n)
  have nat : ∀ {a b : Fin (n + 1) → SimplexCategory} (f : a ⟶ b)
      (x : ((condensationPresentation.{u} (n + 1)).obj (op b)) _⦋0⦌),
      (C.map f.op).app (op ⦋0⦌) ((φ.app (op b)).app (op ⦋0⦌) x) =
        (φ.app (op a)).app (op ⦋0⦌) (((condensationPresentation.{u} (n + 1)).map f.op).app (op ⦋0⦌)
            x) :=
    fun f x => (congrArg (fun t => t.app (op ⦋0⦌) x) (φ.naturality f.op)).symm
  have h₀ : (C.map (firstVertex n (a := ⦋2⦌) 0).op).app (op ⦋0⦌) τ =
      objMap φ (condensationPresentationY (n + 1)) :=
    (nat _ _).trans (congrArg (objMap φ) (Condensation.map_firstVertex_zero_shapeTriangle n))
  have h₁ : (C.map (firstVertex n (a := ⦋2⦌) 1).op).app (op ⦋0⦌) τ =
      objMap φ (condensationPresentationX (n + 1)) :=
    (nat _ _).trans (congrArg (objMap φ) (Condensation.map_firstVertex_one_shapeTriangle n))
  have h₂ : (C.map (firstVertex n (a := ⦋2⦌) 2).op).app (op ⦋0⦌) τ =
      objMap φ (condensationPresentationY (n + 1)) :=
    (nat _ _).trans (congrArg (objMap φ) (Condensation.map_firstVertex_two_shapeTriangle n))
  have e : ∀ v, objMap (Condensation.shapeInner n ≫ φ) (suspensionPt _ v) =
      objMap φ (condensationPresentationY (n + 1)) := fun v =>
    congrArg (objMap φ) (Condensation.objMap_shapeInner_suspensionPt n v)
  have hid : ∀ v : Fin 2, (C.map (firstVertex n (a := ⦋1⦌) v).op).app (op ⦋0⦌)
      ((C.map (toZero (firstIndex n ⦋1⦌)).op).app (op ⦋0⦌)
        (objMap φ (condensationPresentationY (n + 1)))) = objMap φ (condensationPresentationY (n +
            1)) := fun v => by
    change (C.map _ ≫ C.map _).app (op ⦋0⦌) _ = _
    rw [← C.map_comp, ← op_comp, firstVertex_comp_toZero, op_id, C.map_id]
    rfl
  have hX : ((Condensation.shapeInner n ≫ φ).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌)
      (suspendedPoint (condensationPresentationX n)) =
      (C.map (firstHom n (SimplexCategory.δ (1 : Fin 3))).op).app (op ⦋0⦌) τ :=
    (congrArg ((φ.app _).app (op ⦋0⦌)) (Condensation.shapeInner_suspendedPoint_X n)).trans
      (nat _ _).symm
  have hY : ((Condensation.shapeInner n ≫ φ).app (op (firstIndex n ⦋1⦌))).app (op ⦋0⦌)
      (suspendedPoint (condensationPresentationY n)) = (C.map (toZero (firstIndex n ⦋1⦌)).op).app
          (op ⦋0⦌)
        (objMap φ (condensationPresentationY (n + 1))) :=
    (congrArg ((φ.app _).app (op ⦋0⦌)) (Condensation.shapeInner_suspendedPoint_Y n)).trans
      (nat _ _).symm
  have eX := objMap_suspensionArrows (Condensation.shapeInner n ≫ φ) (e 0) (e 1) _ _ hX
    (map_firstVertex_face _ 1 0 rfl h₀) (map_firstVertex_face _ 1 1 rfl h₂)
  refine ⟨triangleWitness τ h₀ h₁ h₂, suspensionArrows (Condensation.shapeInner n ≫ φ) (e 0) (e 1),
    eX.trans (objMap_compComposite_triangleWitness τ h₀ h₁ h₂).symm,
    (objMap_suspensionArrows _ _ _ _ _ hY (hid 0) (hid 1)).trans
      (idHom_eq_arrowOfVertex _ (hid 0) (hid 1)).symm, ?_⟩
  exact (congrArg arrowVertex eX).trans ((arrowVertex_arrowOfVertex _ _).trans (nat _ _))

end HigherFusion.ShapeCondensation
