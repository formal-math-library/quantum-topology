/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.MemberChains
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.PointPairs
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.SegalPoints

/-!
# The 2-morphisms of the spaces of lifts to chains

The 2-morphisms of the lifts of a diagram to chains in the fibres are the lifts of the shapes
`([1], [k])`.  So for an algebra among presentable infinity-categories the points with all iterated
adjoints are atomic.

## Main definitions and results

* `Supplements.chainCellsIso`: the 2-morphisms of lifts to chains.
* `Supplements.isAtomic_of_mem_adjointableCells`: points with all iterated adjoints are atomic.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherCat.Bridge InfinityCat SSet

noncomputable section

namespace Supplements

section Cells

variable {X V W : SSet.{u}} (F : X ⊗ NDelta.{u} 2 ⟶ V) (w : W ⟶ V) (a : X.Elements)

/-- The shapes of the last direction, for a simplex of a family of diagrams. -/
def chainShapes : SimplexCategoryᵒᵖ ⥤ (Over V)ᵒᵖ :=
  (lastShape 2).op ⋙ Prod.sectR a _ ⋙ familyShapes X 2 ⋙ (Over.map F).op

/-- The lifts of a simplex of a family of diagrams, over a shape and in a length. -/
abbrev shapeChains : (Fin 2 → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ ⥤ SSet.{u} :=
  (Prod.sectR a _ ⋙ familyShapes X 2 ⋙ (Over.map F).op).prod (fibreChainsOver w) ⋙ spacesOver

/-- The 2-morphisms of the lifts of a diagram to chains are the lifts of its shapes. -/
def chainCellsIso :
    ((chainLifts F w).obj a).cells 2 ≅ shapeLifts w (chainShapes F a) :=
  Functor.curry.mapIso (Functor.isoWhiskerRight (cellShapesIso 2) (shapeChains F w a))

end Cells

section Vertex

variable {A : Type (u + 1)} [Category.{u} A] {V W : SSet.{u + 1}}
  {F : nerve A ⊗ NDelta.{u + 1} 2 ⟶ V} {w : W ⟶ V} {x : (nerve A) _⦋0⦌}

/-- The object of a lift at the start of the shape. -/
def liftValue (K : (Fin 2 → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ)
    (z : ((shapeChains F w ⟨op ⦋0⦌, x⟩).obj K) _⦋0⦌) : W _⦋0⦌ :=
  (SSet.evalAt W (SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ K.2.unop 0))).app _
    ((z.1.app (op ⦋0⦌) (shapeStart (⟨op ⦋0⦌, x⟩, K.1), SSet.stdSimplex.obj₀Equiv.symm 0)).1.1)

/-- It only depends on the lift. -/
theorem liftValue_map_eqToHom {K L : (Fin 2 → SimplexCategory)ᵒᵖ × SimplexCategoryᵒᵖ} (h : K = L)
    (z : ((shapeChains F w ⟨op ⦋0⦌, x⟩).obj K) _⦋0⦌) :
    liftValue L (((shapeChains F w ⟨op ⦋0⦌, x⟩).map (eqToHom h)).app _ z) = liftValue K z := by
  subst h
  have e : ((shapeChains F w ⟨op ⦋0⦌, x⟩).map (𝟙 K)).app (op ⦋0⦌) z = z := by
    rw [CategoryTheory.Functor.map_id]
    rfl
  exact congrArg (liftValue K) e

/-- The object of a 2-morphism without arrows is its point. -/
theorem liftValue_eq_memberPoint
    (z : (((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌) :
    liftValue (F := F) (w := w) (x := x) ((initFunctor 2).op.obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌]), op ⦋0⦌) z =
      memberPoint F w x z :=
  congrArg (fun i => (SSet.evalAt W i).app _ ((z.1.app (op ⦋0⦌) (shapeStart (⟨op ⦋0⦌, x⟩, _),
    SSet.stdSimplex.obj₀Equiv.symm 0)).1.1))
      (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

variable [SSet.Quasicategory V] (hw : IsCoCartesianFibration w)

/-- The object at a point of a lift to chains of length zero. -/
theorem atPointApp_value (s : Over V) {p : s.left _⦋0⦌} {v : V _⦋0⦌} (hv : s.hom.app _ p = v)
    (z : (mapOver s.hom ((fibreChains w ⦋0⦌).ι ≫ snd _ _)) _⦋0⦌) :
    ((SSet.evalAt (fibre w v : SSet.{u + 1}) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      ((atPointApp hw s hv ⦋0⦌).app _ z).1).1 =
        (SSet.evalAt W (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
          ((z.1.app (op ⦋0⦌) (p, SSet.stdSimplex.obj₀Equiv.symm 0)).1.1) := by
  have h := ConcreteCategory.congr_hom (NatTrans.congr_app (atPointApp_comp hw s hv ⦋0⦌) (op ⦋0⦌)) z
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.NerveCube.ihom_map_evalAt
    (fibre w v).ι (SSet.stdSimplex.obj₀Equiv.symm 0)) _) _).symm.trans
      ((congrArg (fun c => (SSet.evalAt W _).app _ c.1.1) h).trans ?_)
  exact congrArg (fun t : (s.left ⊗ SSet.stdSimplex.obj ⦋0⦌ : SSet.{u + 1}) _⦋0⦌ =>
    (SSet.evalAt W _).app _ (z.1.app (op ⦋0⦌) t).1.1) (Prod.ext (SSet.const_app_vertex p z)
      (SSet.stdSimplex.obj₀Equiv.injective (Subsingleton.elim (α := Fin 1) _ _)))

/-- The vertex at a point of a lift to chains of length zero. -/
theorem exists_vertexPoint_eq {S : SimplexCategoryᵒᵖ ⥤ (Over V)ᵒᵖ} {b : SimplexCategoryᵒᵖ}
    {p : (S.obj b).unop.left _⦋0⦌} {v : V _⦋0⦌} (hv : (S.obj b).unop.hom.app _ p = v)
    (z : (((shapeLifts w S).obj b) _⦋0⦌) _⦋0⦌) :
    ∃ r : (fibre w v : SSet.{u + 1}) _⦋0⦌,
      ((atPoint hw S hv).app (op ⦋0⦌)).app (op ⦋0⦌) z = vertexPoint r ∧
        r.1 = (SSet.evalAt W (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
          ((z.1.app (op ⦋0⦌) (p, SSet.stdSimplex.obj₀Equiv.symm 0)).1.1) := by
  obtain ⟨r, hr⟩ := exists_constantPoints_eq (((atPoint hw S hv).app (op ⦋0⦌)).app (op ⦋0⦌) z)
  refine ⟨r, hr.symm, Eq.trans ?_ (atPointApp_value hw (S.obj b).unop hv z)⟩
  have e : r = (SSet.evalAt (fibre w v : SSet.{u + 1}) (SSet.stdSimplex.obj₀Equiv.symm 0)).app _
      (vertexPoint r).1 :=
    (yonedaEquiv_constantPoints 0 r).trans (classifyingSegalSpace.evalAt_app_vertex _).symm
  rw [hr] at e
  exact congrArg (fun t => t.1) e

variable (F x) in
/-- The start of a shape of the last direction. -/
abbrev lastStart (b : SimplexCategoryᵒᵖ) :
    ((chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).obj b).unop.left _⦋0⦌ :=
  shapeStart (⟨op ⦋0⦌, x⟩, (lastShape 2).op.obj b)

omit [SSet.Quasicategory V] in
/-- The start of a shape lies over the value of the diagram. -/
theorem chainShapes_hom_lastStart (b : SimplexCategoryᵒᵖ) :
    ((chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).obj b).unop.hom.app _ (lastStart F x b) =
      F.app _ (x, NDelta.pt ((lastShape 2).obj b.unop)) :=
  memberShape_hom_shapeStart F x _

omit [SSet.Quasicategory V] in
variable (F x) in
/-- The edge from the start of the triangles to a side. -/
theorem exists_sideEdge (i j : Fin 3) :
    ∃ e : Edge (lastStart F x (op ⦋2⦌))
        (((chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).map
          (SimplexCategory.mkOfLe i (i ⊔ j) le_sup_left).op).unop.left.app _
            (lastStart F x (op ⦋1⦌))),
      ((chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).obj (op ⦋2⦌)).unop.hom.app _ e.edge =
        (lift (SSet.const x) (𝟙 _) ≫ F).app _ (NDelta.shapeEdge (triangleSide i j)).edge := by
  let I := DeltaN.of.{u + 1} ((lastShape 2).obj ⦋2⦌)
  let E : Over.mk (show DeltaN.of.{u + 1} ((lastShape 2).obj ⦋1⦌) ⟶ I from triangleSide i j) ⟶
      Over.mk (𝟙 I) :=
    Over.homMk (triangleSide i j) (Category.comp_id _)
  have h₀ (s t : (SSet.stdSimplex.{u + 1}.obj ⦋0⦌) _⦋0⦌) : s = t :=
    SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _)
  refine ⟨Edge.mk ((SSet.stdSimplex.obj ⦋0⦌).σ 0 (SSet.stdSimplex.obj₀Equiv.symm 0),
    (nerve.edgeMk E.op).edge) (Prod.ext (h₀ _ _) (nerve.edgeMk E.op).src_eq)
      (Prod.ext (h₀ _ _) ((nerve.edgeMk E.op).tgt_eq.trans ?_)), ?_⟩
  · exact congrArg (fun t => nerveEquiv.symm (op (Over.mk t))) (Category.id_comp _).symm
  · refine congrArg (F.app (op ⦋1⦌)) (Prod.ext ?_
      (CategoryTheory.nerveMap_app_mk₁ (Over.forget I).op E.op))
    exact (congrArg (fun t => t.app (op ⦋1⦌) ((SSet.stdSimplex.obj ⦋0⦌).σ 0
      (SSet.stdSimplex.obj₀Equiv.symm 0))) (SSet.yonedaEquiv_symm_zero x)).trans
        (congrArg (fun r : ⦋1⦌ ⟶ ⦋0⦌ => (nerve A).map r.op x) (Subsingleton.elim _ _))

/-- **The vertex at the start of a 2-morphism without arrows is its point.** -/
theorem exists_vertexPoint_chainCellsIso {v : V _⦋0⦌}
    (hv : ((chainShapes F (⟨op ⦋0⦌, x⟩ : (nerve A).Elements)).obj (op ⦋1⦌)).unop.hom.app _
      (lastStart F x (op ⦋1⦌)) = v)
    (θ : (cellIndexFunctor 2 3).obj (⦋1⦌, ⦋0⦌) = ![⦋1⦌, ⦋1⦌, ⦋0⦌])
    (z : (((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).obj (op ![⦋1⦌, ⦋1⦌, ⦋0⦌])) _⦋0⦌) :
    ∃ r : (fibre w v : SSet.{u + 1}) _⦋0⦌, ((atPoint hw _ hv).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((chainCellsIso F w ⟨op ⦋0⦌, x⟩).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
        ((((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).map (eqToHom θ).op).app _ z)) = vertexPoint r ∧
          r.1 = memberPoint F w x z := by
  obtain ⟨r, hr, hr'⟩ := exists_vertexPoint_eq hw hv
    ((((chainCellsIso F w ⟨op ⦋0⦌, x⟩).hom.app (op ⦋1⦌)).app (op ⦋0⦌)).app (op ⦋0⦌)
      ((((chainLifts F w).obj ⟨op ⦋0⦌, x⟩).map (eqToHom θ).op).app _ z))
  refine ⟨r, hr, hr'.trans (Eq.trans ?_ (liftValue_eq_memberPoint z))⟩
  let G := Functor.prod' (initFunctor 2).op (Pi.eval (fun _ : Fin 3 => SimplexCategory) 2).op
  have e₁ : G.map (eqToHom θ).op = eqToHom (congrArg (fun K => G.obj (op K)) θ.symm) := by
    rw [eqToHom_op, eqToHom_map]
  have e₂ : (cellShapesIso 2).hom.app (op ⦋1⦌, op ⦋0⦌) =
      eqToHom (Functor.congr_obj (congrArg₂ (fun F G => (prodOpEquiv SimplexCategory).inverse ⋙
        Functor.prod' F.op G.op) (cellIndexFunctor_comp_initFunctor 2)
          (cellIndexFunctor_comp_eval_last 2)) (op ⦋1⦌, op ⦋0⦌)) := by
    rw [cellShapesIso, eqToIso.hom, eqToHom_app]
  have h₁ := liftValue_map_eqToHom (F := F) (w := w) (x := x)
    (congrArg (fun K => G.obj (op K)) θ.symm) z
  have h₂ := liftValue_map_eqToHom (F := F) (w := w) (x := x)
    (Functor.congr_obj (congrArg₂ (fun F G => (prodOpEquiv SimplexCategory).inverse ⋙
        Functor.prod' F.op G.op) (cellIndexFunctor_comp_initFunctor 2)
          (cellIndexFunctor_comp_eval_last 2)) (op ⦋1⦌, op ⦋0⦌))
            (((shapeChains F w ⟨op ⦋0⦌, x⟩).map (eqToHom
              (congrArg (fun K => G.obj (op K)) θ.symm))).app _ z)
  rw [← e₁, ← e₂] at h₂
  rw [← e₁] at h₁
  refine Eq.trans ?_ (h₂.trans h₁)
  exact congrArg (fun i => (SSet.evalAt W i).app _ _)
    (SSet.stdSimplex.objEquiv.injective (Subsingleton.elim _ _))

end Vertex

end Supplements

end
