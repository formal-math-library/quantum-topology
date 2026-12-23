import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.BarLoops
import Canon.Lemmas.StatementNotions.WittDelooping.Proofs.LoopClasses

/-!
# Classes of loops of the bar construction

Let `M` be a simplicial monoid on which `Bℤ/2` acts by homomorphisms.  Its bar construction is a
superspace with a fixed vertex, and the maps to `M` give maps to the loops at this vertex.  A pair
of elements is a triangle of the bar construction.  So the class of a product is the product of the
classes.

## Main definitions

* `StatementNotions.barSpace`: the bar construction as a superspace.
* `StatementNotions.elementLoops`: the elements as loops.

## Main results

* `StatementNotions.isEquivariantWeakEquivalence_elementLoops`: the loops are the monoid.
* `StatementNotions.autEquiv_mulMap`: the classes of products.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
  HigherFusion FurtherProofs
open CobordismProgram.Bisimplicial
open SSet (loopLift)

noncomputable section

namespace StatementNotions

section Triangle

universe u

/-- Two elements of a monoid as a string. -/
abbrev pairString (A : Type u) [Monoid A] (a b : A) : ComposableArrows (SingleObj A) 2 :=
  .mk₂ (X₀ := SingleObj.star A) (X₁ := SingleObj.star A) (X₂ := SingleObj.star A) a b

theorem pairString_comp {A B : MonCat.{u}} (f : A ⟶ B) (a b : A) :
    pairString A a b ⋙ SingleObj.mapHom A B f.hom = pairString B (f.hom a) (f.hom b) :=
  ComposableArrows.ext₂ rfl rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm
    ((Category.id_comp _).trans (Category.comp_id _)).symm

variable (N : SimplexCategoryᵒᵖ ⥤ MonCat.{u})

/-- The product of a simplicial monoid. -/
def elementsMul : (N ⋙ forget MonCat : SSet.{u}) ⊗ (N ⋙ forget MonCat : SSet.{u}) ⟶
    N ⋙ forget MonCat where
  app n := ↾fun x : N.obj n × N.obj n => x.1 * x.2
  naturality n _ θ := ConcreteCategory.hom_ext _ _ fun x : N.obj n × N.obj n =>
    (map_mul (N.map θ).hom x.1 x.2).symm

/-- The pairs of elements of a simplicial monoid as triangles of the bar construction. -/
def barTriangle : ((N ⋙ forget MonCat : SSet.{u}) ⊗ (N ⋙ forget MonCat : SSet.{u})) ⊗ Δ[2] ⟶
    diag.obj (N ⋙ monoidClassifyingSpace) where
  app n := ↾fun x : (N.obj n × N.obj n) × (Δ[2] : SSet.{u}).obj n =>
    (SSet.stdSimplex.asOrderHom x.2).monotone.functor ⋙ pairString (N.obj n) x.1.1 x.1.2
  naturality n m θ := by
    ext x
    exact (congrArg
      (SSet.stdSimplex.asOrderHom ((Δ[2] : SSet.{u}).map θ x.2)).monotone.functor.comp
      (pairString_comp (N.map θ) x.1.1 x.1.2)).symm

theorem barTriangle_δ {n : SimplexCategoryᵒᵖ} (x : N.obj n × N.obj n) (y : N.obj n)
    (t : (Δ[1] : SSet.{u}).obj n) (i : Fin 3)
    (h : @id (N.obj n) ((pairString (N.obj n) x.1 x.2).map
      ((SimplexCategory.δ i).toOrderHom.monotone.functor.map (homOfLE (Fin.zero_le 1)))) = y) :
    (barTriangle N).app n (x, (SSet.stdSimplex.δ i).app n t) = (barEdge N).app n (y, t) := by
  refine congrArg (fun F : ComposableArrows (SingleObj (N.obj n)) 1 =>
      (SSet.stdSimplex.asOrderHom t).monotone.functor ⋙ F)
    (a₁ := (SimplexCategory.δ i).toOrderHom.monotone.functor ⋙ pairString (N.obj n) x.1 x.2)
    (a₂ := elementPath (N.obj n) y ⋙ Over.forget _) (ComposableArrows.ext₁ rfl rfl ?_)
  refine Eq.trans ?_ ((Category.id_comp _).trans (Category.comp_id _)).symm
  exact h

end Triangle

variable (M : (ActionSimplex BZTwo.{1}.X)ᵒᵖ ⥤ MonCat.{1})

/-- The simplicial monoid without the action. -/
abbrev levels : SimplexCategoryᵒᵖ ⥤ MonCat.{1} :=
  (ActionSimplex.inclusion BZTwo.{1}.X).op ⋙ M

/-- The superspace of the elements of a simplicial monoid. -/
abbrev elementSpace : Superspace.{1} :=
  (ActionSimplex.toMod _).obj (M ⋙ forget MonCat)

/-- The bar construction as a superspace. -/
abbrev barSpace : Superspace.{1} :=
  (ActionSimplex.toMod _).obj ((ActionSimplex.diagonal M).obj monoidClassifyingSpace)

variable {M}

theorem smulApp_barSpace {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n)
    (x : (barSpace M).X.obj n) : smulApp BZTwo.{1}.X (barSpace M).X z x =
      (monoidClassifyingSpace.map (M.map (ActionSimplex.ofSimplex z).op)).app n x :=
  (monoidClassifyingSpace.obj _).map_id_apply _ _

theorem barEdge_smulApp {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n)
    (a : (elementSpace M).X.obj n) (t : (Δ[1] : SSet.{1}).obj n) :
    (barEdge (levels M)).app n (smulApp BZTwo.{1}.X (elementSpace M).X z a, t) =
      smulApp BZTwo.{1}.X (barSpace M).X z ((barEdge (levels M)).app n (a, t)) := by
  refine .trans ?_ (smulApp_barSpace z _).symm
  exact congrArg (fun F : ComposableArrows (Over (SingleObj.star ((levels M).obj n))) 1 =>
    (SSet.stdSimplex.asOrderHom t).monotone.functor ⋙ F ⋙ Over.forget _)
      (elementPath_comp_post (M.map (ActionSimplex.ofSimplex z).op) a).symm

theorem barTriangle_smulApp {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n)
    (a b : (elementSpace M).X.obj n) (t : (Δ[2] : SSet.{1}).obj n) :
    (barTriangle (levels M)).app n ((smulApp BZTwo.{1}.X (elementSpace M).X z a,
        smulApp BZTwo.{1}.X (elementSpace M).X z b), t) =
      smulApp BZTwo.{1}.X (barSpace M).X z ((barTriangle (levels M)).app n ((a, b), t)) := by
  refine .trans ?_ (smulApp_barSpace z _).symm
  exact congrArg (fun F : ComposableArrows (SingleObj ((levels M).obj n)) 2 =>
    (SSet.stdSimplex.asOrderHom t).monotone.functor ⋙ F)
      (pairString_comp (M.map (ActionSimplex.ofSimplex z).op) a b).symm

variable (M) in
/-- The vertex of the bar construction, which is fixed. -/
def barPoint : Superspace.lift.obj (classifyingSuperspace .point) ⟶ barSpace M where
  hom := toUnit _ ≫ monoidClassifyingSpaceBase (levels M)
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z x => by
    refine .trans ?_ (smulApp_barSpace z _).symm
    exact functor_singleObj_ext fun f => (map_one (M.map (ActionSimplex.ofSimplex z).op).hom).symm

variable {W : Superspace.{1}} (γ : barSpace M ⟶ W)

theorem barEdge_comp_boundary : (_ ◁ (∂Δ[1]).ι) ≫ barEdge (levels M) ≫ γ.hom =
    toUnit _ ≫ fixedVertex (barPoint M ≫ γ) :=
  congrArg (· ≫ γ.hom) (barEdge_boundary (levels M))

/-- The elements of a simplicial monoid as loops of the bar construction. -/
def elementLoops : elementSpace M ⟶ loopSuperspace (barPoint M ≫ γ) where
  hom := loopLift (barEdge (levels M) ≫ γ.hom) (barEdge_comp_boundary γ)
  isModHom := ⟨loopSpace_hom_ext _ fun n ⟨z, a⟩ t => by
    have h := loopValue_loopLift _ (barEdge_comp_boundary γ) (n := n)
    refine (h _ t).trans (.trans ?_ ((loopValue_smulApp _ z _ t).trans
      (congrArg (smulApp BZTwo.X W.X z) (h a t))).symm)
    exact (congrArg (γ.hom.app n) (barEdge_smulApp z a t)).trans
      ((isModHom_iff_smulApp _ _ _ γ.hom).1 inferInstance n z _)⟩

variable [SSet.KanComplex W.X]

/-- **The loops of the bar construction are the monoid**, if its right translations by vertices are
weak equivalences. -/
theorem isEquivariantWeakEquivalence_elementLoops
    (hM : ∀ a, IsWeakEquivalence (mulRight (levels M) a)) (hγ : IsEquivariantWeakEquivalence γ) :
    IsEquivariantWeakEquivalence (elementLoops γ) :=
  isWeakEquivalence_loopLift_barEdge hM hγ (barEdge_comp_boundary γ)

section Cylinder

variable {V : Superspace.{1}} {T : SSet.{1}} {h : V.X ⊗ T ⟶ W.X}
  (hG : ∀ {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n) (v : V.X.obj n) (t : T.obj n),
    h.app n (smulApp BZTwo.X V.X z v, t) = smulApp BZTwo.X W.X z (h.app n (v, t)))

/-- An equivariant map from a cylinder as a family of maps of superspaces. -/
def ofCylinder : T ⟶ Superspace.mapSpace V W :=
  mapSpaceCurry ⟨CartesianMonoidalCategory.lift (snd _ _ ≫ snd _ _) (fst _ _) ≫ h,
    fun _ t z x => hG z x.2 t⟩

theorem ofCylinder_value {n : SimplexCategoryᵒᵖ} (t : T.obj n) (x) :
    ((ofCylinder hG).app n t).1.app n (𝟙 n) x = h.app n (x.2, t) :=
  mapSpaceCurry_value _ t x

end Cylinder

variable {V : Superspace.{1}} (φ ψ : V ⟶ elementSpace M)

omit [SSet.KanComplex W.X] in
theorem edgeCylinder_smulApp {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n) (v : V.X.obj n)
    (t : (Δ[1] : SSet.{1}).obj n) :
    ((φ.hom ▷ Δ[1]) ≫ barEdge (levels M) ≫ γ.hom).app n (smulApp BZTwo.X V.X z v, t) =
      smulApp BZTwo.X W.X z (((φ.hom ▷ Δ[1]) ≫ barEdge (levels M) ≫ γ.hom).app n (v, t)) :=
  ((congrArg (fun a => γ.hom.app n ((barEdge (levels M)).app n (a, t)))
    ((isModHom_iff_smulApp _ _ _ φ.hom).1 inferInstance n z v)).trans
      (congrArg (γ.hom.app n) (barEdge_smulApp z _ t))).trans
        ((isModHom_iff_smulApp _ _ _ γ.hom).1 inferInstance n z _)

omit [SSet.KanComplex W.X] in
theorem triangleCylinder_smulApp {n : SimplexCategoryᵒᵖ} (z : BZTwo.{1}.X.obj n) (v : V.X.obj n)
    (t : (Δ[2] : SSet.{1}).obj n) :
    ((CartesianMonoidalCategory.lift φ.hom ψ.hom ▷ Δ[2]) ≫ barTriangle (levels M) ≫ γ.hom).app n
        (smulApp BZTwo.X V.X z v, t) =
      smulApp BZTwo.X W.X z (((CartesianMonoidalCategory.lift φ.hom ψ.hom ▷ Δ[2]) ≫
        barTriangle (levels M) ≫ γ.hom).app n (v, t)) :=
  ((congrArg₂ (fun a b => γ.hom.app n ((barTriangle (levels M)).app n ((a, b), t)))
    ((isModHom_iff_smulApp _ _ _ φ.hom).1 inferInstance n z v)
    ((isModHom_iff_smulApp _ _ _ ψ.hom).1 inferInstance n z v)).trans
      (congrArg (γ.hom.app n) (barTriangle_smulApp z _ _ t))).trans
        ((isModHom_iff_smulApp _ _ _ γ.hom).1 inferInstance n z _)

theorem edge_mapEdge_elementLoops :
    (mapEdge (barPoint M ≫ γ) (Superspace.toMapSpace (φ ≫ elementLoops γ))).edge =
      SSet.yonedaEquiv (ofCylinder (edgeCylinder_smulApp γ φ)) := by
  rw [edge_mapEdge]
  refine congrArg SSet.yonedaEquiv (mapSpace_hom_ext fun n t x => ?_)
  refine (mapEval_value (barPoint M ≫ γ) V
    ((SSet.const (Superspace.toMapSpace (φ ≫ elementLoops γ)) : Δ[1] ⟶ _).app n t) t x).trans
      (.trans ?_ (ofCylinder_value (edgeCylinder_smulApp γ φ) t x).symm)
  exact loopValue_loopLift _ (barEdge_comp_boundary γ) (φ.hom.app n x.2) t

theorem δ_ofCylinder (χ : V ⟶ elementSpace M) (i : Fin 3)
    (h : ∀ {n : SimplexCategoryᵒᵖ} (v : V.X.obj n) (t : (Δ[1] : SSet.{1}).obj n),
      (barTriangle (levels M)).app n ((φ.hom.app n v, ψ.hom.app n v),
        (SSet.stdSimplex.δ i).app n t) = (barEdge (levels M)).app n (χ.hom.app n v, t)) :
    (Superspace.mapSpace V W).δ i
        (SSet.yonedaEquiv (ofCylinder (triangleCylinder_smulApp γ φ ψ))) =
      (mapEdge (barPoint M ≫ γ) (Superspace.toMapSpace (χ ≫ elementLoops γ))).edge := by
  rw [edge_mapEdge_elementLoops, ← SSet.stdSimplex.yonedaEquiv_δ_comp]
  refine congrArg SSet.yonedaEquiv (mapSpace_hom_ext fun n t x => ?_)
  exact (ofCylinder_value (triangleCylinder_smulApp γ φ ψ) ((SSet.stdSimplex.δ i).app n t)
    x).trans ((congrArg (γ.hom.app n) (h x.2 t)).trans
      (ofCylinder_value (edgeCylinder_smulApp γ χ) t x).symm)

/-- The product of two maps to a simplicial monoid. -/
def mulMap : V ⟶ elementSpace M where
  hom := CartesianMonoidalCategory.lift φ.hom ψ.hom ≫ elementsMul (levels M)
  isModHom := (isModHom_iff_smulApp _ _ _ _).2 fun n z v => by
    refine (congrArg₂ (fun a b : (levels M).obj n => a * b)
      ((isModHom_iff_smulApp _ _ _ φ.hom).1 inferInstance n z v)
      ((isModHom_iff_smulApp _ _ _ ψ.hom).1 inferInstance n z v)).trans ?_
    exact (map_mul (M.map (ActionSimplex.ofSimplex z).op).hom _ _).symm

/-- **The class of a product** is the product of the classes. -/
theorem autEquiv_mulMap :
    autEquiv _ V (SSet.π₀.mk (Superspace.toMapSpace (mulMap φ ψ ≫ elementLoops γ))) =
      autEquiv _ V (SSet.π₀.mk (Superspace.toMapSpace (φ ≫ elementLoops γ))) *
        autEquiv _ V (SSet.π₀.mk (Superspace.toMapSpace (ψ ≫ elementLoops γ))) := by
  refine Iso.ext ((autEquiv_mk_hom _ _).trans (.trans ?_ (congrArg₂ (fun a b => a ≫ b)
    (autEquiv_mk_hom _ (Superspace.toMapSpace (ψ ≫ elementLoops γ)))
    (autEquiv_mk_hom _ (Superspace.toMapSpace (φ ≫ elementLoops γ)))).symm))
  exact (edgeHom_comp_of_triangle
    (SSet.yonedaEquiv (ofCylinder (triangleCylinder_smulApp γ ψ φ))) _ _ _
    (δ_ofCylinder γ ψ φ ψ 2 fun v t => barTriangle_δ _ _ _ t 2 rfl)
    (δ_ofCylinder γ ψ φ φ 0 fun v t => barTriangle_δ _ _ _ t 0 rfl)
    (δ_ofCylinder γ ψ φ (mulMap φ ψ) 1 fun v t => barTriangle_δ _ _ _ t 1 rfl)).symm

end StatementNotions
