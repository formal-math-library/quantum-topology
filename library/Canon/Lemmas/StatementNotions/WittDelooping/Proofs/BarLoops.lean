import Canon.CobordismProgram.InvertibleTheories.Proofs.Segal.LoopComparison
import Canon.Lemmas.HigherCat.DeloopGammaMonoidal
import Canon.Lemmas.HigherCat.HomotopyPullbackPasting
import Canon.Lemmas.StatementNotions.WittDelooping.BarFibration

/-!
# The loops of the bar construction of a simplicial monoid

An element of a simplicial monoid `N` is a loop of its bar construction.  If the right translations
by vertices are weak equivalences, then this map from `N` to the loops is a weak equivalence: the
space of paths is contractible, and a contraction of the fibre in it moves an element along its
loop.

## Main definitions

* `StatementNotions.pathContraction`: the contraction of the fibre in the space of paths.
* `StatementNotions.barEdge`: the loops of the bar construction.

## Main results

* `StatementNotions.isWeakEquivalence_loopLift_barEdge`: the loops are the monoid.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite HigherCat
open CobordismProgram.Bisimplicial
open CobordismSingularities.Pullback (isHomotopyPullback_flip_iff)
open SSet (loopLift)

namespace StatementNotions

/-- An element `m` of a monoid as a path: the morphism over the vertex from the path `m` to the
constant path. -/
def elementPath (A : Type u) [Monoid A] (m : A) : ComposableArrows (Over (SingleObj.star A)) 1 :=
  .mk₁ (Over.homMk m (one_mul m) : Over.mk (Y := SingleObj.star A) m ⟶ Over.mk (𝟙 _))

theorem elementPath_comp_post {A B : MonCat.{u}} (f : A ⟶ B) (m : A) :
    elementPath A m ⋙ Over.post (SingleObj.mapHom A B f.hom) = elementPath B (f.hom m) := by
  have h {X Y Z : Over (SingleObj.star B)} (e : Y = Z) (p : X ⟶ Y) :
      (p ≫ eqToHom e).left = p.left := by
    subst e
    exact congrArg CommaMorphism.left (Category.comp_id p)
  refine ComposableArrows.ext₁ rfl (congrArg Over.mk (map_one f.hom)) (Over.OverMorphism.ext ?_)
  exact ((congrArg CommaMorphism.left (Category.id_comp _)).trans
    (h (congrArg Over.mk (map_one f.hom)).symm (elementPath B (f.hom m)).hom)).symm

variable (N : SimplexCategoryᵒᵖ ⥤ MonCat.{u})

/-- The contraction of the fibre in the space of paths. -/
def pathContraction : (N ⋙ forget MonCat : SSet.{u}) ⊗ Δ[1] ⟶ diag.obj (N ⋙ monoidPaths) where
  app n := ↾fun x : N.obj n × (Δ[1] : SSet.{u}).obj n =>
    (SSet.stdSimplex.asOrderHom x.2).monotone.functor ⋙ elementPath (N.obj n) x.1
  naturality n m θ := by
    ext x
    exact (congrArg
      (SSet.stdSimplex.asOrderHom ((Δ[1] : SSet.{u}).map θ x.2)).monotone.functor.comp
      (elementPath_comp_post (N.map θ) x.1)).symm

theorem ι₀_pathContraction : SSet.ι₀ ≫ pathContraction N = toPaths N := by
  ext n x
  exact functor_ext_over (functor_singleObj_ext fun f =>
    congrArg (fun g => g.left) ((elementPath (N.obj n) x).map_id 0)) fun _ => rfl

/-- The constant path. -/
def constantPath : (Δ[0] : SSet.{u}) ⟶ diag.obj (N ⋙ monoidPaths) :=
  SSet.yonedaEquiv.symm ((Functor.const _).obj (Over.mk (𝟙 (SingleObj.star (N.obj (op ⦋0⦌))))))

theorem ι₁_pathContraction : SSet.ι₁ ≫ pathContraction N =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ constantPath N := by
  ext n x
  have h : N.map (n.unop.const ⦋0⦌ 0).op 1 = 1 := map_one (N.map (n.unop.const ⦋0⦌ 0).op).hom
  exact functor_ext_over (functor_singleObj_ext fun f => (congrArg (fun g => g.left)
    ((elementPath (N.obj n) x).map_id 1)).trans h.symm) fun _ => h.symm

/-- The elements of a simplicial monoid as loops of the bar construction. -/
def barEdge : (N ⋙ forget MonCat : SSet.{u}) ⊗ Δ[1] ⟶ diag.obj (N ⋙ monoidClassifyingSpace) :=
  pathContraction N ≫ diag.map (Functor.whiskerLeft N monoidPaths.start)

theorem constantPath_start : constantPath N ≫ diag.map (Functor.whiskerLeft N monoidPaths.start) =
    toUnit _ ≫ monoidClassifyingSpaceBase N := by
  ext n x
  exact functor_singleObj_ext fun f => map_one (N.map (SSet.stdSimplex.objEquiv x).op).hom

theorem barEdge_boundary : (_ ◁ (∂Δ[1]).ι) ≫ barEdge N =
    toUnit _ ≫ monoidClassifyingSpaceBase N := by
  refine CobordismProgram.boundary_comp_eq_of_ends fun i => ?_
  match i with
  | 0 =>
    exact congrArg (· ≫ diag.map (Functor.whiskerLeft N monoidPaths.start)) (ι₀_pathContraction N)
  | 1 =>
    exact (congrArg (· ≫ diag.map (Functor.whiskerLeft N monoidPaths.start))
      (ι₁_pathContraction N)).trans (congrArg (_ ≫ ·) (constantPath_start N))

variable {N}

/-- **The loops of the bar construction of a simplicial monoid are the monoid**, if its right
translations by vertices are weak equivalences. -/
theorem isWeakEquivalence_loopLift_barEdge (hN : ∀ a, IsWeakEquivalence (mulRight N a))
    {W : SSet.{u}} [SSet.KanComplex W] {γ : diag.obj (N ⋙ monoidClassifyingSpace) ⟶ W}
    (hγ : IsWeakEquivalence γ) (h : (_ ◁ (∂Δ[1]).ι) ≫ barEdge N ≫ γ =
      toUnit _ ≫ monoidClassifyingSpaceBase N ≫ γ) :
    IsWeakEquivalence (loopLift _ h) := by
  obtain ⟨P, α, f, hα, hα', _⟩ := CobordismProgram.exists_anodyne_fibration
    (diag.map (Functor.whiskerLeft N monoidPaths.start) ≫ γ)
  have := CobordismProgram.kanComplex_of_fibration f
  have := kanComplex_stdSimplex_zero.{u}
  have hsq := (isHomotopyPullback_flip_iff _ _ _ _).1 (isHomotopyPullback_monoidPaths N hN)
  have w (e : (N ⋙ forget MonCat : SSet.{u}) ⟶ Δ[0]) :
      e ≫ toUnit _ ≫ monoidClassifyingSpaceBase N ≫ γ = (toPaths N ≫ α) ≫ f := by
    rw [Category.assoc, hα, ← Category.assoc (toPaths N), ← hsq.w, Category.assoc,
      ← Category.assoc e]
    exact congrArg (· ≫ _) (toUnit_unique _ _)
  have : IsIso (SSet.stdSimplex.isTerminalObj₀.{u}.from (𝟙_ SSet.{u})) :=
    Limits.isIso_of_isTerminal SemiCartesianMonoidalCategory.isTerminalTensorUnit
      SSet.stdSimplex.isTerminalObj₀ _
  have hP : IsWeakEquivalence (SSet.stdSimplex.isTerminalObj₀.from P) := by
    refine (IsWeakEquivalence.of_anodyneExtensions hα').of_comp_left ?_
    rw [SSet.stdSimplex.isTerminalObj₀.hom_ext (α ≫ _)
      (toUnit _ ≫ SSet.stdSimplex.isTerminalObj₀.from _)]
    exact (isWeakEquivalence_toUnit_monoidPaths N).comp (isWeakEquivalence_of_isIso _)
  have hl := (isHomotopyPullback_iff_of_replacement hsq.w
    (isWeakEquivalence_of_isIso (SSet.stdSimplex.isTerminalObj₀.from _))
    (.of_anodyneExtensions hα') hγ (f₁ := toUnit _ ≫ monoidClassifyingSpaceBase N ≫ γ)
    (by rw [← Category.assoc, toUnit_unique (_ ≫ toUnit _) (𝟙 _), Category.id_comp]) hα.symm
    (w _)).1 hsq
  refine CobordismProgram.isWeakEquivalence_loopLift_of_contraction (f := f) (j := toPaths N ≫ α)
    (p₀ := constantPath N ≫ α) hP (pathContraction N ≫ α) ?_ ?_ ?_ (w _) ?_ _ ?_ h
  · rw [← Category.assoc, ι₀_pathContraction]
  · rw [← Category.assoc, ι₁_pathContraction, Category.assoc]
  · rw [Category.assoc, hα, ← Category.assoc, constantPath_start, Category.assoc]
  · rwa [hoPullback.lift_congr _ (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _) rfl] at hl
  · rw [Category.assoc, hα, ← Category.assoc]
    rfl

end StatementNotions
