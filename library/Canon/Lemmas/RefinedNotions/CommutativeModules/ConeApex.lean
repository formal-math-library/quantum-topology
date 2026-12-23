import Canon.Lemmas.InfinityCat.KanExtension.ColimitEdgeNerve
import Canon.Lemmas.InfinityCat.KanExtension.InitialCone

/-!
# Colimit cones of coCartesian edges

## Main results

* `InfinityCat.NerveCone.isCoCartesianEdge_edge_of_isInitial`: if a diagram over a category with an
  initial object consists of coCartesian edges, so does its colimit cone.
-/

universe u

open CategoryTheory SSet Simplicial Opposite Limits

namespace InfinityCat

/-- **The apex of a colimit cone of coCartesian edges** is reached from the value at an initial
object by a coCartesian edge. -/
theorem NerveCone.isCoCartesianEdge_edge_of_isInitial {K L D : Type u} [Category.{0} K]
    [Category.{0} L] [Category.{0} D] {X : SSet.{u}} {p : X ⟶ nerve D}
    (hp : IsCoCartesianFibration p) {o : K} (ho : IsInitial o) (B : Join K (Fin 1) ⥤ L)
    (F : nerve L ⟶ X) (hB : NerveCone.IsColimitOver p (nerveMap B ≫ F))
    (h : ∀ k, IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁
      (B.map ((Join.inclLeft K (Fin 1)).map (ho.to k)))))) :
    IsCoCartesianEdge p (F.app _ (ComposableArrows.mk₁ (B.map (Join.edge o (0 : Fin 1))))) := by
  have := hp.1
  let A : Join K (Fin 1) ⥤ L := (Functor.const _).obj (B.obj (.left o))
  let τ : A ⟶ B :=
    { app := fun x ↦ match x with
        | .left k => B.map ((Join.inclLeft K (Fin 1)).map (ho.to k))
        | .right j => B.map (Join.edge o j)
      naturality := fun x y g ↦ by
        cases g with
        | left x y g =>
          refine (Category.id_comp _).trans (Eq.trans ?_ (B.map_comp _ _))
          exact congrArg B.map (congrArg (Join.inclLeft K (Fin 1)).map (ho.hom_ext _ _))
        | right x y g =>
          refine (Category.id_comp _).trans (Eq.trans ?_ (B.map_comp _ _))
          exact congrArg B.map rfl
        | edge x y =>
          refine (Category.id_comp _).trans (Eq.trans ?_ (B.map_comp _ _))
          exact congrArg B.map rfl }
  refine NerveCone.isCoCartesianEdge_app_apex τ hp F ?_ hB h
  refine NerveCone.isColimitOver_of_isInitial ho fun e ↦ ?_
  let b : (nerve L) _⦋0⦌ := nerveEquiv.symm (B.obj (.left o))
  exact (congrArg (IsCoCartesianEdge p) ((congrArg (F.app _) (show (nerveMap A).app _ e =
    (nerve L).σ 0 b from CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl)).trans
      (σ_naturality_apply F 0 b))).mpr (isCoCartesianEdge_σ ‹_› _)

end InfinityCat
