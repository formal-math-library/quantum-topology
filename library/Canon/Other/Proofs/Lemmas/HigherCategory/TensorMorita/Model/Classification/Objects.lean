import Canon.Other.Proofs.HigherCategory.SegalSpace.Hom
import Canon.Other.Proofs.Lemmas.HigherCategory.Homotopic
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.AdjointPair
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.Assembly
import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.InvertibleHomotopy

/-!
# Objects of a classification

An object of a multi-simplicial space gives one of its classification in a direction: the constant
map at it. Degeneracies carry it to the constant maps at the degenerate objects.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Simplicial Opposite
open CartesianMonoidalCategory (fst snd lift)

universe u

namespace Canon

/-- Every vertex lies in the core. -/
theorem vertex_mem_core {S : SSet.{u}} [SSet.Quasicategory S] (x : S _⦋0⦌) :
    x ∈ S.core.obj (op ⦋0⦌) := fun g ↦ by
  rw [Subsingleton.elim g (SimplexCategory.σ 0)]
  exact SSet.isEquivalenceEdge_σ x

namespace MultiSimplicialSpace

variable {n : ℕ} (i : Fin n) {X : MultiSimplicialSpace.{u} n}

/-- An object as a vertex along a direction. -/
def objectVertex (x : X.Object) (k : (MultiSimplex n)ᵒᵖ) :
    ((directionVertices i X).obj k) _⦋0⦌ :=
  degenerate x ((directionFunctor i k.unop).obj ⦋0⦌)

theorem directionVertices_map_objectVertex (x : X.Object) {k k' : (MultiSimplex n)ᵒᵖ} (u : k ⟶ k') :
    ((directionVertices i X).map u).app _ (objectVertex i x k) = objectVertex i x k' :=
  map_degenerate_self x _

/-- An object is an object along every direction. -/
theorem objectVertex_mem (x : X.Object) (k : (MultiSimplex n)ᵒᵖ)
    [SSet.Quasicategory ((directionVertices i X).obj (op (zeroAbove i k.unop)))] :
    objectVertex i x k ∈ (directionObjects i X k).obj (op ⦋0⦌) :=
  ⟨objectVertex i x _, vertex_mem_core _,
    directionVertices_map_objectVertex i x (toZeroAbove i k.unop).op⟩

variable [∀ k, SSet.Quasicategory ((directionVertices i X).obj k)]

/-- The object of a classification at an object. -/
noncomputable def classifyObject (x : X.Object) : (classify i X).Object :=
  ⟨ihomVertex (SSet.const (objectVertex i x (op (MultiSimplex.zero n)))),
    (mem_pinnedMaps_iff _ _ _).2 fun p ↦ by
      rw [evalVertex_ihomVertex]
      refine (congrArg (· ∈ (directionObjects i X _).obj _) ?_).mpr
        (objectVertex_mem i x (op (MultiSimplex.zero n)))
      exact (congrArg (fun f : (⦋0⦌ : SimplexCategory) ⟶ ⦋0⦌ ↦
          ((directionVertices i X).obj _).map f.op
        (objectVertex i x _)) (Subsingleton.elim _ (𝟙 _))).trans
          (((directionVertices i X).obj _).map_id_apply _ _)⟩

/-- The degeneracies of the object of a classification are the constant maps. -/
theorem degenerate_classifyObject_val (x : X.Object) (k : MultiSimplex n) :
    (degenerate (classifyObject i x) k).1 =
      ihomVertex (SSet.const (X := SSet.stdSimplex.{u}.obj (k i)) (objectVertex i x (op k))) := by
  let g := (MultiSimplex.toZero k).op
  change ((ihom _).map ((directionVertices i X).map g) ≫
      (MonoidalClosed.pre (SSet.stdSimplex.map (g.unop i))).app _).app _
        (ihomVertex (SSet.const (objectVertex i x (op (MultiSimplex.zero n))))) = _
  rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
  rw [ihomVertex, ← SSet.yonedaEquiv_comp, ← curry_natural_right, Category.assoc,
    SSet.const_comp, directionVertices_map_objectVertex, ← ihomVertex, pre_app_ihomVertex,
    SSet.comp_const]

end MultiSimplicialSpace

end Canon
