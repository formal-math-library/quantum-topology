/-
Maps of the spaces of simplices over given objects.
-/
import Canon.CobordismLurie.HomotopyBicategory.Diagram.Bicategory
import Canon.Lemmas.StatementNotions.HomotopyBicategory.DiagramMap

/-!
# Maps of the spaces of simplices over given objects

A map of (n+1)-uple simplicial spaces induces maps of the spaces of simplices of the first
direction over given objects and over their images; they commute with the operators of that
direction. For n-fold Segal spaces they give a map of the diagrams of homotopy categories.

## Main definitions and results

* `StatementNotions.simplexSpaceMap φ h`: the map of spaces of simplices.
* `StatementNotions.simplexMap_comp_simplexSpaceMap`: it commutes with faces and degeneracies.
* `StatementNotions.simplexDiagramMap φ hX hY`: the map of diagrams of homotopy categories.
-/

universe u v w

open CategoryTheory Simplicial Opposite MonoidalCategory CartesianMonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace CobordismLurie

namespace StatementNotions

section Tuple

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] {M M' M'' : C}

/-- The power of a map. -/
def tupleMap (f : M ⟶ M') : ∀ N : ℕ, tuplePow M N ⟶ tuplePow M' N
  | 0 => f
  | N + 1 => f ⊗ₘ tupleMap f N

/-- The entries of the power of a map. -/
theorem tupleMap_pr (f : M ⟶ M') :
    ∀ {N : ℕ} (i : Fin (N + 1)), tupleMap f N ≫ tuplePr M' i = tuplePr M i ≫ f
  | 0, i => by simp [tupleMap, tuplePr]
  | N + 1, i => by
    refine Fin.cases (tensorHom_fst _ _) (fun j => ?_) i
    show (f ⊗ₘ tupleMap f N) ≫ snd M' _ ≫ tuplePr M' j = (snd M _ ≫ tuplePr M j) ≫ f
    rw [tensorHom_snd_assoc, tupleMap_pr f j, Category.assoc]

/-- The power of a map commutes with a choice of entries. -/
theorem tupleLift_comp_tupleMap (f : M ⟶ M') {K N : ℕ} (k : Fin (K + 1) → Fin (N + 1)) :
    (tupleLift fun i => tuplePr M (k i)) ≫ tupleMap f K =
      tupleMap f N ≫ tupleLift fun i => tuplePr M' (k i) :=
  tuple_hom_ext fun i => by
    rw [Category.assoc, tupleMap_pr, Category.assoc, tupleLift_pr, ← Category.assoc, tupleLift_pr,
      tupleMap_pr]

/-- The power of an identity. -/
theorem tupleMap_id : ∀ N : ℕ, tupleMap (𝟙 M) N = 𝟙 _
  | 0 => rfl
  | N + 1 => by rw [tupleMap, tupleMap_id N, id_tensorHom_id]

/-- The power of a composite. -/
theorem tupleMap_comp (f : M ⟶ M') (g : M' ⟶ M'') :
    ∀ N : ℕ, tupleMap (f ≫ g) N = tupleMap f N ≫ tupleMap g N
  | 0 => rfl
  | N + 1 => by rw [tupleMap, tupleMap_comp f g N, tupleMap, tupleMap, tensorHom_comp_tensorHom]

end Tuple

section Spaces

variable {n : ℕ} {X Y Z : NUpleSimplicialSpace.{u} (n + 1)}

/-- The map that `φ` induces from the space of simplices over the objects `x` to that over their
images `y`. On the spaces of arrows it is `homSpaceMap`. -/
noncomputable def simplexSpaceMap (φ : X ⟶ Y) {N : ℕ} {x : Fin (N + 1) → X.Obj}
    {y : Fin (N + 1) → Y.Obj} (h : ∀ i, objMap φ (x i) = y i) :
    simplexSpace X x ⟶ simplexSpace Y y :=
  hoPullbackFunctor.map ((curryMap φ).app (op ⦋N⦌)) (𝟙 _) (tupleMap ((curryMap φ).app (op ⦋0⦌)) N)
    (tuple_hom_ext fun i => by
      rw [Category.assoc, tupleMap_pr, Category.assoc, ← Category.assoc, tupleLift_pr, tupleLift_pr]
      exact curryMap_naturality φ _)
    (tuple_hom_ext fun i => by
      rw [Category.assoc, tupleMap_pr, Category.id_comp, ← Category.assoc, tupleLift_pr,
        tupleLift_pr, objPoint_comp_curryMap, h i])

/-- The maps of spaces of simplices commute with the operators of the first direction. -/
theorem simplexMap_comp_simplexSpaceMap (φ : X ⟶ Y) {M N : ℕ} {x : Fin (M + 1) → X.Obj}
    {y : Fin (M + 1) → Y.Obj} {x' : Fin (N + 1) → X.Obj} {y' : Fin (N + 1) → Y.Obj}
    (h : ∀ i, objMap φ (x i) = y i) (h' : ∀ i, objMap φ (x' i) = y' i)
    (f : (⟨M, x⟩ : LabelledSimplex X.Obj) ⟶ ⟨N, x'⟩)
    (g : (⟨M, y⟩ : LabelledSimplex Y.Obj) ⟶ ⟨N, y'⟩) (e : f.1 = g.1) :
    simplexMap (s := ⟨M, x⟩) (t := ⟨N, x'⟩) X f ≫ simplexSpaceMap φ h =
      simplexSpaceMap φ h' ≫ simplexMap (s := ⟨M, y⟩) (t := ⟨N, y'⟩) Y g := by
  obtain ⟨f, hf⟩ := f
  obtain ⟨g, hg⟩ := g
  obtain rfl : f = g := e
  refine (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  apply hoPullbackFunctor.map_congr
  · exact curryMap_naturality φ f.op
  · rfl
  · exact tupleLift_comp_tupleMap _ _

/-- The identity induces the identity. -/
theorem simplexSpaceMap_id {N : ℕ} (x : Fin (N + 1) → X.Obj) :
    simplexSpaceMap (𝟙 X) (x := x) (y := x) (fun _ => rfl) = 𝟙 (simplexSpace X x) := by
  have h₁ : (curryMap (𝟙 X)).app (op ⦋N⦌) = 𝟙 _ := by rw [curryMap_id]; rfl
  have h₀ : tupleMap ((curryMap (𝟙 X)).app (op ⦋0⦌)) N = 𝟙 _ := by
    rw [curryMap_id]
    exact tupleMap_id N
  unfold simplexSpaceMap
  rw [hoPullbackFunctor.map_congr _ _ h₁ rfl h₀]
  ext K : 2
  exact hoPullback.map_id _ _

/-- A composite induces the composite. -/
theorem simplexSpaceMap_comp (φ : X ⟶ Y) (ψ : Y ⟶ Z) {N : ℕ} {x : Fin (N + 1) → X.Obj}
    {y : Fin (N + 1) → Y.Obj} {z : Fin (N + 1) → Z.Obj} (h : ∀ i, objMap φ (x i) = y i)
    (h' : ∀ i, objMap ψ (y i) = z i) (h'' : ∀ i, objMap (φ ≫ ψ) (x i) = z i) :
    simplexSpaceMap (φ ≫ ψ) h'' = simplexSpaceMap φ h ≫ simplexSpaceMap ψ h' := by
  refine Eq.trans ?_ (hoPullbackFunctor.map_comp _ _ _ _ _ _ _ _ _ _).symm
  apply hoPullbackFunctor.map_congr
  · rw [curryMap_comp]; rfl
  · exact (Category.comp_id _).symm
  · rw [curryMap_comp]; exact tupleMap_comp _ _ N

end Spaces

variable {n : ℕ} {X Y : NUpleSimplicialSpace.{u} (n + 2)}

/-- The map of diagrams of homotopy categories of the spaces of simplices that a map of n-fold
Segal spaces induces. -/
noncomputable def simplexDiagramMap (φ : X ⟶ Y) (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y) :
    DiagramMap (simplexDiagram hX).toFunctor (simplexDiagram hY).toFunctor (objMap φ) :=
  ⟨fun h => FirstHoCat.map (simplexSpaceMap φ h), fun h h' f g e =>
    (FirstHoCat.map_comp _ _).symm.trans ((congrArg (fun q => FirstHoCat.map q)
      (simplexMap_comp_simplexSpaceMap φ h h' f g e)).trans (FirstHoCat.map_comp _ _))⟩

/-- The map of diagrams preserves the chosen objects over the 0-simplices. -/
theorem simplexDiagramMap_basePoint (φ : X ⟶ Y) (hX : IsNFoldSegal X) (hY : IsNFoldSegal Y)
    (a : X.Obj) : ((simplexDiagramMap φ hX hY).vertex a).obj (HomotopyBicategory.basePoint hX a) =
      HomotopyBicategory.basePoint hY (objMap φ a) :=
  (Functor.congr_obj ((simplexDiagramMap φ hX hY).2 (DiagramMap.image_point _ a)
    (DiagramMap.image_pair _ a a) ((LabelledSimplex.pair a a).vertex 0)
    ((LabelledSimplex.pair (objMap φ a) (objMap φ a)).vertex 0) rfl) ⟨X.idHom a⟩).trans
    (congrArg (fun f => (pr (simplexDiagram hY).toFunctor
      ((LabelledSimplex.pair (objMap φ a) (objMap φ a)).vertex 0)).obj ⟨f⟩)
      (objMap_homSpaceMap_idHom φ a))

end StatementNotions
