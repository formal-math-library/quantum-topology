/-
The 2-morphisms of spaces of composite algebras.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomPaths
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.ConstantEnds
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.DiagramRestrictions

/-!
# The 2-morphisms of spaces of composite algebras

The 2-morphisms between two 1-morphisms of composite algebras have diagrams with the same ends.  Two
2-morphisms are homotopic if an edge joins them that is constant at all ends.

## Main definitions and results

* `Supplements.twoIncl`: the inclusion of the 2-morphisms into the cells.
* `Supplements.π₀_mk_eq_of_edge`: edges of cells that give paths of 2-morphisms.
* `Supplements.twoDiagram`: the diagram of a 2-morphism.
* `Supplements.comap_inclAt_twoDiagram_eq`, `comap_endMap_twoDiagram_eq`: its ends.
-/

universe u v v' v''

noncomputable section

open CategoryTheory Opposite Simplicial SSet InfinityCat HigherCat HigherCat.Bridge MonoidalCategory
open CartesianMonoidalCategory (fst)
open Canon.MultiSimplicialSpace Published2.DuskinNerve
open Canon (MultiSimplex MultiSimplicialSpace)
open ComparisonTheorems.TCPresentation

namespace Supplements

section Indices

/-- The multi-index of 2-morphisms with two given entries. -/
abbrev double (a b : SimplexCategory) : MultiSimplex 3 :=
  (MultiSimplex.cons 2).obj (a, (MultiSimplex.cons 1).obj (b, MultiSimplex.zero 1))

variable {a a' b b' : SimplexCategory}

/-- The map of multi-indices of a map of the first entries. -/
abbrev leftMap (f : a' ⟶ a) : double a' b ⟶ double a b :=
  (MultiSimplex.cons 2).map (X := (a', _)) (Y := (a, _)) (f, 𝟙 _)

/-- The map of multi-indices of a map of the second entries. -/
abbrev rightMap (g : b' ⟶ b) : double a b' ⟶ double a b :=
  (MultiSimplex.cons 2).map (X := (a, _)) (Y := (a, _)) (𝟙 a,
    (MultiSimplex.cons 1).map (X := (b', _)) (Y := (b, _)) (g, 𝟙 _))

/-- The map of shapes of an end of the first entries. -/
theorem cellShapeMap_leftMap (p : Fin 2) :
    cellShapeMap.{u} (leftMap (b := ⦋1⦌) (SimplexCategory.δ p)) = endMap p ▷ Δ[1] :=
  (congrArg (_ ⊗ₘ ·) (SSet.stdSimplex.{u}.map_id ⦋1⦌)).trans (MonoidalCategory.tensorHom_id _ _)

/-- The maps of shapes of the ends of the second entries. -/
theorem cellShapeMap_rightMap :
    cellShapeMap.{u} (rightMap (a := a) (SimplexCategory.δ (1 : Fin 2))) = fst _ _ ≫ ι₀ ∧
      cellShapeMap.{u} (rightMap (a := a) (SimplexCategory.δ (0 : Fin 2))) = fst _ _ ≫ ι₁ := by
  have h (p : Fin 2) :
      cellShapeMap.{u} (rightMap (a := a) (SimplexCategory.δ p)) = _ ◁ stdSimplex.δ p :=
    (congrArg (· ⊗ₘ _) ((NDelta.overFunctor.{u} 1).map_id fun _ => a)).trans
      (MonoidalCategory.id_tensorHom _ _)
  obtain ⟨h₀, h₁⟩ := whiskerLeft_δ_comp (𝟙 (NDelta.over.{u} (fun _ : Fin 1 => a) ⊗ Δ[1]))
  rw [Category.comp_id, Category.comp_id] at h₀ h₁
  exact ⟨(h 1).trans h₀, (h 0).trans h₁⟩

end Indices

/-- The ends of a morphism. -/
theorem slice_map_eq_objectSimplex {n : ℕ} {X : MultiSimplicialSpace.{u} (n + 1)} {x y : X.Object}
    {k : MultiSimplex n} (z : ((Hom x y).obj (op k)) _⦋0⦌) (i : Fin 2) :
    ((X.slice.map (SimplexCategory.δ i).op).app (op k)).app _ z.1 =
      objectSimplex (![y, x] i) k := by
  obtain ⟨h₁, h₀⟩ := (mem_homSubcomplex_vertex_iff _ _ _ _).1 z.2
  fin_cases i
  exacts [h₀, h₁]

section Cells

variable {X : MultiSimplicialSpace.{u} 3} {x y : X.Object} (f g : (Hom x y).Object)

/-- The inclusion of the space of 2-morphisms into that of the cells. -/
def twoIncl : (Hom f g).obj (op (MultiSimplex.zero 1)) ⟶ X.obj (op (double ⦋1⦌ ⦋1⦌)) :=
  (homι f g).app _ ≫ (homι x y).app _

/-- The 2-morphisms have constant ends in both directions. -/
theorem hasConstantEnds_twoIncl :
    HasConstantEnds X 0 (twoIncl f g) ∧ HasConstantEnds X 1 (twoIncl f g) :=
  ⟨(hasConstantEnds_homι x y _).comp ((homι f g).app _),
    HasConstantEnds.succ (i := 0) (hasConstantEnds_homι f g _)⟩

variable {f g} {z z' : (Hom f g).Object}

/-- Two 2-morphisms are homotopic if an edge of cells joins them that is constant at the ends. -/
theorem π₀_mk_eq_of_edge (e : Edge ((twoIncl f g).app _ z) ((twoIncl f g).app _ z'))
    (h : ∀ i, SSet.yonedaEquiv.symm e.edge ≫ X.map (leftMap (SimplexCategory.δ i)).op =
      SSet.const ((X.map (leftMap (SimplexCategory.δ i)).op).app _ ((twoIncl f g).app _ z)))
    (h' : ∀ i, SSet.yonedaEquiv.symm e.edge ≫ X.map (rightMap (SimplexCategory.δ i)).op =
      SSet.const ((X.map (rightMap (SimplexCategory.δ i)).op).app _ ((twoIncl f g).app _ z))) :
    SSet.π₀.mk z = SSet.π₀.mk z' :=
  π₀_mk_hom_hom_eq e
    (fun i => (h i).trans (congrArg SSet.const (slice_map_eq_objectSimplex z.1 i)))
    fun i => (h' i).trans
      (congrArg SSet.const (congrArg Subtype.val (slice_map_eq_objectSimplex z i)))

end Cells

/-- Diagrams of chains that agree over a map agree over it at each place. -/
theorem comap_eval_eq {B : Type v} [Bicategory.{v', v''} B] {l : SimplexCategory} {K A : SSet.{u}}
    {φ : A ⟶ K} {H H' : Diagram K (Chains B l)} (i : Fin (l.len + 1)) (h : H.comap φ = H'.comap φ) :
    (Chains.eval i H).comap φ = (Chains.eval i H').comap φ :=
  congrArg (Chains.eval i) h

variable {B : Type v} [Bicategory.{v', v''} B] {X : MultiSimplicialSpace.{max v v' v''} 3}
  (j : X ⟶ (rowsAmbient (rows B) 1).obj (1 : ℕ)) {x y : X.Object} {f g : (Hom x y).Object}

/-- The diagram of a 2-morphism. -/
abbrev twoDiagram (z : (Hom f g).Object) : Diagram (cellShape (double ⦋1⦌ ⦋1⦌)) B :=
  Chains.eval (l := ⦋0⦌) 0 (pointDiagram j ((twoIncl f g).app _ z))

variable (z z' : (Hom f g).Object)

/-- The diagrams of the 2-morphisms with given source and target agree at the ends of the maps. -/
theorem comap_inclAt_twoDiagram_eq (p : Fin 2) :
    (twoDiagram j z).comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p)) =
      (twoDiagram j z').comap (inclAt _ (SSet.stdSimplex.obj₀Equiv.symm p)) := by
  have h := reindex_pointDiagram_eq (j := j) (w := rightMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ p))
    ((hasConstantEnds_twoIncl f g).2.map_eq (rightMap (SimplexCategory.const ⦋0⦌ ⦋1⦌ p)) rfl z z')
  exact comap_eval_eq 0 (comap_inclAt_eq (a := ⦋1⦌) (c := ⦋0⦌) p h)

/-- The diagrams of the 2-morphisms with given source and target agree at the ends of the
algebras. -/
theorem comap_endMap_twoDiagram_eq (p : Fin 2) :
    (twoDiagram j z).comap (endMap p ▷ Δ[1]) = (twoDiagram j z').comap (endMap p ▷ Δ[1]) := by
  have h := reindex_pointDiagram_eq (j := j) (w := leftMap (SimplexCategory.δ p))
    ((hasConstantEnds_twoIncl f g).1.map_eq (leftMap (SimplexCategory.δ p)) rfl z z')
  exact comap_eval_eq 0 (comap_endMap_eq (c := ⦋0⦌) p h)

end Supplements
