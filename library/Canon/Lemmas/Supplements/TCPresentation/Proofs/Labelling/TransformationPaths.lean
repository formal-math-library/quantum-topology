/-
Paths of 1-morphisms from transformations of their diagrams.
-/
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.PrescribedParts
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.BimoduleDiagrams
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.DiagramEdges
import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Labelling.HomPaths
import Canon.Lemmas.Checks.Proofs.MoritaMappingSpaces.AlgebraEnds
import Canon.Lemmas.Supplements.TCPresentation.Proofs.Transformations.DisjointParts

/-!
# Paths of 1-morphisms from transformations of their diagrams

Two 1-morphisms between the same algebras in `Rex_k` are homotopic if a transformation by
equivalences joins their diagrams that is isomorphic to an identity at both ends.

## Main definitions and results

* `Supplements.oneIndex`, `Supplements.endIndex`: the multi-index of the 1-morphisms and its
  ends.
* `Supplements.isUnitCell_of_iso`: equivalences over identities are stable under isomorphism.
* `Supplements.π₀_mk_hom_eq_of_trans`: the path of a transformation.
-/

universe w u

open CategoryTheory Simplicial SSet Bicategory Published2.DuskinNerve Opposite
open MonoidalCategoryStruct (tensorObj whiskerRight)
open CartesianMonoidalCategory (fst)
open ComparisonTheorems.TCPresentation ComparisonTheorems.TCPresentation.Diagrams
open Canon (MultiSimplex)
open Canon.MultiSimplicialSpace HigherCat HigherCat.Bridge InfinityCat CobordismLow.DualLink

namespace Supplements

/-- The multi-index of the 1-morphisms. -/
abbrev oneIndex : MultiSimplex 3 :=
  (MultiSimplex.cons 2).obj (⦋1⦌, MultiSimplex.zero 2)

/-- The inclusion of an end in the multi-index of the 1-morphisms. -/
abbrev endIndex (p : Fin 2) : (MultiSimplex.cons 2).obj (⦋0⦌, MultiSimplex.zero 2) ⟶ oneIndex :=
  (MultiSimplex.cons 2).map (X := (⦋0⦌, MultiSimplex.zero 2)) (Y := (⦋1⦌, MultiSimplex.zero 2))
    (SimplexCategory.δ p, 𝟙 _)

section Ends

/-- The two ends of the edge are disjoint parts of it. -/
theorem endMap_injective (n : SimplexCategoryᵒᵖ) : Function.Injective
    fun p : Σ _ : Fin 2, (chainShape.{u} 0).obj n => (endMap p.1).app n p.2 := by
  let d : Fin 2 → ((fun _ => ⦋0⦌ : Fin 1 → SimplexCategory) ⟶ fun _ => ⦋1⦌) :=
    fun v _ => SimplexCategory.δ v
  have hd : ∀ v i, Mono (d v i) := fun v i => inferInstanceAs (Mono (SimplexCategory.δ v))
  have hne {v v' : Fin 2} (hv : v ≠ v') (x y) : d v 0 x ≠ d v' 0 y := fun h =>
    hv (Fin.succAbove_left_injective (funext fun t => by
      obtain rfl : x = t := Subsingleton.elim (α := Fin 1) _ _
      obtain rfl : x = y := Subsingleton.elim (α := Fin 1) _ _
      exact h))
  rintro ⟨v, x⟩ ⟨v', y⟩ h
  obtain rfl : v = v' := by
    by_contra hv
    exact Checks.MoritaMapping.overMap_app_ne.{u} (i := 0) (hne hv) n x y h
  have := Checks.MoritaMapping.mono_overMap.{u} (d v) (hd v)
  exact congrArg _ ((mono_iff_injective _).1 (((NatTrans.mono_iff_mono_app _).1 this) n) h)

/-- The two ends of the shape of the diagrams of 1-morphisms are disjoint parts of it. -/
theorem cellShapeMap_endIndex_injective (n : SimplexCategoryᵒᵖ) :
    Function.Injective fun p : Σ _ : Fin 2, (cellShape.{u}
      ((MultiSimplex.cons 2).obj (⦋0⦌, MultiSimplex.zero 2))).obj n =>
        (cellShapeMap (endIndex p.1)).app n p.2 := by
  rintro ⟨v, x, x'⟩ ⟨v', y, y'⟩ h
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 (endMap_injective n (a₁ := ⟨v, x⟩) (a₂ := ⟨v', y⟩)
    (congrArg Prod.fst h))
  obtain rfl := eq_of_heq h'
  obtain rfl : x' = y' := SSet.stdSimplex.ext _ _ fun _ => Subsingleton.elim (α := Fin 1) _ _
  rfl

end Ends

variable {k : Type w} [Field k]

/-- A 1-cell isomorphic to an equivalence over an identity is one. -/
theorem isUnitCell_of_iso {l : SimplexCategory} {a b : Chains (RexOp.{w} k) l} {F G : a ⟶ b}
    (e : F ≅ G) (hF : IsUnitCell F) : IsUnitCell G := by
  obtain ⟨h₂, h₀, h₁⟩ := δ_cellTriangle (ρ_ F ≪≫ e)
  have key := Canon.isEquivalenceEdge_triangle (cellTriangle (ρ_ F ≪≫ e))
    (h₀ ▸ isEquivalenceEdge_cellEdge (λ_ (𝟙 b)) (λ_ (𝟙 b)))
  rw [h₂, h₁] at key
  exact ⟨key.1 hF.1, (congrArg _ (baseMap_eq (RexOp.proj k) (e.inv.app 0))).trans hF.2⟩

variable {Y T : SegalGamma ⥤ NUpleSimplicialSpace.{w + 2} (1 + 1 + 1)}
  {ι : Y ⟶ rowsAmbient (rows (RexOp.{w} k)) 1} (hι : IsAlgRowsEmbedding (rexProj k) ι) {i : T ⟶ Y}
  (hi : ∀ K, IsComponentInclusion ((i.app (1 : ℕ)).app K))
  {x y : ((toGammaSpace T).level 1).Object} {f g : (Hom x y).Object}

include hι hi

/-- Two 1-morphisms between the same objects are homotopic if a diagram over a cylinder with trivial
1-cells that is constant over both ends joins their diagrams. -/
theorem π₀_mk_hom_eq_of_diagram
    {Z : Diagram (tensorObj (cellShape oneIndex) Δ[1]) (Chains (RexOp.{w} k) ⦋0⦌)}
    (h₀ : Z.comap ι₀ = partDiagram ι i (K := oneIndex) f.1)
    (h₁ : Z.comap ι₁ = partDiagram ι i (K := oneIndex) g.1)
    (hZ : ∀ s, IsUnitCell (Z.map (prodEdge (.id s) edge₁)))
    (hc : ∀ p : Fin 2, ∃ Z' : Diagram _ _, Z.comap (whiskerRight (cellShapeMap (endIndex p)) Δ[1]) =
      Z'.comap (fst _ _)) : SSet.π₀.mk f = SSet.π₀.mk g := by
  obtain ⟨e, he⟩ := exists_edge_of_diagram hι hi (K := oneIndex) h₀ h₁ hZ
  refine π₀_mk_hom_eq e fun p => ?_
  obtain ⟨Z', hZ'⟩ := hc p
  have hw : ((toGammaSpace T).level 1).map (endIndex p).op = (T.obj (1 : ℕ)).map (endIndex p).op :=
    toGammaSpace_level_map 1 (endIndex p).op
  have hf (f : (Hom x y).Object) : ((T.obj (1 : ℕ)).map (endIndex p).op).app _ f.1 =
      objectSimplex (![y, x] p) (MultiSimplex.zero 2) := by
    rw [← hw]
    refine ((mem_homSubcomplex_iff_ends _).1 f.2 p).trans ?_
    rw [SimplexCategory.hom_zero_zero (SimplexCategory.const _ _ 0), op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have : IsIso (endIndex p 2) := inferInstanceAs (IsIso (𝟙 (⦋0⦌ : SimplexCategory)))
  have key := he (endIndex p) Z' ((hf f).trans (hf g).symm) hZ'
  rw [hf f, ← hw] at key
  exact key

/-- Two 1-morphisms between the same objects are homotopic if a transformation by equivalences over
identities that is isomorphic to an identity at both ends joins their diagrams. -/
theorem π₀_mk_hom_eq_of_trans {σ : Diagrams.mk (partDiagram ι i (K := oneIndex) f.1) ⟶
      Diagrams.mk (partDiagram ι i (K := oneIndex) g.1)} (hσ : ∀ s, IsUnitCell (σ.app s))
    (h : ∀ p : Fin 2, ∃ h, Nonempty (restrictMap (cellShapeMap (endIndex p)) σ ≅ eqToHom h)) :
    SSet.π₀.mk f = SSet.π₀.mk g := by
  choose h α using h
  obtain ⟨σ', β, hσ'⟩ := exists_restrictMap_eq _ (cellShapeMap_endIndex_injective _) σ _
    fun p => (α p).some
  obtain ⟨Z, hZ, hZ'⟩ := exists_curry_eq_arrowDiagram_of_parts _ h hσ'
    cellShapeMap_endIndex_injective
  refine π₀_mk_hom_eq_of_diagram hι hi (Z := Z) ?_ ?_ (fun s => ?_) fun p => ⟨_, hZ' p⟩
  · exact (comap_ι₀_eq Z).trans (congrArg (fun W => (W.obj (stdSimplex.obj₀Equiv.symm 0)).as) hZ)
  · exact (comap_ι₁_eq Z).trans (congrArg (fun W => (W.obj (stdSimplex.obj₀Equiv.symm 1)).as) hZ)
  · have key {W : Diagram Δ[1] (Diagrams (cellShape.{w + 2} oneIndex) (Chains (RexOp.{w} k) ⦋0⦌))}
        (hW : W = arrowDiagram σ') : IsUnitCell ((W.map edge₁).app s) := by
      subst hW
      exact isUnitCell_of_iso (isoApp β s) (hσ s)
    exact key hZ

end Supplements
