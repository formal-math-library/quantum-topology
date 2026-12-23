import Canon.Lemmas.InfinityCat.Operators.PointwiseUnit
import Canon.Lemmas.PointedMorita.GridsAndFamilies
import Canon.Lemmas.PointedMorita.Proofs.RestrictionMaps

/-!
# The infinity-category of algebras on full grids

If the unit is initial, restriction to full grids is an equivalence from the infinity-category of
algebras on families of cells to that of algebras on full grids.

## Main definitions and results

* `FactorizationHomology.gridAlgebras`: algebras on full grids.
* `FactorizationHomology.FitTogether.isEquivalence_fullToFamily`: the equivalence.
-/

universe u

open CategoryTheory Opposite SSet Simplicial InfinityCat Operators

noncomputable section

namespace FactorizationHomology

variable {n : ℕ} {K : Fin n → SimplexCategory} {P : ObjectProperty (Over (DeltaN.of.{u} K))}
  {T : ObjectProperty (CellFamily.{u} K)}

/-- The maps on the full grids with the property `P` that send inert maps to coCartesian edges. -/
def gridAlgebras (P : ObjectProperty (Over (DeltaN.of.{u} K))) {V : SSet.{u}} (q : V ⟶ NFin.{u}) :
    Set (nerve P.FullSubcategoryᵒᵖ ⟶ V) :=
  {M | ∀ ⦃X Y : P.FullSubcategoryᵒᵖ⦄ (f : X ⟶ Y), DeltaN.IsInert f.unop.hom.left →
    IsCoCartesianEdge q ((nerve.edgeMk f).map M).edge}

/-- **Algebras on full grids are algebras on families of cells**, as infinity-categories, if the
unit is initial. -/
theorem FitTogether.isEquivalence_fullToFamily (h : FitTogether P T)
    (C : SymmetricMonoidalInfinityCategory.{u}) (hu : HasInitialUnit C.proj) :
    IsEquivalence (mapsOverMap (p := nerveMap (T.ι ⋙ CellFamily.index K))
      (p' := nerveMap ((P.ι ⋙ Over.forget _).op ⋙ DeltaN.cut n)) (nerveMap h.fullToFamily)
      (𝟙 C.total) rfl (Category.id_comp C.proj) (A := {N | CellFamily.IsAlgebra C.proj N})
      (A' := gridAlgebras P C.proj) fun _ hN _ _ =>
        h.isCoCartesianEdge_fullToFamily C.isSymmetricMonoidal hN) := by
  refine isEquivalence_mapsOverMap rfl {C | HasInitialUnit C.proj}
    (fun C hC L => hasInitialUnit_pointwise C L hC) (fun C => {N | CellFamily.IsAlgebra C.proj N})
    (fun C => gridAlgebras P C.proj) (fun C _ L φ hφ => ⟨fun hA k => ⟨?_, fun x m i hx =>
      (isCoCartesianEdge_pointwise_iff _).1 (hA.isCoCartesianEdge_proj x i hx) k⟩, fun hA =>
      ⟨hφ, fun x m i hx => (isCoCartesianEdge_pointwise_iff _).2 fun k =>
        (hA k).isCoCartesianEdge_proj x i hx⟩⟩)
    (fun C _ L φ _ hφ X Y f hf => (isCoCartesianEdge_pointwise_iff _).2 fun k => hφ k f hf)
    (fun C _ N hN X Y => h.isCoCartesianEdge_fullToFamily C.isSymmetricMonoidal hN)
    (fun C hC M hMi hM => ?_)
    (fun C hC N hN N' hN' _ _ => h.areNaturallyEquivalentOver C.isSymmetricMonoidal hC hN hN') C hu
  · rw [Category.assoc, pointwiseEvalMap_proj, hφ]
  · obtain ⟨N, hN, hNM⟩ := h.exists_isAlgebra C.isSymmetricMonoidal hC hM @hMi
    exact ⟨N, hN, hN.comp_eq, hNM⟩

end FactorizationHomology
