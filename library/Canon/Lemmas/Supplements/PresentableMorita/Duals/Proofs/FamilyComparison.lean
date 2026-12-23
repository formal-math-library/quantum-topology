import Canon.CobordismLurie.HomotopyBicategory.Proofs.Comparison
import Canon.Lemmas.Supplements.PresentableMorita.Duals.FamilyBicategory
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.ArrowClasses
import Canon.Lemmas.Supplements.PresentableMorita.Duals.Proofs.FamilyReading

/-!
# The homotopy bicategory and the pinned space of the chains

The homotopy bicategory of a simplicial infinity-category with the Segal condition compares with the
pinned space of its chains, and the comparison is an equivalence on the categories of morphisms.

## Main definitions and results

* `Supplements.familyReading`: the simplices with given vertices, read in the pinned space.
* `Supplements.isEquivalence_hom_familyReading`: it is an equivalence on categories of morphisms.
* `Supplements.familyComparison`: the comparison.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
open HigherCat HigherCat.Bridge InfinityCat CobordismLurie CobordismLurie.HomotopyBicategory
open CobordismLow.DimensionTwo.DualPart

noncomputable section

namespace Supplements

variable {Φ : SimplicialObject SSet.{u}} (hΦ : IsSegalFamily Φ)

include hΦ in
/-- The chains of the simplices of each dimension form a complete Segal space. -/
theorem IsSegalFamily.isCompleteSegalSpace_chains (k : SimplexCategoryᵒᵖ) :
    IsCompleteSegalSpace ((chains Φ).obj k) :=
  have := hΦ.quasicategory_obj k
  isCompleteSegalSpace_chains_row k

include hΦ in
/-- The pinned space of the chains is marked by the objects. -/
theorem IsSegalFamily.isMarked_pinned : IsMarked (pinnedMark (chains Φ)) :=
  HigherCat.Bridge.isMarked_pinned (fun k => (hΦ.isCompleteSegalSpace_chains k).1)
    hΦ.isSegalSpace_chains_column

include hΦ in
/-- The chains of simplices with given vertices form a Segal space. -/
theorem IsSegalFamily.isSegalSpace_simplicesWith (s : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌)) :
    IsSegalSpace (classifyingDiagram (simplicesWith Φ s.len s.vert : SSet.{u})) :=
  have := hΦ.quasicategory_simplicesWith s
  (AdditionalLemmas.InfinityTwo.isCompleteSegalSpace_classifyingDiagram _).1

/-- The points of the pinned space given by simplices have the marks of the vertices. -/
theorem pinnedMarks_toPinned (s : LabelledSimplex (Φ _⦋0⦌ _⦋0⦌))
    (x : ((classifyingDiagram (simplicesWith Φ s.len s.vert : SSet.{u})) _⦋0⦌) _⦋0⦌) :
    pinnedMarks (chains Φ) (((toPinned s).app (op ⦋0⦌)).app (op ⦋0⦌) x) =
      fun j => chainPoint (s.vert j) := by
  rw [← toMarkFibre_ι]
  exact pinnedMarks_markFibreι (((toMarkFibre s).app (op ⦋0⦌)).app (op ⦋0⦌) x)

/-- The simplices with given vertices, read in the pinned space of the chains. -/
def familyReading : DiagramReading (familyDiagram Φ) hΦ.isMarked_pinned where
  mark a := ⟨chainPoint a⟩
  real s := pointsFunctor (hΦ.isSegalSpace_simplicesWith s) (constantPoints _) ⋙
    HoPoint.map (toPinned s)
  natural {s t} f := by
    have h₁ := hoFunctor_map_comp_pointsFunctor (hZ := hΦ.isSegalSpace_simplicesWith t)
      (hZ' := hΦ.isSegalSpace_simplicesWith s) (simplicesWithMap f)
      (classifyingDiagramMap (simplicesWithMap f)) (constantPoints_naturality (simplicesWithMap f))
    have h₂ := congrArg (HoPoint.map (hZ := hΦ.isSegalSpace_simplicesWith t)
      (hZ' := hΦ.isMarked_pinned.isPinned.segal s.len)) (classifyingDiagramMap_toPinned f)
    rw [HoPoint.map_comp (hZ' := hΦ.isSegalSpace_simplicesWith s),
      HoPoint.map_comp (hZ' := hΦ.isMarked_pinned.isPinned.segal t.len)] at h₂
    exact (congrArg (· ⋙ HoPoint.map (toPinned s)) h₁).trans
      (congrArg (pointsFunctor (hΦ.isSegalSpace_simplicesWith t) (constantPoints _) ⋙ ·) h₂)
  marks s x i := (pinnedMarks_apply (chains Φ) _ i).symm.trans
    (congrFun (pinnedMarks_toPinned s _) i)

include hΦ in
/-- The fibre over the marks of two objects has Kan complexes as levels. -/
theorem IsSegalFamily.kanComplex_markFibre {N : ℕ} (v : Fin (N + 1) → levelPoint (chains Φ) 0)
    (m : SimplexCategoryᵒᵖ) : SSet.KanComplex ((markFibre (chains Φ) v).obj m) := by
  have := (hΦ.isCompleteSegalSpace_chains (op ⦋N⦌)).1.kanComplex_obj m
  have := (hΦ.isCompleteSegalSpace_chains (op ⦋0⦌)).1.kanComplex_obj m
  have : SSet.KanComplex ((vertexRows (chains Φ _⦋0⦌) _⦋N⦌).obj m) :=
    kanComplex_vertexPower (op ⦋N⦌) _
  have : SSet.KanComplex (((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{u})).obj m) :=
    kanComplex_stdSimplex_zero
  exact kanComplex_hoPullback _ _

include hΦ in
/-- Chains of arrows with given ends have the same classes as their points in the pinned space. -/
theorem IsSegalFamily.bijective_mapπ₀_toPinned (a b : Φ _⦋0⦌ _⦋0⦌) (x y) :
    Function.Bijective (SSet.mapπ₀ (mapSpace.map (toPinned (LabelledSimplex.pair a b)) x y)) := by
  have h₁ := (isWeakEquivalence_mapSpace_map (toMarkFibre (LabelledSimplex.pair a b))
    (fun m => hΦ.isWeakEquivalence_toMarkFibre a b _)
    (fun m => (hΦ.isSegalSpace_simplicesWith _).1 m) (fun m => hΦ.kanComplex_markFibre _ _)
    x y).bijective_mapπ₀
  have h₂ := bijective_mapπ₀_markFibreι (fun k => (hΦ.isCompleteSegalSpace_chains k).1)
    (fun j => chainPoint ((LabelledSimplex.pair a b).vert j))
    (((toMarkFibre (LabelledSimplex.pair a b)).app (op ⦋0⦌)).app (op ⦋0⦌) x)
    (((toMarkFibre (LabelledSimplex.pair a b)).app (op ⦋0⦌)).app (op ⦋0⦌) y)
  suffices h : ∀ φ, toMarkFibre (LabelledSimplex.pair a b) ≫ markFibreι (chains Φ) _ = φ →
      Function.Bijective (SSet.mapπ₀ (mapSpace.map φ x y)) from h _ (toMarkFibre_ι _)
  rintro _ rfl
  rw [← mapSpace.map_comp]
  exact (congrArg Function.Bijective (funext fun c => SSet.mapπ₀_comp_apply _ _ c)).mpr (h₂.comp h₁)

/-- The reading is an equivalence on every category of morphisms. -/
theorem isEquivalence_hom_familyReading (a b : Φ _⦋0⦌ _⦋0⦌) :
    ((familyReading hΦ).hom a b).IsEquivalence := by
  let s := LabelledSimplex.pair a b
  have := hΦ.quasicategory_simplicesWith s
  let G : level (familyDiagram Φ) s ⥤ HoPoint (hΦ.isSegalSpace_simplicesWith s) :=
    pointsFunctor (hΦ.isSegalSpace_simplicesWith s) (constantPoints _)
  have : G.IsEquivalence :=
    isEquivalence_pointsFunctor_constantPoints (hΦ.isSegalSpace_simplicesWith s)
  refine isEquivalence_of_comp_pointFunctor (toPinned s) G (Iso.refl _)
    (hΦ.bijective_mapπ₀_toPinned a b) fun e => ?_
  have he : pinnedMarks (chains Φ) (N := 1) (b := 0) e.edge = fun j => chainPoint (s.vert j) := by
    refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩) <;> rw [pinnedMarks_apply]
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark (chains Φ)) (levelMap θ e.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 = SimplexCategory.δ 1)).trans e.start_eq
    · exact (congrArg (fun θ : ⦋0⦌ ⟶ ⦋1⦌ => markOf (pinnedMark (chains Φ)) (levelMap θ e.edge))
        (by decide : SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 = SimplexCategory.δ 0)).trans e.end_eq
  obtain ⟨w, hw⟩ := mem_range_markFibreι (Y := chains Φ) e.edge he
  obtain ⟨z, hz⟩ := (hΦ.isWeakEquivalence_toMarkFibre a b (op ⦋0⦌)).bijective_mapπ₀.2 (SSet.π₀.mk w)
  obtain ⟨z, rfl⟩ := SSet.π₀.mk_surjective z
  refine ⟨z, ?_⟩
  rw [SSet.mapπ₀_mk] at hz
  have h := congrArg
    (SSet.mapπ₀ ((markFibreι (chains Φ) fun j => chainPoint (s.vert j)).app (op ⦋0⦌))) hz
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, hw] at h
  rw [← toMarkFibre_ι]
  exact h

/-- The comparison of the homotopy bicategory with that of the pinned space of the chains. -/
def familyComparison : MarkedComparison (FamilyBicat hΦ) hΦ.isMarked_pinned where
  obj a := (familyReading hΦ).mark a
  hom a b := (familyReading hΦ).hom a b
  unit a := (familyReading hΦ).unit FamilyBicat.base a
  comp f g := (familyReading hΦ).comp hΦ.isSegalDiagram f g
  comp_left f _ _ ψ := (familyReading hΦ).comp_left hΦ.isSegalDiagram f ψ
  comp_right φ g := (familyReading hΦ).comp_right hΦ.isSegalDiagram φ g
  associator f g k := by
    obtain ⟨ω, A, B, C, θ, h, h₁, h₂⟩ :=
      (familyReading hΦ).exists_bracket_assocIso hΦ.isSegalDiagram f g k
    exact ⟨3, ω, 0, 1, 2, 3, by decide, by decide, by decide, A, B, C, θ, h, h₁, h₂⟩
  leftUnitor f := (familyReading hΦ).exists_bracket_leftIso hΦ.isSegalDiagram FamilyBicat.base f
  rightUnitor f := (familyReading hΦ).exists_bracket_rightIso hΦ.isSegalDiagram FamilyBicat.base f

end Supplements

end
