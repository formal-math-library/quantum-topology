import Canon.Lemmas.LanglandsSpectral.RK1.ArrowGrowth
import Canon.Lemmas.LanglandsStatement.LocalSystems.FieldPoints.SectionsAdjunct
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.LocalSystemsP1.DiscreteRigidified.Evaluation

/-!
# Evaluation at a section from the sections along a generating diagram

Let a family `f` of maps out of `N` have sections over the common ends of two families of arrows
out of the parameter and the diagram generating `N`, and let the value of a section `σ` of `N` be
the element of the diagram at one choice of elements.  Then the value of `f` at `σ`, moved along
the first arrow, and the section there are both homotopic to the value of `f` at the moved triple.

## Main results

* `LanglandsSpectral.exists_homotopies_evalSection`: the two homotopies.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open SSet.ArrowRetraction InfinityCat InfinityCat.mappingFibration
  SatakeTheory.RankOne.InfinityCat.mappingFibration

noncomputable section

namespace SatakeTheory.RankOne.LanglandsSpectral

open _root_.LanglandsSpectral

variable {S : SSet.{u}} {N W K T : Over S}
  (ρ : arrowTriples N.hom (𝟙 S) ⟶ N.left) (hρ : ρ ≫ N.hom = arrowTriples.hom N.hom (𝟙 S))
  (u : K ⟶ N) (α β : T.left ⊗ K.left ⟶ (ihom (Δ[1] : SSet.{u})).obj S)
  (hα : α ≫ arrowSource S = fst T.left K.left ≫ T.hom)
  (hβ : β ≫ arrowSource S = snd T.left K.left ≫ K.hom)
  (hαβ : β ≫ arrowTarget S = α ≫ arrowTarget S)

/-- **Evaluation at a section from the sections.**  Along a choice `c` of elements with the value
of `σ`, the value at `σ` moved along the first arrows and the section at the elements are both
homotopic to one map: the first homotopy lies over the arrows, the second over their common
ends. -/
theorem exists_homotopies_evalSection
    (hρc : constTriple N.hom (𝟙 S) ≫ ρ = pullback.fst N.hom (𝟙 S))
    (σ : Over.mk (𝟙 S) ⟶ N) (c : T.left ⟶ T.left ⊗ K.left) (hc : c ≫ fst _ _ = 𝟙 _)
    (hcσ : c ≫ snd _ _ ≫ u.left = (c ≫ β) ≫ source S ≫ σ.left)
    (f : T ⟶ mappingFibration N W) :
    ∃ (v : T.left ⟶ W.left) (H₁ H₂ : T.left ⊗ Δ[1] ⟶ W.left),
      (SSet.ι₀ ≫ H₁ = (f ≫ evalSection σ W).left ∧ SSet.ι₁ ≫ H₁ = v ∧
        H₁ ≫ W.hom = toHomotopy (c ≫ α)) ∧
      (SSet.ι₀ ≫ H₂ = c ≫ sectionsAdjunct ρ hρ u α β hα hβ hαβ f ∧ SSet.ι₁ ≫ H₂ = v ∧
        H₂ ≫ W.hom = fst _ _ ≫ (c ≫ α) ≫ target S) := by
  let g := c ≫ α
  let b := c ≫ β
  have hσ : σ.left ≫ N.hom = 𝟙 S := Over.w σ
  have hg : g ≫ source S = T.hom := by
    rw [Category.assoc, hα, reassoc_of% hc]
  have hb : b ≫ target S = g ≫ target S := by
    rw [Category.assoc, hαβ, Category.assoc]
  -- the moved triple
  let m : T.left ⟶ arrowTriples T.hom N.hom :=
    triplesLift T.hom N.hom (𝟙 _) g ((g ≫ target S) ≫ σ.left)
      ((Category.id_comp _).trans hg.symm) (by rw [Category.assoc, Category.assoc, hσ]; simp)
  -- growing the arrow
  let P₁ : T.left ⊗ Δ[1] ⟶ arrowTriples T.hom N.hom :=
    triplesLift T.hom N.hom (fst _ _) (grow g) (toHomotopy g ≫ σ.left)
      (by rw [grow_source, hg]) (by rw [grow_target, Category.assoc, hσ, Category.comp_id])
  -- shrinking the arrow of the element
  let P₃ : T.left ⊗ Δ[1] ⟶ arrowTriples N.hom (𝟙 S) :=
    triplesLift N.hom (𝟙 S) (toHomotopy b ≫ σ.left) (shrink b) (fst _ _ ≫ g ≫ target S)
      (by rw [shrink_source, Category.assoc, hσ, Category.comp_id])
      (by rw [shrink_target, hb, Category.comp_id])
  have hM : (P₃ ≫ ρ) ≫ N.hom = fst _ _ ≫ g ≫ target S := by
    rw [Category.assoc, hρ]
    exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans (Category.comp_id _)
  let P₂ : T.left ⊗ Δ[1] ⟶ arrowTriples T.hom N.hom :=
    triplesLift T.hom N.hom (fst _ _) (fst _ _ ≫ g) (P₃ ≫ ρ)
      (by rw [Category.assoc, hg]) (by rw [hM, Category.assoc])
  have h10 : SSet.ι₀ ≫ P₁ = sectionTriple T σ := by
    refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, SSet.ι₀_fst, sectionTriple, Category.assoc,
        constTriple_point, pullback.lift_fst]
    · rw [Category.assoc, triplesLift_arrow, ι₀_grow, hg, sectionTriple, Category.assoc,
        constTriple_arrow, pullback.lift_fst_assoc, Category.id_comp]
    · rw [Category.assoc, triplesLift_end, ← Category.assoc, ← comp_source, hg, sectionTriple,
        Category.assoc, constTriple_end, pullback.lift_snd]
  have h11 : SSet.ι₁ ≫ P₁ = m := by
    refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, SSet.ι₁_fst, triplesLift_point]
    · rw [Category.assoc, triplesLift_arrow, ι₁_grow, triplesLift_arrow]
    · rw [Category.assoc, triplesLift_end, triplesLift_end, ← Category.assoc, ← comp_target]
  have h30 : SSet.ι₀ ≫ P₃ ≫ ρ = c ≫ movedPoint ρ u α β hβ hαβ := by
    rw [movedPoint, ← Category.assoc SSet.ι₀, ← Category.assoc c]
    refine congrArg (· ≫ ρ) (triples_ext ?_ ?_ ?_)
    · refine Eq.trans ?_ ((Category.assoc c _ _).trans
        (congrArg (c ≫ ·) (triplesLift_point _ _ _ _ _ _ _))).symm
      rw [Category.assoc, triplesLift_point, ← Category.assoc, ← comp_source, hcσ, Category.assoc]
    · rw [Category.assoc, triplesLift_arrow, ι₀_shrink, Category.assoc, triplesLift_arrow]
    · refine Eq.trans ?_ ((Category.assoc c _ _).trans
        (congrArg (c ≫ ·) (triplesLift_end _ _ _ _ _ _ _))).symm
      rw [Category.assoc, triplesLift_end, SSet.ι₀_fst_assoc]
      exact Category.assoc _ _ _
  have h31 : SSet.ι₁ ≫ P₃ ≫ ρ = (g ≫ target S) ≫ σ.left := by
    have e : SSet.ι₁ ≫ P₃ = pullback.lift ((g ≫ target S) ≫ σ.left) (g ≫ target S)
        (by rw [Category.assoc, hσ]) ≫ constTriple N.hom (𝟙 S) := by
      refine triples_ext ?_ ?_ ?_
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (constTriple_point _ _)).trans (pullback.lift_fst _ _ _))).symm
        rw [Category.assoc, triplesLift_point, ← Category.assoc, ← comp_target, hb]
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (constTriple_arrow _ _)).trans (pullback.lift_fst_assoc _ _ _ _))).symm
        rw [Category.assoc, triplesLift_arrow, ι₁_shrink, hb, Category.assoc (g ≫ target S),
          reassoc_of% hσ]
        exact congrArg ((g ≫ target S) ≫ ·) (Category.id_comp _).symm
      · refine Eq.trans ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
          (constTriple_end _ _)).trans (pullback.lift_snd _ _ _))).symm
        rw [Category.assoc, triplesLift_end, SSet.ι₁_fst_assoc]
    rw [← Category.assoc, e, Category.assoc, hρc, pullback.lift_fst]
  have h20 : SSet.ι₀ ≫ P₂ = c ≫ sectionsTriple ρ hρ u α β hα hβ hαβ := by
    refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, SSet.ι₀_fst, Category.assoc, sectionsTriple,
        triplesLift_point, hc]
    · rw [Category.assoc, triplesLift_arrow, SSet.ι₀_fst_assoc, Category.assoc, sectionsTriple,
        triplesLift_arrow]
    · rw [Category.assoc, triplesLift_end, h30, Category.assoc, sectionsTriple, triplesLift_end]
  have h21 : SSet.ι₁ ≫ P₂ = m := by
    refine triples_ext ?_ ?_ ?_
    · rw [Category.assoc, triplesLift_point, SSet.ι₁_fst, triplesLift_point]
    · rw [Category.assoc, triplesLift_arrow, SSet.ι₁_fst_assoc, triplesLift_arrow]
    · rw [Category.assoc, triplesLift_end, h31, triplesLift_end]
  refine ⟨m ≫ adjunctMap f, P₁ ≫ adjunctMap f, P₂ ≫ adjunctMap f, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · rw [← Category.assoc, h10, comp_evalSection_left, ← constTriple_adjunctMap]
    exact Category.assoc _ _ _
  · rw [← Category.assoc, h11]
  · rw [Category.assoc, adjunctMap_hom]
    refine (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans ?_
    rw [Category.assoc, hσ, Category.comp_id]
  · rw [← Category.assoc, h20, sectionsAdjunct, Category.assoc]
  · rw [← Category.assoc, h21]
  · rw [Category.assoc, adjunctMap_hom]
    exact (triplesLift_end_assoc _ _ _ _ _ _ _ _).trans hM

end SatakeTheory.RankOne.LanglandsSpectral
