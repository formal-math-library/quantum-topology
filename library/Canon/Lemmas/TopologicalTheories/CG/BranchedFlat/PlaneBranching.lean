/-
Total branching over a flat plane in a space without first homology.
-/
import Canon.Lemmas.TopologicalTheories.CG.BranchedFlat.HomologyBranching
import Canon.Lemmas.TopologicalTheories.CG.CoverHomology.PlaneSequence

/-!
# Coverings of the complement of a flat plane

If `H₁ X = 0`, every punctured tube of a flat plane in `X` carries the first homology of the
complement.  The monodromy of a covering with an abelian transitive deck group only sees
homology, so in a connected one every deck translate of a point over a punctured tube is reached
inside the tube: cyclic coverings are totally branched over the plane.

## Main results

* `FarTopology.CG.surjective_homology_puncturedTube`: tubes carry the first homology.
-/

open Set Metric TopManifold Topology SingularHomology CategoryTheory AlgebraicTopology
open CassonGordon

noncomputable section

namespace FarTopology.CG

variable {X : Type} [TopologicalSpace X] {f : ℝ × ℝ → X}

/-- **Punctured tubes carry the first homology of the complement** when that of the space
vanishes. -/
theorem surjective_homology_puncturedTube (hf : IsClosedEmbedding f)
    (hflat : ∀ q, HasFlatChartAt 4 2 (range f) (f q))
    [Subsingleton (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj (ModuleCat.of ℤ ℤ)).obj
      (TopCat.of X))]
    {e : OpenPartialHomeomorph ((ℝ × ℝ) × EuclideanSpace ℝ (Fin 2)) X}
    (he : ∀ y ∈ e.source, (e y ∈ range f ↔ y.2 = 0) ∧ (y.2 = 0 → e y = f y.1)) {r : ℝ} (hr : 0 < r)
    (hsub : ball (0 : ℝ × ℝ) r ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r ⊆ e.source) :
    Function.Surjective (subspaceHomologyIncl (ModuleCat.of ℤ ℤ) (sdiff_subset_compl _ _ :
      e '' (ball 0 r ×ˢ ball 0 r) \ range f ⊆ (range f)ᶜ) 1) := by
  let M := ModuleCat.of ℤ ℤ
  set S := ball (0 : ℝ × ℝ) r with hS
  set B := e '' (S ×ˢ ball 0 r) with hB
  have hBZ : B ∩ range f = f '' S := image_planeTube_inter_range he hsub (mem_ball_self hr)
  have : ContractibleSpace ↥(S ×ˢ ball (0 : EuclideanSpace ℝ (Fin 2)) r) :=
    ((convex_ball _ _).prod (convex_ball _ _)).contractibleSpace
      ((nonempty_ball.2 hr).prod (nonempty_ball.2 hr))
  have : ContractibleSpace ↥B := (e.homeomorphOfImageSubsetSource hsub rfl).symm.contractibleSpace
  have hBa : Subsingleton (subspaceHomology M B 1) :=
    ModuleCat.subsingleton_of_isZero ((isAcyclic_of_contractibleSpace M B).2 1 one_ne_zero)
  have sq : IsCoverSquare (B \ range f) (range f)ᶜ B (planeAdjoin f S) := by
    refine ⟨hf.isClosed_range.isOpen_compl,
      e.isOpen_image_of_subset_source (isOpen_ball.prod isOpen_ball) hsub, inter_comm _ _, ?_⟩
    ext x
    by_cases hx : x ∈ range f
    · constructor
      · rintro (h | h)
        · exact absurd hx h
        · exact Or.inr (hBZ ▸ ⟨h, hx⟩)
      · rintro (h | h)
        · exact absurd hx h
        · exact Or.inr ((hBZ.symm ▸ h : x ∈ B ∩ range f)).1
    · exact iff_of_true (Or.inl hx) (Or.inl hx)
  have hball : openRect (-r) r (-r) r = S := by
    ext ⟨a, b⟩
    simp [hS, openRect, Prod.norm_def, abs_lt]
  have hι := bijective_incl_planeAdjoin_univ M hf hflat (show -r < r by linarith)
    (show -r < r by linarith) 1
  rw [hball] at hι
  have : Subsingleton (subspaceHomology M (planeAdjoin f S) 1) :=
    ((univHomologyEquiv M 1).injective.comp hι.1).subsingleton
  intro x
  obtain ⟨z, hz, -⟩ := (sq.incl_eq_incl_iff M 1 x 0).1 (Subsingleton.elim _ _)
  exact ⟨z, hz⟩

end FarTopology.CG
