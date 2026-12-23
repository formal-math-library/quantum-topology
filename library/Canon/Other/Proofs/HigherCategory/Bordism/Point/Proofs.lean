import Canon.Other.Proofs.HigherCategory.Bordism.Point
import Canon.Other.Proofs.HigherCategory.SegalSpace.Completion
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.GammaSegal
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Kan
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.PointDualizable
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Existence
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.SymmetricMonoidal

/-!
# Proof: the bordism `(∞, n)`-categories
-/

open CategoryTheory

namespace Canon

/-- Framed and unoriented bordisms form symmetric monoidal `n`-fold Segal spaces under disjoint
union, and their completions are symmetric monoidal complete `n`-fold Segal spaces.

Route: follows Calaque and Scheimbauer, Propositions 5.11, 5.19 and 7.2. Kan levels:
`kanComplex_pBord`, `kanComplex_pBordFr`. Essential constancy:
`isWeakEquivalence_toZeroAbove_pBord`, `isWeakEquivalence_toZeroAbove_pBordFr`. Segal condition:
`isSegalSpace_direction_pBord`, `isSegalSpace_direction_pBordFr`. Disjoint union:
`isWeakEquivalence_segalMap_pBord`, `isWeakEquivalence_segalMap_pBordFr`. Lemma 3.7:
`GammaSpace.IsCompletion.isSymmetricMonoidalCompleteNFoldSegalSpace`, with completions from
`GammaSpace.exists_isCompletion`. Departures: families are continuous in the parameter, so in
place of smoothed paths and their flows the Segal squares are strict pullbacks
(`Bordism.isPullback_segalSquare`) in which, after normalising the grids, paths lift by blending
members near the shared interval (`Bordism.StructuredFamily.exists_extension`), whence homotopy
pullbacks (`isHomotopyPullback_of_deformed_pathLifting`); framed and unframed bordisms are treated
at once as bordisms with tuples of vertical vector fields. -/
theorem bordism_symmetricMonoidalCompleteNFoldSegalSpace_proved (n : ℕ) :
    ((PBordFr n).IsSymmetricMonoidalNFoldSegalSpace ∧
        (∃ (B : GammaSpace n) (η : PBordFr n ⟶ B), GammaSpace.IsCompletion η) ∧
        ∀ (B : GammaSpace n) (η : PBordFr n ⟶ B), GammaSpace.IsCompletion η →
          B.IsSymmetricMonoidalCompleteNFoldSegalSpace) ∧
      (PBord n).IsSymmetricMonoidalNFoldSegalSpace ∧
        (∃ (B : GammaSpace n) (η : PBord n ⟶ B), GammaSpace.IsCompletion η) ∧
        ∀ (B : GammaSpace n) (η : PBord n ⟶ B), GammaSpace.IsCompletion η →
          B.IsSymmetricMonoidalCompleteNFoldSegalSpace := by
  have hFr := isSymmetricMonoidalNFoldSegalSpace_pBordFr n
  have h : (PBord n).IsSymmetricMonoidalNFoldSegalSpace :=
    ⟨fun m ↦ ⟨⟨fun k ↦ kanComplex_pBord (SegalGamma.mk m, k),
        fun i k ↦ isSegalSpace_direction_pBord m i k⟩,
        fun i k hk ↦ isWeakEquivalence_toZeroAbove_pBord m i k hk⟩,
      isWeakEquivalence_segalMap_pBord⟩
  exact ⟨⟨hFr, GammaSpace.exists_isCompletion hFr.isNFold,
      fun _ _ hη ↦ hη.isSymmetricMonoidalCompleteNFoldSegalSpace hFr⟩,
    h, GammaSpace.exists_isCompletion h.isNFold,
    fun _ _ hη ↦ hη.isSymmetricMonoidalCompleteNFoldSegalSpace h⟩

/-- Every object of the `(∞, n)`-category of framed bordisms is fully dualisable.

Route: the completion itself, in a pointed injectively fibrant model, has duals
(`GammaSpace.IsCompletion.isFullyDualizable_of_images`): each object lies in the component of an
image and, adjointable cells being closed under composition along triangles
(`MultiSimplicialSpace.IsComposite.isAdjointPair`), each cell has adjoints as soon as the images
have. An image is moved along a path to a normal cell (`Bordism.exists_isNormalCell`), through
which the space of planar grids maps to framed bordisms; this space is levelwise homotopy discrete
(`Bordism.isHomotopyDiscrete_planarGrids`), so the adjunctions of falling and rising steps among
its types (`Bordism.isAdjointPair_steps`) pass to injectively fibrant targets
(`Bordism.hasAdjointsAt_map_pBordFr`). For objects, which are then finitely many framed points,
the steps give evaluations and coevaluations (`Bordism.hasAdjointsAt_map_deloop_pBordFr`). -/
theorem bordismFr_object_isFullyDualizable_proved (n : ℕ) (hn : 1 ≤ n) :
    (∃ (B : GammaSpace n) (η : PBordFr n ⟶ B), GammaSpace.IsCompletion η ∧
        B.IsSymmetricMonoidalCompleteNFoldSegalSpace) ∧
      ∀ (B : GammaSpace n) (η : PBordFr n ⟶ B), GammaSpace.IsCompletion η →
        ∀ x : B.Object, B.IsFullyDualizable x := by
  obtain ⟨⟨-, ⟨B, η, hη⟩, hB⟩, -⟩ := bordism_symmetricMonoidalCompleteNFoldSegalSpace_proved n
  refine ⟨⟨B, η, hη, hB B η hη⟩, fun B η hη x ↦ ?_⟩
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  exact hη.isFullyDualizable_pBordFr x

end Canon
