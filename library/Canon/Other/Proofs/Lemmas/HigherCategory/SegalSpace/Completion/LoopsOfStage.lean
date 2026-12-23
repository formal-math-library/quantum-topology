import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.LoopsPeel
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.StageEdges
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.StageOfZero

/-!
# The stage of a direction keeps loops

An extension of the map of an injectively fibrant `(k + 1)`-fold Segal space into the stage of one
of its directions is fully faithful in that direction at the degenerate simplices. So it induces a
levelwise weak equivalence on `k`-fold loops, for the last direction provided that the loops are
complete.

## Main results

* `Canon.MultiSimplicialSpace.exists_toStage_extension_loops`
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

open SimplicialSpace

/-- The degeneracies of an object have degenerate vertices in every direction. -/
theorem degenerate_mem_pinnedLevel {n : ℕ} {X : MultiSimplicialSpace.{u} n} (i : Fin n)
    (c : X.Object) (p : MultiSimplex n) :
    degenerate c p ∈ (pinnedLevel i X (op p)).obj (op ⦋0⦌) :=
  (mem_pinnedLevel_iff i X _).2 fun _ ↦ ⟨degenerate c _,
    (map_degenerate_self c _).trans (map_degenerate_self c _).symm⟩

/-- An extension of the map to the stage of a direction induces a levelwise weak equivalence on
loops, for the last direction if the loops are complete. -/
theorem exists_toStage_extension_loops {k : ℕ} {X : MultiSimplicialSpace.{u} (k + 1)}
    (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace) (i : Fin (k + 1)) (c : X.Object)
    (hc : i = Fin.last k → (loops (k := k) (n := 1) X c).IsCompleteNFoldSegalSpace) :
    ∃ u : X ⟶ stage i X, SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι i X ≫ u)) =
        SSet.π₀.mk (mapSpace.ofHom (toStage i X)) ∧
      IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) u c) := by
  have hS := isInjectivelyFibrant_stage hX (isSegalAlong_of_isNFoldSegalSpace hX hN i)
  have : Mono (pinnedEndsι i X) :=
    @NatTrans.mono_of_mono_app _ _ _ _ _ _ (pinnedEndsι i X) fun q ↦
      inferInstanceAs (Mono (pinnedLevel i X q).ι)
  obtain ⟨u, hu⟩ := hS (pinnedEndsι i X) inferInstance
    (isLevelwiseWeakEquivalence_pinnedEndsι i hX hN) (toStage i X)
  have hu' := congrArg (fun f ↦ SSet.π₀.mk (mapSpace.ofHom f)) hu
  refine ⟨u, hu', ?_⟩
  by_cases hi : i = Fin.last k
  · subst hi
    refine isLevelwiseWeakEquivalence_loopsMap_of_fullyFaithful_last hX hS
      (fun p ↦ isCompleteSegalSpace_direction_stage_of_le hX hN
        (fun j hj ↦ absurd hj (Fin.le_last j).not_gt) le_rfl p
        fun l hl ↦ absurd hl (Fin.le_last l).not_gt)
      u c (hc rfl) (fun p x y ↦ ?_)
      (fun p _ ↦ surjective_π₀_of_toStage_extension hX hN hu' (op p))
      (fun p hp hz ↦ isWeakEquivalence_toStage_extension_last_of_zero hX hN hu' p hp hz)
    have := isIso_pinnedEndsι_app (X := X) (i := Fin.last k)
      (k := (directionFunctor (Fin.last k) p).obj ⦋0⦌)
      fun l hl ↦ absurd hl (Fin.le_last l).not_gt
    have hb := ((isIso_iff_bijective (((pinnedEndsι (Fin.last k) X).app
      (op ((directionFunctor (Fin.last k) p).obj ⦋0⦌))).app (op ⦋0⦌))).1 inferInstance).2
    obtain ⟨x', rfl⟩ := hb x
    obtain ⟨y', rfl⟩ := hb y
    exact isWeakEquivalence_edgesBetweenMap_toStage_extension hX hN hu x' y'
  · exact isLevelwiseWeakEquivalence_loopsMap_of_edgesBetweenMap hX hS u c hi fun p ↦
      isWeakEquivalence_edgesBetweenMap_toStage_extension hX hN hu
        ⟨_, degenerate_mem_pinnedLevel i c _⟩ ⟨_, degenerate_mem_pinnedLevel i c _⟩

end Canon.MultiSimplicialSpace
