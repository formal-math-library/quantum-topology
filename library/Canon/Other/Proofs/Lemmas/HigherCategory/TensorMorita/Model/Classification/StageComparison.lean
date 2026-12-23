import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComplete
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StagePoints
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageProperties

/-!
# Comparison with the stage of a direction

An injectively fibrant `n`-fold Segal space maps to the stage of a direction, surjectively on
components, naturally up to homotopy, and injectively on components if it is complete. The stage
is an injectively fibrant `n`-fold Segal space, complete from its direction on if the space is so
above it, and complete if the space is.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ} {i : Fin n} {X Y : MultiSimplicialSpace.{u} n}

/-- The classification is levelwise equivalent to the stage. -/
theorem exists_classifyToStage (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (i : Fin n) : ∃ θ : classify i X ⟶ stage i X, IsLevelwiseWeakEquivalence θ := by
  have hS := isSegalAlong_of_isNFoldSegalSpace hX hN i
  obtain ⟨e, -⟩ := exists_classifyNatIso hS
  exact ⟨e.hom ≫ pinnedVerticesToStage i X, fun k ↦ (IsWeakEquivalence.of_isIso (e.hom.app k)).comp
    (isLevelwiseWeakEquivalence_pinnedVerticesToStage hX hS k)⟩

/-- The stage is an `n`-fold Segal space. -/
theorem isNFoldSegalSpace_stage (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (i : Fin n) : (stage i X).IsNFoldSegalSpace := by
  obtain ⟨θ, hθ⟩ := exists_classifyToStage hX hN i
  exact (isNFoldSegalSpace_classify hX hN i).of_levelwise hθ
    (isInjectivelyFibrant_stage hX (isSegalAlong_of_isNFoldSegalSpace hX hN i)).kanComplex_obj

/-- The stage is complete from its direction on if the space is complete above it. -/
theorem isCompleteSegalSpace_direction_stage_of_le (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace)
    (hc : ∀ j, i < j → ∀ k : MultiSimplex n, (∀ l, j < l → k l = ⦋0⦌) →
      (X.direction j k).IsCompleteSegalSpace)
    {j : Fin n} (hij : i ≤ j) (k : MultiSimplex n) (hk : ∀ l, j < l → k l = ⦋0⦌) :
    ((stage i X).direction j k).IsCompleteSegalSpace := by
  obtain ⟨θ, hθ⟩ := exists_classifyToStage hX hN i
  exact isCompleteSegalSpace_direction_replaced_classify hX hN hc hθ
    (isInjectivelyFibrant_stage hX (isSegalAlong_of_isNFoldSegalSpace hX hN i)) hij k hk

/-- The stage of a complete space is complete. -/
theorem isCompleteNFoldSegalSpace_stage (hX : IsInjectivelyFibrant X)
    (hC : X.IsCompleteNFoldSegalSpace) (i : Fin n) : (stage i X).IsCompleteNFoldSegalSpace where
  toIsNFoldSegalSpace := isNFoldSegalSpace_stage hX hC.toIsNFoldSegalSpace i
  isComplete j k hk := by
    rcases le_or_gt i j with hij | hji
    · exact isCompleteSegalSpace_direction_stage_of_le hX hC.toIsNFoldSegalSpace
        (fun l _ ↦ hC.isComplete l) hij k hk
    · exact isCompleteSegalSpace_direction_stage_of_lt hX hC hji k hk

/-- The map to the stage extends over all simplices up to homotopy. -/
theorem exists_toStage_extension (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (i : Fin n) : ∃ u : X ⟶ stage i X,
      SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι i X ≫ u)) =
        SSet.π₀.mk (mapSpace.ofHom (toStage i X)) :=
  mapSpace.exists_comp_eq_of_levelwise
    (isInjectivelyFibrant_stage hX (isSegalAlong_of_isNFoldSegalSpace hX hN i))
    (isLevelwiseWeakEquivalence_pinnedEndsι i hX hN) _

/-- Extensions of the maps to the stages commute with maps up to homotopy. -/
theorem mk_ofHom_stageMap_eq (hX : IsInjectivelyFibrant X) (hN : X.IsNFoldSegalSpace)
    (hY : IsInjectivelyFibrant Y) (hN' : Y.IsNFoldSegalSpace) (f : X ⟶ Y)
    {u : X ⟶ stage i X} {v : Y ⟶ stage i Y}
    (hu : SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι i X ≫ u)) =
      SSet.π₀.mk (mapSpace.ofHom (toStage i X)))
    (hv : SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι i Y ≫ v)) =
      SSet.π₀.mk (mapSpace.ofHom (toStage i Y))) :
    SSet.π₀.mk (mapSpace.ofHom (f ≫ v)) = SSet.π₀.mk (mapSpace.ofHom (u ≫ stageMap i f)) := by
  refine ((mapSpace.isWeakEquivalence_precomp_of_levelwise
    (isLevelwiseWeakEquivalence_pinnedEndsι i hX hN)
    (isInjectivelyFibrant_stage hY
      (isSegalAlong_of_isNFoldSegalSpace hY hN' i)))).bijective_mapπ₀.1 ?_
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
    ← pinnedEndsMap_ι_assoc, ← Category.assoc]
  refine (mapSpace.π₀_mk_ofHom_comp_left (pinnedEndsMap i f) hv).trans ?_
  rw [← toStage_naturality]
  exact (mapSpace.π₀_mk_ofHom_comp_right hu (stageMap i f)).symm

/-- An extension of the map to the stage is surjective on components at every level. -/
theorem surjective_π₀_of_toStage_extension (hX : IsInjectivelyFibrant X)
    (hN : X.IsNFoldSegalSpace) {u : X ⟶ stage i X}
    (hu : SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι i X ≫ u)) =
      SSet.π₀.mk (mapSpace.ofHom (toStage i X))) (k : (MultiSimplex n)ᵒᵖ) :
    Function.Surjective (SSet.mapπ₀ (u.app k)) := by
  have hS := isSegalAlong_of_isNFoldSegalSpace hX hN i
  intro w
  obtain ⟨c, rfl⟩ := surjective_π₀_toStage hX hS k w
  obtain ⟨x, rfl⟩ := c.mk_surjective
  refine ⟨SSet.mapπ₀ ((pinnedEndsι i X).app k) (SSet.π₀.mk x), ?_⟩
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, SSet.mapπ₀_mk]
  exact (mapSpace.isHomotopic_app_of_π₀_eq (isInjectivelyFibrant_stage hX hS) hu k).π₀_mk_eq x

/-- On a complete space an extension of the map to the stage is injective on components. -/
theorem injective_π₀_of_toStage_extension (hX : IsInjectivelyFibrant X)
    (hC : X.IsCompleteNFoldSegalSpace) {u : X ⟶ stage i X}
    (hu : SSet.π₀.mk (mapSpace.ofHom (pinnedEndsι i X ≫ u)) =
      SSet.π₀.mk (mapSpace.ofHom (toStage i X))) (k : (MultiSimplex n)ᵒᵖ) :
    Function.Injective (SSet.mapπ₀ (u.app k)) := by
  have hN := hC.toIsNFoldSegalSpace
  have hS := isSegalAlong_of_isNFoldSegalSpace hX hN i
  have hp := fun x ↦
    (mapSpace.isHomotopic_app_of_π₀_eq (isInjectivelyFibrant_stage hX hS) hu k).π₀_mk_eq x
  intro a b h
  obtain ⟨a, rfl⟩ := ((isLevelwiseWeakEquivalence_pinnedEndsι i hX hN) k).bijective_mapπ₀.2 a
  obtain ⟨b, rfl⟩ := ((isLevelwiseWeakEquivalence_pinnedEndsι i hX hN) k).bijective_mapπ₀.2 b
  obtain ⟨x, rfl⟩ := a.mk_surjective
  obtain ⟨y, rfl⟩ := b.mk_surjective
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h ⊢
  rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk] at h
  exact π₀_mk_eq_of_toStage hX hC k x y ((hp x).symm.trans (h.trans (hp y)))

end Canon.MultiSimplicialSpace
