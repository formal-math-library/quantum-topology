import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Surjective
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Classification.StageComparison

/-!
# Completions are surjective on components at every level

A completion of an `n`-fold Segal space meets every component of every level: the stages of the
directions, from the last down to the first, replace a space by a complete one along maps
surjective on components, naturally up to homotopy, and a complete one by complete ones along maps
injective on components.
-/

open CategoryTheory Simplicial Opposite

universe u

namespace Canon.MultiSimplicialSpace

variable {n : ℕ}

private theorem exists_completeFrom {X A : MultiSimplicialSpace.{u} n} (f : X ⟶ A)
    (hX : X.IsNFoldSegalSpace) (hX' : IsInjectivelyFibrant X) (hA : A.IsCompleteNFoldSegalSpace)
    (hA' : IsInjectivelyFibrant A) (d : ℕ) :
    ∃ (Y B : MultiSimplicialSpace.{u} n) (u : X ⟶ Y) (e : A ⟶ B) (g : Y ⟶ B),
      Y.IsNFoldSegalSpace ∧ IsInjectivelyFibrant Y ∧
      (∀ j : Fin n, n ≤ j + d → ∀ k : MultiSimplex n, (∀ l, j < l → k l = ⦋0⦌) →
        (Y.direction j k).IsCompleteSegalSpace) ∧
      B.IsCompleteNFoldSegalSpace ∧ IsInjectivelyFibrant B ∧
      (∀ v, Function.Injective (SSet.mapπ₀ (e.app (op v)))) ∧
      (∀ v, Function.Surjective (SSet.mapπ₀ (u.app (op v)))) ∧
      SSet.π₀.mk (mapSpace.ofHom (f ≫ e)) = SSet.π₀.mk (mapSpace.ofHom (u ≫ g)) := by
  induction d with
  | zero =>
    refine ⟨X, A, 𝟙 X, 𝟙 A, f, hX, hX', fun j hj ↦ absurd j.isLt (by omega), hA, hA',
      fun v a b h ↦ ?_, fun v a ↦ ⟨a, SSet.mapπ₀_id_apply a⟩, by simp⟩
    exact (SSet.mapπ₀_id_apply a).symm.trans (h.trans (SSet.mapπ₀_id_apply b))
  | succ d ih =>
    obtain ⟨Y, B, u, e, g, hY, hY', hc, hB, hB', he, hu, sq⟩ := ih
    by_cases hd : n ≤ d
    · exact ⟨Y, B, u, e, g, hY, hY', fun j _ ↦ hc j (by omega), hB, hB', he, hu, sq⟩
    let i : Fin n := ⟨n - (d + 1), by omega⟩
    obtain ⟨uY, hu'⟩ := exists_toStage_extension hY' hY i
    obtain ⟨uB, he'⟩ := exists_toStage_extension hB' hB.toIsNFoldSegalSpace i
    refine ⟨stage i Y, stage i B, u ≫ uY, e ≫ uB, stageMap i g, isNFoldSegalSpace_stage hY' hY i,
      isInjectivelyFibrant_stage hY' (isSegalAlong_of_isNFoldSegalSpace hY' hY i),
      fun j hj ↦ isCompleteSegalSpace_direction_stage_of_le hY' hY
        (fun l hl ↦ hc l (by have := Fin.lt_def.1 hl; simp only [i] at this; omega))
        (Fin.le_def.2 (by simp only [i]; omega)),
      isCompleteNFoldSegalSpace_stage hB' hB i,
      isInjectivelyFibrant_stage hB'
        (isSegalAlong_of_isNFoldSegalSpace hB' hB.toIsNFoldSegalSpace i),
      fun v a b h ↦ he v (injective_π₀_of_toStage_extension hB' hB he' (op v)
        ((SSet.mapπ₀_comp_apply _ _ a).symm.trans (h.trans (SSet.mapπ₀_comp_apply _ _ b)))),
      fun v c ↦ ?_, ?_⟩
    · obtain ⟨b, rfl⟩ := surjective_π₀_of_toStage_extension hY' hY hu' (op v) c
      obtain ⟨a, rfl⟩ := hu v b
      exact ⟨a, SSet.mapπ₀_comp_apply _ _ a⟩
    · rw [← Category.assoc, Category.assoc u]
      exact (mapSpace.π₀_mk_ofHom_comp_right sq uB).trans ((congrArg
          (fun w ↦ SSet.π₀.mk (mapSpace.ofHom w))
        (Category.assoc u g uB)).trans (mapSpace.π₀_mk_ofHom_comp_left u
          (mk_ofHom_stageMap_eq hY' hY hB' hB.toIsNFoldSegalSpace g hu' he')))

/-- A completion is surjective on the components of every level. -/
theorem IsCompletion.surjective_π₀ {X A : MultiSimplicialSpace.{u} n} {η : X ⟶ A}
    (hη : IsCompletion η) (v : MultiSimplex n) :
    Function.Surjective (SSet.mapπ₀ (η.app (op v))) := by
  refine hη.surjective_π₀_of_extension (fun f hX hX' hA hA' ↦ ?_) v
  obtain ⟨Y, B, u, e, g, hY, hY', hc, hB, hB', he, hu, sq⟩ :=
    exists_completeFrom f hX hX' hA hA' n
  exact ⟨Y, B, u, e, g, ⟨hY, fun j k hk ↦ hc j (by omega) k hk⟩, hY', hB, hB', he, hu, sq⟩

end Canon.MultiSimplicialSpace
