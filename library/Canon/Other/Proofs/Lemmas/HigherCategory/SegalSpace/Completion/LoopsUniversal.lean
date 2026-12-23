import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.Components
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Completion.LoopsOfStage
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Complete
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.Loops.Homotopy
import Canon.Other.Proofs.Lemmas.HigherCategory.WeakEquivalence.TwoOutOfSix

/-!
# A completion keeps complete loops

If the loops in all but the last direction of an injectively fibrant `(k + 1)`-fold Segal space are
complete, a completion into an injectively fibrant space induces a levelwise weak equivalence on
them. The stages of the directions give maps of the space and of its completion to complete spaces
which keep loops, universality gives a map in between, and two out of six applies.

## Main results

* `Canon.MultiSimplicialSpace.IsCompletion.isLevelwiseWeakEquivalence_loopsMap`
-/

open CategoryTheory Opposite Simplicial

universe u

namespace Canon.MultiSimplicialSpace

variable {k : ℕ}

/-- Loops of a composite are the composite of the loops. -/
theorem loopsMap_comp {X Y Z : MultiSimplicialSpace.{u} (k + 1)} (F : X ⟶ Y) (G : Y ⟶ Z)
    (c : X.Object) :
    loopsMap (k := k) (n := 1) (F ≫ G) c =
      loopsMap (k := k) (n := 1) F c ≫ loopsMap (k := k) (n := 1) G (Object.map F c) :=
  rfl

private theorem exists_completeFrom {X A : MultiSimplicialSpace.{u} (k + 1)} (f : X ⟶ A)
    (hX : X.IsNFoldSegalSpace) (hX' : IsInjectivelyFibrant X) (hA : A.IsCompleteNFoldSegalSpace)
    (hA' : IsInjectivelyFibrant A) (c : X.Object)
    (hc : (loops (k := k) (n := 1) X c).IsCompleteNFoldSegalSpace) (d : ℕ) :
    ∃ (Y B : MultiSimplicialSpace.{u} (k + 1)) (u : X ⟶ Y) (e : A ⟶ B) (g : Y ⟶ B),
      Y.IsNFoldSegalSpace ∧ IsInjectivelyFibrant Y ∧
      (∀ j : Fin (k + 1), k + 1 ≤ j + d → ∀ l : MultiSimplex (k + 1), (∀ a, j < a → l a = ⦋0⦌) →
        (Y.direction j l).IsCompleteSegalSpace) ∧
      B.IsCompleteNFoldSegalSpace ∧ IsInjectivelyFibrant B ∧
      IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) u c) ∧
      IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) e (Object.map f c)) ∧
      SSet.π₀.mk (mapSpace.ofHom (f ≫ e)) = SSet.π₀.mk (mapSpace.ofHom (u ≫ g)) := by
  induction d with
  | zero =>
    exact ⟨X, A, 𝟙 X, 𝟙 A, f, hX, hX', fun j hj ↦ absurd j.isLt (by omega), hA, hA',
      fun j ↦ IsWeakEquivalence.id _, fun j ↦ IsWeakEquivalence.id _, by simp⟩
  | succ d ih =>
    obtain ⟨Y, B, u, e, g, hY, hY', hl, hB, hB', hu, he, sq⟩ := ih
    by_cases hd : k + 1 ≤ d
    · exact ⟨Y, B, u, e, g, hY, hY', fun j _ ↦ hl j (by omega), hB, hB', hu, he, sq⟩
    let i : Fin (k + 1) := ⟨k - d, by omega⟩
    have hcY : (loops (k := k) (n := 1) Y (Object.map u c)).IsCompleteNFoldSegalSpace :=
      hc.of_levelwise hu fun j ↦ (isNUpleSegalSpace_loops hY' hY.toIsNUpleSegalSpace _).isKan j
    obtain ⟨uY, hu', hwu⟩ := exists_toStage_extension_loops hY' hY i (Object.map u c) fun _ ↦ hcY
    obtain ⟨uB, he', hwe⟩ := exists_toStage_extension_loops hB' hB.toIsNFoldSegalSpace i
      (Object.map e (Object.map f c)) fun _ ↦ hB.loops hB' _
    refine ⟨stage i Y, stage i B, u ≫ uY, e ≫ uB, stageMap i g, isNFoldSegalSpace_stage hY' hY i,
      isInjectivelyFibrant_stage hY' (isSegalAlong_of_isNFoldSegalSpace hY' hY i),
      fun j hj ↦ isCompleteSegalSpace_direction_stage_of_le hY' hY
        (fun a ha ↦ hl a (by have := Fin.lt_def.1 ha; simp only [i] at this; omega))
        (Fin.le_def.2 (by simp only [i]; omega)),
      isCompleteNFoldSegalSpace_stage hB' hB i,
      isInjectivelyFibrant_stage hB'
        (isSegalAlong_of_isNFoldSegalSpace hB' hB.toIsNFoldSegalSpace i),
      loopsMap_comp u uY c ▸ fun j ↦ (hu j).comp (hwu j),
      loopsMap_comp e uB _ ▸ fun j ↦ (he j).comp (hwe j), ?_⟩
    rw [← Category.assoc, Category.assoc u]
    exact (mapSpace.π₀_mk_ofHom_comp_right sq uB).trans ((congrArg
        (fun w ↦ SSet.π₀.mk (mapSpace.ofHom w))
      (Category.assoc u g uB)).trans (mapSpace.π₀_mk_ofHom_comp_left u
        (mk_ofHom_stageMap_eq hY' hY hB' hB.toIsNFoldSegalSpace g hu' he')))

/-- A completion between injectively fibrant spaces induces a levelwise weak equivalence on loops
which are complete. -/
theorem IsCompletion.isLevelwiseWeakEquivalence_loopsMap {X Y : MultiSimplicialSpace.{u} (k + 1)}
    {η : X ⟶ Y} (hη : IsCompletion η) (hX : IsInjectivelyFibrant X) (hY : IsInjectivelyFibrant Y)
    (c : X.Object) (hc : (loops (k := k) (n := 1) X c).IsCompleteNFoldSegalSpace) :
    IsLevelwiseWeakEquivalence (loopsMap (k := k) (n := 1) η c) := by
  obtain ⟨Z, B, u, e, g, hZ, hZ', hl, hB, hB', hu, he, sq⟩ :=
    exists_completeFrom η hη.isNFold hX hη.isComplete hY c hc (k + 1)
  have hZc : Z.IsCompleteNFoldSegalSpace := ⟨hZ, fun j l ↦ hl j (by omega) l⟩
  -- the map given by universality
  obtain ⟨a, ha⟩ := (hη.universal Z hZc hZ').bijective_mapπ₀.2 (SSet.π₀.mk (mapSpace.ofHom u))
  obtain ⟨φ, rfl⟩ := a.mk_surjective
  obtain ⟨r, rfl⟩ := mapSpace.ofHom_surjective φ
  rw [SSet.mapπ₀_mk, mapSpace.precomp_ofHom] at ha
  have hr : SSet.π₀.mk (mapSpace.ofHom (r ≫ g)) = SSet.π₀.mk (mapSpace.ofHom e) :=
    (hη.universal B hB hB').bijective_mapπ₀.1 (by
      rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk, mapSpace.precomp_ofHom, mapSpace.precomp_ofHom,
        ← Category.assoc]
      exact (mapSpace.π₀_mk_ofHom_comp_right ha g).trans sq.symm)
  have h₁ := (isLevelwiseWeakEquivalence_loopsMap_iff_of_π₀_eq hZ' ha c).2 hu
  have h₂ := (isLevelwiseWeakEquivalence_loopsMap_iff_of_π₀_eq hB' hr (Object.map η c)).2 he
  rw [loopsMap_comp] at h₁ h₂
  exact fun j ↦ IsWeakEquivalence.of_comp_comp (h₁ j) (h₂ j)

end Canon.MultiSimplicialSpace
