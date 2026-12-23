import Canon.Lemmas.SatakeTheory.CoarseFunctor.Cover.DiagramTStructure
import Canon.Lemmas.SatakeTheory.MainEquivalence.Finiteness.Proofs.BoundedSheaves

/-!
# Coherent sheaves are bounded

On a stack with one affine scheme as smooth atlas the degrees of a sheaf are those of its value at
the atlas, so coherent sheaves are bounded.

## Main result

* `SatakeTheory.MainEquivalence.exists_bounds_of_isCoherent`
-/

universe u

open CategoryTheory CategoryTheory.Triangulated DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsSpectral Simplicial SSet

noncomputable section

namespace SatakeTheory.MainEquivalence

open CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k}

/-- **Coherent sheaves are bounded** on a stack with one affine scheme as smooth atlas. -/
theorem exists_bounds_of_isCoherent (hY : IsArtinStack Y) {v : PUnit.{u + 2} → Y.points _⦋0⦌}
    (hv : IsSmoothAtlas Y v) {t : TStructure (StableHomotopy (isStableCategory_qcoh Y))}
    (ht : ∀ M, t.le 0 M ↔ M.as.as ∈ connectiveSheaves Y)
    {M : StableHomotopy (isStableCategory_qcoh Y)}
    (hM : ∀ (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌) (a),
      ((valueTuple Y M.as.as y.1).obj a).toDGModule.IsCoherent) :
    ∃ n m : ℤ, t.le n M ∧ t.ge m M := by
  have hT := isEquivalence_toAnimated k
  have := pointSlice.quasicategory_base Y
  have hC := isStableCategory_qcoh Y
  obtain ⟨w, j, hj⟩ := exists_dgPoint_model hT (v ⟨⟩)
  have hw := IsSmoothPoint.of_isInvertibleEdge (Y := Y) (hv.1 ⟨⟩) j hj
  choose a b hab using fun i => (hM ⟨w, mem_smoothPoints_of_isSmoothPoint hw⟩ i).1
  obtain ⟨A, hA⟩ := (Set.finite_range a).bddBelow
  obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
  have h1 (n m : ℤ)
      (h : ∀ i, ((valueTuple Y M.as.as w).obj i).toDGModule.HomologyVanishes (m - n)) :
      ∀ i, ((valueTuple Y (M⟦n⟧).as.as w).obj i).toDGModule.HomologyVanishes m := by
    let := suspensionHasShift hC
    exact (homologyVanishes_valueTuple_shift_iff (suspensionShiftIso hC) M w n m).2 h
  have h2 := isTStructure_of_stableHomotopy hC t
  have h3 : {x | t.le 0 (hoObj x)} = connectiveSheaves Y := Set.ext fun x => ht (hoObj x)
  have h4 : {x | t.ge 0 (hoObj x)} = atlasCoconnective Y v := by
    rw [h2.coconnective_eq_rightOrthogonal, h3, atlasCoconnective_eq hT hv,
      (isTStructure_smoothPoints hY).coconnective_eq_rightOrthogonal]
  refine ⟨-A, -B, (le_iff_le_zero t _ M).2 ?_, (ge_iff_ge_zero t _ M).2 ?_⟩
  · rw [ht, connectiveSheaves_eq_atlasConnective hv]
    exact fun _ => ⟨w, nonempty_iso_of_isInvertibleEdge j hj, fun i n hn => h1 _ _ (fun i =>
      hab i _ (.inl (by linarith [hA ⟨i, rfl⟩]))) i⟩
  · have h5 : (M⟦-B⟧).as.as ∈ atlasCoconnective Y v := fun _ =>
      ⟨w, nonempty_iso_of_isInvertibleEdge j hj, fun i n hn => h1 _ _ (fun i =>
        hab i _ (.inr (by linarith [hB ⟨i, rfl⟩]))) i⟩
    exact h4.superset h5

end SatakeTheory.MainEquivalence

end
