import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.ColumnCut

/-!
# A filling of the disc of a column carried by the motion

A motion of a column carries the tangle over a kept disc in its moving part at the first time to
one at the last, with the same code: in particular that over its own disc when no event takes
place.

## Main results

* `LinkCobordism.ColumnMotion.isFilling_map_of_keeps`, `LinkCobordism.ColumnMotion.isFilling_map`.
-/

noncomputable section

open Set Function

namespace Canon.LinkCobordism.ColumnMotion

variable {L₀ L₁ L L' : Link} {T : LinkCobordism L₀ L₁} {c c₀ : ℝ × ℝ} {r ρ a b : ℝ}
  (M : T.ColumnMotion c r c₀ ρ a b) {k : ℕ} {e : Fin k → PictureEnd} {U : VirtualTangleDiagram k}
  {point : Fin U.numCrossings → ℝ × ℝ} {ends : Fin U.numCrossings → Fin 4 → PictureEnd}
  {inner : Fin U.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- A motion carries along, with the same code, the tangle over a kept disc of its moving part. -/
theorem isFilling_map_of_keeps (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L)
    (hL' : T.IsSliceAt b L') {c₁ : ℝ × ℝ} {r₁ : ℝ}
    (hmov : ∀ P ∈ roundDisc c₁ r₁, T.IsMovingPart c r a b P)
    (hrimT : ∀ p ∈ T.carrier, p.2 ∈ Icc a b →
      ((p.1 0 - c₁.1) ^ 2 + (p.1 1 - c₁.2) ^ 2 = r₁ ^ 2) →
      ∀ v ∈ tangentSpan T.carrier p, v.2 = 0 →
        (p.1 0 - c₁.1) * v.1 0 + (p.1 1 - c₁.2) * v.1 1 = 0 → v = 0)
    (hkeep : (∀ t x, (M.planeFlow t x).1 ∈ openRoundDisc c₁ r₁ ↔ x.1 ∈ openRoundDisc c₁ r₁) ∧
      (∀ t x, (M.planeFlow t x).1 ∈ roundDisc c₁ r₁ ↔ x.1 ∈ roundDisc c₁ r₁) ∧
      ∀ x θ, x.1 = circlePlanePoint c₁ r₁ θ → ∃ φ : ℝ → ℝ, Continuous φ ∧ φ 0 = θ ∧
        ∀ u, (M.planeFlow u x).1 = circlePlanePoint c₁ r₁ (φ u))
    (h : L.IsFilling (.disc c₁ r₁) e U point ends inner) :
    L'.IsFilling (.disc c₁ r₁) (fun j => Prod.map M.spaceMap id (e j)) U
      (fun x => M.planeMap (point x)) (fun x j => Prod.map M.spaceMap id (ends x j))
      fun z => M.spaceMap '' inner z := by
  refine ⟨?_, fun x => h.isPositive_eq x, fun o => h.isInward_eq o⟩
  rcases h.refines with ⟨c', r', hH, hp⟩ | ⟨hk, -⟩
  swap
  · exact absurd (hk.hole_eq (Fin.cast hk.eq_one.symm 0)) (by simp)
  obtain ⟨rfl, rfl⟩ : c₁ = c' ∧ r₁ = r' := by simpa using hH
  have hin : ∀ x, ((setsOff (fun i => ends i) e x).1 0, (setsOff (fun i => ends i) e x).1 1) ∈
      roundDisc c₁ r₁ := by
    rintro (⟨i, j⟩ | o)
    · have hs : L.IsSlotList (point i) (ends i) := hp.isHoleList i
      rw [show setsOff (fun i => ends i) e (Sum.inl ⟨i, j⟩) = ends i j from rfl, hs.shadow_eq j]
      exact le_of_lt (α := ℝ) (hp.proper.subset i (Set.mem_singleton _))
    · obtain ⟨θ, -, -, hθ⟩ := hp.isRimList.2.2
      show ((e o).1 0, (e o).1 1) ∈ roundDisc c₁ r₁
      rw [hθ o]
      refine le_of_eq (α := ℝ) ?_
      show (c₁.1 + r₁ * Real.cos (θ o) - c₁.1) ^ 2 + (c₁.2 + r₁ * Real.sin (θ o) - c₁.2) ^ 2 = _
      linear_combination r₁ ^ 2 * Real.cos_sq_add_sin_sq (θ o)
  exact .inl ⟨c₁, r₁, rfl, M.isPiece_map hcol hL hL' hp (fun x => hkeep.1 (b - a) (x, a))
    (M.isRimList_map_of_keeps hcol.lt hL hL' hp.proper.radius_pos
      (fun P hP => hmov P (le_of_eq (α := ℝ) hP)) hrimT hkeep hp.isRimList)
    (fun P hP => hmov P (le_of_lt (α := ℝ) hP.1)) (fun x => hmov _ (hin x))
    (fun i c' r' hi => by simp at hi)
    fun i P hi => hmov P (le_of_lt (α := ℝ) (hp.proper.subset i (by rw [hi]; rfl)))⟩

/-- **A motion without events carries the tangle over the disc along.** -/
theorem isFilling_map (hcol : T.IsColumn c r a b) (hL : T.IsSliceAt a L) (hL' : T.IsSliceAt b L')
    (hgen : ∀ τ ∈ Icc a b, T.IsGenericOver τ univ)
    (h : L.IsFilling (.disc c r) e U point ends inner) :
    L'.IsFilling (.disc c r) (fun j => Prod.map M.spaceMap id (e j)) U
      (fun x => M.planeMap (point x)) (fun x j => Prod.map M.spaceMap id (ends x j))
      fun z => M.spaceMap '' inner z :=
  M.isFilling_map_of_keeps hcol hL hL' (fun _ _ => .inr hgen) hcol.rim_transverse
    ⟨M.mem_openRoundDisc_iff, M.mem_roundDisc_iff, M.exists_angle⟩ h

end Canon.LinkCobordism.ColumnMotion

end
