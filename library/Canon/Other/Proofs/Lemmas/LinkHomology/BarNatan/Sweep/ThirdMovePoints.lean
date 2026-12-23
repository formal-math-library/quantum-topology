import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.StepMapExistence.ThirdMove

/-!
# Points off the sides of a triangle

In a state of the common retract of a third move every circle passes a point off the sides of the
triangle, and such points are carried by the slide alone.

## Main results

* `ReidemeisterThreeData.exists_not_isSidePoint`;
* `ReidemeisterThreeData.circlesAgree_bigonPoint`,
  `ReidemeisterThreeData.circlesAgree_isotopyPoint`.
-/

namespace Canon.LinkHomology

namespace Triangle

/-- With `c` smoothed to `1`, or with `a` only, every side leads out of the triangle. -/
theorem exists_out_onCircle : ∀ x y z : Bool, (z = true ∨ x = true ∧ y = false) → ∀ l,
    ∃ m, side m = m ∧ OnCircle (pairing (bits x y z)) l m := by
  decide +kernel

theorem fixed_of_out : ∀ l, side l = l → isotopy l = l ∧ bigon l = l := by decide

end Triangle

namespace ReidemeisterThreeData

variable {D D' : LinkDiagram} (M : ReidemeisterThreeData D D')

/-- Each circle of a state of the retract passes a point off the sides. -/
theorem exists_not_isSidePoint {S : Finset (Fin D.numCrossings)} (hS : M.InSummand S)
    (p : MarkedPoint D.toUnorientedDiagram) :
    ∃ p', ¬M.IsSidePoint p' ∧ markedCircle p' S = markedCircle p S := by
  by_cases hp : M.IsSidePoint p
  swap
  · exact ⟨p, hp, rfl⟩
  obtain ⟨l, -, rfl⟩ := hp
  have hP := M.isLocalPicture S
  rw [M.cornerBits_eq] at hP
  obtain ⟨m, hm, hlm⟩ := Triangle.exists_out_onCircle (decide (M.crossingA ∈ S))
    (decide (M.crossingB ∈ S)) (decide (M.crossingC ∈ S))
    (by rcases hS with h | ⟨h, h'⟩ <;> simp [*]) l
  exact ⟨.inl (M.localSlot m), fun h => (M.isSidePoint_inl_iff m).1 h hm,
    ((markedCircle_inl_eq_iff S).2
      (hP.rel ((Triangle.onCircle_iff (Triangle.pairing_involutive _) _ _).1 hlm))).symm⟩

/-- Off the sides the local maps of points fix everything. -/
theorem localPoint_of_not_isSidePoint {ψ : Fin 3 × Fin 4 → Fin 3 × Fin 4}
    (hψ : ∀ l, Triangle.side l = l → ψ l = l) {p : MarkedPoint D.toUnorientedDiagram}
    (hp : ¬M.IsSidePoint p) : M.localPoint ψ p = p := by
  rcases p with x | i
  · simp only [localPoint, Sum.map_inl]
    refine congrArg Sum.inl ?_
    by_cases hx : ∃ l, M.localSlot l = x
    · obtain ⟨l, rfl⟩ := hx
      rw [extendLocal_apply M.localSlot_injective,
        hψ l (not_not.1 fun h => hp ⟨l, h, rfl⟩)]
    · exact extendLocal_of_not ψ fun l e => hx ⟨l, e⟩
  · rfl

theorem bigonPoint_of_not_isSidePoint {p : MarkedPoint D.toUnorientedDiagram}
    (hp : ¬M.IsSidePoint p) : M.bigonPoint p = M.slidPoint p := by
  rw [M.bigonPoint_eq, Function.comp_apply,
    M.localPoint_of_not_isSidePoint (fun l h => (Triangle.fixed_of_out l h).2) hp]

theorem isotopyPoint_of_not_isSidePoint {p : MarkedPoint D.toUnorientedDiagram}
    (hp : ¬M.IsSidePoint p) : M.isotopyPoint p = M.slidPoint p := by
  rw [M.isotopyPoint_eq, Function.comp_apply,
    M.localPoint_of_not_isSidePoint (fun l h => (Triangle.fixed_of_out l h).1) hp]

/-- Where `c` has the `1`-smoothing the planar isotopy keeps the circles. -/
theorem circlesAgree_isotopyPoint {S : Finset (Fin D.numCrossings)} (hS : M.crossingC ∈ S) :
    CirclesAgree M.isotopyPoint S (S.image M.samePlace) := by
  obtain ⟨i, q, B, -, rfl⟩ := M.exists_blockState_eq (.inl hS)
  obtain rfl : i = true := M.mem_blockState.2.2.2.1 hS
  rw [M.image_blockState, M.isotopyPoint_eq]
  exact M.circlesAgree_isotopy

/-- From `100` the identification with the slid `010` keeps the circles. -/
theorem circlesAgree_bigonPoint {S : Finset (Fin D.numCrossings)} (hc : M.crossingC ∉ S)
    (ha : M.crossingA ∈ S) (hb : M.crossingB ∉ S) :
    CirclesAgree M.bigonPoint S
      ((insert M.crossingB (S.erase M.crossingA)).image M.samePlace) := by
  obtain ⟨i, q, B, hi | ⟨hi, hq⟩, rfl⟩ := M.exists_blockState_eq (.inr ⟨ha, hb⟩)
  · exact absurd (M.mem_blockState.2.2.2.2 hi) hc
  subst hi hq
  obtain ⟨hab, hac, hbc⟩ := M.crossing_ne
  obtain ⟨ho, -, -, hc'⟩ := M.mem_blockState (i := false) (q := (true, false)) (B := B)
  rw [show insert M.crossingB ((M.blockState false (true, false) B).erase M.crossingA) =
    M.blockState false (false, true) B from M.eq_blockState
      (fun x => by simp [ho x, show x.1 ≠ M.crossingB from Ne.symm (x.2 1),
        show x.1 ≠ M.crossingA from Ne.symm (x.2 0)])
      (by simp [hab]) (by simp) (by simp [hc', hac.symm, hbc.symm]),
    M.image_blockState, M.bigonPoint_eq]
  exact M.circlesAgree_bigon

end ReidemeisterThreeData

end Canon.LinkHomology
