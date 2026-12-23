import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.FillPiece
import Canon.Other.Proofs.LinkHomology.BarNatan.Cut

/-!
# A cut disc holds the whole picture

When a drawn diagram is cut by a piece in a disc, with the crossings at their places and the free
circles at their points, every component lies over the disc.

## Main results

* `LinkDiagram.Drawing.shadow_mem_of_cut`.
-/

noncomputable section

open Set Function

namespace Canon

namespace Link

variable {L : Link} {k : ℕ} {H : PictureHole} {e : Fin k → PictureEnd}
  {T : VirtualTangleDiagram k} {point : Fin T.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- The crossings of a filling, their ends and its circles lie over the hole. -/
theorem IsFilling.shadow_mem_carrier (h : L.IsFilling H e T point ends circle)
    (he : L.IsHoleList H e) :
    (∀ x, point x ∈ H.carrier) ∧ (∀ x j, ((ends x j).1 0, (ends x j).1 1) ∈ H.carrier) ∧
      ∀ a i, circle a = range (L.curve i) → L.shadow i 0 ∈ H.carrier := by
  refine ⟨fun x => h.refines.carrier_subset x rfl, fun x j => ?_, fun a i ha => ?_⟩
  · rcases h.refines with ⟨c, r, rfl, hp⟩ | ⟨hk, -⟩
    · exact le_of_lt (α := ℝ) (hp.proper.subset x ((hp.isHoleList x).shadow_mem j))
    · show ((ends x j).1 0, (ends x j).1 1) ∈ _
      rw [hk.end_eq x j]
      exact he.shadow_mem _
  · rcases h.refines with ⟨c, r, rfl, hp⟩ | ⟨-, h0⟩
    · obtain ⟨i', hi', hint⟩ := (hp.range_circle ▸ mem_range_self a : circle a ∈ _)
      obtain ⟨s, hs⟩ := (hi'.symm.trans ha).symm.subset ⟨0, rfl⟩
      rw [show L.shadow i 0 = L.shadow i' s from congrArg (fun x => (x 0, x 1)) hs.symm]
      exact le_of_lt (α := ℝ) (hint s).1
    · exact (Fin.cast h0 a).elim0

end Link

namespace LinkDiagram.Drawing

variable {D : LinkDiagram} {L : Link} (V : D.Drawing L) {d : ℕ} {k : Fin d → ℕ}
  {R : PictureRegion d} {A : ArcCode k 0} {hole : ∀ i, Fin (k i) → PictureEnd}
  {circle : Fin A.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}
  {T : ∀ i, VirtualTangleDiagram (k i)} {point : ∀ i, Fin (T i).numCrossings → ℝ × ℝ}
  {ends : ∀ i, Fin (T i).numCrossings → Fin 4 → PictureEnd}
  {inner : ∀ i, Fin (T i).numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- **A cut disc holds the whole picture.** -/
theorem shadow_mem_of_cut (hA : L.IsPiece R hole (fun o => o.elim0) circle A.arc)
    (hfill : ∀ i, L.IsFilling (R.hole i) (hole i) (T i) (point i) (ends i) (inner i))
    (c : BarNatan.Cut A T (VirtualTangleDiagram.ofLinkDiagram D))
    (hpoint : ∀ i x, V.crossingPoint (c.crossing ⟨i, x⟩) = point i x)
    (hcircle : ∀ z, V.circleSet (c.circle z) =
      L.filledCircle ends hole (fun o => o.elim0) circle inner (Equiv.sumAssoc _ _ _ z))
    (i : Fin L.numComponents) (s : ℝ) : L.shadow i s ∈ openRoundDisc R.centre R.radius := by
  have hcar := fun h => (hfill h).shadow_mem_carrier (hA.isHoleList h)
  obtain ⟨s₀, hs₀⟩ : ∃ s₀, L.shadow i s₀ ∈ openRoundDisc R.centre R.radius := by
    by_cases hi : ∀ y, (V.strand y).1 ≠ i
    · obtain ⟨a, ha⟩ := V.freeCircle.surjective ⟨i, hi⟩
      obtain ⟨z, rfl⟩ := c.circle.surjective a
      have hz : V.circleSet (c.circle z) = range (L.curve i) := by
        show range (L.curve _) = _
        rw [ha]
      rw [hcircle] at hz
      rcases z with (a | ⟨h, q⟩) | S
      · obtain ⟨i', hi', hint⟩ := (hA.range_circle ▸ mem_range_self a : circle a ∈ _)
        have hz' : circle a = range (L.curve i) := hz
        obtain ⟨t, ht⟩ := (hz'.symm.trans hi').subset (mem_range_self 0)
        exact ⟨0, (show L.shadow i 0 = L.shadow i' t from
          congrArg (fun x => (x 0, x 1)) ht.symm) ▸ (hint t).1⟩
      · exact ⟨0, hA.proper.subset h ((hcar h).2.2 q i hz)⟩
      · obtain ⟨i', hi', z, hz', hend⟩ :=
          (L.mem_loopCircle_iff).1 (hz.symm.subset (mem_range_self 0))
        obtain ⟨t, ht⟩ := hi'
        obtain rfl : i' = i := (L.eq_imp i' i t 0 ht).1
        obtain ⟨u, hu⟩ := hend
        refine ⟨u, ?_⟩
        show ((L.curve i' u) 0, (L.curve i' u) 1) ∈ _
        rw [hu]
        rcases z with ⟨h, ⟨x, j⟩ | o⟩ | ⟨h, o⟩ | o
        · exact hA.proper.subset h ((hcar h).2.1 x j)
        · exact hA.proper.subset h ((hA.isHoleList h).shadow_mem o)
        · exact hA.proper.subset h ((hA.isHoleList h).shadow_mem o)
        · exact o.elim0
    · push Not at hi
      obtain ⟨⟨x, b⟩, rfl⟩ := hi
      obtain ⟨⟨h, y⟩, rfl⟩ := c.crossing.surjective x
      refine ⟨(V.strand (c.crossing ⟨h, y⟩, b)).2, ?_⟩
      exact ((V.shadow_strand _ b).trans (hpoint h y)).symm ▸ hA.proper.subset h ((hcar h).1 y)
  by_contra hs
  have hf : Continuous fun u =>
      ((L.shadow i u).1 - R.centre.1) ^ 2 + ((L.shadow i u).2 - R.centre.2) ^ 2 := by
    have := (L.smooth i).continuous
    unfold Link.shadow
    fun_prop
  obtain ⟨u, -, hu⟩ := intermediate_value_uIcc hf.continuousOn
    (mem_uIcc_of_le (le_of_lt (α := ℝ) hs₀) (not_lt.1 hs))
  obtain ⟨o, -⟩ := hA.isRimList.2.1 i u hu
  exact o.elim0

end LinkDiagram.Drawing

end Canon

end
