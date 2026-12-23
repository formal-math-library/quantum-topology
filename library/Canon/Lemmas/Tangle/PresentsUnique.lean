/-
The code of the plane diagram of a tangle is unique up to a relabelling.
-/
import Canon.Lemmas.Tangle.MarkingPoints

/-!
# Uniqueness of the code of a tangle diagram

Two oriented codes of the plane diagram of one tangle (`TangleB.RawPD.Presents`) differ by a
relabelling of the crossings and a rotation of the labels of the four ends at each crossing
(`TangleB.RawPD.IsoCarrying`); the end points keep their names.

A dart of a code placed on a tangle is determined by its point and by whether the tangle runs out
along it (`TangleB.RawPD.IsMarking.eq_of_markPoint_eq`).  So the darts of the two codes are matched
by these data: the end `0` of a crossing of the first code goes to the dart of the second code at
the same point with the same direction, which fixes the crossing of the second code and the
rotation; the end `1` then goes to the next end counterclockwise, because in both codes this is
the end on the other branch that points to the left; the end point darts sit at the end points
of the tangle on each face, from left to right, in both codes.  A map of darts that keeps points
and directions carries arcs to arcs, since an arc ends at the first marked point after its
starting point.

## Main results

* `TangleB.RawPD.IsMarking.edge_map`: a map of the darts of two codes of one tangle that keeps the
  points and the directions of the darts carries arcs to arcs.
* `TangleB.RawPD.IsMarking.isoCarrying`, `TangleB.RawPD.Presents.isoCarrying`: two oriented codes of
  the diagram of one tangle differ by a relabelling.
-/

open Set

namespace TangleB

namespace RawPD

variable {a b k l : ℕ} {T : TangleB k l} {D D' : RawPD a b} {o : D.Orientation}
  {o' : D'.Orientation} {comp : D.Dart → Fin k ⊕ Fin l} {par : D.Dart → ℝ}
  {comp' : D'.Dart → Fin k ⊕ Fin l} {par' : D'.Dart → ℝ}

namespace IsMarking

/-- Two darts of two codes of one tangle that sit at the same point and are directed alike have
the same directed velocity. -/
theorem markDir_eq_of_markPoint_eq (hm : D.IsMarking o T comp par)
    (hm' : D'.IsMarking o' T comp' par') {d : D.Dart} {d' : D'.Dart}
    (h : markPoint T comp' par' d' = markPoint T comp par d) (ho : o'.out d' = o.out d) :
    markDir o' T comp' par' d' = markDir o T comp par d := by
  obtain ⟨hx, hs⟩ := T.curve_eq_imp (hm'.par_mem_familyDomain d') (hm.par_mem_familyDomain d) h
  unfold markDir
  rw [hx] at hs
  rw [ho, hx, T.deriv_curve_eq_of_sameParam hs]

/-- **A map of darts that keeps points and directions carries arcs to arcs.**  For two codes of
the diagram of one tangle, a map of the darts of the first to the darts of the second under which
every dart keeps its point and its direction commutes with the arcs. -/
theorem edge_map (hm : D.IsMarking o T comp par) (hm' : D'.IsMarking o' T comp' par')
    (φ : D.Dart → D'.Dart) (hpt : ∀ d, markPoint T comp' par' (φ d) = markPoint T comp par d)
    (hout : ∀ d, o'.out (φ d) = o.out d) (d : D.Dart) : D'.edge (φ d) = φ (D.edge d) := by
  -- a dart along which the tangle runs out
  have key : ∀ d, o.out d = true → D'.edge (φ d) = φ (D.edge d) := by
    intro d hd
    obtain ⟨δ, hδ, -, hp, harc, hfree⟩ := hm.exists_edge hd
    obtain ⟨hx, hs⟩ := T.curve_eq_imp (hm'.par_mem_familyDomain (φ d))
      (hm.par_mem_familyDomain d) (hpt d)
    rw [hx] at hs
    have hcurve : ∀ θ, T.curve (comp' (φ d)) (par' (φ d) + θ) = T.curve (comp d) (par d + θ) := by
      intro θ
      rw [hx]
      exact T.curve_eq_of_sameParam (hs.add_right θ)
    refine hm'.edge_eq_of ((hout d).trans hd) ?_ hδ ?_ ?_ ?_
    · rw [hout, o.out_edge, hd]
      rfl
    · rw [hpt, hp, hcurve]
    · intro i hi
      rw [hx] at hi
      rw [hi] at hs
      have h1 : par' (φ d) = par d := hs
      rw [h1]
      exact harc i hi
    · intro θ hθ
      rw [hcurve]
      exact hfree θ hθ
  rcases hb : o.out d with _ | _
  · have h1 : o.out (D.edge d) = true := by
      rw [o.out_edge, hb]
      rfl
    have h2 := key (D.edge d) h1
    rw [D.edge_edge] at h2
    rw [← h2, D'.edge_edge]
  · exact key d hb

/-- **Two codes of one tangle differ by a relabelling.**  Two oriented codes placed on the same
tangle in generic position have the same crossings, ends, arcs, strands in front and directions
up to a renaming of the crossings and a rotation of the labels of the ends at each crossing. -/
theorem isoCarrying (hm : D.IsMarking o T comp par) (hm' : D'.IsMarking o' T comp' par')
    (hT : T.HasGenericProjection) : IsoCarrying D D' o.out o'.out := by
  classical
  refine ⟨hm.2.2.2.2.2.2.2.2.2.2.2.2.2.trans hm'.2.2.2.2.2.2.2.2.2.2.2.2.2.symm, ?_⟩
  -- the dart of `D'` at the point of the end `0` of a crossing of `D`, with the same direction
  have hex : ∀ c : D.Crossing, ∃ x' : D'.Crossing × ZMod 4,
      markPoint T comp' par' (Sum.inl x') = markPoint T comp par (Sum.inl (c, 0)) ∧
        o'.out (Sum.inl x') = o.out (Sum.inl (c, 0)) := fun c =>
    hm'.exists_markPoint_eq hT (hm.markPoint_mem_carrier _) (hm.proj_markPoint_mem_crossings _) _
  choose g hg using hex
  -- the four ends at a crossing keep their points and directions
  have hcross : ∀ (c : D.Crossing) (j : ZMod 4),
      markPoint T comp' par' (Sum.inl ((g c).1, j + (g c).2)) =
          markPoint T comp par (Sum.inl (c, j)) ∧
        o'.out (Sum.inl ((g c).1, j + (g c).2)) = o.out (Sum.inl (c, j)) := by
    intro c j
    have h0 : markPoint T comp' par' (Sum.inl ((g c).1, 0 + (g c).2)) =
          markPoint T comp par (Sum.inl (c, 0)) ∧
        o'.out (Sum.inl ((g c).1, 0 + (g c).2)) = o.out (Sum.inl (c, 0)) := by
      rw [zero_add]
      exact hg c
    have h1 : markPoint T comp' par' (Sum.inl ((g c).1, 1 + (g c).2)) =
          markPoint T comp par (Sum.inl (c, 1)) ∧
        o'.out (Sum.inl ((g c).1, 1 + (g c).2)) = o.out (Sum.inl (c, 1)) := by
      have e1 : ((g c).1, 1 + (g c).2) = D'.rot (g c) := by
        show ((g c).1, 1 + (g c).2) = ((g c).1, (g c).2 + 1)
        rw [add_comm]
      rw [e1]
      -- the point: the other point of the tangle over the crossing
      have hpt1 : markPoint T comp' par' (Sum.inl (D'.rot (g c))) =
          markPoint T comp par (Sum.inl (c, 1)) := by
        have hproj : proj (markPoint T comp' par' (Sum.inl (D'.rot (g c)))) =
            proj (markPoint T comp par (Sum.inl (c, 1))) := by
          rw [hm'.proj_markPoint_rot, (hg c).1]
          exact (hm.markPoint_zero_one c).2
        rcases hT.2.2 _ (hm.markPoint_mem_carrier (Sum.inl (c, 0))) _
          (hm.markPoint_mem_carrier (Sum.inl (c, 1))) _
          (hm'.markPoint_mem_carrier (Sum.inl (D'.rot (g c)))) (hm.markPoint_zero_one c).2
          hproj.symm with h | h | h
        · exact absurd h (hm.markPoint_zero_one c).1
        · exact h.symm
        · exfalso
          apply hm'.markPoint_rot_ne (g c)
          rw [← h, (hg c).1]
      refine ⟨hpt1, ?_⟩
      -- the direction: the end on the other branch that points to the left
      by_contra hne
      have hopp1 : o'.out (Sum.inl (D'.opp (D'.rot (g c)))) = o.out (Sum.inl (c, 1)) := by
        rw [o'.out_opp]
        cases h1 : o'.out (Sum.inl (D'.rot (g c))) <;> cases h2 : o.out (Sum.inl (c, 1)) <;>
          simp_all
      have hd1 := hm.markDir_eq_of_markPoint_eq hm' (d := Sum.inl (c, 1))
        (d' := Sum.inl (D'.opp (D'.rot (g c)))) ((hm'.markPoint_opp _).trans hpt1) hopp1
      rw [hm'.markDir_opp] at hd1
      have hd0 := hm.markDir_eq_of_markPoint_eq hm' (d := Sum.inl (c, 0)) (d' := Sum.inl (g c))
        (hg c).1 (hg c).2
      have hpos' := hm'.det2_markDir_rot_pos hT (g c)
      have hpos : 0 < det2 (markDir o T comp par (Sum.inl (c, 0)))
          (markDir o T comp par (Sum.inl (c, 1))) := hm.det2_markDir_rot_pos hT (c, 0)
      rw [hd0] at hpos'
      rw [← hd1, det2_neg_right] at hpos
      linarith
    have hopp : ∀ i : ZMod 4,
        (markPoint T comp' par' (Sum.inl ((g c).1, i + (g c).2)) =
            markPoint T comp par (Sum.inl (c, i)) ∧
          o'.out (Sum.inl ((g c).1, i + (g c).2)) = o.out (Sum.inl (c, i))) →
        (markPoint T comp' par' (Sum.inl ((g c).1, i + 2 + (g c).2)) =
            markPoint T comp par (Sum.inl (c, i + 2)) ∧
          o'.out (Sum.inl ((g c).1, i + 2 + (g c).2)) = o.out (Sum.inl (c, i + 2))) := by
      rintro i ⟨hp, ho⟩
      have e1 : ((g c).1, i + 2 + (g c).2) = D'.opp ((g c).1, i + (g c).2) := by
        show ((g c).1, i + 2 + (g c).2) = ((g c).1, i + (g c).2 + 2)
        rw [add_right_comm]
      have e2 : (c, i + 2) = D.opp (c, i) := rfl
      rw [e1, e2, hm'.markPoint_opp, hm.markPoint_opp, o'.out_opp, o.out_opp, hp, ho]
      exact ⟨rfl, rfl⟩
    rcases zmod_four_cases j with rfl | rfl | rfl | rfl
    · exact h0
    · exact h1
    · exact hopp 0 h0
    · exact hopp 1 h1
  -- the crossings are matched bijectively
  have hinj : Function.Injective fun c => (g c).1 := by
    intro c c' h
    have h' : (g c).1 = (g c').1 := h
    have h1 : proj (markPoint T comp par (Sum.inl (c, 0))) =
        proj (markPoint T comp par (Sum.inl (c', 0))) := by
      rw [← (hg c).1, ← (hg c').1, hm'.proj_markPoint_eq (g c), hm'.proj_markPoint_eq (g c'), h']
    exact hm.fst_eq_of_proj_markPoint_eq h1
  have hsurj : Function.Surjective fun c => (g c).1 := by
    intro c'
    obtain ⟨x, hx, -⟩ := hm.exists_markPoint_eq hT (hm'.markPoint_mem_carrier (Sum.inl (c', 0)))
      (hm'.proj_markPoint_mem_crossings (c', 0)) true
    refine ⟨x.1, ?_⟩
    have h1 : proj (markPoint T comp' par' (Sum.inl (g x.1))) =
        proj (markPoint T comp' par' (Sum.inl (c', 0))) := by
      rw [(hg x.1).1, ← hm.proj_markPoint_eq x, hx]
    exact hm'.fst_eq_of_proj_markPoint_eq h1
  refine ⟨Equiv.ofBijective (fun c => (g c).1) ⟨hinj, hsurj⟩, fun c => (g c).2, ?_, ?_, ?_⟩
  · -- arcs
    have hpt : ∀ d, markPoint T comp' par' (dartMap (Equiv.ofBijective (fun c => (g c).1)
        ⟨hinj, hsurj⟩) (fun c => (g c).2) d) = markPoint T comp par d := by
      rintro (x | p)
      · exact (hcross x.1 x.2).1
      · exact hm.markPoint_inr_eq hm' (fun _ => rfl) rfl p
    have hout : ∀ d, o'.out (dartMap (Equiv.ofBijective (fun c => (g c).1)
        ⟨hinj, hsurj⟩) (fun c => (g c).2) d) = o.out d := by
      rintro (x | p)
      · exact (hcross x.1 x.2).2
      · exact hm.out_inr_eq hm' (fun _ => rfl) rfl p
    exact hm.edge_map hm' _ hpt hout
  · -- strands in front
    intro x
    have hiff : D'.isOver ((g x.1).1, x.2 + (g x.1).2) = true ↔ D.isOver x = true := by
      rw [hm'.isOver_iff, hm.isOver_iff]
      have e1 : D'.rot ((g x.1).1, x.2 + (g x.1).2) = ((g x.1).1, x.2 + 1 + (g x.1).2) := by
        show ((g x.1).1, x.2 + (g x.1).2 + 1) = ((g x.1).1, x.2 + 1 + (g x.1).2)
        rw [add_right_comm]
      have e2 : D.rot x = (x.1, x.2 + 1) := rfl
      rw [e1, e2, (hcross x.1 x.2).1, (hcross x.1 (x.2 + 1)).1]
    show D'.isOver ((g x.1).1, x.2 + (g x.1).2) = D.isOver x
    cases h1 : D'.isOver ((g x.1).1, x.2 + (g x.1).2) <;> cases h2 : D.isOver x <;> simp_all
  · -- directions
    rintro (x | p)
    · exact (hcross x.1 x.2).2
    · exact hm.out_inr_eq hm' (fun _ => rfl) rfl p

end IsMarking

/-- **The code of the plane diagram of a tangle is unique.**  Two oriented codes of the plane
diagram of one tangle differ by a relabelling: a bijection of the crossings and a rotation of the
labels of the four ends at each crossing, the end points being kept, which carries arcs to arcs,
strands in front to strands in front and directions to directions; and the two codes have the
same number of components without crossings. -/
theorem Presents.isoCarrying {T : TangleB k l} {D D' : RawPD a b} {o : D.Orientation}
    {o' : D'.Orientation} (h : D.Presents o T) (h' : D'.Presents o' T) :
    RawPD.IsoCarrying D D' o.out o'.out := by
  obtain ⟨hT, comp, par, hm⟩ := h
  obtain ⟨-, comp', par', hm'⟩ := h'
  exact hm.isoCarrying hm' hT

end RawPD

end TangleB
