/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.BadArc.Absorption
import Canon.Lemmas.QuantumTrace.BadArc.CornerInverse
import Canon.Lemmas.Skein.Closure.EndNumbering
import Canon.Lemmas.Surface.IdealRealization.Unglue

/-!
# The absorbers of the boundary sides of a glued space of triangles

Let `S` be the glued space of a labelling of the sides of finitely many ideal triangles.  For a
boundary side `b` of `S` and a finite family of stated tangles, take a chart at the puncture
which `b` leaves, so deep that the end of its corner arc on `b` lies at a smaller parameter of
the side than every end of the tangles of the family.  If the corner arc arrives on another
boundary side, its class with the states `+` is invertible modulo the bad arcs, and it absorbs
a state `-` on `b` of every tangle of the family whose states are sorted on `b`
(`Skein.StatedSkein.exists_mk_mul_mk_arcTangle_sub_mem_badArcIdeal`).  If it arrives on `b`
itself, the same holds for the twisted corner arc, whose end on the leaving side is the higher
one, once its class with the states `-`, `+` lies in the ideal of the bad arcs and its class
with the states `+` is invertible on the right modulo that ideal.

## Main statements

* `Skein.StatedTangle.finite_setOf_fst_mem_ends`: a stated tangle has ends over finitely many
  points.
* `Surface.IdealTriangulation.exists_pos_forall_isSidePoint_lt`: finitely many points of a side
  lie at parameters bounded below.
* `Skein.StatedSkein.exists_cornerBand_absorber_sideSet`: the absorber of a boundary side for a
  finite family of stated tangles is the class of a corner band of a chart.
* `Skein.StatedSkein.exists_absorber_sideSet`: the absorber, with the chart forgotten.
-/

universe u t

open scoped Manifold ContDiff
open Set Surface Surface.IdealRealization Surface.ClosurePattern

noncomputable section

namespace Skein

/-- A stated tangle has ends over finitely many points of the surface. -/
theorem StatedTangle.finite_setOf_fst_mem_ends {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {S : Type*}
    [TopologicalSpace S] [ChartedSpace H S] {X : Set S} {L : Type*} (T : StatedTangle I X L) :
    {z : S | ∃ l, ∃ p ∈ T.1.2 l, p.1 = z}.Finite := by
  obtain ⟨n, m, c, a, σ, hp, -, he⟩ := T.2
  refine (Set.finite_range fun e : Fin m × Bool => (a e.1 (endParam e.2, 0)).1).subset ?_
  rintro z ⟨l, p, hp', rfl⟩
  rw [he] at hp'
  obtain ⟨e, -, s, hs, rfl⟩ := mem_bandEnds_iff.1 hp'
  exact ⟨e, (hp.fst_eq_of_mem_endSegment ⟨s, hs, rfl⟩).symm⟩

end Skein

namespace Surface.IdealTriangulation

/-- Finitely many points of a surface with an ideal triangulation lie, on a given side of a
face, at parameters above some positive number. -/
theorem exists_pos_forall_isSidePoint_lt {S : Type*} [TopologicalSpace S] {F E : Type*}
    (lam : IdealTriangulation S F E) (f : F) (k : Fin 3) {Z : Set S} (hZ : Z.Finite) :
    ∃ t₀ : ℝ, 0 < t₀ ∧ ∀ z ∈ Z, ∀ s, lam.IsSidePoint f k s z → t₀ < s := by
  induction Z, hZ using Set.Finite.induction_on with
  | empty => exact ⟨1, one_pos, fun z hz => absurd hz (Set.notMem_empty z)⟩
  | @insert z Z _ _ ih =>
    obtain ⟨t₀, ht₀, h⟩ := ih
    by_cases hex : ∃ s, lam.IsSidePoint f k s z
    · obtain ⟨s₀, hs₀⟩ := hex
      refine ⟨min t₀ (s₀ / 2), lt_min ht₀ (half_pos hs₀.pos_lt_one.1), ?_⟩
      rintro z' (rfl | hz') s hs
      · rw [hs.param_eq hs₀]
        exact (min_le_right _ _).trans_lt (half_lt_self hs₀.pos_lt_one.1)
      · exact (min_le_left _ _).trans_lt (h z' hz' s hs)
    · refine ⟨t₀, ht₀, ?_⟩
      rintro z' (rfl | hz') s hs
      · exact absurd ⟨s, hs⟩ hex
      · exact h z' hz' s hs

end Surface.IdealTriangulation

namespace Skein

variable {ι : Type u} [Finite ι] {E : Type t} {side : ι → Fin 3 → E}
  [hs : Fact (SideLeTwo side)] {hsurj : ∀ e, ∃ i k, side i k = e} {R : Type*} [CommRing R]
  {r : Rˣ}

/-- **The corner band absorbing a boundary side.**  In the glued space of a labelling of the sides of
finitely many ideal triangles, let `Q b ψ` be a property of the charts `ψ` at the puncture which
the boundary side `b` leaves.  Let every boundary side have such charts with the property whose
corner arcs end on the side at arbitrarily small parameters (`hcorner`), and let, for a chart
with the property whose corner arc arrives on the same boundary side, the class of the twisted
corner arc with the states `-`, `+` lie in the ideal of the bad arcs and its class with the
states `+` be invertible on the right modulo that ideal (`hone`).  Then for every boundary side
`b` and every finite family of stated tangles there is a chart `ψ` with the property whose
corner arc leaves on `b`, such that the band `U` over the corner arc with the states `+` (the
twisted one if the corner arc arrives on `b`, else the straight one) is invertible on the right
modulo the bad arcs, and such that for every tangle `Y` of
the family whose states are sorted on `b`, with an end with the state `-` on `b`, the product
`[Y] [U]` is, modulo the bad arcs, a multiple of the class of a stated tangle with as many ends
as `Y` and the sum of the states of `Y` plus `2`. -/
theorem StatedSkein.exists_cornerBand_absorber_sideSet
    {Q : BoundarySide side → (EuclideanHalfSpace 2 → IdealRealization side) → Prop}
    (hcorner : ∀ (b : BoundarySide side) (t₀ : ℝ), 0 < t₀ →
      ∃ (ψ : EuclideanHalfSpace 2 → IdealRealization side) (t : ℝ),
        IsOrientedCorner orientation ψ ∧ Q b ψ ∧ t < t₀ ∧
          (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint b.1.1 b.1.2 t
            (ψ (halfPlanePt 0 (-1))))
    (hone : ∀ (b : BoundarySide side) (ψ : EuclideanHalfSpace 2 → IdealRealization side)
      (hψ : IsOrientedCorner orientation ψ), Q b ψ → ψ (halfPlanePt 0 (-1)) ∈ sideSet b →
      ψ (halfPlanePt 0 1) ∈ sideSet b →
      StatedSkein.mk orientation R r (arcTangle hψ.isTangleParam_arch_return (-1) 1) ∈
          StatedSkein.badArcIdeal orientation R r ∧
        ∃ N, StatedSkein.mk orientation R r (arcTangle hψ.isTangleParam_arch_return 1 1) * N -
          1 ∈ StatedSkein.badArcIdeal orientation R r)
    (b : BoundarySide side)
    (Ys : Finset (StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side))) :
    ∃ (ψ : EuclideanHalfSpace 2 → IdealRealization side) (t : ℝ)
      (hψ : IsOrientedCorner orientation ψ)
      (U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)), Q b ψ ∧
      (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint b.1.1 b.1.2 t
        (ψ (halfPlanePt 0 (-1))) ∧
      ((ψ (halfPlanePt 0 1) ∈ sideSet b ∧ U = arcTangle hψ.isTangleParam_arch_return 1 1) ∨
        (ψ (halfPlanePt 0 1) ∉ sideSet b ∧ U = arcTangle hψ.isTangleParam_arch 1 1)) ∧
      U.1.2 (-1) = ∅ ∧
      (∃ N, StatedSkein.mk orientation R r U * N - 1 ∈
        StatedSkein.badArcIdeal orientation R r) ∧
      ∀ Y ∈ Ys, (∀ p ∈ Y.1.2 1, ∀ q ∈ Y.1.2 (-1), p.1 ∈ sideSet b → q.1 ∈ sideSet b →
          q.2 < p.2) → (∃ q ∈ Y.1.2 (-1), q.1 ∈ sideSet b) →
        ∃ (c : R) (J : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)),
          J.endCount univ = Y.endCount univ ∧ J.stateSum univ = Y.stateSum univ + 2 ∧
            StatedSkein.mk orientation R r Y * StatedSkein.mk orientation R r U -
              c • StatedSkein.mk orientation R r J ∈
                StatedSkein.badArcIdeal orientation R r := by
  set lam := IdealTriangulation.ofSide side hsurj hs.out with hlam'
  have := lam.t2Space
  have hlam : lam.IsSmooth (𝓡∂ 2) orientation := IdealTriangulation.isSmooth_ofSide hsurj
  have hb : lam.IsBoundaryEdge (lam.side b.1.1 b.1.2) := isBoundaryEdge_ofSide_side hsurj b
  have hedge : lam.edgeSet (lam.side b.1.1 b.1.2) = sideSet b := edgeSet_ofSide_side hsurj b
  -- a parameter of the side below all the ends of the family
  obtain ⟨t₀, ht₀, hdeep⟩ := lam.exists_pos_forall_isSidePoint_lt b.1.1 b.1.2
    (Z := ⋃ Y ∈ (Ys : Set (StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side))),
      {z | ∃ l, ∃ p ∈ Y.1.2 l, p.1 = z})
    (Ys.finite_toSet.biUnion fun Y _ => Y.finite_setOf_fst_mem_ends)
  obtain ⟨ψ, t, hψ, hQ, htt₀, hside⟩ := hcorner b t₀ ht₀
  have hleave : ψ (halfPlanePt 0 (-1)) ∈ sideSet b := hedge ▸ hside.mem_edgeSet
  -- an arc with the states `+`, `+` has no end with the state `-`
  have hplus : ∀ {aU : ℝ × ℝ → IdealRealization side × ℝ}
      (hU : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => aU)),
      (arcTangle hU (1 : ℤˣ) 1).1.2 (-1) = ∅ := by
    intro aU hU
    ext p
    simp only [mem_arcTangle_ends, mem_empty_iff_false, iff_false, not_exists, not_and]
    intro s _ h
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact absurd h (by decide)
  -- the absorption, for an arc over the standard curve of the chart
  have habs : ∀ {η : ℝ → ℝ}
      (hU : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
        (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 =>
          verticalBand (fun t => ψ (arch (fun t => 2 * t - 1) t)) η (1 / 4))),
      (ψ (halfPlanePt 0 1) ∈ sideSet b → η 1 < η 0) →
      StatedSkein.mk orientation R r (arcTangle hU (-1) 1) ∈
        StatedSkein.badArcIdeal orientation R r →
      ∀ Y ∈ Ys, (∀ p ∈ Y.1.2 1, ∀ q ∈ Y.1.2 (-1), p.1 ∈ sideSet b → q.1 ∈ sideSet b →
          q.2 < p.2) → (∃ q ∈ Y.1.2 (-1), q.1 ∈ sideSet b) →
        ∃ (c : R) (J : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)),
          J.endCount univ = Y.endCount univ ∧ J.stateSum univ = Y.stateSum univ + 2 ∧
            StatedSkein.mk orientation R r Y * StatedSkein.mk orientation R r (arcTangle hU 1 1) -
              c • StatedSkein.mk orientation R r J ∈
                StatedSkein.badArcIdeal orientation R r := by
    intro η hU hη hbad Y hY hsorted hminus
    obtain ⟨J, h1, h2, h3⟩ := StatedSkein.exists_mk_mul_mk_arcTangle_sub_mem_badArcIdeal R r
      hlam hb hU (t := t)
      (by
        change lam.IsSidePoint b.1.1 b.1.2 t (ψ (arch (fun t => 2 * t - 1) 0))
        rw [arch_zero_eq_halfPlanePt]
        exact hside)
      (by
        intro h
        change ψ (arch (fun t => 2 * t - 1) 1) ∈ lam.edgeSet (lam.side b.1.1 b.1.2) at h
        rw [arch_one_eq_halfPlanePt, hedge] at h
        have := hη h
        simpa [verticalBand_apply] using this)
      hbad Y (hedge ▸ hsorted) (hedge ▸ hminus)
      (fun l p hp s hs => htt₀.trans (hdeep p.1
        (mem_iUnion₂.2 ⟨Y, Finset.mem_coe.2 hY, l, p, hp, rfl⟩) s hs))
    exact ⟨_, J, h1, h2, h3⟩
  by_cases harrive : ψ (halfPlanePt 0 1) ∈ sideSet b
  · -- the corner arc arrives on the same side: the twisted corner arc
    obtain ⟨hbad, hinv⟩ := hone b ψ hψ hQ hleave harrive
    exact ⟨ψ, t, hψ, _, hQ, hside, Or.inl ⟨harrive, rfl⟩, hplus _, hinv,
      habs hψ.isTangleParam_arch_return (fun _ => by norm_num) hbad⟩
  · -- the corner arc arrives on another side: the corner arc
    have hne : connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side))
          (ψ (halfPlanePt 0 (-1))) ≠
        connectedComponentIn ((𝓡∂ 2).boundary (IdealRealization side))
          (ψ (halfPlanePt 0 1)) := by
      rw [connectedComponentIn_boundary_eq_sideSet hsurj hleave]
      intro h
      refine harrive (h ▸ mem_connectedComponentIn ?_)
      have h0 : halfPlanePt 0 1 ≠ 0 := by
        intro h0
        have e1 : (halfPlanePt 0 1).val 1 = 0 := by
          rw [h0]
          rfl
        rw [halfPlanePt_val_one] at e1
        exact one_ne_zero e1
      exact (hψ.2.2.2.1 _ h0).2 (by rw [halfPlanePt_val_zero, max_self])
    exact ⟨ψ, t, hψ, _, hQ, hside, Or.inr ⟨harrive, rfl⟩, hplus _,
      ⟨_, (StatedSkein.mk_arcTangle_arch_mul_sub_one_mem_badArcIdeal R r hψ hne
        hψ.isTangleParam_arch).1⟩,
      habs hψ.isTangleParam_arch (fun h => absurd h harrive)
        (TwoSidedIdeal.subset_span ⟨_, (isCornerArc_arcTangle_arch hψ _ (-1) 1).isBadArc, rfl⟩)⟩

/-- **The absorber of a boundary side.**  In the glued space of a labelling of the sides of
finitely many ideal triangles, let `Q b ψ` be a property of the charts `ψ` at the puncture which
the boundary side `b` leaves.  Let every boundary side have such charts with the property whose
corner arcs end on the side at arbitrarily small parameters (`hcorner`), and let, for a chart
with the property whose corner arc arrives on the same boundary side, the class of the twisted
corner arc with the states `-`, `+` lie in the ideal of the bad arcs and its class with the
states `+` be invertible on the right modulo that ideal (`hone`).  Then for every boundary side
`b` and every finite family of stated tangles there is a stated tangle `U` with all states `+`,
whose class is invertible on the right modulo the bad arcs, such that for every tangle `Y` of
the family whose states are sorted on `b`, with an end with the state `-` on `b`, the product
`[Y] [U]` is, modulo the bad arcs, a multiple of the class of a stated tangle with as many ends
as `Y` and the sum of the states of `Y` plus `2`. -/
theorem StatedSkein.exists_absorber_sideSet
    {Q : BoundarySide side → (EuclideanHalfSpace 2 → IdealRealization side) → Prop}
    (hcorner : ∀ (b : BoundarySide side) (t₀ : ℝ), 0 < t₀ →
      ∃ (ψ : EuclideanHalfSpace 2 → IdealRealization side) (t : ℝ),
        IsOrientedCorner orientation ψ ∧ Q b ψ ∧ t < t₀ ∧
          (IdealTriangulation.ofSide side hsurj hs.out).IsSidePoint b.1.1 b.1.2 t
            (ψ (halfPlanePt 0 (-1))))
    (hone : ∀ (b : BoundarySide side) (ψ : EuclideanHalfSpace 2 → IdealRealization side)
      (hψ : IsOrientedCorner orientation ψ), Q b ψ → ψ (halfPlanePt 0 (-1)) ∈ sideSet b →
      ψ (halfPlanePt 0 1) ∈ sideSet b →
      StatedSkein.mk orientation R r (arcTangle hψ.isTangleParam_arch_return (-1) 1) ∈
          StatedSkein.badArcIdeal orientation R r ∧
        ∃ N, StatedSkein.mk orientation R r (arcTangle hψ.isTangleParam_arch_return 1 1) * N -
          1 ∈ StatedSkein.badArcIdeal orientation R r)
    (b : BoundarySide side)
    (Ys : Finset (StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side))) :
    ∃ U : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side), U.1.2 (-1) = ∅ ∧
      (∃ N, StatedSkein.mk orientation R r U * N - 1 ∈
        StatedSkein.badArcIdeal orientation R r) ∧
      ∀ Y ∈ Ys, (∀ p ∈ Y.1.2 1, ∀ q ∈ Y.1.2 (-1), p.1 ∈ sideSet b → q.1 ∈ sideSet b →
          q.2 < p.2) → (∃ q ∈ Y.1.2 (-1), q.1 ∈ sideSet b) →
        ∃ (c : R) (J : StatedSurfaceTangle (𝓡∂ 2) (IdealRealization side)),
          J.endCount univ = Y.endCount univ ∧ J.stateSum univ = Y.stateSum univ + 2 ∧
            StatedSkein.mk orientation R r Y * StatedSkein.mk orientation R r U -
              c • StatedSkein.mk orientation R r J ∈
                StatedSkein.badArcIdeal orientation R r := by
  obtain ⟨_, _, _, U, -, -, -, h⟩ :=
    StatedSkein.exists_cornerBand_absorber_sideSet hcorner hone b Ys
  exact ⟨U, h⟩

end Skein
