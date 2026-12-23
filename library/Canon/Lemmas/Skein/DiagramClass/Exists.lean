/-
A positively ordered tangle over every stated diagram.
-/
import Canon.Skein.DiagramClass
import Canon.Lemmas.Skein.DiagramClass.HeightChange
import Canon.Lemmas.Skein.TangleBands
import Canon.Lemmas.Skein.TangleDiagram.Fibres

/-!
# A stated diagram has a class

Let `D` be a stated tangle in diagram position of an oriented surface `S`, and let `k` be a
smooth function on `S` which increases along every boundary edge, in the direction of the
boundary, and takes different values at different points of one boundary edge.  The shear
`(z, h) ↦ (z, h + N k z)` is a change of heights.  The tangle `D` has finitely many boundary
points and its heights are bounded, so for `N` large the shear puts the ends of `D` in the
positive order: its image is a positively ordered stated tangle in diagram position with the
stated diagram of `D`.

## Main results

* `Skein.StatedTangle.IsInDiagramPosition.exists_hasDiagramOf`: a positively ordered stated
  tangle in diagram position with the stated diagram of a given one.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

omit [FiniteDimensional ℝ E] in
/-- **A stated diagram has a positively ordered tangle over it.**  Let `D` be a stated tangle in
diagram position of the oriented surface `S`, and let `k` be a smooth function on `S` which
increases along the boundary, in the direction induced by the orientation, and which is
injective on every boundary edge.  Then there is a positively ordered stated tangle in diagram
position with the stated diagram of `D`: the image of `D` under a shear
`(z, h) ↦ (z, h + N k z)`. -/
theorem StatedTangle.IsInDiagramPosition.exists_hasDiagramOf {o : Manifold.Orientation I S}
    {D : StatedSurfaceTangle I S} (hD : D.IsInDiagramPosition) {k : S → ℝ}
    (hk : ContMDiff I 𝓘(ℝ, ℝ) ∞ k) (hmono : ∀ v w, BoundaryPrecedes o v w → k v < k w)
    (hinj : ∀ v ∈ I.boundary S, ∀ w ∈ I.boundary S,
      connectedComponentIn (I.boundary S) v = connectedComponentIn (I.boundary S) w →
      k v = k w → v = w) :
    ∃ T : StatedSurfaceTangle I S,
      T.HasDiagramOf D ∧ T.IsInDiagramPosition ∧ T.IsPositivelyOrdered o := by
  obtain ⟨n, m, c, a, σ, hpos, hD1⟩ := hD
  have hpar : IsTangleParam I (I.boundary S) c a := hpos.1
  -- the heights of the tangle are bounded
  obtain ⟨M, hM⟩ := hpar.1.isCompact.exists_bound_of_continuousOn
    (f := fun p : S × ℝ => p.2) continuous_snd.continuousOn
  -- the boundary points of the diagram are finitely many
  have hfin : (Prod.fst '' bandSystemSet c a ∩ I.boundary S).Finite := by
    rw [hpar.fst_image_inter_boundary]
    exact finite_range _
  -- the smallest gap between the values of `k` at two of them
  obtain ⟨δ, hδ, hgap⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ Prod.fst '' bandSystemSet c a ∩ I.boundary S,
      ∀ w ∈ Prod.fst '' bandSystemSet c a ∩ I.boundary S, k v < k w → δ ≤ k w - k v := by
    set G : Set ℝ := insert 1 ((fun x : S × S => k x.2 - k x.1) ''
      {x | x ∈ (Prod.fst '' bandSystemSet c a ∩ I.boundary S) ×ˢ
        (Prod.fst '' bandSystemSet c a ∩ I.boundary S) ∧ k x.1 < k x.2}) with hG
    have hGfin : G.Finite :=
      (((hfin.prod hfin).subset fun x hx => hx.1).image _).insert 1
    obtain ⟨δ, hδG, hmin⟩ := G.exists_min_image id hGfin (insert_nonempty _ _)
    refine ⟨δ, ?_, fun v hv w hw hvw => hmin _ (Or.inr ⟨(v, w), ⟨⟨hv, hw⟩, hvw⟩, rfl⟩)⟩
    rcases hδG with rfl | ⟨x, hx, rfl⟩
    · exact one_pos
    · exact sub_pos.2 hx.2
  set N : ℝ := (2 * M + 1) / δ with hN
  set f : S × ℝ → ℝ := fun p => p.2 + N * k p.1 with hf
  have hfs : ContMDiff (I.prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞ f :=
    contMDiff_snd.add (contMDiff_const.mul (hk.comp contMDiff_fst))
  have hfpos : ∀ z t, 0 < deriv (fun s => f (z, s)) t := fun z t => by
    have e : (fun s => f (z, s)) = fun s => s + N * k z := rfl
    rw [e, deriv_add_const, deriv_id'']
    exact one_pos
  -- the shear puts two boundary points in the order of the values of `k`
  have key : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ I.boundary S →
      q.1 ∈ I.boundary S → k p.1 < k q.1 → f p < f q := by
    intro p hp q hq hpb hqb hlt
    have h1 := hgap p.1 ⟨⟨p, hp, rfl⟩, hpb⟩ q.1 ⟨⟨q, hq, rfl⟩, hqb⟩ hlt
    have h2 : |p.2| ≤ M := by simpa using hM p hp
    have h3 : |q.2| ≤ M := by simpa using hM q hq
    have hM0 : 0 ≤ M := (abs_nonneg _).trans h2
    have h4 : 2 * M + 1 ≤ N * (k q.1 - k p.1) := by
      have h5 : 2 * M + 1 = N * δ := by
        rw [hN, div_mul_cancel₀ _ hδ.ne']
      rw [h5]
      exact mul_le_mul_of_nonneg_left h1 (div_nonneg (by linarith) hδ.le)
    have h6 := (abs_le.1 h2).2
    have h7 := (abs_le.1 h3).1
    show p.2 + N * k p.1 < q.2 + N * k q.1
    linarith
  have hend : ∀ p ∈ bandSystemSet c a, ∀ q ∈ bandSystemSet c a, p.1 ∈ I.boundary S →
      q.1 ∈ I.boundary S →
      connectedComponentIn (I.boundary S) p.1 = connectedComponentIn (I.boundary S) q.1 →
      f p = f q → p = q := by
    intro p hp q hq hpb hqb hcc hpq
    by_cases hfst : p.1 = q.1
    · refine Prod.ext hfst ?_
      have h1 : p.2 + N * k p.1 = q.2 + N * k q.1 := hpq
      rw [hfst] at h1
      linarith
    · exfalso
      rcases lt_or_gt_of_ne (fun h : k p.1 = k q.1 => hfst (hinj p.1 hpb q.1 hqb hcc h))
        with h | h
      · exact (key p hp q hq hpb hqb h).ne hpq
      · exact (key q hq p hp hqb hpb h).ne hpq.symm
  have hpos' := hpos.comp_heightChange hfs hfpos hend
  refine ⟨⟨(bandSystemSet (fun i x => ((c i x).1, f (c i x))) fun j x => ((a j x).1, f (a j x)),
    bandEnds (fun j x => ((a j x).1, f (a j x))) σ), n, m, _, _, σ, hpos'.1, rfl, rfl⟩,
    ⟨f, hfs, hfpos, ?_, fun l => ?_⟩, ⟨n, m, _, _, σ, hpos', rfl⟩, ?_⟩
  · rw [hD1]
    exact TangleStack.bandSystemSet_comp (fun p : S × ℝ => (p.1, f p)) c a
  · rw [hD1]
    exact TangleStack.bandEnds_comp (fun p : S × ℝ => (p.1, f p)) a σ l
  · have e : bandSystemSet (fun i x => ((c i x).1, f (c i x)))
        (fun j x => ((a j x).1, f (a j x))) =
        (fun p : S × ℝ => (p.1, f p)) '' bandSystemSet c a :=
      TangleStack.bandSystemSet_comp (fun p : S × ℝ => (p.1, f p)) c a
    intro p' hp' q' hq' hprec
    obtain ⟨p, hp, rfl⟩ : p' ∈ (fun p : S × ℝ => (p.1, f p)) '' bandSystemSet c a := by
      rw [← e]
      exact hp'
    obtain ⟨q, hq, rfl⟩ : q' ∈ (fun p : S × ℝ => (p.1, f p)) '' bandSystemSet c a := by
      rw [← e]
      exact hq'
    have hlt : k p.1 < k q.1 := hmono _ _ hprec
    obtain ⟨ψ, hψ, x, -, y, -, hx, hy, -, hxp, hyq⟩ := hprec
    have hpb : p.1 ∈ I.boundary S := hxp ▸ (hψ.2.2.2 x).2 hx
    have hqb : q.1 ∈ I.boundary S := hyq ▸ (hψ.2.2.2 y).2 hy
    exact key p hp q hq hpb hqb hlt

end Skein
