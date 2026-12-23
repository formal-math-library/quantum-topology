import Canon.Other.Proofs.Lemmas.Knot.Picture.Cut.SingleArc
import Canon.Other.Proofs.Lemmas.Knot.Picture.Trivial.FlatTangle
import Canon.Other.Proofs.Lemmas.LinkHomology.BarNatan.Local.Component

/-!
# The arcs of a link over a disc without crossings

Where a link crosses the rim of a disc transversally and its tangle over the disc has no crossing
and no circle, each connected part of it over the closed disc meets the rim at two points only,
which the tangle joins. So the tangle can be read off from the connected parts.

## Main results

* `Link.IsFilling.connectedComponentIn_iff`: the ends in one connected part are those of one arc;
* `Link.IsFilling.exists_entry`: a point over the disc follows an end in its connected part.
-/

noncomputable section

open Set Function Sum

namespace Canon.Link

open UnorientedVirtualTangleDiagram BarNatan

variable {L : Link} {c : ℝ × ℝ} {r : ℝ} {m : ℕ} {e : Fin m → PictureEnd}
  {T : VirtualTangleDiagram m} {point : Fin T.numCrossings → ℝ × ℝ}
  {ends : Fin T.numCrossings → Fin 4 → PictureEnd}
  {circle : Fin T.numFreeCircles → Set (EuclideanSpace ℝ (Fin 3))}

/-- An arc over the disc is a whole connected part of the link there. -/
private theorem IsRimArcs.connectedComponentIn_eq {n : ℕ} {comp : Fin n → Fin L.numComponents}
    {lo hi : Fin n → ℝ} (h : L.IsRimArcs c r comp lo hi)
    (hesc : ∀ i, ∃ s, L.shadow i s ∉ roundDisc c r) {j : Fin n} {u : ℝ}
    (hu : u ∈ Icc (lo j) (hi j)) :
    connectedComponentIn (L.overDisc c r) (L.curve (comp j) u) =
      L.curve (comp j) '' Icc (lo j) (hi j) := by
  have hsub : ∀ j, L.curve (comp j) '' Icc (lo j) (hi j) ⊆ L.overDisc c r := by
    rintro j _ ⟨v, hv, rfl⟩
    exact ⟨mem_iUnion.2 ⟨_, v, rfl⟩, h.mem_disc j v hv⟩
  have hx : L.curve (comp j) u ∈ L.overDisc c r := hsub j ⟨u, hu, rfl⟩
  refine subset_antisymm ?_ ((isPreconnected_Icc.image _
    (L.smooth _).continuous.continuousOn).subset_connectedComponentIn ⟨u, hu, rfl⟩ (hsub j))
  have hclosed : ∀ j, IsClosed (L.curve (comp j) '' Icc (lo j) (hi j)) := fun j =>
    (isCompact_Icc.image (L.smooth _).continuous).isClosed
  refine (isPreconnected_iff_subset_of_disjoint_closed.1 isPreconnected_connectedComponentIn _
    (⋃ k : {k // k ≠ j}, L.curve (comp k.1) '' Icc (lo k.1) (hi k.1)) (hclosed j)
    (isClosed_iUnion_of_finite fun k => hclosed k.1) (fun x hx' => ?_) ?_).resolve_right
    fun hright => ?_
  · obtain ⟨hxL, hxd⟩ := connectedComponentIn_subset _ _ hx'
    obtain ⟨i, v, rfl⟩ := mem_iUnion.1 hxL
    obtain ⟨k, q, rfl, hq⟩ := h.cover i v (hesc i) hxd
    have hmem : L.curve (comp k) v ∈ L.curve (comp k) '' Icc (lo k) (hi k) :=
      ⟨_, hq, L.curve_add_int _ _ _⟩
    by_cases hk : k = j
    · subst hk; exact .inl hmem
    · exact .inr (mem_iUnion.2 ⟨⟨k, hk⟩, hmem⟩)
  · refine eq_empty_of_forall_notMem fun x ⟨_, ⟨v, hv, hvx⟩, hx'⟩ => ?_
    obtain ⟨k, w, hw, hwx⟩ := mem_iUnion.1 hx'
    exact k.2 (h.eq_imp j k.1 v hv w hw (hvx.trans hwx.symm)).1.symm
  · obtain ⟨k, w, hw, hwx⟩ := mem_iUnion.1 (hright (mem_connectedComponentIn hx))
    exact k.2 (h.eq_imp j k.1 u hu w hw hwx.symm).1.symm

variable (h : L.IsFilling (.disc c r) e T point ends circle) [IsEmpty (Fin T.numCrossings)]
  [IsEmpty (Fin T.numFreeCircles)]
  (hne : ∀ i s, ((L.shadow i s).1 - c.1) ^ 2 + ((L.shadow i s).2 - c.2) ^ 2 = r ^ 2 →
    L.radialSpeed c i s ≠ 0)

include h hne

/-- With no circle over the disc every component leaves it. -/
theorem IsFilling.exists_notMem (i : Fin L.numComponents) :
    ∃ s, L.shadow i s ∉ roundDisc c r := by
  by_contra hall
  push Not at hall
  obtain ⟨g, -⟩ := h.isPiece.range_circle.superset ⟨i, rfl, fun s =>
    ⟨mem_openRoundDisc_of_forall_mem hne hall s, fun hmem =>
      isEmptyElim (mem_iUnion.1 hmem).choose⟩⟩
  exact isEmptyElim g

/-- A point over the disc follows an end of the tangle in its connected part over the disc. -/
theorem IsFilling.exists_entry (i : Fin L.numComponents) (u : ℝ)
    (hu : L.shadow i u ∈ roundDisc c r) :
    ∃ o v, v ≤ u ∧ (e o).1 = L.curve i v ∧ (∀ w ∈ Icc v u, L.shadow i w ∈ roundDisc c r) ∧
      connectedComponentIn (L.overDisc c r) (e o).1 =
        connectedComponentIn (L.overDisc c r) (L.curve i u) := by
  obtain ⟨n, comp, lo, hi, hA⟩ := exists_isRimArcs hne
  obtain ⟨j, q, rfl, hq⟩ := hA.cover i u (h.exists_notMem hne i) hu
  obtain ⟨o, ho⟩ := h.isPiece.isRimList.2.1 _ _ (hA.rim j (lo j) (mem_insert _ _))
  have hpt : (e o).1 = L.curve (comp j) (lo j - q) := by
    rw [ho, show lo j = lo j - q + q by ring, L.curve_add_int, add_sub_cancel_right]
  refine ⟨o, lo j - q, by linarith [hq.1], hpt, fun w hw => ?_, ?_⟩
  · rw [← L.shadow_add_int _ w q]
    exact hA.mem_disc j _ ⟨by linarith [hw.1], by linarith [hw.2, hq.2]⟩
  · rw [ho, ← L.curve_add_int (comp j) u q,
      hA.connectedComponentIn_eq (h.exists_notMem hne) hq,
      hA.connectedComponentIn_eq (h.exists_notMem hne) (left_mem_Icc.2 (hA.lt j).le)]

/-- The ends of the tangle in one connected part of the link over the disc are those of one
arc. -/
theorem IsFilling.connectedComponentIn_iff (hT : T.IsPlanar) (o o' : Fin m) :
    (e o').1 ∈ connectedComponentIn (L.overDisc c r) (e o).1 ↔
      o' = o ∨ o' = (stateSmoothing hT ∅).arc o := by
  have hP := h.isPiece
  have hr : 0 < r := hP.proper.radius_pos
  have hinj : Injective fun a => (e a).1 := fun a b hab =>
    hP.isRimList.injective_shadow hr (show ((e a).1 0, (e a).1 1) = ((e b).1 0, (e b).1 1) by
      simp only at hab; rw [hab])
  set M := (stateSmoothing hT ∅).arc with hM
  have hMne : ∀ a, M a ≠ a := fun a => Smoothing.arc_ne _ a
  -- the edge at a rim point
  have harc : ∀ a, tangleArc T (inr a) = inr (M a) := fun a => by
    rcases hb : tangleArc T (inr a) with ⟨x, -⟩ | b
    · exact isEmptyElim x
    have hedge : T.edge (inr a) = inr b :=
      (ArcCode.crossingPointEquiv _ m).symm.injective hb
    rcases (stateSetoid_inr_inr_iff hT (B := ∅)).1
        (.rel _ _ (.inl hedge) : T.stateSetoid ∅ (inr a) (inr b)) with hba | hba
    · exact absurd (hba ▸ hedge) (T.edge_ne _)
    · rw [hba]
  -- the run between the two ends of an arc
  have hrun : ∀ a, ∃ Y, IsPreconnected Y ∧ Y ⊆ L.overDisc c r ∧ (e a).1 ∈ Y ∧
      (e (M a)).1 ∈ Y := by
    have key : ∀ a, (e a).2 = false → ∃ Y, IsPreconnected Y ∧ Y ⊆ L.overDisc c r ∧ (e a).1 ∈ Y ∧
        (e (M a)).1 ∈ Y := fun a ha => by
      obtain ⟨i, s, δ, hδ, hs, ht, -, -, hin⟩ := hP.runsThrough (inr a) (by simp [setsOff, ha])
      rw [harc] at ht
      simp only [setsOff, Sum.elim_inr] at hs ht
      refine ⟨_, isPreconnected_Icc.image _ (L.smooth i).continuous.continuousOn, ?_,
        ⟨s, left_mem_Icc.2 (by linarith), hs⟩, ⟨s + δ, right_mem_Icc.2 (by linarith), ht⟩⟩
      rintro _ ⟨v, hv, rfl⟩
      refine ⟨mem_iUnion.2 ⟨i, v, rfl⟩, ?_⟩
      rcases hv.1.eq_or_lt with rfl | hv₁
      · rw [hs]; exact hP.isRimList.mem_roundDisc a
      rcases hv.2.eq_or_lt with rfl | hv₂
      · rw [ht]; exact hP.isRimList.mem_roundDisc (M a)
      exact le_of_lt (α := ℝ) (hin v ⟨hv₁, hv₂⟩).1
    intro a
    cases ha : (e a).2
    · exact key a ha
    · have hflag := hP.arc_flag (inr a)
      rw [harc] at hflag
      obtain ⟨Y, h₁, h₂, h₃, h₄⟩ := key (M a) (by simpa [setsOff, ha] using hflag)
      rw [hM, Smoothing.arc_arc] at h₄
      exact ⟨Y, h₁, h₂, h₄, h₃⟩
  obtain ⟨n, comp, lo, hi, hA⟩ := exists_isRimArcs hne
  have hesc := h.exists_notMem hne
  obtain ⟨i, s, hs, -, -⟩ := hP.isRimList.1 o
  have hsd : L.shadow i s ∈ roundDisc c r := by
    rw [Link.shadow, hs]; exact hP.isRimList.mem_roundDisc o
  obtain ⟨j, q, rfl, hq⟩ := hA.cover i s (hesc i) hsd
  have hC : connectedComponentIn (L.overDisc c r) (e o).1 =
      L.curve (comp j) '' Icc (lo j) (hi j) := by
    rw [← hs, ← L.curve_add_int (comp j) s q, hA.connectedComponentIn_eq hesc hq]
  -- the arc has two points over the rim
  have htwo : ∀ a, (e a).1 ∈ connectedComponentIn (L.overDisc c r) (e o).1 →
      (e a).1 = L.curve (comp j) (lo j) ∨ (e a).1 = L.curve (comp j) (hi j) := fun a ha => by
    rw [hC] at ha
    obtain ⟨v, hv, hva⟩ := ha
    have hrim := hP.isRimList.sq_add_sq a
    rw [← hva] at hrim
    rcases hA.eq_or_eq_of_mem_rim hne hv hrim with rfl | rfl
    exacts [.inl hva.symm, .inr hva.symm]
  obtain ⟨Y, hY, hYsub, hoY, hMY⟩ := hrun o
  have hmemM : (e (M o)).1 ∈ connectedComponentIn (L.overDisc c r) (e o).1 :=
    hY.subset_connectedComponentIn hoY hYsub hMY
  have hmem : (e o).1 ∈ connectedComponentIn (L.overDisc c r) (e o).1 :=
    mem_connectedComponentIn (hYsub hoY)
  refine ⟨fun ho' => ?_, fun ho' => ho'.elim (· ▸ hmem) (· ▸ hmemM)⟩
  rcases htwo o hmem with h₁ | h₁ <;> rcases htwo (M o) hmemM with h₂ | h₂ <;>
    rcases htwo o' ho' with h₃ | h₃
  all_goals first
    | exact .inl (hinj (h₃.trans h₁.symm))
    | exact .inr (hinj (h₃.trans h₂.symm))
    | exact absurd (hinj (h₂.trans h₁.symm)) (hMne o)

end Canon.Link

end
