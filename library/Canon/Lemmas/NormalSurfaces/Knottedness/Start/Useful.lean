/-
The first stage of a knot exterior is useful.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.LakeEuler
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.ConnectedBoundary
import Canon.Lemmas.NormalSurfaces.Knottedness.Start.LakeCocycle

/-!
# The first stage is useful

When closed walks in the boundary on which a face cocycle is odd are essential in the tetrahedra,
the boundary of a disc of the first stage parts the lakes into two colours, and with at most four
classes of face cocycles one of the colours is a disc. As the first stage has no marks, this disc
has trivial boundary.

## Main results

* `IsStageData.componentSetoid_start`: the first stage of an exterior is one component.
* `IsStageData.isUseful_start`.
-/

namespace NormalSurfaces.Knottedness

open Equiv TruncatedTetrahedron PatternedComplex Stage

namespace IsStageData

variable {V : Type*} [DecidableEq V] {n : ℕ} {v : Fin n → Fin 4 → V} (h : IsStageData v)

/-- The first stage of an exterior is one component. -/
theorem componentSetoid_start (hX : IsExteriorData v) (d e : Fin h.start.size) :
    h.start.componentSetoid d e := by
  obtain ⟨i, hi⟩ := h.exists_cellSetoid_tetraDart d
  obtain ⟨j, hj⟩ := h.exists_cellSetoid_tetraDart e
  let o : Fin n → Fin h.start.size := fun k => h.tetraDart k (0, 0, 0)
  let s : Fin n → Fin n → Prop := fun k l => h.start.componentSetoid (o k) (o l)
  have hstep : ∀ p q, Matched v p q → s p.1 q.1 := by
    intro p q e
    obtain ⟨x, hx⟩ := (exists_region_eq p.2).2
    obtain ⟨-, hgl, -⟩ := glueFun_of_matched h (d := (p.1, x)) (a := p.2) hx e
    refine Setoid.trans' _ (componentSetoid_of_cellSetoid (h.cellSetoid_tetraDart p.1 x))
      (Setoid.trans' _ (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl))) ?_)
    rw [h.glue_tetraDart, hgl]
    exact componentSetoid_of_cellSetoid (Setoid.symm' _ (h.cellSetoid_tetraDart _ _))
  -- tetrahedra at one vertex
  have hstar : ∀ k a l b, v k a = v l b → s k l := fun k a l b e =>
    (hX.vertex_star (fun m => s k m) (v k a) (fun p q hpq _ =>
      ⟨fun hp => Setoid.trans' _ hp (hstep p q hpq),
        fun hq => Setoid.trans' _ hq (Setoid.symm' _ (hstep p q hpq))⟩)
      k a l b rfl e.symm).1 (Setoid.refl' _ _)
  have hbdry : ∀ k, ∃ p, partner v p = none ∧ s k p.1 := fun k =>
    hX.exists_boundary (fun m => s k m) (fun p q hpq hp => Setoid.trans' _ hp (hstep p q hpq)) k
      (Setoid.refl' _ _)
  obtain ⟨p, hp, hip⟩ := hbdry i
  obtain ⟨q, hq, hjq⟩ := hbdry j
  have hface : ∀ p : Fin n × Fin 4, ∃ b, v p.1 b ∈ faceSet v p := fun p => by
    obtain ⟨b, hb⟩ := exists_ne p.2
    exact ⟨b, Finset.mem_image_of_mem _ (Finset.mem_erase.2 ⟨hb, Finset.mem_univ _⟩)⟩
  obtain ⟨b, hb⟩ := hface p
  obtain ⟨c, hc⟩ := hface q
  obtain ⟨k, a, hka, hsk⟩ := hX.boundary_connected (fun x => ∃ k a, v k a = x ∧ s p.1 k)
    (fun r _ x hx y hy ⟨k, a, hka, hk⟩ => by
      obtain ⟨a', -, rfl⟩ := Finset.mem_image.1 hx
      obtain ⟨b', -, rfl⟩ := Finset.mem_image.1 hy
      exact ⟨r.1, b', rfl, Setoid.trans' _ hk (hstar k a r.1 a' hka)⟩)
    (v p.1 b) (v q.1 c) ⟨p, hp, hb⟩ ⟨q, hq, hc⟩ ⟨p.1, b, rfl, Setoid.refl' _ _⟩
  exact Setoid.trans' _ (componentSetoid_of_cellSetoid (Setoid.symm' _ hi)) <|
    Setoid.trans' _ hip <| Setoid.trans' _ hsk <| Setoid.trans' _ (hstar k a q.1 c hka) <|
      Setoid.trans' _ (Setoid.symm' _ hjq) (componentSetoid_of_cellSetoid hj)

/-- **The first stage of the exterior of a knot is useful.** -/
theorem isUseful_start (hopen : h.HasOpenEdges) (hX : IsExteriorData v)
    (hlink : HasLinkPotentials v) (hodd : HasOddWalksEssential v) (hfour : HasFourFaceClasses v) :
    h.start.IsUseful := by
  intro P hP _
  have hsep := h.hasSeparateCaps_start
  have hω : ∀ d e, h.start.vertexSetoid d e → h.cornerVertex e = h.cornerVertex d :=
    fun d e => h.cornerVertex_eq_of_vertexSetoid
  have hz := fun z (hz : h.start.IsLakeCocycle z) =>
    h.exists_isFaceCocycle_of_isLakeCocycle hopen hX hlink hz
  obtain ⟨col, hcol⟩ : ∃ col, P.IsColouring col := by
    refine (hP.exists_isColouring_or_oddLoop hsep hω (IsFaceCocycle v)
      (fun w hw d hd a b c ha hb hc => ?_) fun z hz' => ?_).resolve_right ?_
    · obtain ⟨p, hp, hmem⟩ := h.exists_face_of_lake hd
      exact hw p hp _ (hmem a ha) _ (hmem b hb) _ (hmem c hc)
    · obtain ⟨w, g, hw, hg, hwg⟩ := hz z hz'
      refine ⟨w, g, hw, fun d hd => ?_, hwg⟩
      have hne : h.start.kind d ≠ .glued := by simp [hd]
      rw [turn_apply]
      exact hg _ _ (vertexSetoid_next_boundaryMate hne)
    · rintro ⟨w, hw, x, k, hxk, hstep, hsum, hnull⟩
      obtain ⟨G, _, ρ, hρ, hne⟩ := hodd w hw x k ⟨hxk, fun i hi => by
        obtain ⟨d, a, b, hd, ha, hb, ea, eb⟩ := hstep i hi
        obtain ⟨p, hp, hmem⟩ := h.exists_face_of_lake hd
        exact ⟨p, hp, ea ▸ hmem a ha, eb ▸ hmem b hb⟩⟩ hsum
      refine hne (hnull G ρ fun a b c hab hac => ?_)
      obtain ⟨a', ha⟩ := h.exists_cornerVertex_eq a
      obtain ⟨b', hb⟩ := h.exists_cornerVertex_eq b
      obtain ⟨c', hc⟩ := h.exists_cornerVertex_eq c
      rw [h.cellIndex_eq_of_cellSetoid hab] at hb
      rw [h.cellIndex_eq_of_cellSetoid hac] at hc
      rw [ha, hb, hc]
      exact hρ _ _ _ _
  obtain ⟨F, hF⟩ := hfour
  have hχ := card_lake_le h.start hsep hω (IsFaceCocycle v) hz F fun w w' hw hw' e => by
    obtain ⟨f, hf⟩ := hF w w' hw hw' e
    refine ⟨f, fun d hd => ?_⟩
    obtain ⟨p, hp, hmem⟩ := h.exists_face_of_lake hd
    exact hf p hp _ (hmem d (Perm.SameCycle.refl _ _)) _
      (hmem _ (Perm.sameCycle_apply_right.2 (Perm.SameCycle.refl _ _)))
  obtain ⟨col', hcol', hside⟩ := hP.exists_isDiscSide hsep h.hasRegularVertices_start
    (fun d e hd he => (h.hasConnectedBoundary_start hX).2 d e hd he
      (h.componentSetoid_start hX d e)) hχ hcol
  refine ⟨col', hcol', hside, fun d e hd _ => absurd hd.1.1 (by simp [h.mark_start]),
    fun A hA _ => Set.eq_empty_iff_forall_notMem.2 fun d hd => ?_⟩
  exact absurd (hA d hd).1.1 (by simp [h.mark_start])

end IsStageData

end NormalSurfaces.Knottedness
