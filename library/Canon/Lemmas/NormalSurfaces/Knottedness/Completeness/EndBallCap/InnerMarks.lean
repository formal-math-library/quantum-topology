/-
The marks inside the node of an end ball.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.BandEuler
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.EndBallCap.Forest
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FaceBoundary
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.UnglueVertices
import Canon.Lemmas.NormalSurfaces.Knottedness.GoodStage
import Canon.Lemmas.NormalSurfaces.Knottedness.Invariance.Cut
import Canon.Lemmas.NormalSurfaces.Knottedness.PatternGraph
import Canon.Lemmas.NormalSurfaces.Knottedness.Sound.Frontier

/-!
# The marks inside an end node

In a good stage the complex opened at the quads has separate caps, regular vertices and no loose
ends. So the marks in the open disc of an end node are a forest with at most three ends at the
band, and with one branch exactly when there are three. A set of regions there that is closed
across unmarked edges and misses the band would be bounded by marks alone, so there is none: each
face of an old lake comes to the band.

## Main results

* `IsEndBall.hasSeparateCaps_opened`, `hasRegularVertices_opened`, `hasClosedMarks_opened`.
* `IsEndBall.innerMarks_branches`: the branches inside.
* `IsEndBall.exists_band_faceSetoid`: each face comes to the band.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool} {b : Bool}
  {K : Finset (Fin C.size)} {U : Point P.count → Prop}
  (h : P.IsEndBall s K b U) (hG : C.IsGoodStage) (hs : P.IsCoorientation s)
include h hG hs

/-- No region to be unglued meets a cap. -/
theorem kind_flip_frontierRegions_ne_cap (d : Fin (C.cut P).size)
    (hd : d ∈ P.frontierRegions K U) : (C.cut P).kind ((C.cut P).flip d) ≠ .cap := by
  have key : ∀ u, P.IsEndQuadDart K U u →
      (C.cut P).kind ((C.cut P).flip (cutEquiv P u)) ≠ .cap := by
    intro u hu hc
    have hW : cutEquiv P u ∈ P.frontierRegions K U := mem_frontierRegions.2 (Or.inl hu)
    have hband := (capBand_cutEquiv _).1 (h.capBand_of_isEndQuadDart hu)
    have hband' : P.capBand s b K U ((C.cut P).flip (cutEquiv P u)) := by
      rwa [cut_flip, capBand_cutEquiv, isEndBand_cutFlip]
    refine ((h.isEdgeBand_capBand hG.steady hG.separateCaps hs).not_of_cap _ ?_).1 hband'
    show h.opened.kind _ = _
    rw [kind_unglue_of_not_mem _ (fun hm => by
      have := h.isUngluable_frontierRegions.kind _ hm
      rw [hc] at this
      cases this)]
    exact hc
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rcases mem_frontierRegions.1 hd with hu | hu
  · exact key u hu
  · have hk : (C.cut P).kind (cutEquiv P u) = .glued :=
      h.isUngluable_frontierRegions.kind _ hd
    rw [← (hG.steady.cut P) _ hk, cut_glue]
    exact key _ hu

/-- **The opened complex keeps lakes and caps apart.** -/
theorem hasSeparateCaps_opened : h.opened.HasSeparateCaps :=
  h.isUngluable_frontierRegions.hasSeparateCaps_unglue (hG.steady.cut P)
    (fun _ => (hG.separateCaps.cut hG.steady P).kind_flip_ne_cap_of_lake)
    (h.kind_flip_frontierRegions_ne_cap hG hs)

omit hs in
/-- **The opened complex has regular vertices.** -/
theorem hasRegularVertices_opened : h.opened.HasRegularVertices :=
  h.isUngluable_frontierRegions.hasRegularVertices_unglue (hG.steady.cut P) (hG.capped.cut P)

omit hs in
/-- **The opened complex has no loose ends.** -/
theorem hasClosedMarks_opened : h.opened.HasClosedMarks :=
  (hG.closedMarks.cut hG.separateCaps hG.steady P).unglue (hG.separateCaps.cut hG.steady P)
    (fun d hd => (marksOnSeams_cut hG.marksOnSeams P d hd).1) h.isUngluable_frontierRegions

omit h hG hs in
/-- The inner darts: old lakes of the node, off the band. -/
theorem mem_innerLakeDarts {N : Finset (Fin (C.cut P).size)} {u : Fin (C.cut P).size} :
    u ∈ P.innerLakeDarts s b K U N ↔ u ∈ N ∧ P.IsOldLakeDart u ∧ ¬ P.capBand s b K U u := by
  simp [innerLakeDarts]

variable {N : Finset (Fin (C.cut P).size)} (hN : P.IsEndNode h N)
include hN

omit hG hs in
/-- An edge is in the node or outside. -/
theorem mem_iff_of_circle {x y : Fin (C.cut P).size}
    (hxy : circleSetoid h.opened.flip h.opened.glue x y) : x ∈ N ↔ y ∈ N :=
  iff_of_circleSetoid (C := h.opened) (fun d hd => ⟨(hN.flip_mem d).2 hd, (hN.glue_mem d).2 hd⟩) hxy

omit hG hs in
/-- A vertex is in the node or outside. -/
theorem mem_iff_of_vertexSetoid {x y : Fin (C.cut P).size}
    (hxy : h.opened.vertexSetoid x y) : x ∈ N ↔ y ∈ N := by
  induction hxy with
  | rel x y hxy =>
    rcases hxy with rfl | ⟨-, rfl⟩
    · exact (hN.rot_mem x).symm
    · exact ((hN.rot_mem _).trans ((hN.flip_mem _).trans (hN.glue_mem x))).symm
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

omit hG hs hN in
open Classical in
/-- The inner darts are lakes. -/
theorem kind_of_mem_innerLakeDarts {u : Fin (C.cut P).size}
    (hu : u ∈ P.innerLakeDarts s b K U N) : h.opened.kind u = .lake := by
  obtain ⟨hm, ⟨hk, -⟩, -⟩ := mem_innerLakeDarts.1 hu
  rw [kind_unglue_of_not_mem _ fun hW => ?_]
  · exact hk
  have := h.isUngluable_frontierRegions.kind _ hW
  rw [hk] at this
  cases this

open Classical in
/-- The other side of an inner edge is inner. -/
theorem boundaryMate_mem_innerLakeDarts {u : Fin (C.cut P).size}
    (hu : u ∈ P.innerLakeDarts s b K U N) :
    h.opened.boundaryMate u ∈ P.innerLakeDarts s b K U N := by
  have hk := h.kind_of_mem_innerLakeDarts hu
  obtain ⟨hm, -, hnb⟩ := mem_innerLakeDarts.1 hu
  have hc := h.opened.circleSetoid_boundaryMate u
  have hm' := (h.mem_iff_of_circle hN hc).1 hm
  have hB := h.isEdgeBand_capBand hG.steady hG.separateCaps hs
  have hband : ∀ x y, circleSetoid h.opened.flip h.opened.glue x y →
      (P.capBand s b K U x ↔ P.capBand s b K U y) := fun x y =>
    iff_of_circleSetoid (C := h.opened) fun d hd => ⟨(hB.flip d).2 hd, (hB.glue d).2 hd⟩
  have hk' := h.hasSeparateCaps_opened hG hs u hk
  obtain ⟨w, hw⟩ := (cutEquiv P).surjective (h.opened.boundaryMate u)
  rw [← hw] at hc hm' hk' ⊢
  have hnb' : ¬ P.capBand s b K U (cutEquiv P w) := mt (hband _ _ hc).2 hnb
  have hW : cutEquiv P w ∉ P.frontierRegions K U := fun hW =>
    hnb' (h.capBand_of_isEndQuadDart ((hN.quad_mem w hW).1 hm'))
  refine mem_innerLakeDarts.2 ⟨hm', ⟨(kind_unglue_of_not_mem _ hW).symm.trans hk', ?_⟩, hnb'⟩
  intro p hp
  obtain rfl := (cutEquiv P).injective hp
  exact hnb' ((capBand_cutEquiv _).2 ((hN.beside_mem p).1 hm'))

open Classical in
/-- A vertex of an inner tail off the band has such tails only. -/
theorem inner_of_vertexSetoid {x y : Fin (C.cut P).size}
    (hx : x ∈ P.innerLakeDarts s b K U N)
    (hxt : ¬ bandEndTail (C := h.opened) (P.capBand s b K U) x)
    (hy : h.opened.kind y = .lake) (hxy : h.opened.vertexSetoid x y) :
    y ∈ P.innerLakeDarts s b K U N ∧
      ¬ bandEndTail (C := h.opened) (P.capBand s b K U) y := by
  obtain ⟨d, rfl⟩ := h.exists_foot_of_mem_innerLakeDarts hs hN hx hxt
  obtain ⟨hm, -, hf⟩ := (h.mem_innerLakeDarts_foot_iff hs hN d).2 ⟨hx, hxt⟩
  obtain ⟨d', rfl, hd'⟩ := h.isExitFoot_of_vertexSetoid hG.steady hG.separateCaps hs hxy
  exact (h.mem_innerLakeDarts_foot_iff hs hN d').1
    ⟨(h.mem_iff_of_vertexSetoid hN hxy).1 hm, hy, mt hd'.1 hf⟩

open Classical in
/-- A mark inside is a mark of the cut complex. -/
private theorem cut_mark_of_mem_innerLakeDarts {d : Fin (C.cut P).size}
    (hd : d ∈ P.innerLakeDarts s b K U N) (hm : h.opened.mark d = true) :
    (C.cut P).mark d = true := by
  rcases (h.isUngluable_frontierRegions.isUnglueMarked_iff (hG.steady.cut P)).1
    ((mark_unglue _ d).1 hm) with e | ⟨e, -⟩ | ⟨e, hk⟩
  · exact e
  · have := h.isUngluable_frontierRegions.kind _ e
    rw [(mem_innerLakeDarts.1 hd).2.1.1] at this
    cases this
  · obtain ⟨w, hw⟩ := (cutEquiv P).surjective ((C.cut P).flip d)
    have hwN : cutEquiv P w ∈ N := hw ▸ (hN.flip_mem d).2 (Finset.mem_filter.1 hd).1
    refine absurd ?_ (mem_innerLakeDarts.1 hd).2.2
    refine ((h.isEdgeBand_capBand hG.steady hG.separateCaps hs).flip d).1 ?_
    rw [show h.opened.flip d = cutEquiv P w from hw.symm]
    exact h.capBand_of_isEndQuadDart ((hN.quad_mem w (hw ▸ e)).1 hwN)

omit hs hN in
open Classical in
/-- A mark inside meets a second one. -/
private theorem two_le_markDegree {d : Fin (C.cut P).size}
    (hd : d ∈ P.innerLakeDarts s b K U N) (hm : h.opened.mark d = true) :
    2 ≤ h.opened.markDegree d := by
  obtain ⟨e, hne', hel, hde⟩ := (h.hasClosedMarks_opened hG) d
    ⟨hm, h.kind_of_mem_innerLakeDarts hd⟩
  refine (Set.one_lt_ncard (Set.toFinite _)).2
    ⟨d, ⟨h.kind_of_mem_innerLakeDarts hd, hm, Setoid.refl' _ _⟩,
    e, ⟨hel.2, hel.1, ?_⟩, hne'.symm⟩
  exact (vertexSetoid_of_sameCycle_turn (by rw [h.kind_of_mem_innerLakeDarts hd]; decide) hde).1

open Classical in
/-- **The branches inside**: the marks inside meet in twos or threes, in threes at no vertex, or
at one when three marks come to the band; when none comes there is none. -/
theorem innerMarks_branches :
    (∀ d ∈ P.innerLakeDarts s b K U N, h.opened.mark d = true →
      ¬ bandEndTail (C := h.opened) (P.capBand s b K U) d →
        h.opened.markDegree d = 2 ∨ h.opened.markDegree d = 3) ∧
    Nat.card {d // (d ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark d = true ∧
        ¬ bandEndTail (C := h.opened) (P.capBand s b K U) d) ∧ h.opened.markDegree d = 3} =
      (if Nat.card {d // d ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark d = true ∧
        bandEndTail (C := h.opened) (P.capBand s b K U) d} = 3 then 3 else 0) ∧
    (IsEmpty {d // d ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark d = true ∧
        bandEndTail (C := h.opened) (P.capBand s b K U) d} →
      ∀ d ∈ P.innerLakeDarts s b K U N, h.opened.mark d = false) := by
  set T := fun d => bandEndTail (C := h.opened) (P.capBand s b K U) d
  have hseam : ∀ d ∈ P.innerLakeDarts s b K U N, h.opened.mark d = true →
      (C.cut P).mark d = true := fun d hd hm => h.cut_mark_of_mem_innerLakeDarts hG hs hN hd hm
  let D := {d : Fin (C.cut P).size // d ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark d = true}
  let m : D → D := fun d => ⟨h.opened.boundaryMate d.1,
    h.boundaryMate_mem_innerLakeDarts hG hs hN d.2.1,
    (mark_boundaryMate (C := h.opened) d.1).trans d.2.2⟩
  let r : Setoid D := h.opened.vertexSetoid.comap Subtype.val
  let E : Finset D := Finset.univ.filter fun d => T d.1
  have hne : ∀ d : D, h.opened.kind d.1 ≠ .glued := fun d =>
    ne_of_eq_of_ne (h.kind_of_mem_innerLakeDarts d.2.1) (by decide)
  have hdeg : ∀ d : D, ¬ T d.1 → h.opened.markDegree d.1 = Nat.card {e : D // r d e} := by
    intro d hd
    refine (Nat.card_coe_set_eq _).symm.trans ?_
    refine (Nat.card_eq_of_bijective (fun e : {e : D // r d e} => (⟨e.1.1,
      h.kind_of_mem_innerLakeDarts e.1.2.1, e.1.2.2, e.2⟩ :
        {e | h.opened.kind e = .lake ∧ h.opened.mark e = true ∧ h.opened.vertexSetoid d.1 e}))
      ⟨fun e e' he => ?_, fun e => ?_⟩).symm
    · exact Subtype.ext (Subtype.ext (congrArg Subtype.val he :))
    · obtain ⟨e, hk, hm, hv⟩ := e
      exact ⟨⟨⟨e, (h.inner_of_vertexSetoid hG hs hN d.2.1 hd hk hv).1, hm⟩, hv⟩, rfl⟩
  have hinv : ∀ d, m (m d) = d := fun d => Subtype.ext (h.opened.boundaryMate_boundaryMate d.1)
  have hexits : E.card = Nat.card {d // d ∈ P.innerLakeDarts s b K U N ∧
      h.opened.mark d = true ∧ T d} := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr
      { toFun := fun d => ⟨d.1.1, d.1.2.1, d.1.2.2, (Finset.mem_filter.1 d.2).2⟩
        invFun := fun d => ⟨⟨d.1, d.2.1, d.2.2.1⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, d.2.2.2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨hle, hcount, hempty⟩ := branches_of_forest (D := D) hinv
    (fun d e => boundaryMate_ne (hne d) (congrArg Subtype.val e)) r (E := E)
    (fun x y hxy hx => Finset.mem_filter.2 ⟨Finset.mem_univ _, by_contra fun hy =>
      (h.inner_of_vertexSetoid hG hs hN y.2.1 hy (h.kind_of_mem_innerLakeDarts x.2.1)
        (Setoid.symm' _ hxy)).2 (Finset.mem_filter.1 hx).2⟩)
    (fun A hA heven => by
      have h₀ := hN.no_circle {u | ∃ a ∈ A, a.1 = u} (fun u ⟨a, ha, e⟩ => e ▸
        ⟨a.2.1, hseam _ a.2.1 a.2.2, fun ht => (hA a ha).1 (Finset.mem_filter.2
          ⟨Finset.mem_univ _, ht⟩), m a, (hA a ha).2.2, rfl⟩) (fun u ⟨a, ha, e⟩ => by
        subst e
        have hc : Nat.card {e // e ∈ {u | ∃ a ∈ A, a.1 = u} ∧
            h.opened.vertexSetoid a.1 e} = (A.filter fun x => ⟦x⟧ = (⟦a⟧ : Quotient r)).card := by
          rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
          let φ : ↥(A.filter fun x => ⟦x⟧ = (⟦a⟧ : Quotient r)) →
              {e // e ∈ {u | ∃ a ∈ A, a.1 = u} ∧ h.opened.vertexSetoid a.1 e} := fun x =>
            ⟨x.1.1, ⟨x.1, (Finset.mem_filter.1 x.2).1, rfl⟩,
              Setoid.symm' r (Quotient.exact (Finset.mem_filter.1 x.2).2)⟩
          refine (Nat.card_eq_of_bijective φ ⟨fun x y e =>
            Subtype.ext (Subtype.ext (congrArg (fun z => z.1) e)), ?_⟩).symm
          rintro ⟨e, ⟨x, hx, rfl⟩, hv⟩
          exact ⟨⟨x, Finset.mem_filter.2 ⟨hx, Quotient.sound (Setoid.symm' _ hv)⟩⟩, rfl⟩
        exact hc ▸ heven _)
      exact Finset.eq_empty_iff_forall_notMem.2 fun a ha =>
        (Set.eq_empty_iff_forall_notMem.1 h₀) a.1 ⟨a, ha, rfl⟩)
    (fun d hd => by
      have hd' : ¬ T d.1 := fun ht => hd (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)
      obtain ⟨e, hne', hel, hde⟩ := (h.hasClosedMarks_opened hG) d.1
        ⟨d.2.2, h.kind_of_mem_innerLakeDarts d.2.1⟩
      have hv := (vertexSetoid_of_sameCycle_turn (hne d) hde).1
      refine Nat.succ_le_of_lt (Finite.one_lt_card_iff_nontrivial.2 ⟨⟨d, Setoid.refl' _ _⟩,
        ⟨⟨e, (h.inner_of_vertexSetoid hG hs hN d.2.1 hd' hel.2 hv).1, hel.1⟩, hv⟩,
        fun e' => hne' ?_⟩)
      exact (congrArg (fun z => z.1.1) e').symm)
    (by
      rw [hexits]
      refine le_trans (Nat.card_le_card_of_injective (β := {d // d ∈ P.innerLakeDarts s b K U N ∧
        (C.cut P).mark d = true ∧ T d})
        (fun d => ⟨d.1, d.2.1, hseam _ d.2.1 d.2.2.1, d.2.2.2⟩)
        fun x y e => Subtype.ext (congrArg Subtype.val e :)) hN.exits_le)
  refine ⟨fun d hd hm ht => ?_, ?_, fun hE d hd => ?_⟩
  · have hnE : (⟨d, hd, hm⟩ : D) ∉ E := fun e => ht (Finset.mem_filter.1 e).2
    have h₁ := hle _ hnE
    rw [← hdeg ⟨d, hd, hm⟩ ht] at h₁
    change h.opened.markDegree d ≤ 3 at h₁
    have h₂ := h.two_le_markDegree hG hd hm
    omega
  · rw [← hexits, ← hcount]
    refine Nat.card_congr
      { toFun := fun d => ⟨⟨d.1, d.2.1.1, d.2.1.2.1⟩,
          fun e => d.2.1.2.2 (Finset.mem_filter.1 e).2, (hdeg _ d.2.1.2.2).symm.trans d.2.2⟩
        invFun := fun d => ⟨d.1.1, ⟨d.1.2.1, d.1.2.2,
          fun ht => d.2.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)⟩,
          (hdeg _ fun ht => d.2.1 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht⟩)).trans d.2.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  · refine Bool.eq_false_iff.2 fun hm => (hempty ?_).false ⟨d, hd, hm⟩
    refine Finset.eq_empty_iff_forall_notMem.2 fun e he => hE.false
      ⟨e.1, e.2.1, e.2.2, (Finset.mem_filter.1 he).2⟩

omit hG in
/-- Some old lake of the node is at the band: a lowest segment at an exit. -/
private theorem exists_band_oldLake : ∃ v ∈ N, P.IsOldLakeDart v ∧ P.capBand s b K U v := by
  obtain ⟨p, hp⟩ := h.exists_frontier
  obtain ⟨e, he⟩ : ∃ e, P.IsExit K U e := by
    by_cases hb : s p = b
    · obtain ⟨e, he, -⟩ := h.isExit_of_isFrontier hs hp hb
      exact ⟨e, he⟩
    · obtain ⟨e, he, -⟩ := h.isExit_of_isFrontier hs (p := P.arc p)
        ⟨(h.arc p).2 hp.1, fun hU => hp.2 (by rwa [← P.arc_gluePoint, h.arc] at hU)⟩
        (by rw [hs.arc]; revert hb; cases s p <;> cases b <;> simp)
      exact ⟨e, he⟩
  have hke : C.kind e = .lake := (h.isEndLakes.isEndLake e he.1).kind_eq
  have hqN : cutEquiv P (.seg ⟨C.flip e, 0⟩) ∈ N :=
    (hN.quad_mem _ (mem_frontierRegions.2
      (Or.inl ⟨e, he, h.count_rot_pos he.1, Or.inl rfl⟩))).2
      ⟨e, he, h.count_rot_pos he.1, Or.inl rfl⟩
  have heN : cutEquiv P (.seg ⟨e, 0⟩) ∈ N := by
    have := (hN.flip_mem _).2 hqN
    rw [cut_flip] at this
    convert this using 3
    exact (congrArg CutDart.seg (Place.ext_val (C.flip_flip e)
      (by simp [P.count_flip, h.count_eq_zero he.1]))).symm
  have heo : P.IsOldLakeDart (cutEquiv P (.seg ⟨e, 0⟩)) :=
    ⟨(cut_kind P _).trans hke, fun q hq => nomatch (cutEquiv P).injective hq⟩
  exact ⟨_, heN, heo, (capBand_cutEquiv _).2 (Or.inl ⟨rfl, Or.inr (Or.inl he)⟩)⟩

open Classical in
/-- A face of an old lake of the node that does not come to the band is inside. -/
private theorem mem_innerLakeDarts_of_faceSetoid {u : Fin (C.cut P).size} (hu : u ∈ N)
    (hold : P.IsOldLakeDart u)
    (hoff : ∀ v ∈ N, P.IsOldLakeDart v → h.opened.faceSetoid u v → ¬ P.capBand s b K U v)
    {v : Fin (C.cut P).size} (hv : h.opened.faceSetoid u v) :
    v ∈ P.innerLakeDarts s b K U N := by
  let F : Fin (C.cut P).size → Prop := fun v => h.opened.faceSetoid u v
  have hmm : ∀ x : Fin (C.cut P).size,
      h.opened.boundaryMate (h.opened.boundaryMate x) = x := h.opened.boundaryMate_boundaryMate
  have hin : ∀ v, v ∈ N → P.IsOldLakeDart v → F v → v ∈ P.innerLakeDarts s b K U N :=
    fun v hv hvo hFv => mem_innerLakeDarts.2 ⟨hv, hvo, hoff v hv hvo hFv⟩
  suffices hclosed : ∀ x y, h.opened.faceSetoid x y →
      ((F x → x ∈ N ∧ P.IsOldLakeDart x) ↔ (F y → y ∈ N ∧ P.IsOldLakeDart y)) from
    have hc := (hclosed u v hv).1 (fun _ => ⟨hu, hold⟩) hv
    hin v hc.1 hc.2 hv
  intro x y hxy
  induction hxy with
  | rel x y hxy =>
    obtain ⟨hkx, hky, hxy⟩ := hxy
    have hFxy : F x ↔ F y := ⟨fun e => Setoid.trans' _ e
        (Relation.EqvGen.rel _ _ ⟨hkx, hky, hxy⟩),
      fun e => Setoid.trans' _ e (Setoid.symm' _ (Relation.EqvGen.rel _ _ ⟨hkx, hky, hxy⟩))⟩
    rcases hxy with rfl | ⟨-, rfl⟩
    · refine ⟨fun hx hy => ⟨(hN.next_mem x).2 (hx (hFxy.2 hy)).1, (hx (hFxy.2 hy)).2.next⟩,
        fun hy hx => ?_⟩
      obtain ⟨hy₁, hy₂⟩ := hy (hFxy.1 hx)
      have hx₁ : x ∈ N := (hN.next_mem x).1 hy₁
      exact ⟨hx₁, hy₂.of_next⟩
    · refine ⟨fun hx hy => ?_, fun hy hx => ?_⟩
      · obtain ⟨hx₁, hx₂⟩ := hx (hFxy.2 hy)
        obtain ⟨hy₁, hy₂, -⟩ := mem_innerLakeDarts.1
          (h.boundaryMate_mem_innerLakeDarts hG hs hN (hin x hx₁ hx₂ (hFxy.2 hy)))
        exact ⟨hy₁, hy₂⟩
      · obtain ⟨hy₁, hy₂⟩ := hy (hFxy.1 hx)
        have hm := h.boundaryMate_mem_innerLakeDarts hG hs hN (hin _ hy₁ hy₂ (hFxy.1 hx))
        replace hm : x ∈ P.innerLakeDarts s b K U N :=
          (congrArg (· ∈ P.innerLakeDarts s b K U N) (hmm x)).mp hm
        obtain ⟨hx₁, hx₂, -⟩ := mem_innerLakeDarts.1 hm
        exact ⟨hx₁, hx₂⟩
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

open Classical in
/-- **Each face of an old lake comes to the band**, when no vertex of the band has two marks
inside. -/
theorem exists_band_faceSetoid
    (honce : ∀ x ∈ P.innerLakeDarts s b K U N, ∀ y ∈ P.innerLakeDarts s b K U N,
      h.opened.mark x = true → h.opened.mark y = true →
      bandEndTail (C := h.opened) (P.capBand s b K U) x →
      h.opened.vertexSetoid x y → x = y)
    {u : Fin (C.cut P).size} (hu : u ∈ N) (hold : P.IsOldLakeDart u) :
    ∃ v ∈ N, P.IsOldLakeDart v ∧ P.capBand s b K U v ∧ h.opened.faceSetoid u v := by
  by_contra hcon
  let F : Fin (C.cut P).size → Prop := fun v => h.opened.faceSetoid u v
  have hW : ∀ v, P.IsOldLakeDart v → v ∉ P.frontierRegions K U := fun v hv hW => by
    have := h.isUngluable_frontierRegions.kind _ hW
    rw [hv.1] at this
    cases this
  have hkold : ∀ v, P.IsOldLakeDart v → h.opened.kind v = .lake := fun v hv =>
    (kind_unglue_of_not_mem _ (hW v hv)).trans hv.1
  have hmm : ∀ x : Fin (C.cut P).size,
      h.opened.boundaryMate (h.opened.boundaryMate x) = x := h.opened.boundaryMate_boundaryMate
  -- the face is inside
  have hinner : ∀ v, F v → v ∈ P.innerLakeDarts s b K U N := fun v hv =>
    h.mem_innerLakeDarts_of_faceSetoid hG hs hN hu hold
      (fun v hv hvo hFv hb => hcon ⟨v, hv, hvo, hb, hFv⟩) hv
  have hreg := h.hasRegularVertices_opened hG
  have hsep := h.hasSeparateCaps_opened hG hs
  -- its boundary
  let A : Set (Fin (C.cut P).size) :=
    {x | h.opened.kind x = .lake ∧ ¬ (F x ↔ F (h.opened.boundaryMate x))}
  have hAin : ∀ x ∈ A, x ∈ P.innerLakeDarts s b K U N ∧ h.opened.mark x = true := by
    rintro x ⟨hk, hx⟩
    by_cases hF : F x
    · refine ⟨hinner x hF, ?_⟩
      by_contra hm
      exact hx (iff_of_true hF (Setoid.trans' _ hF (Relation.EqvGen.rel _ _
        ⟨hk, hsep x hk, Or.inr ⟨by simpa using hm, rfl⟩⟩)))
    · have hF' : F (h.opened.boundaryMate x) := by_contra fun e => hx (iff_of_false hF e)
      have hm' := h.boundaryMate_mem_innerLakeDarts hG hs hN (hinner _ hF')
      rw [hmm] at hm'
      refine ⟨hm', ?_⟩
      by_contra hm
      exact hF (Setoid.trans' _ hF' (Setoid.symm' _ (Relation.EqvGen.rel _ _
        ⟨hk, hsep x hk, Or.inr ⟨by simpa using hm, rfl⟩⟩)))
  have hmate : ∀ x ∈ A, h.opened.boundaryMate x ∈ A := fun x hx => by
    refine ⟨hsep x hx.1, ?_⟩
    rw [hmm]
    exact fun e => hx.2 e.symm
  have heven : ∀ d ∈ A, Even (Nat.card {e // e ∈ A ∧ h.opened.vertexSetoid d e}) := fun d _ =>
    hsep.even_card_face_boundary F (fun x hx =>
      have hxy : h.opened.faceSetoid x (h.opened.next x) :=
        Relation.EqvGen.rel _ _ ⟨hx, (h.opened.kind_next x).trans hx, Or.inl rfl⟩
      ⟨fun e => Setoid.trans' _ e (Setoid.symm' _ hxy), fun e => Setoid.trans' _ e hxy⟩) d
  have hnt : ∀ x ∈ A, ¬ bandEndTail (C := h.opened) (P.capBand s b K U) x := by
    intro x hx ht
    have h₁ : Nat.card {e // e ∈ A ∧ h.opened.vertexSetoid x e} = 1 := by
      refine Nat.card_eq_one_iff_unique.2 ⟨⟨fun e e' => Subtype.ext ?_⟩,
        ⟨⟨x, hx, Setoid.refl' _ _⟩⟩⟩
      obtain ⟨hi, hm⟩ := hAin x hx
      exact (honce x hi e.1 (hAin _ e.2.1).1 hm (hAin _ e.2.1).2 ht e.2.2).symm.trans
        (honce x hi e'.1 (hAin _ e'.2.1).1 hm (hAin _ e'.2.1).2 ht e'.2.2)
    have := heven x hx
    rw [h₁] at this
    exact absurd this (by decide)
  have hA₀ : A = ∅ := hN.no_circle A (fun d hd => by
    obtain ⟨hi, hm⟩ := hAin d hd
    exact ⟨hi, h.cut_mark_of_mem_innerLakeDarts hG hs hN hi hm, hnt d hd, hmate d hd⟩) heven
  -- so it is all
  have hmate' : ∀ x ∈ P.innerLakeDarts s b K U N, (F x ↔ F (h.opened.boundaryMate x)) :=
    fun x hx => by_contra fun e => (Set.eq_empty_iff_forall_notMem.1 hA₀) x
      ⟨h.kind_of_mem_innerLakeDarts hx, e⟩
  have hall : ∀ x y, Relation.EqvGen (fun x y => x ∈ N ∧ P.IsOldLakeDart x ∧
      (y = (C.cut P).next x ∨ (x ∈ P.innerLakeDarts s b K U N ∧
        y = h.opened.boundaryMate x))) x y → (F x ↔ F y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      obtain ⟨hx, hxo, rfl | ⟨hxi, rfl⟩⟩ := hxy
      · have hst : h.opened.faceSetoid x ((C.cut P).next x) :=
          Relation.EqvGen.rel _ _ ⟨hkold x hxo, hkold _ hxo.next, Or.inl rfl⟩
        exact ⟨fun e => Setoid.trans' _ e hst, fun e => Setoid.trans' _ e (Setoid.symm' _ hst)⟩
      · exact hmate' x hxi
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  obtain ⟨v, hv, hvo, hvb⟩ := h.exists_band_oldLake hs hN
  refine hcon ⟨v, hv, hvo, hvb, ?_⟩
  exact (hall u _ (hN.inner_connected u hu _ hv hold hvo)).1 (Setoid.refl' _ _)

end NormalSurfaces.Knottedness.PatternedComplex.Pattern.IsEndBall
