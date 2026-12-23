/-
The lakes of the cells over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.LakeDarts

/-!
# The lakes of the cells over a band disc

With the quads over the frontier of a band disc unglued, the cells over it make one component. Its
lakes are the quads, the upper copy of the disc and the lakes beyond the parallel. The regions
glued to the quads are outside.

## Main results

* `IsBallRim.hasConnectedBoundary_opened`: each component has one boundary.
* `IsBallRim.isOver_iff_isCapLake`: the lakes of these cells.
* `IsBallRim.not_isOver_glue_of_isRimQuadDart`: the partners of the quads are outside.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

namespace IsBallRim

variable (h : P.IsBallRim s A) (hG : C.IsGoodStage) {col : Place h.parallel.count → Bool}
  (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)

include h hcol hfalse

/-- A true dart is over the disc, as the side of the colour is connected. -/
theorem isOver_of_isTrueDart
    (htriv : (∃ p, A p ∧ A (P.gluePoint p)) → h.parallel.IsTrivialSide col)
    (hnone : (¬ ∃ p, A p ∧ A (P.gluePoint p)) → ∀ x, col x = false)
    {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .lake) (hd : IsTrueDart col d) :
    h.IsOver d := by
  obtain ⟨i, hi⟩ := hd
  by_cases hI : ∃ p, A p ∧ A (P.gluePoint p)
  swap
  · rw [hnone hI] at hi
    cases hi
  have hI' : ∃ p, A p ∧ A p ∧ A (P.gluePoint p) := hI.imp fun p hp => ⟨hp.1, hp⟩
  obtain ⟨y, hy⟩ := (h.disc.isCutBandDisc.isDisc_parallel h.coorient hI').2.2
  -- a true dart with a point
  have hgoal : h.IsOver y.1 := by
    rcases eq_tailPoint_or_headPoint y with ⟨e, he, hye⟩ | ⟨e, he, hye⟩ <;>
      obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e <;>
      (rw [show y.1 = cutEquiv P u from congrArg (fun z => z.1) hye]) <;>
      simp only [discTailMark, discHeadMark, symm_apply_apply] at he
    · exact h.isOver_of_discTail he
    · exact (h.isOver_cutFlip u).1 (h.isOver_of_discTail he)
  obtain ⟨j, hj⟩ : IsTrueDart col y.1 := by
    cases e : col ⟨y.1, y.2.castSucc⟩
    · exact ⟨y.2.succ, (h.col_succ hcol hy y.2).trans (congrArg not e)⟩
    · exact ⟨_, e⟩
  have hinv : ∀ a b : h.parallel.sideGaps col, Relation.EqvGen
      (fun a b : h.parallel.sideGaps col =>
        h.parallel.gapSetoid a.1 b.1 ∨ h.parallel.faceSetoid a.1 b.1) a b →
      (h.IsOver a.1.1 ↔ h.IsOver b.1.1) := by
    intro a b hab
    induction hab with
    | rel a b e =>
      rcases e with e | e
      · have key : ∀ u v, h.parallel.gapSetoid u v → h.parallel.gapSetoid a.1 u →
            (h.IsOver u.1 ↔ h.IsOver v.1) := by
          intro u v huv
          induction huv with
          | rel u v e =>
            intro hu
            rcases e with rfl | ⟨-, rfl⟩
            · exact h.isOver_congr (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))
            · refine h.isOver_congr (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ?_)))
              exact (h.glue_opened (h.notMem_of_gapSetoid hcol hfalse a.2.1 a.2.2 hu)).symm
          | refl => exact fun _ => Iff.rfl
          | symm u v huv ih =>
            exact fun hu => (ih (Setoid.trans' _ hu (Setoid.symm' _ huv))).symm
          | trans u v w huv _ ih ih' =>
            exact fun hu => (ih hu).trans (ih' (Setoid.trans' _ hu huv))
        exact key _ _ e (Setoid.refl' _ _)
      · have key : ∀ u v, h.parallel.faceSetoid u v → (h.IsOver u.1 ↔ h.IsOver v.1) := by
          intro u v huv
          induction huv with
          | rel u v e =>
            subst e
            have hreg : (C.cut P).SameRegion u.1 (h.parallel.nextGap u).1 := by
              rw [nextGap]
              split_ifs
              · exact h.parallel.sameRegion_arc ⟨u.1, ⟨_, ‹_›⟩⟩
              · exact (Perm.sameCycle_apply_right).2 (Perm.SameCycle.refl _ _)
            obtain ⟨n, hn⟩ :=
              (show (C.cut P).next.SameCycle u.1 _ from hreg).exists_nat_pow_eq
            rw [← hn]
            clear hn hreg
            induction n with
            | zero => exact Iff.rfl
            | succ n ih =>
              obtain ⟨w, hw⟩ := (cutEquiv P).surjective (((C.cut P).next ^ n) u.1)
              rw [pow_succ', Perm.mul_apply, ← hw, cut_next, h.isOver_cutNext, hw]
              exact ih
          | refl => exact Iff.rfl
          | symm _ _ _ ih => exact ih.symm
          | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
        exact key _ _ e
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (hinv ⟨⟨y.1, j⟩, hy, hj⟩ ⟨⟨d, i⟩, hk, hi⟩
    ((htriv hI).isDiscSide.1 _ _)).1 hgoal

omit hcol hfalse in
/-- **The opened complex keeps a connected boundary.** -/
theorem hasConnectedBoundary_opened (hG : C.IsGoodStage)
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q) :
    h.opened.HasConnectedBoundary := by
  have hsteady := hG.steady.cut P
  refine h.isUngluable_rimRegions.hasConnectedBoundary hsteady (hG.capped.cut P)
    (fun _ => (hG.separateCaps.cut hG.steady P).kind_flip_ne_cap)
    h.kind_flip_rimRegions_ne_cap
    (hG.exact.cut hG.spherical P)
    (hasConnectedBoundary_cut hG.spherical hG.exact hG.connectedBoundary
      (hsteady.hasRegularVertices (hG.capped.cut P)) (hG.separateCaps.cut hG.steady P) hP)
    fun d hd => ?_
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  -- a dart along an arc in every unglued region
  have halong : ∀ v : P.CutDart, cutEquiv P v ∈ P.rimRegions s A →
      ∃ q, v = .along q ∨ P.cutNext v = .along q := by
    intro v hv
    rcases mem_rimRegions.1 hv with hv | hv
    · obtain ⟨p, hp, hd, q, -, hgq, e⟩ := h.exists_quad_cases hv
      obtain ⟨q', -, hgq', -, e₂, -, e₄⟩ := h.cutNext_quad hp hd
      rcases e with rfl | rfl | rfl | rfl
      exacts [⟨_, Or.inl rfl⟩, ⟨_, Or.inr e₂⟩, ⟨_, Or.inl rfl⟩, ⟨_, Or.inr e₄⟩]
    · -- the partner of a quad
      have hkv := cutKind_of_isRimQuadDart hv
      obtain ⟨w, hw⟩ : ∃ w, P.cutNext w = P.cutGlue v := by
        obtain ⟨n, hn⟩ := (cutEquiv P).surjective ((C.cut P).next.symm (cutEquiv P (P.cutGlue v)))
        exact ⟨n, (cutEquiv P).injective (by rw [← cut_next, hn, Equiv.apply_symm_apply])⟩
      have hwq : P.IsRimQuadDart s A w := (h.isRimQuadDart_cutNext_iff w).1 (hw ▸ hv)
      have hwk := cutKind_of_isRimQuadDart hwq
      have hvw : P.cutNext v = P.cutGlue w := by
        rw [← P.cutNext_cutGlue_cutNext w hwk, hw, P.cutGlue_cutGlue]
      obtain ⟨p, hp, hd, q, -, hgq, e⟩ := h.exists_quad_cases hwq
      obtain ⟨q', -, hgq', e₁, e₂, e₃, e₄⟩ := h.cutNext_quad hp hd
      obtain rfl : q' = q := eq_of_gapBefore_eq (hgq'.trans hgq.symm)
      have hg : ∀ x : Point P.count, C.kind x.1 = .glued →
          ∃ y, P.cutGlue (.along x) = .along y := fun x hx => ⟨_, if_pos hx⟩
      rcases e with rfl | rfl | rfl | rfl
      · obtain ⟨y, hy⟩ := hg p hwk
        exact ⟨y, Or.inr (hvw.trans hy)⟩
      · refine ⟨P.gluePoint (P.arc q'), Or.inl ?_⟩
        rw [← P.cutGlue_cutGlue v, ← hw, e₂]
        have hk' := (P.cutKind_cutNext (.seg (P.upperGap s (P.arc p)))).trans hwk
        rw [e₂] at hk'
        exact if_pos hk'
      · obtain ⟨y, hy⟩ := hg q' hwk
        exact ⟨y, Or.inr (hvw.trans hy)⟩
      · refine ⟨P.gluePoint (P.arc p), Or.inl ?_⟩
        rw [← P.cutGlue_cutGlue v, ← hw, e₄]
        exact if_pos hp.kind_eq
  obtain ⟨q, hq⟩ := halong u hd
  refine ⟨cutEquiv P (.beside q), by rw [cut_kind]; rfl, ?_⟩
  have hmem : cutEquiv P (.along q) ∈ P.rimRegions s A := by
    rcases hq with rfl | hq
    · exact hd
    · rw [← hq, ← cut_next]
      exact h.isUngluable_rimRegions.next_mem _ hd
  have hka : h.opened.kind (cutEquiv P (.along q)) = .lake := kind_unglue_of_mem _ hmem
  have hkb : h.opened.kind (cutEquiv P (.beside q)) = .lake := h.kind_opened_of_cutKind rfl
  have hku : h.opened.kind (cutEquiv P u) = .lake := kind_unglue_of_mem _ hd
  refine Setoid.trans' _ (y := cutEquiv P (.along q)) ?_
    (Relation.EqvGen.rel _ _ ⟨hka, hkb, Or.inr ?_⟩)
  · rcases hq with rfl | hq
    · exact Setoid.refl' _ _
    · exact Relation.EqvGen.rel _ _ ⟨hku, hka, Or.inl (by
        show _ = (C.cut P).next _
        rw [cut_next, hq])⟩
  · have e : (C.cut P).flip (cutEquiv P (.along q)) = cutEquiv P (.beside q) := cut_flip P _
    rw [h.boundaryMate_opened_flip hka (by rwa [e]), e]

/-- **The lakes of the cells over the disc.** -/
theorem isOver_iff_isCapLake (hG : C.IsGoodStage)
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q)
    (htriv : (∃ p, A p ∧ A (P.gluePoint p)) → h.parallel.IsTrivialSide col)
    (hnone : (¬ ∃ p, A p ∧ A (P.gluePoint p)) → ∀ x, col x = false)
    {d : Fin (C.cut P).size} :
    h.opened.kind d = .lake ∧ h.IsOver d ↔ IsCapLake s A col d := by
  constructor
  swap
  · refine fun hd => ⟨h.kind_of_isCapLake hd, ?_⟩
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rcases hd with hd | ⟨r, hA, hdr, e⟩ | hd
    · rw [symm_apply_apply] at hd
      exact h.isOver_of_isRimQuadDart hd
    · rw [e, show (CutDart.beside r : P.CutDart) = P.cutFlip (.along r) from rfl, h.isOver_cutFlip]
      simpa [upperRep, hdr] using h.isOver_upperRep hA
    · rcases h.isRunEdge_or_isTrueDart hcol hfalse hd with e | e
      · rw [symm_apply_apply] at e
        exact h.isOver_of_isRunEdge e
      · exact h.isOver_of_isTrueDart hcol hfalse htriv hnone hd.1 e
  rintro ⟨hk, hd⟩
  obtain ⟨r, hr, hdr⟩ := h.exists_frontier_down
  have hXbd := h.hasConnectedBoundary_opened hG hP
  have hrk : h.opened.kind (cutEquiv P (.along r)) = .lake :=
    h.kind_opened_of_isRimQuadDart ((h.isRimQuadDart_along_iff hdr).2 hr)
  have hbd := hXbd.2 _ _ hrk hk (hd r hr.1 hdr)
  have hback : ∀ a, IsCapLake s A col ((C.cut P).next a) → IsCapLake s A col a := fun a ha => by
    obtain ⟨n, hn⟩ := (Perm.SameCycle.refl (C.cut P).next a).apply_left.exists_nat_pow_eq
    have : ∀ m, IsCapLake s A col (((C.cut P).next ^ m) ((C.cut P).next a)) := fun m => by
      induction m with
      | zero => exact ha
      | succ m ih => rw [pow_succ', Perm.mul_apply]; exact h.isCapLake_next ih
    exact hn ▸ this n
  have key : ∀ a b, h.opened.boundarySetoid a b → (IsCapLake s A col a ↔ IsCapLake s A col b) := by
    intro a b hab
    induction hab with
    | rel a b e =>
      obtain ⟨-, -, rfl | rfl⟩ := e
      · exact ⟨h.isCapLake_next, hback a⟩
      · exact ⟨fun ha => h.isCapLake_boundaryMate hcol hfalse hG ha, fun ha => by
          have := h.isCapLake_boundaryMate hcol hfalse hG ha
          rwa [boundaryMate_boundaryMate] at this⟩
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  exact (key _ _ hbd).1 (Or.inl (by
    rw [symm_apply_apply]; exact (h.isRimQuadDart_along_iff hdr).2 hr))

/-- **The partners of the quads are outside.** -/
theorem not_isOver_glue_of_isRimQuadDart (hG : C.IsGoodStage)
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q)
    (htriv : (∃ p, A p ∧ A (P.gluePoint p)) → h.parallel.IsTrivialSide col)
    (hnone : (¬ ∃ p, A p ∧ A (P.gluePoint p)) → ∀ x, col x = false)
    {u : P.CutDart} (hu : P.IsRimQuadDart s A u) :
    ¬ h.IsOver ((C.cut P).glue (cutEquiv P u)) := by
  intro hover
  have hW : (C.cut P).glue (cutEquiv P u) ∈ P.rimRegions s A :=
    h.isUngluable_rimRegions.glue_mem _ (mem_rimRegions.2 (Or.inl hu))
  have hglued : (C.cut P).kind ((C.cut P).glue (cutEquiv P u)) = .glued :=
    h.isUngluable_rimRegions.kind _ hW
  rcases (h.isOver_iff_isCapLake hcol hfalse hG hP htriv hnone).1
    ⟨kind_unglue_of_mem _ hW, hover⟩ with hq | ⟨r, -, -, e⟩ | ⟨hk, -⟩
  · rw [cut_glue, symm_apply_apply] at hq
    exact h.not_isRimQuadDart_cutGlue hu hq
  · rw [e, cut_kind] at hglued
    cases hglued
  · rw [hk] at hglued
    cases hglued

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
