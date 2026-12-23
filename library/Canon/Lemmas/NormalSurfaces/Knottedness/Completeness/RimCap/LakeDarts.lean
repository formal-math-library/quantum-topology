/-
The darts of the lakes over a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Chain
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Opened
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Runs

/-!
# The darts of the lakes over a band disc

With the quads over the frontier of a band disc unglued, the lakes over it are the quads, the upper
copy of the disc and the lakes beyond the parallel. Their darts are closed under the successor and
the mate in the boundary, and those of the quads, the upper copy and the runs lie over the disc.

## Main definitions

* `PatternedComplex.Pattern.IsCapLake`: the lakes listed above.
* `IsBallRim.IsOver`: the darts of the cells over the disc.

## Main results

* `IsBallRim.isCapLake_next`, `IsBallRim.isCapLake_boundaryMate`: the lakes are closed.
* `IsBallRim.isOver_of_isRimQuadDart`, `IsBallRim.isOver_of_isRunEdge`: darts over the disc.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

variable (s A) in
/-- A lake over the disc: a quad, the upper copy, or a lake beyond the parallel. -/
def IsCapLake {Q : (C.cut P).Pattern} (col : Place Q.count → Bool) (d : Fin (C.cut P).size) :
    Prop :=
  P.IsRimQuadDart s A ((cutEquiv P).symm d) ∨
    (∃ r, A r ∧ s r = false ∧ d = cutEquiv P (.beside r)) ∨ IsFarSide s A col d

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- A dart of the cells over the disc. -/
def IsOver (d : Fin (C.cut P).size) : Prop :=
  ∀ p, A p → s p = false → h.opened.componentSetoid (cutEquiv P (.along p)) d

/-- The darts of a quad are lakes when it is unglued. -/
theorem kind_opened_of_isRimQuadDart {u : P.CutDart} (hu : P.IsRimQuadDart s A u) :
    h.opened.kind (cutEquiv P u) = .lake :=
  kind_unglue_of_mem _ (mem_rimRegions.2 (Or.inl hu))

/-- A lake of the cut complex stays one. -/
theorem kind_opened_of_cutKind {u : P.CutDart} (hu : P.cutKind u = .lake) :
    h.opened.kind (cutEquiv P u) = .lake :=
  h.isUngluable_rimRegions.kind_unglue_of_lake ((cut_kind P u).trans hu)

/-- An edge with lakes on both sides in one cell has them as mates. -/
theorem boundaryMate_opened_flip {d : Fin (C.cut P).size} (h₁ : h.opened.kind d = .lake)
    (h₂ : h.opened.kind ((C.cut P).flip d) = .lake) :
    h.opened.boundaryMate d = (C.cut P).flip d :=
  ((eq_or_eq_boundaryMate (C := h.opened) (d := d) (e := (C.cut P).flip d)
    (by rw [h₁]; decide) (by rw [h₂]; decide)
    (circleSetoid_left _ _ d)).resolve_left ((C.cut P).flip_ne d)).symm

/-- **Across the upper copy** lies its next cell, a quad or an old lake. -/
theorem boundaryMate_opened_beside {r : Point P.count} (hA : A r) (hd : s r = false) :
    (A (P.gluePoint r) ∧ C.kind r.1 = .glued ∧
        h.opened.boundaryMate (cutEquiv P (.beside r)) =
          cutEquiv P (.beside (P.gluePoint (P.arc r)))) ∨
      ((C.kind r.1 = .lake ∨ P.IsFrontier A r) ∧
        h.opened.boundaryMate (cutEquiv P (.beside r)) = cutEquiv P (.along r)) := by
  have hb : h.opened.kind (cutEquiv P (.beside r)) = .lake := h.kind_opened_of_cutKind rfl
  by_cases hf : C.kind r.1 = .lake ∨ P.IsFrontier A r
  · refine Or.inr ⟨hf, ?_⟩
    have ha : h.opened.kind (cutEquiv P (.along r)) = .lake := by
      rcases hf with hk | hf
      · exact h.kind_opened_of_cutKind hk
      · exact h.kind_opened_of_isRimQuadDart ((h.isRimQuadDart_along_iff hd).2 hf)
    have e : (C.cut P).flip (cutEquiv P (.beside r)) = cutEquiv P (.along r) := cut_flip P _
    rw [h.boundaryMate_opened_flip hb (by rwa [e]), e]
  obtain ⟨hl, hnf⟩ := not_or.1 hf
  have hg : A (P.gluePoint r) := not_not.1 fun e => hnf ⟨hA, e⟩
  have hk : C.kind r.1 = .glued := by
    by_contra hk
    exact hl (kind_eq_lake_of_ne hk fun e => by
      have := P.count_eq_zero_of_cap _ e
      have := r.2.2
      omega)
  refine Or.inl ⟨hg, hk, ?_⟩
  have hr : cutEquiv P (.along r) ∉ P.rimRegions s A :=
    mt (h.along_mem_rimRegions_iff hA hd).1 hnf
  set x := P.gluePoint (P.arc r)
  have h₁ : circleSetoid h.opened.flip h.opened.glue (cutEquiv P (.beside r))
      (cutEquiv P (.along r)) := by
    have := circleSetoid_left h.opened.flip h.opened.glue (cutEquiv P (.beside r))
    rwa [show h.opened.flip (cutEquiv P (.beside r)) = cutEquiv P (.along r) from
      cut_flip P _] at this
  have h₂ : circleSetoid h.opened.flip h.opened.glue (cutEquiv P (.along r))
      (cutEquiv P (.along x)) := by
    have := circleSetoid_right h.opened.flip h.opened.glue (cutEquiv P (.along r))
    rwa [h.glue_opened hr, cut_glue, cutGlue, if_pos hk] at this
  have h₃ : circleSetoid h.opened.flip h.opened.glue (cutEquiv P (.along x))
      (cutEquiv P (.beside x)) := by
    have := circleSetoid_left h.opened.flip h.opened.glue (cutEquiv P (.along x))
    rwa [show h.opened.flip (cutEquiv P (.along x)) = cutEquiv P (.beside x) from
      cut_flip P _] at this
  have hk' : C.kind (P.arc r).1 = .glued := (P.kind_arc r).trans hk
  refine ((eq_or_eq_boundaryMate (by rw [hb]; decide) (by
    rw [h.kind_opened_of_cutKind (u := .beside x) rfl]; decide)
    (Setoid.trans' _ h₁ (Setoid.trans' _ h₂ h₃))).resolve_left fun e => ?_).symm
  have e' : x = r := CutDart.beside.inj ((cutEquiv P).injective e)
  refine C.glue_not_sameCycle r.1 hk ?_
  have hs' := P.sameRegion_arc r
  have : C.glue (P.arc r).1 = r.1 := by rw [← fst_gluePoint]; exact congrArg (fun z => z.1) e'
  rw [show C.glue r.1 = (P.arc r).1 by rw [← this, C.glue_glue]]
  exact hs'

/-- Across a far edge lies its quad. -/
theorem boundaryMate_opened_far {p q : Point P.count} (hp : P.IsFrontier A p) (hup : s p = true)
    (hq : P.gapBefore q = p.place) :
    P.IsRimQuadDart s A (.along q) ∧
      h.opened.boundaryMate (cutEquiv P (.beside q)) = cutEquiv P (.along q) := by
  have hd : s (P.arc p) = false := by rw [h.coorient.arc, hup]; rfl
  obtain ⟨q', -, hq', e₁, e₂, -, -⟩ := h.cutNext_quad (h.isFrontier_arc hp) hd
  rw [P.arc_arc] at hq' e₁ e₂
  obtain rfl : q' = q := eq_of_gapBefore_eq (by rw [hq', upperGap_of_up hup, hq])
  have hQ : P.IsRimQuadDart s A (.along q') :=
    ⟨P.arc p, h.isFrontier_arc hp, hd, 2, by omega, ((congrArg P.cutNext e₁).trans e₂).symm⟩
  refine ⟨hQ, ?_⟩
  have e : (C.cut P).flip (cutEquiv P (.beside q')) = cutEquiv P (.along q') := cut_flip P _
  rw [h.boundaryMate_opened_flip (h.kind_opened_of_cutKind rfl)
    (by rw [e]; exact h.kind_opened_of_isRimQuadDart hQ), e]

/-- The cells over the disc hold its whole upper side. -/
theorem isOver_upperRep {x : Point P.count} (hx : A x) :
    h.IsOver (cutEquiv P (P.upperRep s x)) := by
  intro p hp hdp
  let K : Fin h.opened.size → Quotient h.opened.componentSetoid := Quotient.mk _
  have hr : ∀ d, K (h.opened.rot d) = K d := fun d =>
    (Quotient.sound (s := h.opened.componentSetoid) (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have hf : ∀ d, K (h.opened.flip d) = K d := fun d =>
    (Quotient.sound (s := h.opened.componentSetoid)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))).symm
  have hn : ∀ d, K ((C.cut P).next d) = K d := fun d => (hr _).trans (hf d)
  have hg : ∀ d, K (h.opened.glue d) = K d := fun d =>
    (Quotient.sound (s := h.opened.componentSetoid)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))).symm
  let F : Point P.count → Quotient h.opened.componentSetoid := fun x =>
    K (cutEquiv P (P.upperRep s x))
  have harc : ∀ x, s x = false → F (P.arc x) = F x := fun x hx => by
    have hu : s (P.arc x) = true := by rw [h.coorient.arc, hx]; rfl
    simp only [F, upperRep, hx, hu, if_true, Bool.false_eq_true, if_false]
    rw [← hn (cutEquiv P (.along x)), cut_next]
    rfl
  have hflip : ∀ x, s x = true → F (P.flipPoint x) = F x := fun x hx => by
    have hd : s (P.flipPoint x) = false := by rw [h.coorient.flip, hx]; rfl
    simp only [F, upperRep, hx, hd, if_true, Bool.false_eq_true, if_false]
    refine Eq.trans ?_ (hr _)
    show _ = K ((C.cut P).rot _)
    rw [cut_rot]
    refine congrArg (fun u => K (cutEquiv P u)) (Eq.symm ?_)
    show P.cutNext (.seg (P.flipGap x.place)) = _
    rw [flipGap_place]
    exact P.cutNext_seg_eq_along rfl rfl
  have hgl : ∀ x, s x = false → A x → A (P.gluePoint x) → F (P.gluePoint x) = F x := by
    intro x hx hAx hAg
    by_cases hk : C.kind x.1 = .glued
    · have hu : s (P.gluePoint x) = true := by rw [h.coorient.glue x hk, hx]; rfl
      simp only [F, upperRep, hx, hu, if_true, Bool.false_eq_true, if_false]
      rw [← hg (cutEquiv P (.along x)), h.glue_opened (mt (h.along_mem_rimRegions_iff hAx hx).1
        fun e => e.2 hAg), cut_glue, cutGlue, if_pos hk, ← hn (cutEquiv P (.along _)), cut_next]
      show _ = K (cutEquiv P (.seg (P.arc (P.gluePoint (P.arc x))).place))
      rw [P.arc_gluePoint, P.arc_arc]
    · rw [P.gluePoint_eq_self hk]
  have key : ∀ u v, A u → (v = P.arc u ∨ v = P.flipPoint u ∨
      v = P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) u) → F v = F u := by
    rintro u v hu (rfl | rfl | rfl)
    · cases hsu : s u
      · exact harc u hsu
      · rw [← harc (P.arc u) (by rw [h.coorient.arc, hsu]; rfl), P.arc_arc]
    · cases hsu : s u
      · rw [← hflip (P.flipPoint u) (by rw [h.coorient.flip, hsu]; rfl), P.flipPoint_flipPoint]
      · exact hflip u hsu
    · by_cases hI : A u ∧ A (P.gluePoint u)
      · rw [show P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) u =
          P.gluePoint u from if_pos hI]
        by_cases hk : C.kind u.1 = .glued
        · cases hsu : s u
          · exact hgl u hsu hI.1 hI.2
          · rw [← hgl (P.gluePoint u) (by rw [h.coorient.glue u hk, hsu]; rfl) hI.2
              (by rw [P.gluePoint_gluePoint]; exact hI.1), P.gluePoint_gluePoint]
        · rw [P.gluePoint_eq_self hk]
      · rw [show P.pieceGlue (fun q => A q ∧ A (P.gluePoint q)) u = u from if_neg hI]
  have hF : F p = F x := by
    have hrel := h.disc.isCutBandDisc.connected p x hp hx
    clear hx hp hdp
    induction hrel with
    | rel u v e => exact (key u v e.1 e.2).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have e : K (cutEquiv P (.along p)) = F p := by simp [F, upperRep, hdp]
  exact Quotient.exact (e.trans hF)

/-- The cells over the disc are whole cells. -/
theorem isOver_congr {d e : Fin (C.cut P).size} (hde : h.opened.componentSetoid d e) :
    h.IsOver d ↔ h.IsOver e :=
  ⟨fun hd p hp hs => Setoid.trans' _ (hd p hp hs) hde,
    fun he p hp hs => Setoid.trans' _ (he p hp hs) (Setoid.symm' _ hde)⟩

/-- Along a rim one stays in the cells over the disc. -/
theorem isOver_cutNext (u : P.CutDart) :
    h.IsOver (cutEquiv P (P.cutNext u)) ↔ h.IsOver (cutEquiv P u) := by
  refine (h.isOver_congr (Setoid.trans' _
    (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl))) (Relation.EqvGen.rel _ _ (Or.inl ?_)))).symm
  show cutEquiv P (P.cutNext u) = (C.cut P).rot ((C.cut P).flip (cutEquiv P u))
  rw [cut_flip, cut_rot, P.cutFlip_cutFlip]

/-- Flipping one stays there. -/
theorem isOver_cutFlip (u : P.CutDart) :
    h.IsOver (cutEquiv P (P.cutFlip u)) ↔ h.IsOver (cutEquiv P u) :=
  (h.isOver_congr (Relation.EqvGen.rel _ _ (Or.inr (Or.inl (cut_flip P u).symm)))).symm

/-- The rising segments are over the disc. -/
theorem isOver_seg_upperGap {a : Point P.count} (ha : A a) :
    h.IsOver (cutEquiv P (.seg (P.upperGap s a))) := by
  have := h.isOver_upperRep ha
  cases hs : s a
  · simp only [upperRep, hs, Bool.false_eq_true, if_false] at this
    rw [upperGap_of_down hs, ← h.isOver_cutNext,
      P.cutNext_seg_eq_along (q := a) rfl rfl]
    exact this
  · rw [upperGap_of_up hs]
    simpa [upperRep, hs] using this

/-- The quads are over the disc. -/
theorem isOver_of_isRimQuadDart {u : P.CutDart} (hu : P.IsRimQuadDart s A u) :
    h.IsOver (cutEquiv P u) := by
  obtain ⟨p, hp, hd, i, -, rfl⟩ := hu
  induction i with
  | zero => simpa [upperRep, hd] using h.isOver_upperRep hp.1
  | succ i ih => rwa [Function.iterate_succ_apply', h.isOver_cutNext]

/-- A tail of the parallel is over the disc. -/
theorem isOver_of_discTail {u : P.CutDart}
    (hu : P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u) : h.IsOver (cutEquiv P u) := by
  rcases u with x | q | r
  · obtain ⟨p, hp, -, hup, rfl⟩ := hu
    simpa [upperRep, hup] using h.isOver_upperRep hp
  · obtain ⟨p, hp, -, -, hup, e⟩ := hu
    rw [← P.cutNext_seg_eq_along (x := P.gapBefore q) (q := q) rfl rfl, h.isOver_cutNext, ← e]
    simpa [upperRep, hup] using h.isOver_upperRep hp
  · obtain ⟨a, ha, -, -, hd, e⟩ := hu
    rw [show (CutDart.beside r : P.CutDart) = P.cutFlip (.along r) from rfl, h.isOver_cutFlip,
      ← h.isOver_cutNext]
    show h.IsOver (cutEquiv P (.seg (P.arc r).place))
    rw [← e, ← upperGap_of_down hd]
    exact h.isOver_seg_upperGap ha

/-- A run edge is over the disc. -/
theorem isOver_of_isRunEdge {u : P.CutDart} (hu : P.IsRunEdge s A u) :
    h.IsOver (cutEquiv P u) := by
  rcases hu with ⟨p, q, hp, hup, hq, rfl⟩ | ⟨p, hA, -, ⟨hd, rfl⟩ | ⟨-, rfl⟩⟩
  · rw [show (CutDart.beside q : P.CutDart) = P.cutFlip (.along q) from rfl, h.isOver_cutFlip]
    exact h.isOver_of_isRimQuadDart (h.boundaryMate_opened_far hp hup hq).1
  · simpa [upperRep, hd] using h.isOver_upperRep hA
  · exact h.isOver_seg_upperGap hA

variable (hG : C.IsGoodStage) {col : Place h.parallel.count → Bool}
  (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)

include hcol hfalse

/-- The segment of a true gap in a lake leaves out the unglued regions. -/
theorem notMem_of_gapSetoid {x y : Place h.parallel.count} (hk : (C.cut P).kind x.1 = .lake)
    (hx : col x = true) (hxy : h.parallel.gapSetoid x y) : y.1 ∉ P.rimRegions s A := by
  intro hy
  obtain ⟨u, hu⟩ := (cutEquiv P).surjective y.1
  -- no segment of a true gap is in a quad
  have hquad : ∀ z : Place h.parallel.count, h.parallel.gapSetoid x z →
      ∀ w, z.1 = cutEquiv P w → ¬ P.IsRimQuadDart s A w := by
    intro z hxz w hzw hw
    have hz : col z = true := (hcol.segment x z hxz).symm.trans hx
    have hflip : ∀ v, (C.cut P).flip z.1 = cutEquiv P v → IsTrueDart col (cutEquiv P v) := by
      intro v hv
      let z' := h.parallel.reverseGap (C.cut P).flip h.parallel.count_flip z
      have hz' : col z' = true :=
        (hcol.segment z z' (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm.trans hz
      exact hv ▸ ⟨z'.2, hz'⟩
    obtain ⟨p, hp, hd, q, hq, hgq, e⟩ := h.exists_quad_cases hw
    have hup : s (P.arc p) = true := by rw [h.coorient.arc, hd]; rfl
    rcases e with rfl | e | rfl | e
    · obtain ⟨i, hi⟩ := hflip (.beside p) (by rw [hzw, cut_flip]; rfl)
      have h0 := (h.count_parallel_upper hd).2
      rw [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega),
        hfalse _ rfl (Or.inr (Or.inr ⟨p, hp.1, hd, Or.inr rfl⟩))] at hi
      cases hi
    rotate_left
    · refine h.not_isTrueDart_of_isRunEdge hfalse (Or.inl ⟨P.arc p, q, h.isFrontier_arc hp, hup,
        hgq.trans (upperGap_of_up hup), rfl⟩) (hflip (.beside q) (by rw [hzw, cut_flip]; rfl))
    all_goals
      subst e
      -- the segment is on the band
      let T : Fin (C.cut P).size → Prop := fun v =>
        P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) ((cutEquiv P).symm v) ∧
          ∃ g, (cutEquiv P).symm v = .seg g
      have hTf : ∀ v, T v → T ((C.cut P).flip v) := by
        rintro v ⟨hv, g, hg⟩
        obtain rfl : v = cutEquiv P (.seg g) := by rw [← hg, apply_symm_apply]
        rw [symm_apply_apply] at hv
        obtain ⟨a, ha, rfl⟩ := hv
        refine ⟨?_, P.flipGap (P.upperGap s a), by rw [cut_flip, symm_apply_apply]; rfl⟩
        rw [cut_flip, symm_apply_apply]
        exact ⟨P.flipPoint a, (isCutRim_congr (circleSetoid_left _ _ a)).1 ha,
          upperGap_flipPoint h.coorient a⟩
      have hTg : ∀ v, T v → T ((C.cut P).glue v) := by
        rintro v ⟨hv, g, hg⟩
        obtain rfl : v = cutEquiv P (.seg g) := by rw [← hg, apply_symm_apply]
        rw [symm_apply_apply] at hv
        refine ⟨by rw [cut_glue, symm_apply_apply]; exact
          h.disc.isCutBandDisc.band_glue h.coorient hv, ?_⟩
        rw [cut_glue, symm_apply_apply, cutGlue]
        split_ifs
        exacts [⟨_, rfl⟩, ⟨_, rfl⟩]
      have key : ∀ a b, h.parallel.gapSetoid a b → (T a.1 ↔ T b.1) := by
        intro a b hab
        induction hab with
        | rel a b e =>
          rcases e with rfl | ⟨-, rfl⟩
          · exact ⟨hTf _, fun e => by
              have := hTf ((C.cut P).flip a.1) e
              rwa [show (C.cut P).flip ((C.cut P).flip a.1) = a.1 from (C.cut P).flip_flip _]
                at this⟩
          · exact ⟨hTg _, fun e => by
              have := hTg ((C.cut P).glue a.1) e
              rwa [show (C.cut P).glue ((C.cut P).glue a.1) = a.1 from (C.cut P).glue_glue _]
                at this⟩
        | refl => exact Iff.rfl
        | symm _ _ _ ih => exact ih.symm
        | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
      obtain ⟨hb, g, hg⟩ := (key x z hxz).2 (by
        simp only [T, hzw, symm_apply_apply]
        exact ⟨⟨_, (isCutRim_iff_isRim h.disc.flip).2 (by
          first
            | exact (h.isFrontier_arc hp).isRim
            | exact hp.isRim), rfl⟩, _, rfl⟩)
      obtain ⟨v, hv⟩ := (cutEquiv P).surjective x.1
      rw [← hv, symm_apply_apply] at hb
      rw [← hv, cut_kind] at hk
      have h0 := h.count_parallel_of_band hb
      have hfst := hfalse v hk (Or.inl hb)
      obtain ⟨d, i⟩ := x
      obtain rfl : cutEquiv P v = d := hv
      rw [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega), hfst] at hx
      cases hx
  rw [← hu, mem_rimRegions] at hy
  rcases hy with hy | hy
  · exact hquad y hxy u hu.symm hy
  · have hne : (C.cut P).glue y.1 ≠ y.1 := by
      rw [← hu, cut_glue]
      intro e
      have e' := (cutEquiv P).injective e
      rw [e'] at hy
      have := cutKind_of_isRimQuadDart hy
      exact (C.cut P).glue_ne_iff (cutEquiv P u) |>.2 (by rw [cut_kind, this])
        (by rw [cut_glue, e'])
    refine hquad (h.parallel.reverseGap (C.cut P).glue h.parallel.count_glue y)
      (Setoid.trans' _ hxy (Relation.EqvGen.rel _ _ (Or.inr ⟨hne, rfl⟩))) (P.cutGlue u) ?_ hy
    show (C.cut P).glue y.1 = _
    rw [← hu, cut_glue]

/-- A true dart keeps the other dart of its edge, again a true one. -/
theorem boundaryMate_opened_of_isTrueDart {d : Fin (C.cut P).size}
    (hk : (C.cut P).kind d = .lake) (hd : IsTrueDart col d) :
    h.opened.boundaryMate d = (C.cut P).boundaryMate d ∧
      IsTrueDart col ((C.cut P).boundaryMate d) := by
  obtain ⟨i, hi⟩ := hd
  let S : Fin (C.cut P).size → Prop := fun z =>
    (∃ j, h.parallel.gapSetoid ⟨d, i⟩ ⟨z, j⟩) ∧
      circleSetoid h.opened.flip h.opened.glue d z
  have hSf : ∀ z, S z → S ((C.cut P).flip z) := fun z ⟨⟨j, hj⟩, hc⟩ =>
    ⟨⟨_, Setoid.trans' _ hj (Relation.EqvGen.rel _ _ (Or.inl rfl))⟩,
      Setoid.trans' _ hc (circleSetoid_left h.opened.flip h.opened.glue z)⟩
  have hSg : ∀ z, S z → S ((C.cut P).glue z) := fun z hz => by
    obtain ⟨⟨j, hj⟩, hc⟩ := hz
    by_cases hne : (C.cut P).glue z = z
    · rw [hne]
      exact ⟨⟨j, hj⟩, hc⟩
    · refine ⟨⟨_, Setoid.trans' _ hj (Relation.EqvGen.rel _ _ (Or.inr ⟨hne, rfl⟩))⟩,
        Setoid.trans' _ hc ?_⟩
      have := circleSetoid_right h.opened.flip h.opened.glue z
      rwa [h.glue_opened (h.notMem_of_gapSetoid hcol hfalse hk hi hj)] at this
  have hle : circleSetoid (C.cut P).flip (C.cut P).glue ≤ Setoid.ker S :=
    circleSetoid_le (fun z => propext ⟨hSf z, fun e => (C.cut P).flip_flip z ▸ hSf _ e⟩)
      fun z => propext ⟨hSg z, fun e => (C.cut P).glue_glue z ▸ hSg _ e⟩
  have hne : (C.cut P).kind d ≠ .glued := by rw [hk]; decide
  obtain ⟨⟨j, hj⟩, hc⟩ := Eq.mp (hle (circleSetoid_boundaryMate d))
    ⟨⟨i, Setoid.refl' _ _⟩, Setoid.refl' _ _⟩
  refine ⟨((eq_or_eq_boundaryMate (C := h.opened)
    (kind_unglue_ne (hW := h.isUngluable_rimRegions) hne)
    (kind_unglue_ne (hW := h.isUngluable_rimRegions) (kind_boundaryMate_ne hne))
    hc).resolve_left (boundaryMate_ne hne)).symm, j, (hcol.segment _ _ hj).symm.trans hi⟩

/-- The marks at true darts are those of the cut complex. -/
theorem mark_opened_of_isTrueDart (hG : C.IsGoodStage) {d : Fin (C.cut P).size}
    (hk : (C.cut P).kind d = .lake) (hd : IsTrueDart col d) :
    h.opened.mark d = (C.cut P).mark d := by
  obtain ⟨i, hi⟩ := hd
  refine Bool.eq_iff_iff.2 ((mark_unglue h.isUngluable_rimRegions d).trans
    ((h.isUngluable_rimRegions.isUnglueMarked_iff (hG.steady.cut P)).trans ⟨?_, Or.inl⟩))
  rintro (e | ⟨e, -⟩ | ⟨e, -⟩)
  · exact e
  · exact absurd e (h.isUngluable_rimRegions.not_mem (by rw [hk]; decide))
  · exact absurd e (h.notMem_of_gapSetoid hcol hfalse hk hi
      (Relation.EqvGen.rel _ (h.parallel.reverseGap (C.cut P).flip h.parallel.count_flip ⟨d, i⟩)
        (Or.inl rfl)))

/-- **Next to a lake over the disc lie such lakes.** -/
theorem isCapLake_boundaryMate (hG : C.IsGoodStage) {d : Fin (C.cut P).size}
    (hd : IsCapLake s A col d) : IsCapLake s A col (h.opened.boundaryMate d) := by
  have hsegend : ∀ x, P.IsCornerEnd A x → P.IsRim A x →
      IsCapLake s A col (h.opened.boundaryMate (cutEquiv P (.seg (P.upperGap s x)))) := by
    intro x hx hr
    obtain ⟨y, ⟨hy, hend⟩, -, hc, -, e, -⟩ := h.exists_cornerMate hx
    rw [e]
    rcases hend with hk | hf
    · refine Or.inr (Or.inr ⟨by rw [cut_kind]; exact (kind_upperGap y).trans hk, _,
        Perm.SameCycle.refl _ _, Or.inl ?_⟩)
      rw [symm_apply_apply]
      refine Or.inr ⟨y, hy, hk, Or.inr ⟨?_, rfl⟩⟩
      exact (h.isRim_iff_of_corner hc).1 hr
    · exact Or.inl (by rw [symm_apply_apply]; exact (h.isRimQuadDart_seg_upperGap_iff hy).2 hf)
  rcases hd with hd | ⟨r, hA, hdr, rfl⟩ | hd
  · obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [symm_apply_apply] at hd
    have hu : h.opened.kind (cutEquiv P u) = .lake := h.kind_opened_of_isRimQuadDart hd
    obtain ⟨p, hp, hdp, q, hq, hgq, e⟩ := h.exists_quad_cases hd
    have hup : s (P.arc p) = true := by rw [h.coorient.arc, hdp]; rfl
    rcases e with rfl | rfl | rfl | rfl
    · refine Or.inr (Or.inl ⟨p, hp.1, hdp, ?_⟩)
      have e : (C.cut P).flip (cutEquiv P (.along p)) = cutEquiv P (.beside p) := cut_flip P _
      rw [h.boundaryMate_opened_flip hu (by rw [e]; exact h.kind_opened_of_cutKind rfl), e]
    · exact hsegend _ ⟨(h.disc.arc p).2 hp.1, Or.inr (h.isFrontier_arc hp)⟩
        (h.isFrontier_arc hp).isRim
    · have e : (C.cut P).flip (cutEquiv P (.along q)) = cutEquiv P (.beside q) := cut_flip P _
      rw [h.boundaryMate_opened_flip hu (by rw [e]; exact h.kind_opened_of_cutKind rfl), e]
      refine Or.inr (Or.inr ⟨by rw [cut_kind]; rfl, _, Perm.SameCycle.refl _ _, Or.inl ?_⟩)
      rw [symm_apply_apply]
      exact Or.inl ⟨P.arc p, q, h.isFrontier_arc hp, hup, hgq.trans (upperGap_of_up hup), rfl⟩
    · exact hsegend _ ⟨hp.1, Or.inr hp⟩ hp.isRim
  · rcases h.boundaryMate_opened_beside hA hdr with ⟨hg, hk, e⟩ | ⟨hend, e⟩ <;> rw [e]
    · refine Or.inr (Or.inl ⟨_, ?_, ?_, rfl⟩)
      · rw [← P.arc_gluePoint, h.disc.arc]
        exact hg
      · rw [h.coorient.glue _ ((P.kind_arc r).trans hk), h.coorient.arc, hdr]; rfl
    · rcases hend with hk | hf
      · refine Or.inr (Or.inr ⟨by rw [cut_kind]; exact hk, _, Perm.SameCycle.refl _ _, Or.inl ?_⟩)
        rw [symm_apply_apply]
        exact Or.inr ⟨r, hA, hk, Or.inl ⟨hdr, rfl⟩⟩
      · exact Or.inl (by rw [symm_apply_apply]; exact (h.isRimQuadDart_along_iff hdr).2 hf)
  · rcases h.isRunEdge_or_isTrueDart hcol hfalse hd with he | ht
    · obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
      rw [symm_apply_apply] at he
      rcases he with ⟨p, q, hp, hup, hq, rfl⟩ | ⟨p, hA, hk, ⟨hdp, rfl⟩ | ⟨hr, rfl⟩⟩
      · obtain ⟨hQ, e⟩ := h.boundaryMate_opened_far hp hup hq
        exact Or.inl (by rw [e, symm_apply_apply]; exact hQ)
      · have e : (C.cut P).flip (cutEquiv P (.along p)) = cutEquiv P (.beside p) := cut_flip P _
        rw [h.boundaryMate_opened_flip (h.kind_opened_of_cutKind (u := .along p) hk)
          (by rw [e]; exact h.kind_opened_of_cutKind rfl), e]
        exact Or.inr (Or.inl ⟨p, hA, hdp, rfl⟩)
      · exact hsegend p ⟨hA, Or.inl hk⟩ hr
    · obtain ⟨e, ht'⟩ := h.boundaryMate_opened_of_isTrueDart hcol hfalse hd.1 ht
      rw [e]
      exact Or.inr (Or.inr ⟨hG.separateCaps.cut hG.steady P d hd.1, _, Perm.SameCycle.refl _ _,
        Or.inr ht'⟩)

omit hcol hfalse in
/-- A lake over the disc is whole. -/
theorem isCapLake_next {d : Fin (C.cut P).size} (hd : IsCapLake s A col d) :
    IsCapLake s A col ((C.cut P).next d) := by
  rcases hd with hd | ⟨r, hA, hdr, rfl⟩ | ⟨hk, e, hde, he⟩
  · obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
    rw [symm_apply_apply] at hd
    exact Or.inl (by rw [cut_next, symm_apply_apply, h.isRimQuadDart_cutNext_iff]; exact hd)
  · refine Or.inr (Or.inl ⟨P.arc (P.flipPoint r), ?_, ?_, by rw [cut_next]; rfl⟩)
    · rw [h.disc.arc, h.disc.flip]
      exact hA
    · rw [h.coorient.arc, h.coorient.flip, hdr]; rfl
  · exact Or.inr (Or.inr ⟨((C.cut P).kind_next d).trans hk, e,
      (Perm.sameCycle_apply_left).2 hde, he⟩)

omit hcol hfalse in
/-- Such lakes are lakes of the opened complex. -/
theorem kind_of_isCapLake {d : Fin (C.cut P).size} (hd : IsCapLake s A col d) :
    h.opened.kind d = .lake := by
  rcases hd with hd | ⟨r, -, -, rfl⟩ | ⟨hk, -⟩
  · have := h.kind_opened_of_isRimQuadDart hd
    rwa [apply_symm_apply] at this
  · exact h.kind_opened_of_cutKind rfl
  · exact h.isUngluable_rimRegions.kind_unglue_of_lake hk

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
