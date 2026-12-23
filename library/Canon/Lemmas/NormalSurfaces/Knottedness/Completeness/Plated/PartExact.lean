/-
The pattern pushed into a part is exact.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.RefinedFaces
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.SheetExact
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Plated.Sides

/-!
# A pushed pattern is a stack of sheets

The sides of a pattern pushed from a cell into a part are a sheet height. In the lakes the gaps
standing for one face of the cell are joined inside that face, so the connected sublevels of the
sides in the cell are connected sublevels in the lakes. Hence the pattern is exact.

## Main results

* `PatternedComplex.IsRefinement.IsPushed.isSheetHeight`.
* `PatternedComplex.IsRefinement.IsPushed.isExact`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.IsRefinement

open Equiv Function

variable {X Y : PatternedComplex} {cell : Fin X.size → Prop}
  {path : Fin X.size → List (Fin Y.size)} {face : Fin Y.size → Fin X.size}
  {P : X.Pattern} {hP g : Place P.count → ℤ} {Q : Y.Pattern} {H G : Place Q.count → ℤ}
  (hQ : IsPushed cell path face P hP g Q H G) (h : IsRefinement cell path face)
  (hd : P.IsDepth hP) (hg : IsHeight g) (hgarc : ∀ p, g (P.arc p).place = g p.before)

/-- A step between gaps of the lakes not above a value. -/
private def IsLakeStep (Q : Y.Pattern) (G : Place Q.count → ℤ) (k : ℤ) (a b : Place Q.count) :
    Prop :=
  Y.kind a.1 = .lake ∧ Y.kind b.1 = .lake ∧ G a ≤ k ∧ G b ≤ k ∧
    (b = Q.mateGap a ∨ b = Q.nextGap a ∨ b = succPlace Q.count a)

include hQ h hd hg hgarc

/-- Low gaps of one face of the cell are joined by low steps. -/
private theorem IsPushed.eqvGen_isLakeStep_of_faceSetoid {k : ℤ} {x y : Place Q.count}
    (hx : Y.kind x.1 = .lake) (hy : Y.kind y.1 = .lake)
    (hxy : P.faceSetoid (refGap P hP cell path face x.1 x.2.1)
      (refGap P hP cell path face y.1 y.2.1))
    (hk : G x ≤ k) : Relation.EqvGen (IsLakeStep Q G k) x y := by
  suffices key : ∀ {u v}, Relation.EqvGen (IsRefinedStep Q cell path) u v →
      (Y.kind u.1 = .lake ↔ Y.kind v.1 = .lake) ∧ (Y.kind u.1 = .lake →
        G u = G v ∧ (G u ≤ k → Relation.EqvGen (IsLakeStep Q G k) u v)) from
    ((key ((hQ.faceSetoid_refGap_iff h hd hx hy).1 hxy)).2 hx).2 hk
  intro u v huv
  induction huv with
  | rel u v huv =>
    have hv : Y.kind v.1 = .lake := by
      obtain ⟨hu, rfl | ⟨-, rfl⟩⟩ := huv
      · rwa [Q.kind_nextGap]
      · rw [Q.fst_mateGap]
        exact h.kind_mate _ hu
    have heq := hQ.side_eq_of_eqvGen h hd hg hgarc huv.1 hv (.rel _ _ huv)
    refine ⟨iff_of_true huv.1 hv, fun hu => ⟨heq, fun hle => ?_⟩⟩
    refine .rel _ _ ⟨hu, hv, hle, heq ▸ hle, ?_⟩
    obtain ⟨-, e | ⟨-, e⟩⟩ := huv
    exacts [.inr (.inl e), .inl e]
  | refl u => exact ⟨Iff.rfl, fun _ => ⟨rfl, fun _ => .refl u⟩⟩
  | symm u v _ ih =>
    refine ⟨ih.1.symm, fun hv => ?_⟩
    obtain ⟨heq, hrel⟩ := ih.2 (ih.1.2 hv)
    exact ⟨heq.symm, fun hle => .symm _ _ (hrel (heq.trans_le hle))⟩
  | trans u v w _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hu => ?_⟩
    obtain ⟨heq, hrel⟩ := ih.2 hu
    obtain ⟨heq', hrel'⟩ := ih'.2 (ih.1.1 hu)
    exact ⟨heq.trans heq', fun hle =>
      .trans _ _ _ (hrel hle) (hrel' (heq ▸ hle))⟩

omit h hd in
/-- The sides of the cell at a gap that stands for it. -/
private theorem IsPushed.side_eq {x : Place Q.count} (hx : Y.kind x.1 = .lake)
    {K : Place P.count} (hK : P.faceSetoid (refGap P hP cell path face x.1 x.2.1) K) :
    G x = g K :=
  (hQ.side_lake x hx).trans (hg.apply_eq_of_arc hgarc hK)

omit hd in
/-- A low step of the cell lifts to low steps of the lakes. -/
private theorem IsPushed.exists_lift_isLowStep {k : ℤ} {a b : Place P.count}
    (hab : P.IsLowStep g k a b) (ha : cell a.1) :
    cell b.1 ∧ ∃ x y : Place Q.count, Y.kind x.1 = .lake ∧ Y.kind y.1 = .lake ∧
      P.faceSetoid (refGap P hP cell path face x.1 x.2.1) a ∧
      P.faceSetoid (refGap P hP cell path face y.1 y.2.1) b ∧
      Relation.EqvGen (IsLakeStep Q G k) x y := by
  obtain ⟨x, hr, hxa⟩ := exists_refGap_eq h hQ.count_lake ha
  have hx := h.kind_of_isRim hr
  have hxf : P.faceSetoid (refGap P hP cell path face x.1 x.2.1) a :=
    hxa ▸ P.faceSetoid.iseqv.refl a
  obtain ⟨hka, hkb, rfl | rfl | rfl⟩ := hab
  · have hm : Y.kind (Q.mateGap x).1 = .lake := by
      rw [Q.fst_mateGap]
      exact h.kind_mate _ hx
    have hle : x.2.1 ≤ refCount P hP cell path face x.1 := by
      rw [← hQ.count_lake _ hx]
      exact Nat.le_of_lt_succ x.2.2
    have hmb : refGap P hP cell path face (Q.mateGap x).1 (Q.mateGap x).2.1 =
        P.reverseGap X.flip P.count_flip a := by
      refine (congrArg₂ (refGap P hP cell path face) (Q.fst_mateGap x)
        ((Q.val_mateGap x).trans (congrArg (· - x.2.1) (hQ.count_lake _ hx)))).trans ?_
      rw [h.refGap_boundaryMate_of_isRim hr hle, hxa]
    have hmf : P.faceSetoid (refGap P hP cell path face (Q.mateGap x).1 (Q.mateGap x).2.1)
        (P.reverseGap X.flip P.count_flip a) := hmb ▸ P.faceSetoid.iseqv.refl _
    refine ⟨(h.cell_flip _).2 ha, x, _, hx, hm, hxf, hmf, .rel _ _ ⟨hx, hm, ?_, ?_, .inl rfl⟩⟩
    · rwa [hQ.side_eq hg hgarc hx hxf]
    · rwa [hQ.side_eq hg hgarc hm hmf]
  · refine ⟨?_, x, x, hx, hx, hxf, P.faceSetoid.iseqv.trans hxf (.rel _ _ rfl), .refl x⟩
    show cell (P.nextGap a).1
    rw [Pattern.nextGap]
    split
    · next hlt => exact h.cell_of_sameRegion ha (P.sameRegion_arc ⟨a.1, ⟨a.2.1, hlt⟩⟩)
    · exact (h.cell_next _).2 ha
  rcases succPlace_eq_corner_or_place a with ⟨e, e'⟩ | ⟨p, rfl, e'⟩
  · have hn : P.nextGap a = succPlace P.count a := by
      rw [e', Pattern.nextGap, dif_neg (by rw [e]; simp)]
    refine ⟨?_, x, x, hx, hx, hxf, P.faceSetoid.iseqv.trans hxf (.rel _ _ hn.symm), .refl x⟩
    rw [e']
    exact (h.cell_next _).2 ha
  obtain ⟨e, hseg, hmem⟩ := h.exists_segDart (a := p.1) ha
  have hk := h.kind_path p.1 ha e hmem
  have hc : Q.count e = P.count p.1 := by
    rw [hQ.count_lake e hk, h.refCount_rim (a := p.1) ha hmem, if_pos hseg]
  let q : Point Q.count := ⟨e, ⟨p.2.1, by rw [hc]; exact p.2.2⟩⟩
  have hgap : ∀ (i : Fin (P.count p.1 + 1)),
      refGap P hP cell path face e i.1 = (⟨p.1, i⟩ : Place P.count) := fun i => by
    rw [h.refGap_rim (a := p.1) ha hmem, if_pos hseg]
    exact Place.ext_val rfl (min_eq_left (Nat.le_of_lt_succ i.2))
  have hbf : P.faceSetoid (refGap P hP cell path face q.before.1 q.before.2.1) p.before :=
    hgap p.2.castSucc ▸ P.faceSetoid.iseqv.refl _
  have hpf : P.faceSetoid (refGap P hP cell path face q.place.1 q.place.2.1) p.place :=
    hgap p.2.succ ▸ P.faceSetoid.iseqv.refl _
  rw [e'] at hkb ⊢
  refine ⟨ha, q.before, q.place, hk, hk, hbf, hpf,
    .rel _ _ ⟨hk, hk, ?_, ?_, .inr (.inr (succPlace_before q).symm)⟩⟩
  · rwa [hQ.side_eq hg hgarc hk hbf]
  · rwa [hQ.side_eq hg hgarc hk hpf]

variable (hlow : ∀ (k : ℤ) (x y : Place P.count), cell x.1 → cell y.1 → g x ≤ k → g y ≤ k →
  Relation.EqvGen (P.IsLowStep g k) x y)
include hlow

/-- **The sides of a pushed pattern are a sheet height.** -/
theorem IsPushed.isSheetHeight : Q.IsSheetHeight G where
  height := hQ.side_height
  nonneg := hQ.side_nonneg
  flip := hQ.side_flip
  glue := hQ.side_glue
  lake_arc p hp := by
    have hk : Y.kind (Q.arc p).place.1 = .lake :=
      (Y.kind_eq_of_sameRegion (Q.sameRegion_arc p)).trans hp
    have hn : Q.nextGap p.before = (Q.arc p).place := dif_pos p.2.2
    rw [hQ.side_eq hg hgarc hk (P.faceSetoid.iseqv.refl _), hQ.side_lake _ hp, ← hn]
    exact (hg.apply_eq_of_arc hgarc
      (hQ.faceSetoid_refGap_nextGap h hd (x := p.before) hp)).symm
  glued_arc _ hp := hQ.glued_arc hp
  cap := hQ.side_cap
  bridge := hQ.bridge
  low k x y hx hy hxk hyk := by
    show Relation.EqvGen (IsLakeStep Q G k) x y
    have hcell : ∀ {z : Place Q.count}, Y.kind z.1 = .lake →
        cell (refGap P hP cell path face z.1 z.2.1).1 := fun {z} hz =>
      h.cell_of_sameRegion (h.face_cell _ hz) (h.sameRegion_refGap hd hz _ (by
        rw [← hQ.count_lake _ hz]
        exact Nat.le_of_lt_succ z.2.2))
    suffices key : ∀ {a b}, Relation.EqvGen (P.IsLowStep g k) a b →
        (cell a.1 ↔ cell b.1) ∧ (g a ≤ k ↔ g b ≤ k) ∧ (cell a.1 → g a ≤ k →
          ∀ {u v : Place Q.count}, Y.kind u.1 = .lake → Y.kind v.1 = .lake →
            P.faceSetoid (refGap P hP cell path face u.1 u.2.1) a →
            P.faceSetoid (refGap P hP cell path face v.1 v.2.1) b →
            Relation.EqvGen (IsLakeStep Q G k) u v) by
      rw [hQ.side_lake _ hx] at hxk
      rw [hQ.side_lake _ hy] at hyk
      exact (key (hlow k _ _ (hcell hx) (hcell hy) hxk hyk)).2.2 (hcell hx) hxk hx hy
        (P.faceSetoid.iseqv.refl _) (P.faceSetoid.iseqv.refl _)
    intro a b hab
    induction hab with
    | rel a b hab =>
      refine ⟨⟨fun ha => (hQ.exists_lift_isLowStep h hg hgarc hab ha).1, fun hb => ?_⟩,
        iff_of_true hab.1 hab.2.1, fun ha _ u v hu hv hua hvb => ?_⟩
      · obtain ⟨-, -, rfl | rfl | rfl⟩ := hab
        · exact (h.cell_flip _).1 hb
        · rw [Pattern.nextGap] at hb
          split at hb
          · next hlt =>
            exact h.cell_of_sameRegion hb (P.sameRegion_arc ⟨a.1, ⟨a.2.1, hlt⟩⟩).symm
          · exact (h.cell_next _).1 hb
        · exact h.cell_of_sameRegion hb (sameRegion_succPlace a).symm
      obtain ⟨-, x', y', hx', hy', hxa, hyb, hstep⟩ :=
        hQ.exists_lift_isLowStep h hg hgarc hab ha
      refine .trans _ _ _ (hQ.eqvGen_isLakeStep_of_faceSetoid h hd hg hgarc hu hx'
          (P.faceSetoid.iseqv.trans hua (P.faceSetoid.iseqv.symm hxa)) ?_)
        (.trans _ _ _ hstep (hQ.eqvGen_isLakeStep_of_faceSetoid h hd hg hgarc hy' hv
          (P.faceSetoid.iseqv.trans hyb (P.faceSetoid.iseqv.symm hvb)) ?_))
      · exact (hQ.side_eq hg hgarc hu hua).trans_le hab.1
      · exact (hQ.side_eq hg hgarc hy' hyb).trans_le hab.2.1
    | refl a =>
      exact ⟨Iff.rfl, Iff.rfl, fun _ hak u v hu hv hua hva =>
        hQ.eqvGen_isLakeStep_of_faceSetoid h hd hg hgarc hu hv
          (P.faceSetoid.iseqv.trans hua (P.faceSetoid.iseqv.symm hva))
          ((hQ.side_eq hg hgarc hu hua).trans_le hak)⟩
    | symm a b _ ih =>
      exact ⟨ih.1.symm, ih.2.1.symm, fun hb hbk u v hu hv hub hva =>
        .symm _ _ (ih.2.2 (ih.1.2 hb) (ih.2.1.2 hbk) hv hu hva hub)⟩
    | trans a b c _ _ ih ih' =>
      refine ⟨ih.1.trans ih'.1, ih.2.1.trans ih'.2.1, fun ha hak u v hu hv hua hvc => ?_⟩
      obtain ⟨w, hr, hwb⟩ := exists_refGap_eq h hQ.count_lake (ih.1.1 ha)
      have hw := h.kind_of_isRim hr
      have hwf : P.faceSetoid (refGap P hP cell path face w.1 w.2.1) b :=
        hwb ▸ P.faceSetoid.iseqv.refl b
      exact .trans _ _ _ (ih.2.2 ha hak hu hw hua hwf)
        (ih'.2.2 (ih.1.1 ha) (ih.2.1.1 hak) hw hv hwf hvc)

/-- **A pattern pushed into a part is exact.** -/
theorem IsPushed.isExact (hcap : Y.IsVertexCapped) (hopen : Y.HasOpenSideEdges) : Q.IsExact :=
  (hQ.isSheetHeight h hd hg hgarc hlow).isExact hcap hopen h.kind_mate h.potential

end NormalSurfaces.Knottedness.PatternedComplex.IsRefinement
