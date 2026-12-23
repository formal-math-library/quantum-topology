/-
The runs of the parallel of a band disc in the lakes above it.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Colour

/-!
# The runs of the parallel in the lakes above a band disc

Take a colouring with the upper copy of the disc on the side `false`. A run of the parallel in a
lake of that side has one of three forms: the far edge of a quad, an arc of the upper copy in an
old lake, or a segment rising from the rim there. So in a lake with such an edge or with a gap of
the side `true`, every dart is such an edge or has exactly one gap of the side `true`.

## Main definitions

* `PatternedComplex.Pattern.IsFarEdge`, `IsRunEdge`: the edges along which the parallel runs.
* `PatternedComplex.Pattern.IsTrueDart`, `IsFarSide`: darts with true gaps, and their lakes.

## Main results

* `IsBallRim.isRunEdge_or_isTrueDart`: the dichotomy.
* `IsBallRim.eq_of_col_eq_true`: one true gap on a dart.
* `IsBallRim.discTail_of_col_eq_false`: a true dart beginning on the side `false` is at a tail.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

variable (P s A) in
/-- The edge of the sheet above a quad, seen from the new lake. -/
def IsFarEdge (u : P.CutDart) : Prop :=
  ∃ p q, P.IsFrontier A p ∧ s p = true ∧ P.gapBefore q = p.place ∧ u = .beside q

variable (P s A) in
/-- An edge in the lakes along which the parallel of the disc runs, on its far side. -/
def IsRunEdge (u : P.CutDart) : Prop :=
  P.IsFarEdge s A u ∨ ∃ p, A p ∧ C.kind p.1 = .lake ∧
    ((s p = false ∧ u = .along p) ∨ (P.IsRim A p ∧ u = .seg (P.upperGap s p)))

/-- A dart of a lake with a gap of the colour `true`. -/
def IsTrueDart {Q : (C.cut P).Pattern} (col : Place Q.count → Bool) (d : Fin (C.cut P).size) :
    Prop :=
  ∃ i, col ⟨d, i⟩ = true

variable (s A) in
/-- A dart of a lake beyond the parallel. -/
def IsFarSide {Q : (C.cut P).Pattern} (col : Place Q.count → Bool) (d : Fin (C.cut P).size) :
    Prop :=
  (C.cut P).kind d = .lake ∧ ∃ e, (C.cut P).SameRegion d e ∧
    (P.IsRunEdge s A ((cutEquiv P).symm e) ∨ IsTrueDart col e)

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

omit h in
/-- A run edge is in a lake. -/
theorem cutKind_of_isRunEdge {u : P.CutDart} (hu : P.IsRunEdge s A u) : P.cutKind u = .lake := by
  rcases hu with ⟨p, q, -, -, -, rfl⟩ | ⟨p, -, hk, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩
  · rfl
  · exact hk
  · exact (kind_upperGap p).trans hk

/-- The parallel runs along a run edge. -/
theorem discBand_of_isRunEdge {u : P.CutDart} (hu : P.IsRunEdge s A u) :
    P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) u := by
  rcases hu with ⟨p, q, hp, hup, hq, rfl⟩ | ⟨p, hA, -, ⟨hd, rfl⟩ | ⟨hr, rfl⟩⟩
  · exact ⟨p, hup, hq.symm, Or.inl ⟨hp.1, fun e => hp.2 e.2⟩⟩
  · exact Or.inl ⟨hd, Or.inl hA⟩
  · exact ⟨p, (isCutRim_iff_isRim h.disc.flip).2 hr, rfl⟩

/-- Beside the rim the sheet above begins a far edge at the frontier, and elsewhere a tail. -/
theorem isFarEdge_or_discTail {a r : Point P.count} (hA : A a) (hr : P.IsRim A a)
    (hd : s a = false) (e : P.gapBefore a = (P.arc r).place) :
    P.IsFarEdge s A (.beside r) ∨
      P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (.beside r) := by
  by_cases hg : A (P.gluePoint a)
  · exact Or.inr ⟨a, hA, (isCutRim_iff_isRim h.disc.flip).2 hr, ⟨hA, hg⟩, hd, e⟩
  · obtain ⟨q, -, hq, -, -, e₃, -⟩ := h.cutNext_quad ⟨hA, hg⟩ hd
    have hqr : q = r := by
      have e' : (P.arc q).place = (P.arc r).place := by
        rw [← e, ← upperGap_of_down hd]
        exact CutDart.seg.inj e₃
      exact P.arc.injective (place_injective e')
    refine Or.inl ⟨P.arc a, r, h.isFrontier_arc ⟨hA, hg⟩, by rw [h.coorient.arc, hd]; rfl, ?_, rfl⟩
    rw [← hqr, hq, upperGap_of_up (by rw [h.coorient.arc, hd]; rfl)]

/-- **After a run edge comes one or a tail.** -/
theorem next_of_isRunEdge {u : P.CutDart} (hu : P.IsRunEdge s A u) :
    P.IsRunEdge s A (P.cutNext u) ∨
      P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (P.cutNext u) := by
  rcases hu with ⟨p, q, hp, hup, hq, rfl⟩ | ⟨p, hA, hk, ⟨hd, rfl⟩ | ⟨hr, rfl⟩⟩
  · refine (h.isFarEdge_or_discTail (a := P.flipPoint p) (r := P.arc (P.flipPoint q))
      ((h.disc.flip p).2 hp.1) ((isRim_congr (circleSetoid_left _ _ p)).1 hp.isRim)
      (by rw [h.coorient.flip, hup]; rfl) ?_).imp_left Or.inl
    rw [P.arc_arc, ← P.flipGap_flipGap (P.flipPoint q).place, flipGap_place,
      P.flipPoint_flipPoint, hq, flipGap_place]
  · have hA' : A (P.arc p) := (h.disc.arc p).2 hA
    have hk' : C.kind (P.arc p).1 = .lake := (P.kind_arc p).trans hk
    have hu : s (P.arc p) = true := by rw [h.coorient.arc, hd]; rfl
    by_cases hr : P.IsRim A (P.arc p)
    · exact Or.inl (Or.inr ⟨P.arc p, hA', hk', Or.inr ⟨hr, by rw [upperGap_of_up hu]; rfl⟩⟩)
    · exact Or.inr ⟨P.arc p, hA', fun e => hr ((isCutRim_iff_isRim h.disc.flip).1 e), hu, rfl⟩
  · cases hp : s p
    · rw [upperGap_of_down hp, P.cutNext_seg_eq_along rfl rfl]
      exact Or.inl (Or.inr ⟨p, hA, hk, Or.inl ⟨hp, rfl⟩⟩)
    · obtain ⟨q, -, hq, -⟩ := h.exists_above_up hr hp
      obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 hq
      rw [upperGap_of_up hp, P.cutNext_seg_eq_along e₁ e₂]
      exact Or.inr ⟨p, hA, (isCutRim_iff_isRim h.disc.flip).2 hr,
        ⟨hA, by rwa [P.gluePoint_eq_self (by rw [hk]; decide)]⟩, hp, hq.symm⟩

/-- **After a head in a lake comes a run edge or a tail.** -/
theorem next_of_discHead {u : P.CutDart} (hk : P.cutKind u = .lake)
    (hu : P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u) :
    P.IsRunEdge s A (P.cutNext u) ∨
      P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (P.cutNext u) := by
  rcases u with x | r | r
  · obtain ⟨p, hA, -, hup, hp⟩ : ∃ p, A p ∧ ¬ P.IsCutRim A (fun q => A q ∧ A (P.gluePoint q)) p ∧
        s p = true ∧ p.place = P.flipGap x := hu
    have hgap : P.gapBefore (P.flipPoint p) = x := by rw [← flipGap_place, hp, flipGap_flipGap]
    obtain ⟨e₁, e₂⟩ := P.gapBefore_eq_iff.1 hgap
    rw [P.cutNext_seg_eq_along e₁ e₂]
    exact Or.inl (Or.inr ⟨P.flipPoint p, (h.disc.flip p).2 hA, by rw [e₁]; exact hk,
      Or.inl ⟨by rw [h.coorient.flip, hup]; rfl, rfl⟩⟩)
  · obtain ⟨a, hA, hr, -, hd, e⟩ := hu
    have hka : C.kind a.1 = .lake := by
      rw [show a.1 = (P.arc r).1 from (P.gapBefore_eq_iff.1 e).1, P.kind_arc]
      exact hk
    refine Or.inl (Or.inr ⟨a, hA, hka, Or.inr ⟨(isCutRim_iff_isRim h.disc.flip).1 hr, ?_⟩⟩)
    show CutDart.seg (P.arc r).place = _
    rw [upperGap_of_down hd, e]
  · obtain ⟨p, hA, hr, -, hup, e⟩ := hu
    refine (h.isFarEdge_or_discTail (a := P.flipPoint p) (r := P.arc (P.flipPoint r))
      ((h.disc.flip p).2 hA) ?_ (by rw [h.coorient.flip, hup]; rfl) ?_).imp_left Or.inl
    · exact (isCutRim_iff_isRim h.disc.flip).1 ((isCutRim_congr (circleSetoid_left _ _ p)).1 hr)
    · rw [P.arc_arc, ← P.flipGap_flipGap (P.flipPoint r).place, flipGap_place,
        P.flipPoint_flipPoint, ← e, flipGap_place]

variable {col : Place h.parallel.count → Bool} (hcol : h.parallel.IsColouring col)
  (hfalse : ∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false)

include hfalse

/-- A run edge has the colour `false`. -/
theorem not_isTrueDart_of_isRunEdge {u : P.CutDart} (hu : P.IsRunEdge s A u) :
    ¬ IsTrueDart col (cutEquiv P u) := by
  rintro ⟨i, hi⟩
  have h0 := h.count_parallel_of_band (h.discBand_of_isRunEdge hu)
  rw [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega),
    hfalse u (cutKind_of_isRunEdge hu) (Or.inl (h.discBand_of_isRunEdge hu))] at hi
  cases hi

/-- The upper copy has no true gaps. -/
theorem not_isTrueDart_upper {r : Point P.count} (hA : A r) (hd : s r = false) {u : P.CutDart}
    (hu : u = .along r ∨ u = .beside r) (hk : P.cutKind u = .lake) :
    ¬ IsTrueDart col (cutEquiv P u) := by
  rintro ⟨i, hi⟩
  have h0 : h.parallel.count (cutEquiv P u) = 0 := by
    rcases hu with rfl | rfl
    exacts [(h.count_parallel_upper hd).1, (h.count_parallel_upper hd).2]
  rw [show i = 0 from Fin.ext (by have := i.2; simp only [Fin.val_zero]; omega),
    hfalse u hk (Or.inr (Or.inr ⟨r, hA, hd, hu⟩))] at hi
  cases hi

include hcol

/-- The last gap before a head is `false`. -/
theorem col_last_of_discHead {u : P.CutDart} (hk : P.cutKind u = .lake)
    (hu : P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u) :
    col ⟨cutEquiv P u, Fin.last _⟩ = false := by
  rw [← hcol.corner _ ((cut_kind P u).trans hk), cut_next]
  refine hfalse _ ((P.cutKind_cutNext u).trans hk) ?_
  rcases h.next_of_discHead hk hu with e | e
  exacts [Or.inl (h.discBand_of_isRunEdge e), Or.inr (Or.inl e)]

omit hfalse in
/-- Across a point the colour changes. -/
theorem col_succ {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .lake)
    (i : Fin (h.parallel.count d)) : col ⟨d, i.succ⟩ = !col ⟨d, i.castSucc⟩ :=
  hcol.point ⟨d, i⟩ hk

/-- **A dart has one gap of the colour `true` at most.** -/
theorem eq_of_col_eq_true {d : Fin (C.cut P).size} (hk : (C.cut P).kind d = .lake)
    {i j : Fin (h.parallel.count d + 1)} (hi : col ⟨d, i⟩ = true) (hj : col ⟨d, j⟩ = true) :
    i = j := by
  classical
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  rw [cut_kind] at hk
  have hcnt : h.parallel.count (cutEquiv P u) =
      (if P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u then 1 else 0) +
        if P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u then 1 else 0 := by
    show markCount _ _ _ = _
    simp [markCount, discTailMark, discHeadMark]
  have hfirst : P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u →
      ∀ k : Fin (h.parallel.count (cutEquiv P u) + 1), k.1 = 0 →
        col ⟨cutEquiv P u, k⟩ = false := fun ht k hk0 => by
    rw [show k = 0 from Fin.ext (by simpa using hk0)]
    exact hfalse u hk (Or.inr (Or.inl ht))
  have hlast : P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u →
      ∀ k : Fin (h.parallel.count (cutEquiv P u) + 1), k.1 = h.parallel.count (cutEquiv P u) →
        col ⟨cutEquiv P u, k⟩ = false := fun hh k hk0 => by
    rw [show k = Fin.last _ from Fin.ext hk0]
    exact h.col_last_of_discHead hcol hfalse hk hh
  refine Fin.ext ?_
  have h₁ := i.2
  have h₂ := j.2
  by_cases ht : P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u <;>
    by_cases hh : P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u <;>
    simp only [ht, hh, if_true, if_false] at hcnt
  · have a₁ : i.1 ≠ 0 := fun e => by simp [hfirst ht i e] at hi
    have a₂ : j.1 ≠ 0 := fun e => by simp [hfirst ht j e] at hj
    have a₃ : i.1 ≠ h.parallel.count (cutEquiv P u) := fun e => by simp [hlast hh i e] at hi
    have a₄ : j.1 ≠ h.parallel.count (cutEquiv P u) := fun e => by simp [hlast hh j e] at hj
    omega
  · have a₁ : i.1 ≠ 0 := fun e => by simp [hfirst ht i e] at hi
    have a₂ : j.1 ≠ 0 := fun e => by simp [hfirst ht j e] at hj
    omega
  · have a₃ : i.1 ≠ h.parallel.count (cutEquiv P u) := fun e => by simp [hlast hh i e] at hi
    have a₄ : j.1 ≠ h.parallel.count (cutEquiv P u) := fun e => by simp [hlast hh j e] at hj
    omega
  · omega

/-- At a tail in a lake begins a gap of the colour `true`. -/
theorem isTrueDart_of_discTail {u : P.CutDart} (hk : P.cutKind u = .lake)
    (hu : P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u) :
    IsTrueDart col (cutEquiv P u) := by
  have hpos : 0 < h.parallel.count (cutEquiv P u) := by
    show 0 < markCount _ _ _
    simp [markCount, discTailMark, hu]
  refine ⟨Fin.succ ⟨0, hpos⟩, ?_⟩
  rw [h.col_succ hcol ((cut_kind P u).trans hk)]
  exact (congrArg (fun b => !b) (hfalse u hk (Or.inr (Or.inl hu)))).trans rfl

/-- A true dart that begins on the side `false` is at a tail. -/
theorem discTail_of_col_eq_false {u : P.CutDart} (hk : P.cutKind u = .lake)
    (ht : IsTrueDart col (cutEquiv P u)) (h0 : col ⟨cutEquiv P u, 0⟩ = false) :
    P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u := by
  by_contra hn
  obtain ⟨i, hi⟩ := ht
  have hne : i.1 ≠ 0 := fun e => by
    rw [show i = 0 from Fin.ext (by simpa using e), h0] at hi
    cases hi
  have hh : P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u := by
    by_contra hh
    have := h.count_parallel_eq_zero hn hh
    omega
  have hone : h.parallel.count (cutEquiv P u) = 1 := by
    show markCount _ _ _ = 1
    simp [markCount, discTailMark, discHeadMark, hn, hh]
  have hlast := h.col_last_of_discHead hcol hfalse hk hh
  rw [show Fin.last _ = i from Fin.ext (by simp only [Fin.val_last]; omega)] at hlast
  rw [hlast] at hi
  cases hi

/-- **Beyond the parallel every dart is a run edge or has a true gap.** -/
theorem isRunEdge_or_isTrueDart {d : Fin (C.cut P).size} (hd : IsFarSide s A col d) :
    P.IsRunEdge s A ((cutEquiv P).symm d) ∨ IsTrueDart col d := by
  classical
  let R : Fin (C.cut P).size → Prop := fun d =>
    P.IsRunEdge s A ((cutEquiv P).symm d) ∨ IsTrueDart col d
  have hstep : ∀ e, (C.cut P).kind e = .lake → R e → R ((C.cut P).next e) := by
    intro e hk he
    obtain ⟨u, rfl⟩ := (cutEquiv P).surjective e
    rw [cut_kind] at hk
    have hk' : P.cutKind (P.cutNext u) = .lake := (P.cutKind_cutNext u).trans hk
    have hgo : P.IsRunEdge s A (P.cutNext u) ∨
        P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (P.cutNext u) →
        R ((C.cut P).next (cutEquiv P u)) := fun e => by
      rw [cut_next]
      exact e.imp (fun e => by rwa [symm_apply_apply])
        fun e => h.isTrueDart_of_discTail hcol hfalse hk' e
    rcases he with he | ⟨i, hi⟩
    · exact hgo (h.next_of_isRunEdge (by rwa [symm_apply_apply] at he))
    by_cases hh : P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u
    · exact hgo (h.next_of_discHead hk hh)
    · refine Or.inr ⟨0, ?_⟩
      rw [hcol.corner _ ((cut_kind P u).trans hk)]
      by_cases hl : i.1 = h.parallel.count (cutEquiv P u)
      · rw [show Fin.last _ = i from Fin.ext hl.symm]
        exact hi
      · have hlt : i.1 < h.parallel.count (cutEquiv P u) := by have := i.2; omega
        have ht : P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u := by
          by_contra ht
          have := h.count_parallel_eq_zero ht hh
          omega
        have hone : h.parallel.count (cutEquiv P u) = 1 := by
          show markCount _ _ _ = 1
          simp [markCount, discTailMark, discHeadMark, ht, hh]
        rw [show i = 0 from Fin.ext (by simp only [Fin.val_zero]; omega),
          hfalse u hk (Or.inr (Or.inl ht))] at hi
        cases hi
  obtain ⟨hk, e, hde, he⟩ := hd
  obtain ⟨n, hn⟩ := (show (C.cut P).next.SameCycle d e from hde).symm.exists_nat_pow_eq
  have key : ∀ m, R (((C.cut P).next ^ m) e) ∧
      (C.cut P).kind (((C.cut P).next ^ m) e) = .lake := fun m => by
    induction m with
    | zero => exact ⟨he, ((C.cut P).kind_eq_of_sameRegion hde).trans hk⟩
    | succ m ih =>
      rw [pow_succ', Perm.mul_apply]
      exact ⟨hstep _ ih.2 ih.1, ((C.cut P).kind_next _).trans ih.2⟩
  exact hn ▸ (key n).1

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
