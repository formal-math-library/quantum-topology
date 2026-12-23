/-
The colours beside the parallel of a band disc.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.ParallelDisc
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.ConnectedPurge
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.Push.ColourPotential
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.RimCap.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.SheetCorners

/-!
# The colours beside the parallel of a band disc

When the sheets above the frontier turn their lower sides to a band disc, its parallel stays off
the upper copy of the surface. So the runs along which it turns all lie on one side of it, with
that copy. This side is no trivial one, as it holds the arcs of the copy in the lakes. In a useful
complex the other side is then trivial.

## Main definitions

* `IsBallRim.parallel`: the parallel of the disc in the complex cut along the surface.
* `PatternedComplex.Pattern.IsRimSideDart`: the darts on the side of the upper copy.

## Main results

* `IsBallRim.exists_rimColour`: a colouring with the upper copy false, trivial if anything is true.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}
  {A : Point P.count → Prop}

variable (P s A) in
/-- A dart on the side of the upper copy of the disc: on a run of its parallel, at a tail of it,
or along the upper copy. -/
def IsRimSideDart (u : P.CutDart) : Prop :=
  P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) u ∨
    P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u ∨
    ∃ r, A r ∧ s r = false ∧ (u = .along r ∨ u = .beside r)

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- The parallel of the band disc, in the complex cut along the surface. -/
noncomputable def parallel : (C.cut P).Pattern :=
  runPattern (h.disc.isCutBandDisc.isRunMarking h.coorient)

/-- Without marks there are no points of the parallel. -/
theorem count_parallel_eq_zero {u : P.CutDart}
    (ht : ¬ P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) u)
    (hh : ¬ P.discHead s A (fun q => A q ∧ A (P.gluePoint q)) u) :
    h.parallel.count (cutEquiv P u) = 0 := by
  show markCount _ _ (cutEquiv P u) = 0
  refine markCount_eq_zero ?_ ?_ <;>
    simp only [discTailMark, discHeadMark, symm_apply_apply] <;> assumption

/-- Along its band the parallel has no points. -/
theorem count_parallel_of_band {u : P.CutDart}
    (hu : P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) u) :
    h.parallel.count (cutEquiv P u) = 0 :=
  h.count_parallel_eq_zero (fun e => h.disc.isCutBandDisc.not_band_of_tail h.coorient e hu)
    fun e => h.disc.isCutBandDisc.not_band_of_head h.coorient e hu

/-- No upper gap of a rim point is that of another point. -/
theorem eq_of_upperGap_eq {p r : Point P.count}
    (hp : P.IsCutRim A (fun q => A q ∧ A (P.gluePoint q)) p)
    (e : P.upperGap s r = P.upperGap s p) : r = p := by
  obtain ⟨q, hq⟩ := h.exists_sheet ((isCutRim_iff_isRim h.disc.flip).1 hp)
  exact eq_of_upperGap_eq_lowerGap hq.symm (e.trans hq.symm)

/-- **The parallel stays off the upper copy.** -/
theorem count_parallel_upper {r : Point P.count} (hr : s r = false) :
    h.parallel.count (cutEquiv P (.along r)) = 0 ∧
      h.parallel.count (cutEquiv P (.beside r)) = 0 := by
  have h₁ : ¬ P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (.along r) := by
    rintro ⟨p, -, hp, -, hup, e⟩
    have := h.eq_of_upperGap_eq (r := r) hp (by rw [upperGap_of_up hup, upperGap_of_down hr, e])
    rw [this, hup] at hr
    cases hr
  have h₂ : ¬ P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) (.beside r) := by
    rintro ⟨a, -, ha, -, hd, e⟩
    have hu : s (P.arc r) = true := by rw [h.coorient.arc, hr]; rfl
    have := h.eq_of_upperGap_eq (r := P.arc r) ha
      (by rw [upperGap_of_down hd, upperGap_of_up hu, e])
    rw [this, hd] at hu
    cases hu
  exact ⟨h.count_parallel_eq_zero h₁ h₂, h.count_parallel_eq_zero h₂ h₁⟩

end IsBallRim

variable (P s) in
/-- The dart leaving a point on the upper copy of the surface. -/
def upperRep (x : Point P.count) : P.CutDart :=
  if s x then .seg x.place else .along x

namespace IsBallRim

variable (h : P.IsBallRim s A) {β : Type*} {f : Fin (C.cut P).size → β}
  (hrot : ∀ d, f ((C.cut P).rot d) = f d)
  (hglue : ∀ d, (C.cut P).kind d = .glued → f ((C.cut P).next ((C.cut P).glue d)) = f d)
  (hnext : ∀ d, h.parallel.count d = 0 → f ((C.cut P).next d) = f d)
include hrot hglue hnext

/-- A value kept round corners and along edges without points is one on the upper copy. -/
theorem apply_upperRep_eq {x y : Point P.count}
    (hxy : Relation.EqvGen (fun u v => v = P.arc u ∨ v = P.flipPoint u ∨ v = P.gluePoint u) x y) :
    f (cutEquiv P (P.upperRep s x)) = f (cutEquiv P (P.upperRep s y)) := by
  let F : Point P.count → β := fun x => f (cutEquiv P (P.upperRep s x))
  have harc : ∀ x, s x = false → F (P.arc x) = F x := fun x hx => by
    have hu : s (P.arc x) = true := by rw [h.coorient.arc, hx]; rfl
    simp only [F, upperRep, hx, hu, if_true, Bool.false_eq_true, if_false]
    rw [← hnext _ (h.count_parallel_upper hx).1, cut_next]
    rfl
  have hflip : ∀ x, s x = true → F (P.flipPoint x) = F x := fun x hx => by
    have hd : s (P.flipPoint x) = false := by rw [h.coorient.flip, hx]; rfl
    simp only [F, upperRep, hx, hd, if_true, Bool.false_eq_true, if_false]
    refine Eq.trans ?_ (hrot _)
    rw [cut_rot]
    refine congrArg (fun u => f (cutEquiv P u)) (Eq.symm ?_)
    show P.cutNext (.seg (P.flipGap x.place)) = _
    rw [flipGap_place]
    exact P.cutNext_seg_eq_along rfl rfl
  have hgl : ∀ x, s x = false → C.kind x.1 = .glued → F (P.gluePoint x) = F x := fun x hx hk => by
    have hu : s (P.gluePoint x) = true := by rw [h.coorient.glue x hk, hx]; rfl
    simp only [F, upperRep, hx, hu, if_true, Bool.false_eq_true, if_false]
    refine Eq.trans ?_ (hglue _ (by rw [cut_kind]; exact hk))
    rw [cut_glue, cut_next, cutGlue, if_pos hk]
    show _ = f (cutEquiv P (.seg (P.arc (P.gluePoint (P.arc x))).place))
    rw [P.arc_gluePoint, P.arc_arc]
  suffices key : ∀ u v, (v = P.arc u ∨ v = P.flipPoint u ∨ v = P.gluePoint u) → F v = F u by
    show F x = F y
    induction hxy with
    | rel u v e => exact (key u v e).symm
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  rintro u v (rfl | rfl | rfl)
  · cases hu : s u
    · exact harc u hu
    · rw [← harc (P.arc u) (by rw [h.coorient.arc, hu]; rfl), P.arc_arc]
  · cases hu : s u
    · rw [← hflip (P.flipPoint u) (by rw [h.coorient.flip, hu]; rfl), P.flipPoint_flipPoint]
    · exact hflip u hu
  · by_cases hk : C.kind u.1 = .glued
    · cases hu : s u
      · exact hgl u hu hk
      · rw [← hgl (P.gluePoint u) (by rw [h.coorient.glue u hk, hu]; rfl)
          (by rw [fst_gluePoint, C.kind_glue, hk]), P.gluePoint_gluePoint]
    · rw [P.gluePoint_eq_self hk]

/-- Such a value is that of the disc on its whole side of the parallel. -/
theorem apply_eq_of_isRimSideDart {p₀ : Point P.count} (hp₀ : A p₀) {u : P.CutDart}
    (hu : P.IsRimSideDart s A u) : f (cutEquiv P u) = f (cutEquiv P (P.upperRep s p₀)) := by
  have hA : ∀ {x}, A x → f (cutEquiv P (P.upperRep s x)) = f (cutEquiv P (P.upperRep s p₀)) :=
    fun hx => h.apply_upperRep_eq hrot hglue hnext ((h.disc.connected _ _ hx hp₀).mono
      fun _ _ hab => hab.2.2)
  have hmeet : ∀ {x}, P.IsCutRim A (fun q => A q ∧ A (P.gluePoint q)) x →
      f (cutEquiv P (P.upperRep s x)) = f (cutEquiv P (P.upperRep s p₀)) := fun {x} hx => by
    obtain ⟨a, ha, hAa, -⟩ := hx
    refine Eq.trans ?_ (hA hAa)
    refine h.apply_upperRep_eq hrot hglue hnext ?_
    clear hAa
    induction ha with
    | rel u v e =>
      rcases e with rfl | rfl
      · exact .rel _ _ (Or.inr (Or.inl rfl))
      · exact .rel _ _ (Or.inr (Or.inr rfl))
    | refl => exact .refl _
    | symm _ _ _ ih => exact ih.symm _ _
    | trans _ _ _ _ _ ih ih' => exact ih.trans _ _ _ ih'
  have hbeside : ∀ r, f (cutEquiv P (.beside r)) = f ((C.cut P).next (cutEquiv P (.along r))) :=
    fun r => by rw [next_apply, cut_flip]; exact (hrot _).symm
  have halong : ∀ r, s r = false →
      f (cutEquiv P (.along r)) = f (cutEquiv P (P.upperRep s r)) := fun r hr => by
    simp [upperRep, hr]
  have hseg : ∀ p, s p = false →
      P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) (.seg (P.gapBefore p)) →
      f (cutEquiv P (.seg (P.gapBefore p))) = f (cutEquiv P (.along p)) := fun p hp hb => by
    rw [← hnext _ (h.count_parallel_of_band hb), cut_next, P.cutNext_seg_eq_along rfl rfl]
  have htop : ∀ {p q}, P.IsCutRim A (fun q => A q ∧ A (P.gluePoint q)) p → s p = true →
      p.place = P.gapBefore q →
      f (cutEquiv P (.along q)) = f (cutEquiv P (P.upperRep s p₀)) := fun {p q} hp hup e => by
    rw [← P.cutNext_seg_eq_along (x := P.gapBefore q) (q := q) rfl rfl, ← cut_next, ← e,
      hnext _ (h.count_parallel_of_band
        (show P.discBand s A _ (.seg p.place) from ⟨p, hp, upperGap_of_up hup⟩)), ← hmeet hp]
    simp [upperRep, hup]
  rcases hu with hb | ht | ⟨r, hr, hd, rfl | rfl⟩
  · rcases u with x | r | r
    · obtain ⟨p, hp, rfl⟩ := id hb
      cases hup : s p
      · rw [upperGap_of_down hup] at hb ⊢
        rw [hseg p hup hb, halong p hup, hmeet hp]
      · rw [upperGap_of_up hup, ← hmeet hp]
        simp [upperRep, hup]
    · rcases id hb with ⟨hd, hA' | hA'⟩ | ⟨p, hup, e, hf⟩
      · rw [halong r hd, hA hA']
      · rw [halong r hd, ← hA hA']
        exact h.apply_upperRep_eq hrot hglue hnext (.rel _ _ (Or.inr (Or.inr rfl)))
      · refine htop ?_ hup e
        rcases hf with hf | hf
        · exact ⟨p, Setoid.refl' _ p, hf⟩
        · exact ⟨_, circleSetoid_right _ _ p, hf⟩
    · obtain ⟨p, hup, e, hf⟩ := id hb
      have hb' : P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) (.along r) :=
        Or.inr ⟨p, hup, e, hf⟩
      rw [hbeside, hnext _ (h.count_parallel_of_band hb')]
      refine htop ?_ hup e
      rcases hf with hf | hf
      · exact ⟨p, Setoid.refl' _ p, hf⟩
      · exact ⟨_, circleSetoid_right _ _ p, hf⟩
  · rcases u with x | q | r
    · obtain ⟨p, hp, -, hup, rfl⟩ := ht
      rw [← hA hp]
      simp [upperRep, hup]
    · obtain ⟨p, -, hp, -, hup, e⟩ := ht
      exact htop hp hup e
    · obtain ⟨a, hAa, hr, -, hd, e⟩ := ht
      have hb : P.discBand s A (fun q => A q ∧ A (P.gluePoint q)) (.seg (P.gapBefore a)) :=
        ⟨a, hr, upperGap_of_down hd⟩
      rw [hbeside, cut_next]
      show f (cutEquiv P (.seg (P.arc r).place)) = _
      rw [← e, hseg a hd hb, halong a hd, hA hAa]
  · rw [halong r hd, hA hr]
  · rw [hbeside, hnext _ (h.count_parallel_upper hd).1, halong r hd, hA hr]

end IsBallRim

namespace IsBallRim

variable (h : P.IsBallRim s A)
include h

/-- Without a side between two curves of the disc the parallel has no points. -/
theorem count_parallel_eq_zero_of_forall (hI : ¬ ∃ p, A p ∧ A (P.gluePoint p))
    (d : Fin (C.cut P).size) : h.parallel.count d = 0 := by
  obtain ⟨u, rfl⟩ := (cutEquiv P).surjective d
  suffices key : ∀ w, ¬ P.discTail s A (fun q => A q ∧ A (P.gluePoint q)) w from
    h.count_parallel_eq_zero (key u) (key _)
  rintro (x | q | r)
  · rintro ⟨p, hp, hr, -⟩
    exact hr ⟨p, Setoid.refl' _ p, hp, fun e => hI ⟨p, e⟩⟩
  · rintro ⟨p, -, -, hg, -⟩
    exact hI ⟨p, hg⟩
  · rintro ⟨p, -, -, hg, -⟩
    exact hI ⟨p, hg⟩

/-- **Two darts at each vertex of the upper copy in the lakes**, over a class of points closed
under arcs and round corners. -/
private theorem even_card_upperLakeArcs {J : Point P.count → Prop}
    (hJarc : ∀ {x}, J x → J (P.arc x))
    (hJcls : ∀ {x y}, J x → circleSetoid P.flipPoint P.gluePoint x y → J y)
    {Z : Set (Fin (C.cut P).size)}
    (hZ : ∀ a, a ∈ Z ↔ ∃ r, C.kind r.1 = .lake ∧ s r = false ∧ J r ∧
      (a = cutEquiv P (.along r) ∨ a = cutEquiv P (.beside r)))
    {d : Fin (C.cut P).size} (hd : d ∈ Z) :
    Even (Nat.card {a // a ∈ Z ∧ (C.cut P).vertexSetoid d a}) := by
  let e : Point P.count → Fin (C.cut P).size := fun x =>
    if s x then cutEquiv P (.beside (P.arc x)) else cutEquiv P (.along x)
  let c : Point P.count → Fin (C.cut P).size := fun x =>
    cutEquiv P (.beside (P.arc (if s x then x else P.flipPoint x)))
  have hec : ∀ x, (C.cut P).vertexSetoid (e x) (c x) := fun x => by
    cases hx : s x
    · simp only [e, c, hx, Bool.false_eq_true, if_false]
      exact Relation.EqvGen.rel _ _ (Or.inl (by rw [cut_rot]; rfl))
    · simp only [e, c, hx, if_true]
      exact Setoid.refl' _ _
  have hflipc : ∀ x, circleSetoid P.flipPoint P.gluePoint x
      (if s x then x else P.flipPoint x) := fun x => by
    split_ifs
    exacts [Setoid.refl' _ _, circleSetoid_left _ _ x]
  have hcls : ∀ x y, (C.cut P).vertexSetoid (e x) (e y) ↔
      circleSetoid P.flipPoint P.gluePoint x y := fun x y => by
    have hsd : ∀ x, s (P.arc (if s x then x else P.flipPoint x)) = false := fun x => by
      cases hx : s x <;> simp [h.coorient.arc, h.coorient.flip, hx]
    refine ⟨fun hv => ?_, fun hv => Setoid.trans' _ (hec x)
      (Setoid.trans' _ ?_ (Setoid.symm' _ (hec y)))⟩
    · have := ((vertexSetoid_beside_iff h.coorient).1
        (Setoid.trans' _ (Setoid.symm' _ (hec x)) (Setoid.trans' _ hv (hec y)))).1
      rw [P.arc_arc, P.arc_arc] at this
      exact Setoid.trans' _ (hflipc x) (Setoid.trans' _ this (Setoid.symm' _ (hflipc y)))
    · refine (vertexSetoid_beside_iff h.coorient).2 ⟨?_, (hsd x).trans (hsd y).symm⟩
      rw [P.arc_arc, P.arc_arc]
      exact Setoid.trans' _ (Setoid.symm' _ (hflipc x)) (Setoid.trans' _ hv (hflipc y))
  have hZe : ∀ a, a ∈ Z ↔ ∃ x, C.kind x.1 = .lake ∧ J x ∧ a = e x := fun a => by
    rw [hZ]
    constructor
    · rintro ⟨r, hk, hdr, hjr, rfl | rfl⟩
      · exact ⟨r, hk, hjr, by simp [e, hdr]⟩
      · exact ⟨P.arc r, (P.kind_arc r).trans hk, hJarc hjr,
          by simp [e, h.coorient.arc, hdr, P.arc_arc]⟩
    · rintro ⟨x, hk, hjx, rfl⟩
      cases hx : s x
      · exact ⟨x, hk, hx, hjx, Or.inl (by simp [e, hx])⟩
      · exact ⟨P.arc x, (P.kind_arc x).trans hk, by rw [h.coorient.arc, hx]; rfl, hJarc hjx,
          Or.inr (by simp [e, hx])⟩
  have hfix : ∀ x : Point P.count, P.gluePoint x = x ↔ C.kind x.1 = .lake := fun x => by
    refine ⟨fun hx => kind_eq_lake_of_ne ?_ ?_,
      fun hk => P.gluePoint_eq_self (by rw [hk]; decide)⟩
    · exact fun hk => (C.glue_ne_iff _).2 hk
        ((fst_gluePoint P x).symm.trans (congrArg (fun z : Point P.count => z.1) hx))
    · intro hk
      have := x.2.2
      have := P.count_eq_zero_of_cap _ hk
      omega
  obtain ⟨x, hx, hjx, rfl⟩ := (hZe d).1 hd
  have hff : ∀ z, P.flipPoint z ≠ z := fun z hz =>
    C.flip_ne z.1 ((fst_flipPoint P z).symm.trans (congrArg (fun w : Point P.count => w.1) hz))
  obtain ⟨y, ⟨hne', hy, hxy⟩, huniq⟩ := existsUnique_other_fixed P.flipPoint_flipPoint hff
    P.gluePoint_gluePoint ((hfix x).2 hx)
  have hinj : e y ≠ e x := by
    intro he
    cases h₁ : s y <;> cases h₂ : s x <;>
      simp only [e, h₁, h₂, if_true, Bool.false_eq_true, if_false,
        EmbeddingLike.apply_eq_iff_eq, CutDart.along.injEq, CutDart.beside.injEq,
        reduceCtorEq] at he
    · exact hne' he
    · exact hne' he
  have hset : {a | a ∈ Z ∧ (C.cut P).vertexSetoid (e x) a} = {e x, e y} := by
    ext a
    simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨ha, hv⟩
      obtain ⟨z, hz, -, rfl⟩ := (hZe a).1 ha
      by_cases hzx : z = x
      · exact Or.inl (by rw [hzx])
      · exact Or.inr (by rw [huniq z ⟨hzx, (hfix z).2 hz, (hcls _ _).1 hv⟩])
    · rintro (rfl | rfl)
      · exact ⟨(hZe _).2 ⟨x, hx, hjx, rfl⟩, Setoid.refl' _ _⟩
      · exact ⟨(hZe _).2 ⟨y, (hfix y).1 hy, hJcls hjx hxy, rfl⟩, (hcls _ _).2 hxy⟩
  show Even (Nat.card ↥{a | a ∈ Z ∧ (C.cut P).vertexSetoid (e x) a})
  rw [hset, Nat.card_coe_set_eq, Set.ncard_pair hinj.symm]
  exact ⟨1, rfl⟩

/-- A class of the upper copy with an arc in the lakes is not on a trivial side: those arcs would
be a marked circle. -/
private theorem not_trivialSide_upperClass {col : Place h.parallel.count → Bool}
    (hcol : h.parallel.IsTrivialSide col) {J : Point P.count → Prop}
    (hJarc : ∀ {x}, J x → J (P.arc x))
    (hJcls : ∀ {x y}, J x → circleSetoid P.flipPoint P.gluePoint x y → J y)
    {y₀ : Point P.count} (hy₀ : C.kind y₀.1 = .lake) (hd₀ : s y₀ = false) (hJ₀ : J y₀)
    (hcolJ : ∀ r u, C.kind r.1 = .lake → s r = false → J r →
      (u = CutDart.along r ∨ u = .beside r) → col ⟨cutEquiv P u, 0⟩ = true) : False := by
  let Z : Set (Fin (C.cut P).size) := {d | ∃ r, C.kind r.1 = .lake ∧ s r = false ∧ J r ∧
    (d = cutEquiv P (.along r) ∨ d = cutEquiv P (.beside r))}
  have hZ : ∀ d ∈ Z, h.parallel.IsMarkedTail col d ∧ h.parallel.count d = 0 := by
    rintro d ⟨r, hk, hdr, hjr, hd⟩
    obtain ⟨u, rfl, hu⟩ : ∃ u, d = cutEquiv P u ∧ (u = CutDart.along r ∨ u = .beside r) := by
      rcases hd with rfl | rfl
      exacts [⟨_, rfl, Or.inl rfl⟩, ⟨_, rfl, Or.inr rfl⟩]
    have hcol' := hcolJ r u hk hdr hjr hu
    rcases hu with rfl | rfl
    exacts [⟨⟨by simp [cutMark, hk], by simp [cutKind, hk], hcol'⟩,
        (h.count_parallel_upper hdr).1⟩,
      ⟨⟨by simp [cutMark, hk], by simp [cutKind], hcol'⟩, (h.count_parallel_upper hdr).2⟩]
  have hW : cutEquiv P (.along y₀) ∈ Z := ⟨y₀, hy₀, hd₀, hJ₀, Or.inl rfl⟩
  have hempty := hcol.no_circle Z (fun d hd => ⟨(hZ d hd).1, (hZ d hd).2, ?_⟩) (fun d hd => ?_)
  · exact Set.notMem_empty _ (hempty ▸ hW)
  · -- the other dart of the edge
    obtain ⟨r, hk, hdr, hjr, hd'⟩ := hd
    have hedge : ∀ a b, b = (C.cut P).flip a → a ∈ Z → b ∈ Z →
        ∃ e ∈ Z, e ≠ a ∧ h.parallel.gapSetoid ⟨a, 0⟩ ⟨e, 0⟩ := by
      rintro a b rfl ha hb
      refine ⟨_, hb, (C.cut P).flip_ne a, Relation.EqvGen.rel _ _ (Or.inl ?_)⟩
      exact Place.ext_val rfl (by simp [reverseGap, (hZ a ha).2])
    have ha : cutEquiv P (.along r) ∈ Z := ⟨r, hk, hdr, hjr, Or.inl rfl⟩
    have hb : cutEquiv P (.beside r) ∈ Z := ⟨r, hk, hdr, hjr, Or.inr rfl⟩
    rcases hd' with rfl | rfl
    · exact hedge _ _ (cut_flip P _).symm ha hb
    · exact hedge _ _ (cut_flip P _).symm hb ha
  · exact h.even_card_upperLakeArcs (J := J) hJarc hJcls (fun _ => Iff.rfl) hd

/-- **A colouring with the upper copy on the side `false`**, whose other side is trivial unless
there is none. -/
theorem exists_rimColour (hG : C.IsGoodStage) (hu : (C.cut P).IsUseful)
    (hP : ∀ p : Point P.count, ∃ q, C.kind q.1 = .lake ∧ Relation.EqvGen
      (fun x y => y = P.arc x ∨ y = P.flipPoint x ∨ y = P.gluePoint x) p q) :
    ∃ col, h.parallel.IsColouring col ∧
      (∀ u, P.cutKind u = .lake → P.IsRimSideDart s A u → col ⟨cutEquiv P u, 0⟩ = false) ∧
      ((∃ p, A p ∧ A (P.gluePoint p)) → h.parallel.IsTrivialSide col) ∧
      ((¬ ∃ p, A p ∧ A (P.gluePoint p)) → ∀ x, col x = false) := by
  classical
  by_cases hI : ∃ p, A p ∧ A (P.gluePoint p)
  swap
  · refine ⟨fun _ => false, ⟨fun _ _ _ => rfl, fun _ _ => rfl, fun p _ => absurd p.2.2 ?_,
      fun _ _ => rfl⟩, fun _ _ _ => rfl, fun e => absurd e hI, fun _ _ => rfl⟩
    have := h.count_parallel_eq_zero_of_forall hI p.1
    omega
  have hcut := h.disc.isCutBandDisc
  have hI' : ∃ p, A p ∧ A p ∧ A (P.gluePoint p) := hI.imp fun p hp => ⟨hp.1, hp⟩
  obtain ⟨col, hcol⟩ := hu h.parallel (hcut.isDisc_parallel h.coorient hI')
    (hcut.crossings_parallel_le h.coorient)
  have hsteady := hG.steady.cut P
  have hsep := hG.separateCaps.cut hG.steady P
  obtain ⟨g, hgv, hgn, hgc⟩ := hcol.isColouring.exists_vertexParity
    (hG.exact.cut hG.spherical P) (hG.spherical.cut (P := P)) hsep
    (hsteady.hasRegularVertices (hG.capped.cut P))
    (hasConnectedBoundary_cut hG.spherical hG.exact hG.connectedBoundary
      (hsteady.hasRegularVertices (hG.capped.cut P)) hsep hP)
  -- the values and the component
  have hg₁ : ∀ d, g ((C.cut P).rot d) = g d := fun d =>
    (hgv _ _ (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have hg₂ : ∀ d, (C.cut P).kind d = .glued → g ((C.cut P).next ((C.cut P).glue d)) = g d :=
    fun d hd => (hgv _ _ (Relation.EqvGen.rel _ _ (Or.inr ⟨hd, rfl⟩))).symm
  have hg₃ : ∀ d, h.parallel.count d = 0 → g ((C.cut P).next d) = g d := fun d hd => by
    rw [hgn, hd]
    simp
  let K : Fin (C.cut P).size → Quotient (C.cut P).componentSetoid := Quotient.mk _
  have hr : ∀ d, K ((C.cut P).rot d) = K d := fun d =>
    (Quotient.sound (s := (C.cut P).componentSetoid) (Relation.EqvGen.rel _ _ (Or.inl rfl))).symm
  have hf : ∀ d, K ((C.cut P).flip d) = K d := fun d =>
    (Quotient.sound (s := (C.cut P).componentSetoid)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inl rfl)))).symm
  have hn : ∀ d, K ((C.cut P).next d) = K d := fun d => by rw [next_apply, hr, hf]
  have hgl : ∀ d, K ((C.cut P).next ((C.cut P).glue d)) = K d := fun d => by
    rw [hn]
    exact (Quotient.sound (s := (C.cut P).componentSetoid)
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr rfl)))).symm
  obtain ⟨p₀, hp₀⟩ := h.disc.exists_frontier.imp fun p hp => hp.1
  obtain ⟨y, hy, hjoin⟩ := hP p₀
  obtain ⟨y₀, hy₀, hd₀, hjoin₀⟩ : ∃ y₀, C.kind y₀.1 = .lake ∧ s y₀ = false ∧ Relation.EqvGen
      (fun u v => v = P.arc u ∨ v = P.flipPoint u ∨ v = P.gluePoint u) p₀ y₀ := by
    cases hs : s y
    · exact ⟨y, hy, hs, hjoin⟩
    · exact ⟨P.arc y, (P.kind_arc y).trans hy, by rw [h.coorient.arc, hs]; rfl,
        hjoin.trans _ _ _ (.rel _ _ (Or.inl rfl))⟩
  -- a marked edge on the upper copy
  set W : Fin (C.cut P).size := cutEquiv P (.along y₀)
  have hrep : P.upperRep s y₀ = .along y₀ := by simp [upperRep, hd₀]
  have hval : ∀ u, P.IsRimSideDart s A u →
      g (cutEquiv P u) = g W ∧ (C.cut P).componentSetoid (cutEquiv P u) W := fun u hu => by
    refine ⟨(h.apply_eq_of_isRimSideDart hg₁ hg₂ hg₃ hp₀ hu).trans ?_, Quotient.exact
      ((h.apply_eq_of_isRimSideDart hr (fun d _ => hgl d) (fun d _ => hn d) hp₀ hu).trans ?_)⟩
    · exact (h.apply_upperRep_eq hg₁ hg₂ hg₃ hjoin₀).trans (by rw [hrep])
    · exact (h.apply_upperRep_eq hr (fun d _ => hgl d) (fun d _ => hn d) hjoin₀).trans
        (by rw [hrep])
  have hWk : (C.cut P).kind W = .lake := by rw [cut_kind]; exact hy₀
  have hside : ∀ u, (C.cut P).kind (cutEquiv P u) = .lake → g (cutEquiv P u) = g W ∧
      (C.cut P).componentSetoid (cutEquiv P u) W → col ⟨cutEquiv P u, 0⟩ = col ⟨W, 0⟩ := by
    intro u hk ⟨e₁, e₂⟩
    have e := hgc _ _ hk hWk e₂
    rw [e₁] at e
    have e' := add_left_cancel e
    cases ha : col ⟨cutEquiv P u, 0⟩ <;> cases hb : col ⟨W, 0⟩ <;> simp [ha, hb] at e' ⊢
  refine ⟨col, hcol.isColouring, fun u hk hu =>
    (hside u ((cut_kind P u).trans hk) (hval u hu)).trans ?_, fun _ => hcol, fun e => absurd hI e⟩
  by_contra hne
  rw [Bool.not_eq_false] at hne
  -- the arcs of the upper copy in the lakes would be a marked circle on the side `true`
  let J : Point P.count → Prop := fun r =>
    Relation.EqvGen (fun u v => v = P.arc u ∨ v = P.flipPoint u ∨ v = P.gluePoint u) p₀ r
  have hjoinS : ∀ r, s r = false → J r → ∀ u, (u = CutDart.along r ∨ u = .beside r) →
      g (cutEquiv P u) = g W ∧ (C.cut P).componentSetoid (cutEquiv P u) W := by
    intro r hdr hjr u hu
    have hj := (hjr.symm _ _).trans _ _ _ hjoin₀
    have hrep' : P.upperRep s r = .along r := by simp [upperRep, hdr]
    have hone : g (cutEquiv P (.along r)) = g W ∧
        (C.cut P).componentSetoid (cutEquiv P (.along r)) W := by
      rw [← hrep']
      exact ⟨(h.apply_upperRep_eq hg₁ hg₂ hg₃ hj).trans (by rw [hrep]), Quotient.exact
        ((h.apply_upperRep_eq hr (fun d _ => hgl d) (fun d _ => hn d) hj).trans (by rw [hrep]))⟩
    have hb : (C.cut P).flip (cutEquiv P (.along r)) = cutEquiv P (.beside r) := cut_flip P _
    rcases hu with rfl | rfl
    · exact hone
    · constructor
      · rw [← hone.1, ← hb, ← hg₁, ← next_apply]
        exact hg₃ _ (h.count_parallel_upper hdr).1
      · exact Setoid.trans' _ (Setoid.symm' _
          (Relation.EqvGen.rel _ _ (Or.inr (Or.inl hb.symm)))) hone.2
  refine h.not_trivialSide_upperClass hcol (J := J)
    (fun hx => hx.trans _ _ _ (.rel _ _ (Or.inl rfl)))
    (fun hx hxy => hx.trans _ _ _ (hxy.mono fun u v e => Or.inr (e.imp id id))) hy₀ hd₀ hjoin₀ ?_
  intro r u hk hdr hjr hu
  refine (hside u ?_ (hjoinS r hdr hjr u hu)).trans hne
  rcases hu with rfl | rfl <;> simp [cutKind, hk]

end IsBallRim

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
