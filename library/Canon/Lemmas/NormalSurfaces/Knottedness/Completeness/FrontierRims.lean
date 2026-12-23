/-
Band discs on the rim of the parallelity bundle are the ends of its leaves.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Basic
import Canon.Lemmas.NormalSurfaces.Knottedness.BundleProductSet
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.OpenEulerCut
import Canon.Lemmas.NormalSurfaces.Knottedness.CurveSides

/-!
# Rims of coherent components of the bundle

Let a piece of a two-sided surface have a parallel sheet on the upper side of each of its curves.
Then the gaps on its upper side are parallel, so a frontier side that lies on the rim of the
parallelity bundle has it on the side of the piece. A band disc whose whole frontier lies on the
rim, beside gaps that are not inward, is therefore the lower end of one component of the bundle:
the base of that component is a disc with fewer than four marks, a leaf.

## Main results

* `IsNormal.isParallelGap_upperGap`: a parallel sheet all along a curve makes a parallel cell.
* `eq_of_upperGap_eq_of_isFrontier`: the sheet above coherent frontier gaps is apart.
* `IsBandDisc.exists_leaf`: the band discs on the rim of the bundle.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open Equiv StateCircles Finset

variable {C : PatternedComplex} {P : C.Pattern} {s : Point P.count → Bool}

/-- Of two parallel arcs the one at the later point ends just before the other: the neighbour at
the far dart is its other end. -/
theorem eq_arc_of_adjacent (h : IsArcSystem P.arc) {p q r : Point P.count} (hd : p.1 = q.1)
    (hpq : p.2.1 + 1 = q.2.1) (hq : (P.arc q).1 = (P.arc p).1) (hr : r.1 = (P.arc p).1)
    (hrp : r.2.1 + 1 = (P.arc p).2.1) (hr' : (P.arc r).1 = p.1) : r = P.arc q := by
  have key : ∀ a b : Point P.count, a.1 = b.1 → a.2.1 < b.2.1 → (P.arc b).1 = (P.arc a).1 →
      (P.arc b).2.1 < (P.arc a).2.1 := by
    rintro ⟨d, i⟩ ⟨e, j⟩ he hlt hab
    obtain rfl : d = e := he
    exact h.index_lt (show i < j from hlt) hab.symm
  have h1 := key p q hd (by omega) hq
  rcases lt_trichotomy r.2.1 (P.arc q).2.1 with hlt | heq | hlt
  · omega
  · exact Point.ext_val (hr.trans hq.symm) heq
  · have h2 := key r (P.arc p) hr (by omega) (by rw [P.arc_arc, hr'])
    have h3 := key (P.arc q) r (hq.trans hr.symm) hlt (by rw [P.arc_arc, hr', hd])
    rw [P.arc_arc] at h2 h3
    omega

/-- The neighbour of the same type is the next point on the upper side. -/
theorem HasParallelAbove.exists_adjacent {p : Point P.count} (h : P.HasParallelAbove s p) :
    ∃ q, q.1 = p.1 ∧ P.curveType q = P.curveType p ∧
      (s p = true ∧ p.2.1 + 1 = q.2.1 ∨ s p = false ∧ q.2.1 + 1 = p.2.1) := by
  obtain ⟨q, hne, hq, ht⟩ := h
  cases hs' : s p
  · rw [upperGap_of_down hs'] at hq
    rcases hq with hq | hq
    · refine ⟨q, congrArg (fun x : Place P.count => x.1) hq, ht, .inr ⟨rfl, ?_⟩⟩
      exact congrArg (fun x : Place P.count => (x.2 : ℕ)) hq
    · obtain ⟨h1, h2⟩ := (P.gapBefore_eq_iff).1 hq
      exact absurd (Point.ext_val (p := q) (q := p) h1 h2) hne
  · rw [upperGap_of_up hs'] at hq
    rcases hq with hq | hq
    · exact absurd (place_injective hq) hne
    · refine ⟨q, congrArg (fun x : Place P.count => x.1) hq, ht, .inl ⟨rfl, ?_⟩⟩
      exact (congrArg (fun x : Place P.count => (x.2 : ℕ)) hq).symm

/-- Parallel sheets above both ends of an arc leave a strip on its upper side. -/
theorem IsNormal.isStrip_upperGap (hN : P.IsNormal) (hs : P.IsCoorientation s)
    {p : Point P.count} (hp : P.HasParallelAbove s p) (hp' : P.HasParallelAbove s (P.arc p)) :
    P.IsStrip (P.upperGap s p) := by
  obtain ⟨q, hd, ht, hq⟩ := hp.exists_adjacent
  obtain ⟨r, hrd, hrt, hr⟩ := hp'.exists_adjacent
  have hqa : (P.arc q).1 = (P.arc p).1 := hN.fst_arc_eq ht hd
  have hra : (P.arc r).1 = p.1 := by rw [hN.fst_arc_eq hrt hrd, P.arc_arc]
  rcases hq with ⟨hsp, hq⟩ | ⟨hsp, hq⟩
  · obtain ⟨-, hr⟩ := hr.resolve_left fun e => by simp [hs.arc, hsp] at e
    have he : r = P.arc q := eq_arc_of_adjacent hN.isArcSystem hd.symm hq hqa hrd hr hra
    rw [upperGap_of_up hsp]
    refine ⟨p, q, rfl, (P.gapBefore_eq_iff).2 ⟨hd, ?_⟩, hqa, by rw [← he]; exact hr⟩
    simp only [Point.place, Fin.val_succ]
    omega
  · obtain ⟨-, hr⟩ := hr.resolve_right fun e => by simp [hs.arc, hsp] at e
    have he : q = P.arc r := eq_arc_of_adjacent hN.isArcSystem hrd.symm hr
      (by rw [hra, P.arc_arc]) (by rw [hd, P.arc_arc]) (by rw [P.arc_arc]; exact hq) hqa
    rw [upperGap_of_down hsp]
    refine ⟨q, p, Place.ext_val (by exact hd) ?_, rfl, hqa.symm, ?_⟩
    · simp only [Point.place, gapBefore, Fin.val_succ, Fin.val_castSucc]
      exact hq
    · rw [he, P.arc_arc]
      exact hr

/-- The upper side of the other end of an arc lies across the strip. -/
theorem upperGap_arc (hs : P.IsCoorientation s) {p : Point P.count}
    (h : P.IsStrip (P.upperGap s p)) :
    P.upperGap s (P.arc p) = P.stripMate (P.upperGap s p) := by
  cases hsp : s p
  · rw [upperGap_of_down hsp, upperGap_of_up (by rw [hs.arc, hsp]; rfl), stripMate_eq rfl]
  · rw [upperGap_of_up hsp] at h ⊢
    rw [upperGap_of_down (by rw [hs.arc, hsp]; rfl)]
    obtain ⟨p', q, hp', hq, hd, hn⟩ := h
    obtain rfl := place_injective hp'
    rw [stripMate_eq hq]
    refine Place.ext_val hd.symm ?_
    simp only [gapBefore, Point.place, Fin.val_castSucc, Fin.val_succ]
    omega

/-- A parallel sheet all along a curve makes the gap on its upper side parallel. -/
theorem IsNormal.isParallelGap_upperGap (hN : P.IsNormal) (hs : P.IsCoorientation s)
    {p : Point P.count} (h : ∀ q, P.SameCurve p q → P.HasParallelAbove s q) :
    P.IsParallelGap (P.upperGap s p) := by
  have hstrip : ∀ q, P.SameCurve p q → P.IsStrip (P.upperGap s q) := fun q hq =>
    hN.isStrip_upperGap hs (h q hq) (h _ (hq.trans (P.sameCurve_arc q)))
  let T : Place P.count → Prop := fun x => ∃ q, P.SameCurve p q ∧ P.upperGap s q = x
  have hflip : ∀ x, T x → T (P.flipGap x) := fun x ⟨q, hq, e⟩ =>
    ⟨P.flipPoint q, hq.trans (P.sameCurve_flipPoint q), by rw [upperGap_flipPoint hs, e]⟩
  have hmate : ∀ x, T x → T (P.stripMate x) := fun x ⟨q, hq, e⟩ =>
    ⟨P.arc q, hq.trans (P.sameCurve_arc q), by rw [upperGap_arc hs (hstrip q hq), e]⟩
  have key : ∀ x y, P.gapChainSetoid x y → (T x ↔ T y) := by
    intro x y hxy
    induction hxy with
    | rel x y hxy =>
      rcases hxy with rfl | ⟨hst, rfl⟩
      · exact ⟨hflip x, fun hy => P.flipGap_flipGap x ▸ hflip _ hy⟩
      · exact ⟨hmate x, fun hy => hst.stripMate.2 ▸ hmate _ hy⟩
    | refl x => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  intro y hy
  obtain ⟨q, hq, rfl⟩ := (key _ y hy).1 ⟨p, .refl p, rfl⟩
  exact hstrip q hq

/-- A gap that is not inward is on the upper side of one point only. -/
theorem eq_of_upperGap_eq {p q : Point P.count} (h : ¬ P.IsInwardGap s (P.upperGap s p))
    (he : P.upperGap s p = P.upperGap s q) : q = p := by
  cases hsp : s p <;> cases hsq : s q
  · rw [upperGap_of_down hsp, upperGap_of_down hsq] at he
    obtain ⟨h1, h2⟩ := (P.gapBefore_eq_iff).1 he
    exact (Point.ext_val (h1.trans rfl) h2).symm
  · exact (h ⟨q, p, ((upperGap_of_up hsq).symm.trans he.symm), (upperGap_of_down hsp).symm, hsq,
      hsp⟩).elim
  · exact (h ⟨p, q, (upperGap_of_up hsp).symm, ((upperGap_of_down hsq).symm.trans he.symm), hsp,
      hsq⟩).elim
  · rw [upperGap_of_up hsp, upperGap_of_up hsq] at he
    exact (place_injective he).symm

/-- Being inward is seen alike from all sides of a point of the surface. -/
theorem isInwardGap_upperGap_congr (hs : P.IsCoorientation s) {p q : Point P.count}
    (h : circleSetoid P.flipPoint P.gluePoint p q) :
    P.IsInwardGap s (P.upperGap s p) ↔ P.IsInwardGap s (P.upperGap s q) := by
  induction h with
  | rel x y hxy =>
    rcases hxy with rfl | rfl
    · rw [upperGap_flipPoint hs]
      exact ⟨fun hx => hx.flipGap hs,
        fun hx => by simpa only [P.flipGap_flipGap] using hx.flipGap hs⟩
    · by_cases hk : C.kind x.1 = .glued
      · have hk' : C.kind (P.upperGap s x).1 = .glued := by
          cases hsx : s x
          · rw [upperGap_of_down hsx]
            exact hk
          · rw [upperGap_of_up hsx]
            exact hk
        rw [upperGap_gluePoint hs hk]
        refine ⟨fun hx => hx.glueGap hs hk', fun hx => ?_⟩
        have := hx.glueGap hs (by rw [fst_glueGap, C.kind_glue, hk'])
        rwa [P.glueGap_glueGap] at this
      · rw [P.gluePoint_eq_self hk]
  | refl => exact Iff.rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ ih ih' => exact ih.trans ih'

/-- **The sheet above coherent frontier gaps is apart from the piece.** -/
theorem eq_of_upperGap_eq_of_isFrontier (hs : P.IsCoorientation s) {A : Point P.count → Prop}
    (hflip : ∀ p, A (P.flipPoint p) ↔ A p)
    (hcoh : ∀ p, P.IsFrontier A p → ¬ P.IsInwardGap s (P.upperGap s p))
    {p q : Point P.count} (hp : P.IsRim A p) (he : P.upperGap s p = P.upperGap s q) : q = p := by
  obtain ⟨⟨a, ha, ha'⟩, b, hb, hb'⟩ := hp
  have key : ∀ u v, circleSetoid P.flipPoint P.gluePoint u v → (A u ↔ A v) ∨
      ∃ f, P.IsFrontier A f ∧ circleSetoid P.flipPoint P.gluePoint u f := by
    intro u v huv
    induction huv with
    | rel u v huv =>
      rcases huv with rfl | rfl
      · exact .inl (hflip u).symm
      · by_cases hu : A u <;> by_cases hv : A (P.gluePoint u)
        · exact .inl (iff_of_true hu hv)
        · exact .inr ⟨u, ⟨hu, hv⟩, Setoid.refl' _ u⟩
        · exact .inr ⟨P.gluePoint u, ⟨hv, by rwa [P.gluePoint_gluePoint]⟩,
            circleSetoid_right _ _ u⟩
        · exact .inl (iff_of_false hu hv)
    | refl u => exact .inl Iff.rfl
    | symm u v huv ih =>
      exact ih.imp Iff.symm fun ⟨f, hf, hr⟩ => ⟨f, hf, Setoid.trans' _ (Setoid.symm' _ huv) hr⟩
    | trans u v w huv _ ih ih' =>
      rcases ih with ih | h
      · exact ih'.imp ih.trans fun ⟨f, hf, hr⟩ => ⟨f, hf, Setoid.trans' _ huv hr⟩
      · exact .inr h
  rcases key a b (Setoid.trans' _ (Setoid.symm' _ ha) hb) with h | ⟨f, hf, hr⟩
  · exact absurd (h.1 ha') hb'
  · exact eq_of_upperGap_eq ((isInwardGap_upperGap_congr hs (Setoid.trans' _ ha hr)).not.2
      (hcoh f hf)) he

/-- The base of a component above a band disc is the band disc. -/
private theorem baseEuler_eq_one {A : Point P.count → Prop} (hA : P.IsBandDisc s A)
    (hs : P.IsCoorientation s) {c : Finset (Place P.count)} (hc : c ∈ P.bundleClasses)
    (hmemc : ∀ x, x ∈ c ↔ ∃ p, A p ∧ P.upperGap s p = x)
    (hpg : ∀ p, A p → P.IsParallelGap (P.upperGap s p))
    (hall : ∀ p, A p → ¬ P.IsInwardGap s (P.upperGap s p))
    (hout : ∀ p, A p → C.kind p.1 = .glued → ¬ A (P.gluePoint p) →
      ¬ P.IsParallelGap (P.glueGap (P.upperGap s p))) :
    P.baseEuler c = 1 := by
  classical
  have hclosed := isBundleClosed_of_mem_bundleClasses hc
  let gl : {p // A p} → {p // A p} := fun p =>
    if h : A (P.gluePoint p.1) then ⟨_, h⟩ else p
  let a : Perm {p // A p} := Function.Involutive.toPerm (fun p => ⟨P.arc p.1, (hA.arc _).2 p.2⟩)
    fun p => Subtype.ext (P.arc_arc _)
  let b : Perm {p // A p} := Function.Involutive.toPerm
    (fun p => ⟨P.flipPoint p.1, (hA.flip _).2 p.2⟩)
    fun p => Subtype.ext (P.flipPoint_flipPoint _)
  let g : Perm {p // A p} := Function.Involutive.toPerm gl fun p => by
    by_cases h : A (P.gluePoint p.1)
    · simp [gl, h, P.gluePoint_gluePoint, p.2]
    · simp [gl, h]
  have hgval : ∀ p, (g p).1 = if A (P.gluePoint p.1) then P.gluePoint p.1 else p.1 := fun p => by
    show (gl p).1 = _
    by_cases h : A (P.gluePoint p.1) <;> simp [gl, h]
  let e : {x // x ∈ c} ≃ {p // A p} := (Equiv.ofBijective
    (fun p : {p // A p} => (⟨P.upperGap s p.1, (hmemc _).2 ⟨p.1, p.2, rfl⟩⟩ : {x // x ∈ c}))
    ⟨fun p q h => Subtype.ext
        (eq_of_upperGap_eq (hall p.1 p.2) (congrArg Subtype.val h)).symm,
      fun x => let ⟨p, hp, h⟩ := (hmemc x.1).1 x.2; ⟨⟨p, hp⟩, Subtype.ext h⟩⟩).symm
  have he : ∀ (f₁ : Place P.count → Place P.count) (f₂ : Perm {p // A p})
      (hf₁ : ∀ x, x ∈ c ↔ f₁ x ∈ c),
      (∀ p : {p // A p}, f₁ (P.upperGap s p.1) = P.upperGap s (f₂ p).1) →
      ∀ x : {x // x ∈ c}, f₂ (e x) = e ⟨f₁ x.1, (hf₁ x.1).1 x.2⟩ := by
    intro f₁ f₂ hf₁ h x
    apply e.symm.injective
    rw [Equiv.symm_apply_apply]
    refine Subtype.ext ((h (e x)).symm.trans ?_)
    rw [show P.upperGap s (e x).1 = x.1 from congrArg Subtype.val (e.symm_apply_apply x)]
  have hea := he _ a hclosed.mem_mateIn_iff fun p => by
    rw [mateIn, if_pos (hpg p.1 p.2)]
    exact (upperGap_arc hs (hpg p.1 p.2).isStrip).symm
  have heb := he _ b hclosed.mem_flipGap_iff fun p => (upperGap_flipPoint hs p.1).symm
  have heg := he _ g hclosed.mem_glueIn_iff fun p => by
    rw [hgval]
    by_cases hk : C.kind p.1.1 = .glued
    · by_cases h : A (P.gluePoint p.1)
      · rw [if_pos h, upperGap_gluePoint hs hk, glueIn, if_pos ⟨hpg _ p.2,
          by rwa [fst_upperGap], by rw [← upperGap_gluePoint hs hk]; exact hpg _ h⟩]
      · rw [if_neg h, glueIn, if_neg fun h' => hout p.1 p.2 hk h h'.2.2]
    · rw [glueIn, if_neg fun h' => hk (by rw [← fst_upperGap p.1]; exact h'.2.1),
        P.gluePoint_eq_self hk, ite_self]
  rw [← hA.openEuler_eq, openEuler_eq_eulerChar hA.arc hA.flip
    a b g (fun _ => rfl) (fun _ => rfl) hgval, Pattern.baseEuler,
    card_quotient_comap_eq_numCircles hclosed.mem_flipGap_iff hclosed.mem_glueIn_iff e heb heg,
    card_quotient_comap_eq_numCircles hclosed.mem_mateIn_iff hclosed.mem_glueIn_iff e hea heg,
    card_quotient_comap_eq_numCircles hclosed.mem_flipGap_iff hclosed.mem_mateIn_iff e heb hea,
    Contraction.numCircles_comm b a]

/-- A component above a band disc has fewer than eight marked sides. -/
private theorem card_marks_lt {A : Point P.count → Prop} (hA : P.IsBandDisc s A)
    {c : Finset (Place P.count)} (hmemc : ∀ x, x ∈ c ↔ ∃ p, A p ∧ P.upperGap s p = x) :
    {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card < 8 := by
  classical
  let S : Finset (Point P.count) :=
    univ.filter fun p => A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true
  let I : Finset (Point P.count) :=
    univ.filter fun p => A p ∧ C.kind p.1 = .lake ∧ C.mark p.1 = true ∧ P.IsInner A p
  let R : Finset (Point P.count) :=
    univ.filter fun p => A p ∧ C.kind p.1 = .lake ∧ P.IsRim A p
  have h1 : {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true} ⊆ S.image (P.upperGap s) := by
    intro x hx
    obtain ⟨hxc, hk, hm⟩ := mem_filter.1 hx
    obtain ⟨p, hp, rfl⟩ := (hmemc x).1 hxc
    rw [fst_upperGap] at hk hm
    exact mem_image.2 ⟨p, mem_filter.2 ⟨mem_univ _, hp, hk, hm⟩, rfl⟩
  have h2 : S ⊆ I ∪ R := fun p hp => by
    obtain ⟨-, hp, hk, hm⟩ := mem_filter.1 hp
    rcases isInner_or_isRim (P := P) hp with h | h
    · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, hp, hk, hm, h⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, hp, hk, h⟩)
  have hI : P.innerMarks A = I.card / 2 := by
    rw [innerMarks, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hR : P.lakeEnds A = R.card := by
    rw [lakeEnds, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have h3 := (card_le_card h1).trans (card_image_le.trans ((card_le_card h2).trans
    (card_union_le I R)))
  have h4 := hA.crossings_le
  omega

/-- **A band disc on the rim of the bundle is the lower end of a leaf.** When its frontier gaps are
not inward, none of them lies between two parallel cells, and parallel sheets run above all of it,
the gaps above it make one component of the bundle, without inward gaps, whose base is a disc and
crosses fewer than four marks. -/
theorem IsBandDisc.exists_leaf {A : Point P.count → Prop} (hA : P.IsBandDisc s A)
    (hN : P.IsNormal) (hs : P.IsCoorientation s)
    (hcoh : ∀ p, P.IsFrontier A p → ¬ P.IsInwardGap s (P.upperGap s p))
    (hrim : ∀ p, P.IsFrontier A p → ¬ (P.IsParallelGap (P.upperGap s p) ∧
      P.IsParallelGap (P.upperGap s (P.gluePoint p))))
    (hpar : ∀ p, A p → P.HasParallelAbove s p) :
    ∃ c ∈ P.bundleClasses, (∀ x, x ∈ c ↔ ∃ p, A p ∧ P.upperGap s p = x) ∧
      (∀ x ∈ c, ¬ P.IsInwardGap s x) ∧ P.baseEuler c = 1 ∧
      {x ∈ c | C.kind x.1 = .lake ∧ C.mark x.1 = true}.card < 8 := by
  classical
  have hcurve : ∀ p q, P.SameCurve p q → (A p ↔ A q) := fun p q h =>
    Iff.of_eq (circleSetoid_le (r := Setoid.ker A) (fun x => propext (hA.arc x).symm)
      (fun x => propext (hA.flip x).symm) h)
  have hpg : ∀ p, A p → P.IsParallelGap (P.upperGap s p) := fun p hp =>
    hN.isParallelGap_upperGap hs fun q hq => hpar q ((hcurve p q hq).1 hp)
  have hmate : ∀ p, A p → P.upperGap s (P.arc p) = P.stripMate (P.upperGap s p) := fun p hp =>
    upperGap_arc hs (hpg p hp).isStrip
  have hout : ∀ p, A p → C.kind p.1 = .glued → ¬ A (P.gluePoint p) →
      ¬ P.IsParallelGap (P.glueGap (P.upperGap s p)) := fun p hp hk hn h =>
    hrim p ⟨hp, hn⟩ ⟨hpg p hp, by rwa [upperGap_gluePoint hs hk]⟩
  -- a coherent piece
  have hstep : ∀ p q, P.IsPieceStep A p q →
      (P.IsInwardGap s (P.upperGap s p) ↔ P.IsInwardGap s (P.upperGap s q)) := by
    rintro p q ⟨hp, hq, rfl | rfl | rfl⟩
    · rw [hmate p hp]
      exact ⟨fun h => h.stripMate hs (hpg p hp).isStrip, fun h => (hpg p hp).isStrip.stripMate.2 ▸
        h.stripMate hs (hpg p hp).isStrip.stripMate.1⟩
    · exact isInwardGap_upperGap_congr hs (circleSetoid_left _ _ p)
    · exact isInwardGap_upperGap_congr hs (circleSetoid_right _ _ p)
  obtain ⟨f, hf⟩ := hA.exists_frontier
  have hall : ∀ p, A p → ¬ P.IsInwardGap s (P.upperGap s p) := by
    intro p hp
    have h := hA.connected f p hf.1 hp
    suffices key : ∀ u v, Relation.EqvGen (P.IsPieceStep A) u v →
        (P.IsInwardGap s (P.upperGap s u) ↔ P.IsInwardGap s (P.upperGap s v)) from
      (key f p h).not.1 (hcoh f hf)
    intro u v huv
    induction huv with
    | rel u v huv => exact hstep u v huv
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  -- the component
  let c : Finset (Place P.count) := univ.filter fun y => P.bundleSetoid (P.upperGap s f) y
  have hc : c ∈ P.bundleClasses :=
    mem_image.2 ⟨_, mem_filter.2 ⟨mem_univ _, hpg f hf.1⟩, rfl⟩
  let T : Place P.count → Prop := fun x => ∃ p, A p ∧ P.upperGap s p = x
  have hT : ∀ x y, P.bundleSetoid x y → (T x ↔ T y) := by
    intro x y h
    induction h with
    | rel x y h =>
      obtain ⟨hx, hy, h⟩ := h
      have hflipT : ∀ z, T z → T (P.flipGap z) := fun z ⟨p, hp, e⟩ =>
        ⟨_, (hA.flip p).2 hp, by rw [upperGap_flipPoint hs, e]⟩
      have hmateT : ∀ z, T z → T (P.stripMate z) := fun z ⟨p, hp, e⟩ =>
        ⟨_, (hA.arc p).2 hp, by rw [hmate p hp, e]⟩
      have hglueT : ∀ z, C.kind z.1 = .glued → P.IsParallelGap (P.glueGap z) → T z →
          T (P.glueGap z) := by
        rintro z hk hz ⟨p, hp, rfl⟩
        rw [fst_upperGap] at hk
        refine ⟨P.gluePoint p, by_contra fun hn => hout p hp hk hn hz, ?_⟩
        rw [upperGap_gluePoint hs hk]
      rcases h with rfl | rfl | ⟨hk, rfl⟩
      · exact ⟨hflipT x, fun h => P.flipGap_flipGap x ▸ hflipT _ h⟩
      · exact ⟨hmateT x, fun h => hx.isStrip.stripMate.2 ▸ hmateT _ h⟩
      · refine ⟨hglueT x hk hy, fun h => P.glueGap_glueGap x ▸ hglueT _ ?_ ?_ h⟩
        · rwa [fst_glueGap, C.kind_glue]
        · rwa [P.glueGap_glueGap]
    | refl => exact Iff.rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  have hmemc : ∀ x, x ∈ c ↔ T x := by
    intro x
    simp only [c, mem_filter, mem_univ, true_and]
    refine ⟨fun h => (hT _ x h).1 ⟨f, hf.1, rfl⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    suffices key : ∀ u v, Relation.EqvGen (P.IsPieceStep A) u v →
        P.bundleSetoid (P.upperGap s u) (P.upperGap s v) from key f p (hA.connected f p hf.1 hp)
    intro u v huv
    induction huv with
    | rel u v huv =>
      obtain ⟨hu, hv, rfl | rfl | rfl⟩ := huv
      · exact .rel _ _ ⟨hpg u hu, hpg _ hv, .inr (.inl (hmate u hu))⟩
      · exact .rel _ _ ⟨hpg u hu, hpg _ hv, .inl (upperGap_flipPoint hs u)⟩
      · by_cases hk : C.kind u.1 = .glued
        · exact .rel _ _ ⟨hpg u hu, hpg _ hv,
            .inr (.inr ⟨(fst_upperGap u).symm ▸ hk, upperGap_gluePoint hs hk⟩)⟩
        · rw [P.gluePoint_eq_self hk]
    | refl => exact Setoid.refl' _ _
    | symm _ _ _ ih => exact Setoid.symm' _ ih
    | trans _ _ _ _ _ ih ih' => exact Setoid.trans' _ ih ih'
  exact ⟨c, hc, hmemc, fun x hx => by obtain ⟨p, hp, rfl⟩ := (hmemc x).1 hx; exact hall p hp,
    baseEuler_eq_one hA hs hc hmemc hpg hall hout, card_marks_lt hA hmemc⟩

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
