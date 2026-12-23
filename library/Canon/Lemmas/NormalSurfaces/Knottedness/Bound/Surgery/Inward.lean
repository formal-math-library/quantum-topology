/-
The surgery at a set of inward gaps of a two-sided surface.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.BandDisc.Marks
import Canon.Lemmas.NormalSurfaces.Knottedness.Bound.Surgery.Count
import Canon.Lemmas.NormalSurfaces.Knottedness.Completeness.FrontierRims

/-!
# The surgery at inward gaps

Let a set of inward gaps be closed round edges and across strips, and let each of its segments
reach a strip.  Removing the two sheets at each of its gaps, and gluing them to one another at its
strips, gives a two-sided pattern with the signed numbers of the surface.  Every component of it
has at least the Euler characteristic of the component of the folded surface that it lies in.

## Main definitions

* `PatternedComplex.Pattern.upperMate`: the neighbour across the upper gap.
* `PatternedComplex.Pattern.IsSurgeryGaps`: the sets of gaps.
* `PatternedComplex.Pattern.surgeryPair`, `surgeryGlue`: the pairs and the companion gluing.

## Main results

* `PatternedComplex.Pattern.IsSurgeryGaps.isPairRemoval`, `isFolding_surgery`: the surgery.
* `PatternedComplex.Pattern.IsSurgeryGaps.isCoorientation_surgery`: it is two-sided.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv StateCircles

variable {C : PatternedComplex}

/-- Along a chain of arcs and pairs of opposite signs the ends have opposite signs. -/
theorem IsPairRemoval.sign_otherEnd {count : Fin C.size → ℕ}
    {hc : ∀ d, count (C.flip d) = count d} {a c g : Perm (Point count)}
    (h : IsPairRemoval hc a c g) {s : Point count → Bool} (ha : ∀ x, s (a x) = !s x)
    (hs : ∀ x, c x ≠ x → s (c x) = !s x) (x : {x // c x = x}) :
    s (h.otherEnd x).1 = !s x.1 := by
  classical
  let F := Finset.univ.filter fun z => circleSetoid a c x.1 z
  have hall : ∑ z ∈ F, Pattern.sideSign (s z) = 0 := by
    refine Finset.sum_involution (fun z _ => a z) (fun z _ => ?_) (fun z _ _ => h.arc_ne z)
      (fun z hz => ?_) fun z _ => h.isArcSystem.arc_arc z
    · rw [ha]
      cases s z <;> simp [Pattern.sideSign]
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact Setoid.trans' _ hz (circleSetoid_left _ _ z)
  have hmoved : ∑ z ∈ F.filter (fun z => c z ≠ z), Pattern.sideSign (s z) = 0 := by
    refine Finset.sum_involution (fun z _ => c z) (fun z hz => ?_)
      (fun z hz _ => (Finset.mem_filter.1 hz).2) (fun z hz => ?_) fun z _ => h.pair_pair z
    · rw [hs _ (Finset.mem_filter.1 hz).2]
      cases s z <;> simp [Pattern.sideSign]
    · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
      exact ⟨Setoid.trans' _ hz.1 (circleSetoid_right _ _ z), fun e => hz.2 (c.injective e)⟩
  obtain ⟨hne, hxy⟩ := h.otherEnd_spec x
  have hkept : F.filter (fun z => ¬ c z ≠ z) = {x.1, (h.otherEnd x).1} := by
    ext z
    simp only [F, Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hz, hz'⟩ => (eq_or_ne z x.1).imp_right fun hzx => ?_, ?_⟩
    · exact (h.existsUnique_otherEnd x).unique ⟨hzx, hz', hz⟩
        ⟨fun e => hne (Subtype.ext e), (h.otherEnd x).2, hxy⟩
    · rintro (rfl | rfl)
      · exact ⟨Setoid.refl' _ _, x.2⟩
      · exact ⟨hxy, (h.otherEnd x).2⟩
  rw [← Finset.sum_filter_add_sum_filter_not F (fun z => c z ≠ z), hmoved, zero_add, hkept,
    Finset.sum_pair fun e => hne (Subtype.ext e.symm)] at hall
  revert hall
  cases s x.1 <;> cases s (h.otherEnd x).1 <;> simp [Pattern.sideSign]

namespace Pattern

variable (P : C.Pattern) (s : Point P.count → Bool)

/-- The neighbour across the upper gap, the point itself at the end of its dart. -/
def upperMate (p : Point P.count) : Point P.count :=
  if s p then (if h : p.2.1 + 1 < P.count p.1 then ⟨p.1, ⟨p.2.1 + 1, h⟩⟩ else p)
  else (if h : 0 < p.2.1 then ⟨p.1, ⟨p.2.1 - 1, by omega⟩⟩ else p)

/-- A set of inward gaps at which a surgery is made. -/
structure IsSurgeryGaps (K : Place P.count → Prop) : Prop where
  /-- The gaps are inward. -/
  inward : ∀ x, K x → P.IsInwardGap s x
  /-- The set holds with a gap the gap seen from the other end of the edge. -/
  flip : ∀ x, K x → K (P.flipGap x)
  /-- It holds with a gap the gap seen from the glued region. -/
  glue : ∀ x, K x → C.kind x.1 = .glued → K (P.glueGap x)
  /-- It holds with a strip the strip across. -/
  strip : ∀ x, K x → P.IsStrip x → K (P.stripMate x)
  /-- Each of its segments reaches a strip. -/
  reaches_strip : ∀ x, K x → ∃ y, P.gapSetoid x y ∧ P.IsStrip y

variable {P s}

/-- The two neighbours of an inward gap are the points that have it on their upper sides. -/
theorem IsInwardGap.eq_or_eq {x : Place P.count} (h : P.IsInwardGap s x) :
    ∃ p q : Point P.count, p.place = x ∧ P.gapBefore q = x ∧ s p = true ∧ s q = false ∧
      P.upperGap s p = x ∧ P.upperGap s q = x ∧ ∀ r, P.upperGap s r = x → r = p ∨ r = q := by
  obtain ⟨p, q, hp, hq, h1, h2⟩ := h
  refine ⟨p, q, hp, hq, h1, h2, (upperGap_of_up h1).trans hp, (upperGap_of_down h2).trans hq,
    fun r hr => ?_⟩
  cases h3 : s r
  · rw [upperGap_of_down h3] at hr
    exact Or.inr (eq_of_gapBefore_eq (hr.trans hq.symm))
  · rw [upperGap_of_up h3] at hr
    exact Or.inl (Pattern.place_injective (hr.trans hp.symm))

/-- Across an inward gap the mate has the other sign and the same upper gap. -/
theorem upperMate_spec {p : Point P.count} (h : P.IsInwardGap s (P.upperGap s p)) :
    P.upperGap s (P.upperMate s p) = P.upperGap s p ∧ s (P.upperMate s p) = !s p ∧
      P.upperMate s p ≠ p ∧ (P.upperMate s p).1 = p.1 ∧
      ((P.upperMate s p).2.1 = p.2.1 + 1 ∨ p.2.1 = (P.upperMate s p).2.1 + 1) ∧
      ∀ r, P.upperGap s r = P.upperGap s p → r ≠ p → r = P.upperMate s p := by
  obtain ⟨u, v, hu, hv, hsu, hsv, hgu, hgv, huniq⟩ := h.eq_or_eq
  have e1 : v.1 = u.1 ∧ v.2.1 = u.2.1 + 1 := by
    obtain ⟨a, b⟩ := (P.gapBefore_eq_iff).1 (hv.trans hu.symm)
    exact ⟨a, by simpa [Point.place] using b⟩
  have hne : v ≠ u := fun e => by rw [e, hsu] at hsv; exact Bool.noConfusion hsv
  rcases huniq p rfl with hpu | hpv
  · have hm : P.upperMate s p = v := by
      rw [hpu, upperMate, if_pos hsu, dif_pos (by
        have := v.2.2
        have hc : P.count v.1 = P.count u.1 := congrArg P.count e1.1
        omega)]
      exact Point.ext_val e1.1.symm e1.2.symm
    rw [hm, hpu]
    refine ⟨hgv.trans hgu.symm |>.trans (by rw [← hpu]), by rw [hsv, hsu]; rfl, hne, e1.1,
      Or.inl e1.2, fun r hr hrp => ?_⟩
    exact (huniq r (hr.trans (by rw [hgu]))).resolve_left hrp
  · have hm : P.upperMate s p = u := by
      rw [hpv, upperMate, if_neg (by simp [hsv]), dif_pos (by omega)]
      refine Point.ext_val e1.1 ?_
      show v.2.1 - 1 = u.2.1
      omega
    rw [hm, hpv]
    refine ⟨hgu.trans hgv.symm |>.trans (by rw [← hpv]), by rw [hsv, hsu]; rfl, hne.symm,
      e1.1.symm, Or.inr e1.2, fun r hr hrp => ?_⟩
    exact (huniq r (hr.trans (by rw [hgv]))).resolve_right hrp

/-- The mate of the mate is the point. -/
theorem upperMate_upperMate {p : Point P.count} (h : P.IsInwardGap s (P.upperGap s p)) :
    P.upperMate s (P.upperMate s p) = p := by
  obtain ⟨h1, -, h3, -, -, -⟩ := upperMate_spec h
  exact ((upperMate_spec (h1 ▸ h)).2.2.2.2.2 p h1.symm (Ne.symm h3)).symm

variable {K : Place P.count → Prop} (h : P.IsSurgeryGaps s K) (hs : P.IsCoorientation s)

/-- The kind of a point is that of its upper gap. -/
theorem kind_upperGap (p : Point P.count) : C.kind (P.upperGap s p).1 = C.kind p.1 := by
  cases hp : s p
  · rw [upperGap_of_down hp]; rfl
  · rw [upperGap_of_up hp]; rfl

open Classical in
/-- The pairs of a surgery: the two sheets at each gap of the set. -/
noncomputable def surgeryPair : Perm (Point P.count) :=
  let f : Point P.count → Point P.count := fun p =>
    if K (P.upperGap s p) then P.upperMate s p else p
  have hf : Function.Involutive f := fun p => by
    by_cases hp : K (P.upperGap s p)
    · have hi := h.inward _ hp
      have hp' : K (P.upperGap s (P.upperMate s p)) := by rwa [(upperMate_spec hi).1]
      simp only [f, if_pos hp, if_pos hp', upperMate_upperMate hi]
    · simp only [f, if_neg hp]
  hf.toPerm f

open Classical in
/-- The gluing of the companion: to the mate at the strips of the set. -/
noncomputable def surgeryGlue : Perm (Point P.count) :=
  let f : Point P.count → Point P.count := fun p =>
    if K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p) then P.upperMate s p else P.gluePoint p
  have hf : Function.Involutive f := fun p => by
    by_cases hp : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
    · have hi := h.inward _ hp.1
      have hp' : K (P.upperGap s (P.upperMate s p)) ∧
          P.IsStrip (P.upperGap s (P.upperMate s p)) := by rwa [(upperMate_spec hi).1]
      simp only [f, if_pos hp, if_pos hp', upperMate_upperMate hi]
    · have hp' : ¬ (K (P.upperGap s (P.gluePoint p)) ∧
          P.IsStrip (P.upperGap s (P.gluePoint p))) := by
        by_cases hk : C.kind p.1 = .glued
        · rw [upperGap_gluePoint hs hk]
          rintro ⟨h1, h2⟩
          have hk' : C.kind (P.glueGap (P.upperGap s p)).1 = .glued := by
            rw [fst_glueGap, C.kind_glue, kind_upperGap, hk]
          have h3 := h.glue _ h1 hk'
          have h4 := h2.glueGap hk'
          rw [glueGap_glueGap] at h3 h4
          exact hp ⟨h3, h4⟩
        · rwa [P.gluePoint_eq_self hk]
      simp only [f, if_neg hp, if_neg hp', P.gluePoint_gluePoint]
  hf.toPerm f

/-- The pair of a sheet at a gap of the set. -/
theorem surgeryPair_of_mem {p : Point P.count} (hp : K (P.upperGap s p)) :
    surgeryPair h p = P.upperMate s p :=
  if_pos hp

/-- Off the set nothing is paired. -/
theorem surgeryPair_of_notMem {p : Point P.count} (hp : ¬ K (P.upperGap s p)) :
    surgeryPair h p = p :=
  if_neg hp

/-- The points left in place are those off the set. -/
theorem surgeryPair_eq_self_iff (p : Point P.count) :
    surgeryPair h p = p ↔ ¬ K (P.upperGap s p) :=
  ⟨fun e hp => (upperMate_spec (h.inward _ hp)).2.2.1 ((surgeryPair_of_mem h hp).symm.trans e),
    surgeryPair_of_notMem h⟩

/-- At a strip of the set the companion glues to the mate. -/
theorem surgeryGlue_of_fold {p : Point P.count} (hp : K (P.upperGap s p))
    (hst : P.IsStrip (P.upperGap s p)) : surgeryGlue h hs p = P.upperMate s p :=
  if_pos ⟨hp, hst⟩

/-- Elsewhere it glues as the surface. -/
theorem surgeryGlue_of_not {p : Point P.count}
    (hp : ¬ (K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p))) :
    surgeryGlue h hs p = P.gluePoint p :=
  if_neg hp

/-- The folds are the sheets at the strips of the set. -/
theorem surgeryGlue_eq_pair_iff {p : Point P.count} (hp : surgeryPair h p ≠ p) :
    surgeryGlue h hs p = surgeryPair h p ↔ P.IsStrip (P.upperGap s p) := by
  have hK : K (P.upperGap s p) := not_not.1 fun e => hp (surgeryPair_of_notMem h e)
  refine ⟨fun e => by_contra fun hst => ?_, fun hst => ?_⟩
  · rw [surgeryGlue_of_not h hs fun e' => hst e'.2, surgeryPair_of_mem h hK] at e
    obtain ⟨-, h2, h3, h4, -, -⟩ := upperMate_spec (h.inward _ hK)
    by_cases hk : C.kind p.1 = .glued
    · exact (C.glue_ne_iff p.1).2 hk (by rw [← fst_gluePoint, e, h4])
    · exact h3 (e.symm.trans (P.gluePoint_eq_self hk))
  · rw [surgeryGlue_of_fold h hs hK hst, surgeryPair_of_mem h hK]

namespace IsSurgeryGaps

include h hs

/-- Arcs keep the strips of the set. -/
theorem fold_arc {p : Point P.count} (hp : K (P.upperGap s p))
    (hst : P.IsStrip (P.upperGap s p)) :
    K (P.upperGap s (P.arc p)) ∧ P.IsStrip (P.upperGap s (P.arc p)) ∧
      P.upperMate s (P.arc p) = P.arc (P.upperMate s p) := by
  have hi := h.inward _ hp
  have hu := upperGap_arc hs hst
  have hK : K (P.upperGap s (P.arc p)) := hu ▸ h.strip _ hp hst
  refine ⟨hK, hu ▸ hst.stripMate.1, ?_⟩
  obtain ⟨h1, -, h3, -, -, -⟩ := upperMate_spec hi
  have hu' : P.upperGap s (P.arc (P.upperMate s p)) = P.upperGap s (P.arc p) := by
    rw [upperGap_arc hs (h1 ▸ hst), h1, hu]
  exact ((upperMate_spec (h.inward _ hK)).2.2.2.2.2 _ hu'
    fun e => h3 (P.arc.injective e)).symm

/-- The gaps of the set are carried to gaps of the set by the gluing of the surface. -/
theorem mem_gluePoint_iff (p : Point P.count) :
    K (P.upperGap s (P.gluePoint p)) ↔ K (P.upperGap s p) := by
  by_cases hk : C.kind p.1 = .glued
  · rw [upperGap_gluePoint hs hk]
    refine ⟨fun h1 => ?_, fun h1 => h.glue _ h1 (by rw [kind_upperGap, hk])⟩
    have := h.glue _ h1 (by rw [fst_glueGap, C.kind_glue, kind_upperGap, hk])
    rwa [glueGap_glueGap] at this
  · rw [P.gluePoint_eq_self hk]

/-- The gaps of the set are carried to gaps of the set by the flips. -/
theorem mem_flipPoint_iff (p : Point P.count) :
    K (P.upperGap s (P.flipPoint p)) ↔ K (P.upperGap s p) := by
  rw [upperGap_flipPoint hs]
  refine ⟨fun h1 => ?_, h.flip _⟩
  have := h.flip _ h1
  rwa [flipGap_flipGap] at this

/-- **The surgery removes pairs.** -/
theorem isPairRemoval (hA : IsArcSystem P.arc) :
    IsPairRemoval P.count_flip P.arc (surgeryPair h) (surgeryGlue h hs) where
  count_eq_zero_of_cap := P.count_eq_zero_of_cap
  isArcSystem := hA
  pair_pair p := (surgeryPair h).symm_apply_apply p
  fst_pair p := by
    by_cases hp : K (P.upperGap s p)
    · rw [surgeryPair_of_mem h hp]
      exact (upperMate_spec (h.inward _ hp)).2.2.2.1
    · rw [surgeryPair_of_notMem h hp]
  adjacent p hne := by
    have hp : K (P.upperGap s p) := not_not.1 fun e => hne (surgeryPair_of_notMem h e)
    rw [surgeryPair_of_mem h hp]
    exact (upperMate_spec (h.inward _ hp)).2.2.2.2.1
  pair_flip p := by
    show surgeryPair h (P.flipPoint p) = P.flipPoint (surgeryPair h p)
    by_cases hp : K (P.upperGap s p)
    · have hp' := (h.mem_flipPoint_iff hs p).2 hp
      obtain ⟨h1, -, h3, -, -, -⟩ := upperMate_spec (h.inward _ hp)
      rw [surgeryPair_of_mem h hp, surgeryPair_of_mem h hp']
      refine ((upperMate_spec (h.inward _ hp')).2.2.2.2.2 _ ?_
        fun e => h3 (P.flipPoint.injective e)).symm
      rw [upperGap_flipPoint hs, upperGap_flipPoint hs, h1]
    · rw [surgeryPair_of_notMem h hp,
        surgeryPair_of_notMem h (mt (h.mem_flipPoint_iff hs p).1 hp)]
  glue_glue p := (surgeryGlue h hs).symm_apply_apply p
  arc_glue p := by
    by_cases hp : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
    · obtain ⟨h1, h2, h3⟩ := h.fold_arc hs hp.1 hp.2
      rw [surgeryGlue_of_fold h hs hp.1 hp.2, surgeryGlue_of_fold h hs h1 h2, h3]
    · have hp' : ¬ (K (P.upperGap s (P.arc p)) ∧ P.IsStrip (P.upperGap s (P.arc p))) := fun e => by
        obtain ⟨h1, h2, -⟩ := h.fold_arc hs e.1 e.2
        rw [P.arc_arc] at h1 h2
        exact hp ⟨h1, h2⟩
      rw [surgeryGlue_of_not h hs hp, surgeryGlue_of_not h hs hp', P.arc_gluePoint]
  pair_glue p := by
    by_cases hp : K (P.upperGap s p)
    · obtain ⟨h1, -, h3, -, -, -⟩ := upperMate_spec (h.inward _ hp)
      have hm : K (P.upperGap s (P.upperMate s p)) := h1.symm ▸ hp
      by_cases hst : P.IsStrip (P.upperGap s p)
      · have hstm : P.IsStrip (P.upperGap s (P.upperMate s p)) := h1.symm ▸ hst
        rw [surgeryGlue_of_fold h hs hp hst, surgeryPair_of_mem h hp,
          surgeryPair_of_mem h hm, surgeryGlue_of_fold h hs hm hstm]
      · rw [surgeryGlue_of_not h hs fun e => hst e.2, surgeryPair_of_mem h hp,
          surgeryGlue_of_not h hs fun e => hst (h1 ▸ e.2)]
        have hp' := (h.mem_gluePoint_iff hs p).2 hp
        rw [surgeryPair_of_mem h hp']
        refine ((upperMate_spec (h.inward _ hp')).2.2.2.2.2 _ ?_
          fun e => h3 (P.gluePoint.injective e)).symm
        by_cases hk : C.kind p.1 = .glued
        · rw [upperGap_gluePoint hs hk, upperGap_gluePoint hs (by
            rwa [(upperMate_spec (h.inward _ hp)).2.2.2.1]), h1]
        · rw [P.gluePoint_eq_self hk, P.gluePoint_eq_self (by
            rwa [(upperMate_spec (h.inward _ hp)).2.2.2.1]), h1]
    · rw [surgeryPair_of_notMem h hp, surgeryGlue_of_not h hs fun e => hp e.1,
        surgeryPair_of_notMem h (mt (h.mem_gluePoint_iff hs p).1 hp)]
  fst_glue p := by
    by_cases hp : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
    · have hne : surgeryPair h p ≠ p := fun e => (surgeryPair_eq_self_iff h p).1 e hp.1
      exact Or.inl ⟨hne, (surgeryGlue_eq_pair_iff h hs hne).2 hp.2⟩
    · exact Or.inr (by rw [surgeryGlue_of_not h hs hp, fst_gluePoint])
  glue_eq_self p hk := by
    by_cases hp : K (P.upperGap s p) ∧ P.IsStrip (P.upperGap s p)
    · have hne : surgeryPair h p ≠ p := fun e => (surgeryPair_eq_self_iff h p).1 e hp.1
      exact Or.inl ⟨hne, (surgeryGlue_eq_pair_iff h hs hne).2 hp.2⟩
    · exact Or.inr (by rw [surgeryGlue_of_not h hs hp, P.gluePoint_eq_self hk])
  antitone p q hp hq hk he hlt := by
    rw [surgeryGlue_of_not h hs fun e => (surgeryPair_eq_self_iff h p).1 hp e.1,
      surgeryGlue_of_not h hs fun e => (surgeryPair_eq_self_iff h q).1 hq e.1,
      P.val_gluePoint hk, P.val_gluePoint (by rwa [← he])]
    have := q.2.2
    have : P.count q.1 = P.count p.1 := congrArg P.count he.symm
    omega

/-- Every sheet at the set reaches a strip round its edge. -/
theorem exists_fold (p : Point P.count) (hp : surgeryPair h p ≠ p) :
    ∃ y, circleSetoid P.flipPoint (surgeryGlue h hs) p y ∧
      surgeryGlue h hs y = surgeryPair h y := by
  let Good : Place P.count → Prop := fun x => ∀ r, P.upperGap s r = x → K x →
    ∃ y, circleSetoid P.flipPoint (surgeryGlue h hs) r y ∧
      surgeryGlue h hs y = surgeryPair h y
  have hflip : ∀ x, Good x → Good (P.flipGap x) := fun x hx r hr hK => by
    have hr' : P.upperGap s (P.flipPoint r) = x := by
      rw [upperGap_flipPoint hs, hr, flipGap_flipGap]
    obtain ⟨y, hy, hy'⟩ := hx _ hr' (by have := h.flip _ hK; rwa [flipGap_flipGap] at this)
    exact ⟨y, Setoid.trans' _ (circleSetoid_left _ _ r) hy, hy'⟩
  have hglue : ∀ x, C.kind x.1 = .glued → Good x → Good (P.glueGap x) := fun x hk hx r hr hK => by
    by_cases hst : P.IsStrip (P.upperGap s r)
    · refine ⟨r, Setoid.refl' _ r, ?_⟩
      rw [surgeryGlue_of_fold h hs (hr ▸ hK) hst, surgeryPair_of_mem h (hr ▸ hK)]
    · have hkr : C.kind r.1 = .glued := by rw [← kind_upperGap (s := s), hr, fst_glueGap,
        C.kind_glue, hk]
      have hr' : P.upperGap s (P.gluePoint r) = x := by
        rw [upperGap_gluePoint hs hkr, hr, glueGap_glueGap]
      obtain ⟨y, hy, hy'⟩ := hx _ hr'
        (by rw [← hr']; exact (h.mem_gluePoint_iff hs r).2 (hr ▸ hK))
      refine ⟨y, Setoid.trans' _ ?_ hy, hy'⟩
      have := circleSetoid_right P.flipPoint (surgeryGlue h hs) r
      rwa [surgeryGlue_of_not h hs fun e => hst e.2] at this
  have key : P.gapSetoid ≤ Setoid.ker Good := Setoid.eqvGen_le fun x y hxy => by
    rcases hxy with rfl | ⟨hk, rfl⟩
    · exact propext ⟨hflip x, fun hy => P.flipGap_flipGap x ▸ hflip _ hy⟩
    · have hk' : C.kind x.1 = .glued := (C.glue_ne_iff _).1 hk
      exact propext ⟨hglue x hk', fun hy =>
        P.glueGap_glueGap x ▸ hglue _ (by rw [fst_glueGap, C.kind_glue, hk']) hy⟩
  have hK : K (P.upperGap s p) := not_not.1 fun e => hp (surgeryPair_of_notMem h e)
  obtain ⟨x, hx, hst⟩ := h.reaches_strip _ hK
  have hg : Good (P.upperGap s p) := cast (key hx).symm fun r hr hKx => ⟨r, Setoid.refl' _ r, by
    rw [surgeryGlue_of_fold h hs (hr ▸ hKx) (hr ▸ hst), surgeryPair_of_mem h (hr ▸ hKx)]⟩
  exact hg p rfl hK

/-- **The folded surface of the surgery.** -/
theorem isFolding_surgery (hA : IsArcSystem P.arc) :
    IsFolding P.arc P.flipPoint (surgeryPair h) (surgeryGlue h hs) :=
  (h.isPairRemoval hs hA).isFolding (h.exists_fold hs)

omit hs in
/-- Paired sheets have opposite signs. -/
theorem sign_pair (p : Point P.count) (hp : surgeryPair h p ≠ p) :
    s (surgeryPair h p) = !s p := by
  have hK : K (P.upperGap s p) := not_not.1 fun e => hp (surgeryPair_of_notMem h e)
  rw [surgeryPair_of_mem h hK]
  exact (upperMate_spec (h.inward _ hK)).2.1

/-- **The pattern after the surgery is two-sided.** -/
theorem isCoorientation_surgery (hA : IsArcSystem P.arc) :
    (h.isPairRemoval hs hA).pattern.IsCoorientation
      (s ∘ oldPoint fun p => surgeryPair h p = p) where
  flip q := (congrArg s ((h.isPairRemoval hs hA).oldPoint_flipPoint q)).trans (hs.flip _)
  arc q := (congrArg s ((h.isPairRemoval hs hA).oldPoint_arc q)).trans
    ((h.isPairRemoval hs hA).sign_otherEnd hs.arc h.sign_pair
      (partEquiv (fun p => surgeryPair h p = p) q))
  glue q hq := by
    refine (congrArg s ((h.isPairRemoval hs hA).oldPoint_gluePoint q)).trans ?_
    rw [surgeryGlue_of_not h hs fun e =>
      (surgeryPair_eq_self_iff h _).1 (keep_oldPoint (fun p => surgeryPair h p = p) q) e.1]
    exact hs.glue _ hq

/-- **The surgery keeps the signed numbers.** -/
theorem signedCount_surgery (hA : IsArcSystem P.arc) :
    (h.isPairRemoval hs hA).pattern.signedCount (s ∘ oldPoint fun p => surgeryPair h p = p) =
      P.signedCount s :=
  funext ((h.isPairRemoval hs hA).signedCount_pattern s h.sign_pair)

end IsSurgeryGaps

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
