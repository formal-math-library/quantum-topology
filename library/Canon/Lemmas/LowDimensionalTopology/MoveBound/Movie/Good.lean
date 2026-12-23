/-
Every disc movie has a point at which it can be simplified.
-/
import Canon.Lemmas.LowDimensionalTopology.MoveBound.Movie.Surface
import Canon.Lemmas.NormalSurfaces.Knottedness.CutSphere

/-!
# A point at which a disc can be simplified

All chords between two vertices of the link that lie between two saddles are cut at once, and two
such chords at each interior point of degree at most three that has two.  The Euler characteristics
of the parts show that some part is a disc with at most three points on the cuts, so it has a point
of positive weight off the cuts.  It gives one of the four simplifications of the end game.

## Main results

* `LowDimensionalTopology.Movie.IsDisc.exists_good`.
-/

open Finset Function Equiv StateCircles FlagSurface NormalSurfaces.Knottedness
open NormalSurfaces.FlagMove

noncomputable section

namespace LowDimensionalTopology.Movie

variable {M T : ℕ} [NeZero T] {m : Movie M T}

/-- The saddles after which an interior point has a chord to a vertex of the link. -/
def linkSteps (m : Movie M T) (p : Fin M) : Finset (ZMod T) :=
  (m.saddleSteps p).filter fun t => m.mate (t + 1) p ∈ m.linkPts

/-- The flag after the saddle at which the chord of a flag starts. -/
def topFlag (x : m.Flag) : m.Flag := if x.1.2.2 then x else m.changePolygon x

/-- The chord of a flag joins two vertices and lies between two saddles. -/
def IsLinkCut (x : m.Flag) : Prop :=
  x.1.2.1 ∈ m.linkPts ∧ (m.changeEnd x).1.2.1 ∈ m.linkPts ∧ m.changePolygon x ≠ x

/-- The chord of a flag starts at one of the chosen saddles of its point. -/
def IsCentreCut (C : Fin M → Finset (ZMod T)) (x : m.Flag) : Prop :=
  x.1.2.1 ∈ m.interior ∧ (topFlag x).1.1 ∈ C x.1.2.1

/-- The flags along the cuts. -/
def IsCut (C : Fin M → Finset (ZMod T)) (x : m.Flag) : Prop :=
  IsLinkCut x ∨ IsCentreCut C x ∨ IsCentreCut C (m.changeEnd x)

/-- The point of the flag after the start is the point. -/
theorem topFlag_point (x : m.Flag) : (topFlag x).1.2.1 = x.1.2.1 := by
  rw [topFlag]
  split
  · rfl
  · exact changePolygon_point x

/-- Both flags of a chord at a point have the same flag after the start. -/
theorem topFlag_changePolygon (x : m.Flag) : topFlag (m.changePolygon x) = topFlag x := by
  rcases changePolygon_bool x with e | e
  · rw [e]
  · cases hb : x.1.2.2 <;> simp [topFlag, e, hb]

/-- The other end of the chord after its start. -/
theorem changeEnd_topFlag_point (x : m.Flag) :
    (m.changeEnd (topFlag x)).1.2.1 = (m.changeEnd x).1.2.1 := by
  rw [topFlag]
  split
  · rfl
  · rw [m.isBorderedSurface.comm, changePolygon_point]

variable {C : Fin M → Finset (ZMod T)}

/-- The other end of a cut at a centre is a vertex of the link. -/
theorem IsCentreCut.end_mem (hC : ∀ p, C p ⊆ linkSteps m p) {x : m.Flag}
    (h : IsCentreCut C x) : (m.changeEnd x).1.2.1 ∈ m.linkPts := by
  have ht := (mem_filter.1 (hC _ h.2)).2
  have hb : (topFlag x).1.2.2 = true := by
    rw [topFlag]
    split
    · assumption
    · rename_i hb
      rcases changePolygon_bool x with e | e
      · exact absurd e (changePolygon_ne_self h.1)
      · simpa [e] using hb
  rw [← changeEnd_topFlag_point x, changeEnd_val]
  simpa [pageOf, hb, topFlag_point] using ht

/-- The two kinds of centre cuts are apart. -/
theorem IsCentreCut.not_changeEnd (hC : ∀ p, C p ⊆ linkSteps m p) {x : m.Flag}
    (h : IsCentreCut C x) : ¬ IsCentreCut C (m.changeEnd x) :=
  fun h' => notMem_interior_iff.2 (h.end_mem hC) h'.1

/-- A cut is in the interior of the surface. -/
theorem IsCut.changePolygon_ne {x : m.Flag} (h : IsCut C x) : m.changePolygon x ≠ x := by
  rcases h with h | h | h
  · exact h.2.2
  · exact changePolygon_ne_self h.1
  · exact fun e => changePolygon_ne_self h.1 (m.isBorderedSurface.fixed_apply₀ e)

/-- The cuts are whole chords at each point. -/
theorem isCut_changePolygon_iff (x : m.Flag) : IsCut C (m.changePolygon x) ↔ IsCut C x := by
  have key : ∀ y : m.Flag, IsCut C y → IsCut C (m.changePolygon y) := fun y h => by
    rcases h with h | h | h
    · exact .inl ⟨by rw [changePolygon_point]; exact h.1,
        by rw [m.isBorderedSurface.comm, changePolygon_point]; exact h.2.1,
        fun e => h.2.2 (m.changePolygon.injective e)⟩
    · exact .inr (.inl ⟨by rw [changePolygon_point]; exact h.1,
        by rw [topFlag_changePolygon, changePolygon_point]; exact h.2⟩)
    · exact .inr (.inr ⟨by rw [m.isBorderedSurface.comm, changePolygon_point]; exact h.1,
        by rw [m.isBorderedSurface.comm, topFlag_changePolygon, changePolygon_point]; exact h.2⟩)
  exact ⟨fun h => by simpa using key _ h, key x⟩

/-- The cuts are whole chords at each time. -/
theorem isCut_changeEnd_iff (x : m.Flag) : IsCut C (m.changeEnd x) ↔ IsCut C x := by
  have key : ∀ y : m.Flag, IsCut C y → IsCut C (m.changeEnd y) := fun y h => by
    rcases h with h | h | h
    · exact .inl ⟨h.2.1, by rw [changeEnd_changeEnd]; exact h.1,
        fun e => h.2.2 (by simpa using m.isBorderedSurface.fixed_apply₀ e)⟩
    · exact .inr (.inr (by rwa [changeEnd_changeEnd]))
    · exact .inr (.inl h)
  exact ⟨fun h => by simpa using key _ h, key x⟩

open scoped Classical in
/-- The change of the polygon after the cuts. -/
def cutPolygon (m : Movie M T) (C : Fin M → Finset (ZMod T)) : Perm m.Flag :=
  Involutive.toPerm (fun x => if IsCut C x then x else m.changePolygon x) fun x => by
    by_cases h : IsCut C x
    · simp [h]
    · simp [h, isCut_changePolygon_iff]

open scoped Classical in
/-- The change of the polygon after the cuts, evaluated. -/
theorem cutPolygon_apply (x : m.Flag) :
    cutPolygon m C x = if IsCut C x then x else m.changePolygon x := rfl

/-- Cutting leaves a surface with boundary. -/
theorem isBorderedSurface_cut :
    IsBorderedSurface m.changeEnd m.changeSide (cutPolygon m C) where
  invol₀ := m.isBorderedSurface.invol₀
  invol₁ := m.isBorderedSurface.invol₁
  invol₂ x := Involutive.toPerm_involutive _ x
  ne₀ := m.isBorderedSurface.ne₀
  ne₁ := m.isBorderedSurface.ne₁
  comm x := by
    rw [cutPolygon_apply, cutPolygon_apply]
    by_cases h : IsCut C x
    · rw [if_pos h, if_pos ((isCut_changeEnd_iff x).2 h)]
    · rw [if_neg h, if_neg (mt (isCut_changeEnd_iff x).1 h)]
      exact m.isBorderedSurface.comm x
  ne₀₂ x := by
    rw [cutPolygon_apply]
    split
    · exact m.isBorderedSurface.ne₀ x
    · exact m.isBorderedSurface.ne₀₂ x

/-- The boundary after the cuts. -/
theorem cutPolygon_eq_self_iff (x : m.Flag) :
    cutPolygon m C x = x ↔ IsCut C x ∨ m.changePolygon x = x := by
  rw [cutPolygon_apply]
  split <;> simp_all

/-- Off the cuts a point of the cut surface is a point of the movie. -/
theorem circleSetoid_cut_iff_of_forall {x y : m.Flag}
    (h : ∀ z, circleSetoid m.changeSide (cutPolygon m C) x z → ¬ IsCut C z) :
    circleSetoid m.changeSide (cutPolygon m C) x y ↔ x.1.2.1 = y.1.2.1 := by
  set R := circleSetoid m.changeSide (cutPolygon m C)
  have hle : ∀ u v, circleSetoid m.changeSide m.changePolygon u v → (R x u ↔ R x v) := by
    intro u v e
    refine iff_of_eq (circleSetoid_le (α := m.changeSide) (τ := m.changePolygon)
      (r := Setoid.ker fun z => R x z) (fun z => propext ?_) (fun z => propext ?_) e)
    · exact ⟨fun g => Setoid.trans' _ g (circleSetoid_left _ _ z), fun g => Setoid.trans' _ g
        (Setoid.symm' _ (circleSetoid_left _ _ z))⟩
    · have hstep : ∀ w, R x w → R x (m.changePolygon w) := fun w g => by
        have e' := circleSetoid_right m.changeSide (cutPolygon m C) w
        rw [cutPolygon_apply, if_neg (h w g)] at e'
        exact Setoid.trans' _ g e'
      exact ⟨hstep z, fun g => changePolygon_changePolygon z ▸ hstep _ g⟩
  refine ⟨fun e => circleSetoid_le (α := m.changeSide) (τ := cutPolygon m C)
    (r := Setoid.ker fun z : m.Flag => z.1.2.1) (fun _ => rfl) (fun z => ?_) e,
    fun e => (hle x y (circleSetoid_point_iff.2 e)).1 (Setoid.refl' _ _)⟩
  show z.1.2.1 = (cutPolygon m C z).1.2.1
  rw [cutPolygon_apply]
  split
  · rfl
  · exact (changePolygon_point z).symm

/-- A cut has the point of the flag. -/
theorem cutPolygon_point (x : m.Flag) : (cutPolygon m C x).1.2.1 = x.1.2.1 := by
  rw [cutPolygon_apply]
  split
  · rfl
  · exact changePolygon_point x

/-- Joined flags of one point of the cut surface have the same point. -/
theorem point_eq_of_cut {x y : m.Flag} (e : circleSetoid m.changeSide (cutPolygon m C) x y) :
    x.1.2.1 = y.1.2.1 :=
  circleSetoid_le (α := m.changeSide) (τ := cutPolygon m C)
    (r := Setoid.ker fun z : m.Flag => z.1.2.1) (fun _ => rfl)
    (fun z => (cutPolygon_point z).symm) e

open scoped Classical in
/-- A centre has four flags along its cuts. -/
theorem card_isCentreCut_point {p : Fin M} (hp : p ∈ m.interior) (hC : C p ⊆ linkSteps m p) :
    Nat.card {x : m.Flag // x.1.2.1 = p ∧ IsCentreCut C x} = 2 * (C p).card := by
  have htop : ∀ y : m.Flag, y.1.2.1 = p → (topFlag y).1.2.2 = true := fun y hy => by
    rcases changePolygon_bool y with e | e
    · exact absurd e (changePolygon_ne_self (hy ▸ hp))
    · cases hb : y.1.2.2 <;> simp [topFlag, hb, e]
  have hmk : ∀ t ∈ C p, m.IsSaddleAt t ∧ p ∈ m.changedAt t := fun t ht =>
    mem_saddleSteps.1 (mem_filter.1 (hC ht)).1
  let f : {x : m.Flag // x.1.2.1 = p ∧ IsCentreCut C x} → {t // t ∈ C p} × Bool := fun y =>
    (⟨(topFlag y.1).1.1, by simpa [y.2.1] using y.2.2.2⟩, y.1.1.2.2)
  rw [Nat.card_eq_of_bijective f ⟨fun y z e => ?_, fun z => ?_⟩, Nat.card_prod,
    Nat.card_eq_finsetCard, Nat.card_eq_fintype_card, Fintype.card_bool, mul_comm]
  · simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at e
    have hw : topFlag y.1 = topFlag z.1 := Subtype.ext (Prod.ext e.1 (Prod.ext
      (by rw [topFlag_point, topFlag_point, y.2.1, z.2.1])
      (by rw [htop _ y.2.1, htop _ z.2.1])))
    refine Subtype.ext ?_
    cases hb : y.1.1.2.2
    · simpa [topFlag, hb, ← e.2] using hw
    · simpa [topFlag, hb, ← e.2] using hw
  · obtain ⟨⟨t, ht⟩, b⟩ := z
    let y₁ : m.Flag := ⟨(t, p, true), hmk t ht⟩
    have h₁ : topFlag y₁ = y₁ := rfl
    cases b
    · have hy : topFlag (m.changePolygon y₁) = y₁ := (topFlag_changePolygon y₁).trans h₁
      refine ⟨⟨m.changePolygon y₁, changePolygon_point y₁, ?_, ?_⟩, ?_⟩
      · rw [changePolygon_point]; exact hp
      · rw [hy, changePolygon_point]; exact ht
      · refine Prod.ext (Subtype.ext (congrArg (·.1.1) hy)) ?_
        rcases changePolygon_bool y₁ with e | e
        · exact absurd e (changePolygon_ne_self hp)
        · exact e
    · exact ⟨⟨y₁, rfl, hp, ht⟩, rfl⟩

open scoped Classical in
/-- **The count after the cuts.** -/
theorem four_mul_eulerChar_cut (hd : ∀ p, 0 < m.degree p) (hC : ∀ p, C p ⊆ linkSteps m p)
    (h2 : ∀ p ∈ m.interior, (C p).card = 2 ∨ C p = ∅) :
    4 * FlagSurface.eulerChar m.changeEnd m.changeSide (cutPolygon m C) =
      4 * m.eulerChar + (univ.filter fun x : m.Flag => IsLinkCut x).card +
        (univ.filter fun x : m.Flag => IsCentreCut C x).card := by
  have hc := eight_mul_eulerChar_add (r₂ := cutPolygon m C) isBorderedSurface_cut card_saddle_flags
  have ho := eight_mul_eulerChar_add m.isBorderedSurface card_saddle_flags
  rw [eulerChar_surface hd, numCircles_points hd, card_fixed hd] at ho
  -- the boundary
  set A := univ.filter fun x : m.Flag => IsCentreCut C x with hA
  set L := univ.filter fun x : m.Flag => IsLinkCut x with hL
  set A' := univ.filter fun x : m.Flag => IsCentreCut C (m.changeEnd x) with hA'
  have hA'c : A'.card = A.card := card_equiv m.changeEnd fun x => by simp [hA, hA']
  have hfix : Nat.card {x // cutPolygon m C x = x} =
      2 * m.linkPts.card + (L.card + A.card + A'.card) := by
    have hsplit : (univ.filter fun x => cutPolygon m C x = x) =
        (univ.filter fun x => m.changePolygon x = x) ∪ (L ∪ (A ∪ A')) := by
      ext x
      simp [cutPolygon_eq_self_iff, hA, hA', hL, IsCut, or_comm]
    have hA₀ : Nat.card {x // m.changePolygon x = x} =
        (univ.filter fun x => m.changePolygon x = x).card := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hsplit, card_union_of_disjoint,
      card_union_of_disjoint, card_union_of_disjoint, ← card_fixed hd, hA₀]
    · omega
    · rw [disjoint_left]
      simp only [hA, hA', mem_filter, mem_univ, true_and]
      exact fun x h => h.not_changeEnd hC
    · rw [disjoint_left]
      simp only [hA, hA', hL, mem_union, mem_filter, mem_univ, true_and]
      rintro x h (g | g)
      · exact notMem_interior_iff.2 h.1 g.1
      · exact notMem_interior_iff.2 h.2.1 g.1
    · rw [disjoint_left]
      simp only [hA, hA', hL, mem_union, mem_filter, mem_univ, true_and]
      exact fun x e h => IsCut.changePolygon_ne (C := C) h e
  -- the centres
  set P := m.interior.filter fun p => C p ≠ ∅ with hP
  have hAP : A.card = 4 * P.card := by
    have hmaps : Set.MapsTo (fun x : m.Flag => x.1.2.1) A P := fun x hx => by
      simp only [hA, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx
      simpa [hP, ← nonempty_iff_ne_empty] using ⟨fun t => mem_interior.1 hx.1 t, ⟨_, hx.2⟩⟩
    rw [card_eq_sum_card_fiberwise hmaps, sum_const_nat (m := 4), mul_comm]
    intro p hp
    obtain ⟨hpi, hne⟩ := mem_filter.1 hp
    have := card_isCentreCut_point hpi (hC p)
    rw [(h2 p hpi).resolve_right hne, Nat.card_eq_fintype_card, Fintype.card_subtype] at this
    simp only [hA, filter_filter]
    rw [← show 2 * 2 = 4 from rfl, ← this]
    congr 1
    ext x
    simp [and_comm]
  -- the points
  have hV : numCircles m.changeSide (cutPolygon m C) + P.card =
      Nat.card {q : Quotient (circleSetoid m.changeSide (cutPolygon m C)) //
        ∃ x, cutPolygon m C x = x ∧ Quotient.mk _ x = q} + m.interior.card := by
    set Q := Quotient (circleSetoid m.changeSide (cutPolygon m C))
    let hasFixed : Q → Prop := fun q => ∃ x, cutPolygon m C x = x ∧ Quotient.mk _ x = q
    have hsplit : Nat.card {q // hasFixed q} + Nat.card {q // ¬hasFixed q} = Nat.card Q := by
      rw [← Nat.card_sum, Nat.card_congr (Equiv.sumCompl hasFixed)]
    have hB := card_filter_add_card_filter_not (s := m.interior) fun p => C p ≠ ∅
    rw [← hP] at hB
    suffices h : Nat.card {q // ¬hasFixed q} = (m.interior.filter fun p => ¬C p ≠ ∅).card by
      change Nat.card Q + P.card = Nat.card {q // hasFixed q} + m.interior.card
      omega
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    refine card_bij (fun q _ => Quotient.lift (fun x : m.Flag => x.1.2.1)
      (fun x y e => point_eq_of_cut e) q) ?_ ?_ ?_
    · intro q hq
      induction q using Quotient.inductionOn with
      | _ x =>
        simp only [hasFixed, mem_filter, mem_univ, true_and, not_exists, not_and] at hq
        have hno : ∀ z, circleSetoid m.changeSide (cutPolygon m C) x z → ¬ IsCut C z :=
          fun z e g => hq z ((cutPolygon_eq_self_iff z).2 (.inl g))
            (Quotient.sound (Setoid.symm' _ e))
        have hmem : ∀ z, z.1.2.1 = x.1.2.1 → ¬ IsCut C z ∧ m.changePolygon z ≠ z := fun z e =>
          have hz := (circleSetoid_cut_iff_of_forall hno).2 e.symm
          ⟨hno z hz, fun g => hq z ((cutPolygon_eq_self_iff z).2 (.inr g))
            (Quotient.sound (Setoid.symm' _ hz))⟩
        have hpi : x.1.2.1 ∈ m.interior := by
          by_contra g
          obtain ⟨z, hz, hz'⟩ := exists_fixed_flag (notMem_interior_iff.1 g) (hd _)
          exact (hmem z hz).2 hz'
        show x.1.2.1 ∈ _
        simp only [mem_filter, not_not]
        refine ⟨hpi, eq_empty_of_forall_notMem fun t ht => ?_⟩
        exact (hmem ⟨(t, x.1.2.1, true), mem_saddleSteps.1 (mem_filter.1 (hC _ ht)).1⟩ rfl).1
          (.inr (.inl ⟨hpi, ht⟩))
    · intro u hu v hv e
      induction u using Quotient.inductionOn with
      | _ x =>
        induction v using Quotient.inductionOn with
        | _ y =>
          simp only [hasFixed, mem_filter, mem_univ, true_and, not_exists, not_and] at hu
          exact Quotient.sound ((circleSetoid_cut_iff_of_forall fun z e' g =>
            hu z ((cutPolygon_eq_self_iff z).2 (.inl g))
              (Quotient.sound (Setoid.symm' _ e'))).2 e)
    · intro p hp
      simp only [mem_filter, not_not] at hp
      obtain ⟨t, ht⟩ := card_pos.1 (hd p)
      let x : m.Flag := ⟨(t, p, false), mem_saddleSteps.1 ht⟩
      refine ⟨Quotient.mk _ x, ?_, rfl⟩
      simp only [hasFixed, mem_filter, mem_univ, true_and, not_exists, not_and]
      intro z hz e
      have hzp : z.1.2.1 = p := point_eq_of_cut (Quotient.exact e)
      rcases (cutPolygon_eq_self_iff z).1 hz with g | g
      · rcases g with g | g | g
        · exact notMem_interior_iff.2 g.1 (hzp ▸ hp.1)
        · simpa [hzp, hp.2] using g.2
        · have := g.end_mem hC
          rw [changeEnd_changeEnd, hzp] at this
          exact notMem_interior_iff.2 this hp.1
      · exact changePolygon_ne_self (hzp ▸ hp.1) g
  have hV2 := two_mul_card_fixed_classes (a := m.changeSide) (b := cutPolygon m C)
    (isBorderedSurface_cut (C := C)).invol₁ (isBorderedSurface_cut (C := C)).ne₁
    (isBorderedSurface_cut (C := C)).invol₂
  have hM := card_interior_add_card_linkPts (m := m)
  omega

/-- An interior point has two saddles at least. -/
theorem two_le_degree {p : Fin M} (hp : p ∈ m.interior) (hd : 0 < m.degree p) :
    2 ≤ m.degree p := by
  by_contra h
  have h1 : (m.saddleSteps p).card ≤ 1 := by rw [← Movie.degree]; omega
  obtain ⟨t, ht⟩ := card_pos.1 hd
  obtain ⟨hs, hc⟩ := mem_saddleSteps.1 ht
  have hn := (m.nextChange p ⟨t, hc⟩).2
  have e : (m.nextChange p ⟨t, hc⟩ : ZMod T) = t :=
    card_le_one.1 h1 _ (mem_saddleSteps.2 ⟨isSaddleAt_of_mem_interior hp hn, hn⟩) t ht
  have := mate_nextChange (⟨t, hc⟩ : {t // p ∈ m.changedAt t})
  rw [e] at this
  exact mem_changed.1 hc this

open scoped Classical in
/-- **A point at which the disc can be simplified**: an interior point of degree two or three with
at most one chord to the link, or a vertex with one saddle, the fourth corner of which is interior
or the end of one of the two new boundary chords. -/
theorem IsDisc.exists_good (h : m.IsDisc) (hL : 2 < m.linkPts.card) :
    (∃ p ∈ m.interior, (m.degree p = 2 ∨ m.degree p = 3) ∧ (linkSteps m p).card ≤ 1) ∨
      ∃ p ∈ m.linkPts, ∃ (t : ZMod T) (_ : m.saddleSteps p = {t}),
        m.mate t p ∈ m.linkPts ∧ m.mate (t + 1) p ∈ m.linkPts ∧
        (m.mate (t + 1) (m.mate t p) ∈ m.interior ∨
          (∃ hu, m.IsDeathAt (m.nextChange (m.mate t p) ⟨t, hu⟩)) ∨
          ∃ hu, m.IsBirthAt ((m.nextChange (m.mate (t + 1) p)).symm ⟨t, hu⟩)) := by
  have hd := h.degree_pos hL
  -- the cuts
  obtain ⟨C, hC, h2, hC₀⟩ : ∃ C : Fin M → Finset (ZMod T), (∀ p, C p ⊆ linkSteps m p) ∧
      (∀ p ∈ m.interior, (C p).card = 2 ∨ C p = ∅) ∧
      ∀ p, C p = ∅ → m.degree p < 4 → (linkSteps m p).card ≤ 1 := by
    have hex : ∀ p, ∃ s ⊆ linkSteps m p, (s.card = 2 ∨ s = ∅) ∧
        (s = ∅ → m.degree p < 4 → (linkSteps m p).card ≤ 1) := fun p => by
      by_cases g : 2 ≤ (linkSteps m p).card
      · obtain ⟨s, hs, hs2⟩ := exists_subset_card_eq g
        exact ⟨s, hs, .inl hs2, fun e => by simp [e] at hs2⟩
      · exact ⟨∅, empty_subset _, .inr rfl, fun _ _ => by omega⟩
    choose C hsub hcard hsmall using hex
    exact ⟨C, hsub, fun p _ => hcard p, hsmall⟩
  -- the part
  set w : m.Flag → ℕ := fun x => (if IsLinkCut x then 1 else 0) + if IsCentreCut C x then 1 else 0
    with hw
  have hχ := four_mul_eulerChar_cut hd hC h2
  rw [h.eulerChar_eq] at hχ
  obtain ⟨φ₀, hφ₀⟩ := exists_component_lt (r₀ := m.changeEnd) (r₁ := m.changeSide)
    (r₂ := cutPolygon m C) w (by
      rw [hχ, ← Nat.cast_sum, hw, sum_add_distrib, ← card_filter, ← card_filter]
      push_cast
      omega)
  set S := flagSetoid m.changeEnd m.changeSide (cutPolygon m C)
  set X := Component m.changeEnd m.changeSide (cutPolygon m C) φ₀ with hX
  have hb : IsBorderedSurface (componentPerm₀ m.changeEnd m.changeSide (cutPolygon m C) φ₀)
      (componentPerm₁ m.changeEnd m.changeSide (cutPolygon m C) φ₀)
      (componentPerm₂ m.changeEnd m.changeSide (cutPolygon m C) φ₀) :=
    isBorderedSurface_cut.subtypePerm _ _ _
  obtain ⟨x₀, hx₀, hx₀fix⟩ : ∃ x, S φ₀ x ∧ cutPolygon m C x = x := by
    by_contra hno
    push Not at hno
    obtain ⟨p, hp⟩ := h.linkPts_nonempty
    obtain ⟨z, -, hz⟩ := exists_fixed_flag hp (hd p)
    refine hno z ?_ ((cutPolygon_eq_self_iff z).2 (.inr hz))
    have hstep : ∀ v, S φ₀ v → S φ₀ (m.changePolygon v) := fun v g => by
      have e' := flagSetoid_apply₂ m.changeEnd m.changeSide (cutPolygon m C) v
      rw [cutPolygon_apply, if_neg fun g' => hno v g ((cutPolygon_eq_self_iff v).2 (.inl g'))] at e'
      exact Setoid.trans' _ g e'
    have key : S φ₀ φ₀ = S φ₀ z := flagSetoid_le (r₀ := m.changeEnd) (r₁ := m.changeSide)
      (r₂ := m.changePolygon) (r := Setoid.ker fun v => S φ₀ v)
      (fun v => propext ⟨fun g => Setoid.trans' _ g (flagSetoid_apply₀ _ _ _ v),
        fun g => Setoid.trans' _ g (Setoid.symm' _ (flagSetoid_apply₀ _ _ _ v))⟩)
      (fun v => propext ⟨fun g => Setoid.trans' _ g (flagSetoid_apply₁ _ _ _ v),
        fun g => Setoid.trans' _ g (Setoid.symm' _ (flagSetoid_apply₁ _ _ _ v))⟩)
      (fun v => propext ⟨hstep v, fun g => changePolygon_changePolygon v ▸ hstep _ g⟩)
      (h.isConnected_surface hL φ₀ z)
    exact key ▸ Setoid.refl' S φ₀
  have hle : FlagSurface.eulerChar (componentPerm₀ m.changeEnd m.changeSide (cutPolygon m C) φ₀)
      (componentPerm₁ m.changeEnd m.changeSide (cutPolygon m C) φ₀)
      (componentPerm₂ m.changeEnd m.changeSide (cutPolygon m C) φ₀) ≤ 1 :=
    hb.eulerChar_le_one (isConnected_component _ _ _ φ₀) (φ₀ := ⟨x₀, hx₀⟩) (Subtype.ext hx₀fix)
  set LX := univ.filter fun x : m.Flag => S φ₀ x ∧ IsLinkCut x with hLX
  set AX := univ.filter fun x : m.Flag => S φ₀ x ∧ IsCentreCut C x with hAX
  have hsum : (∑ᶠ x : X, (w x.1 : ℤ)) = LX.card + AX.card := by
    rw [finsum_eq_sum_of_fintype, ← sum_subtype (univ.filter fun x => S φ₀ x)
      (p := fun x => x ∈ X) (fun x => by simp [hX, S]) fun x => (w x : ℤ)]
    simp only [hw, hLX, hAX, ← filter_filter (fun x => S φ₀ x)]
    push_cast
    rw [sum_add_distrib, sum_boole, sum_boole]
  rw [hsum] at hφ₀
  -- the parities
  have hevenL : Even LX.card := by
    refine Finset.even_card_of_involution LX m.changeEnd (fun x hx => ?_)
      (fun x _ => changeEnd_changeEnd x) (fun x _ => m.isBorderedSurface.ne₀ x)
    simp only [hLX, mem_filter, mem_univ, true_and] at hx ⊢
    refine ⟨Setoid.trans' _ hx.1 (flagSetoid_apply₀ _ _ _ x), hx.2.2.1,
      by rw [changeEnd_changeEnd]; exact hx.2.1,
      fun e => hx.2.2.2 (by simpa using m.isBorderedSurface.fixed_apply₀ e)⟩
  have hother : ∀ x ∈ AX, ∃! y, y ≠ x ∧ cutPolygon m C y = y ∧
      circleSetoid m.changeSide (cutPolygon m C) x y := fun x hx => by
    simp only [hAX, mem_filter, mem_univ, true_and] at hx
    exact existsUnique_other_fixed (isBorderedSurface_cut (C := C)).invol₁
      (isBorderedSurface_cut (C := C)).ne₁ (isBorderedSurface_cut (C := C)).invol₂
      ((cutPolygon_eq_self_iff x).2 (.inl (.inr (.inl hx.2))))
  choose oth hoth hothu using hother
  have hothmem : ∀ x hx, oth x hx ∈ AX := fun x hx => by
    obtain ⟨hne, hfix, hxy⟩ := hoth x hx
    have hx' := (mem_filter.1 hx).2
    refine mem_filter.2 ⟨mem_univ _, Setoid.trans' _ hx'.1
      ((le_sup_right : circleSetoid m.changeSide (cutPolygon m C) ≤ S) hxy), ?_⟩
    have hp : (oth x hx).1.2.1 ∈ m.interior := point_eq_of_cut hxy ▸ hx'.2.1
    rcases (cutPolygon_eq_self_iff _).1 hfix with (g | g | g) | g
    · exact absurd hp (notMem_interior_iff.2 g.1)
    · exact g
    · exact absurd hp (notMem_interior_iff.2 (by simpa using g.end_mem hC))
    · exact absurd g (changePolygon_ne_self hp)
  have hevenA : Even AX.card := by
    classical
    refine Finset.even_card_of_involution AX (fun x => if hx : x ∈ AX then oth x hx else x)
      (fun x hx => ?_) (fun x hx => ?_) fun x hx => ?_
    · simpa only [dif_pos hx] using hothmem x hx
    · simp only [dif_pos hx, dif_pos (hothmem x hx)]
      exact ((hothu _ (hothmem x hx)) x ⟨(hoth x hx).1.symm,
        (cutPolygon_eq_self_iff x).2 (.inl (.inr (.inl (mem_filter.1 hx).2.2))),
        Setoid.symm' _ (hoth x hx).2.2⟩).symm
    · simpa only [dif_pos hx] using (hoth x hx).1
  -- the points on the cuts
  set A'X := univ.filter fun x : m.Flag => S φ₀ x ∧ IsCentreCut C (m.changeEnd x) with hA'X
  have hA'c : A'X.card = AX.card := card_equiv m.changeEnd fun x => by
    simp only [hA'X, hAX, mem_filter, mem_univ, true_and]
    exact and_congr_left' ⟨fun g => Setoid.trans' _ g (flagSetoid_apply₀ _ _ _ x),
      fun g => Setoid.trans' _ g (Setoid.symm' _ (flagSetoid_apply₀ _ _ _ x))⟩
  let s := circleSetoid (componentPerm₁ m.changeEnd m.changeSide (cutPolygon m C) φ₀)
    (componentPerm₂ m.changeEnd m.changeSide (cutPolygon m C) φ₀)
  set P := univ.filter fun u : Quotient s => ∃ x : X, IsCut C x.1 ∧ Quotient.mk s x = u with hPdef
  have hs : ∀ x y : X, s x y ↔ circleSetoid m.changeSide (cutPolygon m C) x.1 y.1 := fun x y => by
    change circleSetoid (componentPerm₁ _ _ _ φ₀) (componentPerm₂ _ _ _ φ₀) x y ↔ _
    rw [componentPerm₁, componentPerm₂, circleSetoid_subtypePerm]
    exact Iff.rfl
  have hP : P.card ≤ 3 := by
    let f : m.Flag → Quotient s := fun x =>
      if g : S φ₀ x then Quotient.mk s ⟨x, g⟩ else Quotient.mk s ⟨x₀, hx₀⟩
    have hf : ∀ x : X, f x.1 = Quotient.mk s x := fun x => dif_pos x.2
    have hsub : P ⊆ LX.image f ∪ A'X.image f ∪ AX.image f := fun u hu => by
      obtain ⟨x, hx, rfl⟩ := (mem_filter.1 hu).2
      simp only [mem_union, mem_image]
      rcases hx with g | g | g
      · exact .inl (.inl ⟨x.1, mem_filter.2 ⟨mem_univ _, x.2, g⟩, hf x⟩)
      · exact .inr ⟨x.1, mem_filter.2 ⟨mem_univ _, x.2, g⟩, hf x⟩
      · exact .inl (.inr ⟨x.1, mem_filter.2 ⟨mem_univ _, x.2, g⟩, hf x⟩)
    have h₃ : (AX.image f).card ≤ 1 ∨ 2 < AX.card := by
      refine or_iff_not_imp_right.2 fun g => card_le_one.2 ?_
      rintro a ha b hb
      obtain ⟨x, hx, rfl⟩ := mem_image.1 ha
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hb
      by_cases e : y = x
      · rw [e]
      · have hset : ({x, oth x hx} : Finset m.Flag) = AX := eq_of_subset_of_card_le
          (by simp [insert_subset_iff, hx, hothmem x hx])
          (by rw [card_pair (hoth x hx).1.symm]; omega)
        rw [← hset, mem_insert, mem_singleton] at hy
        obtain rfl := hy.resolve_left e
        rw [hf ⟨x, (mem_filter.1 hx).2.1⟩, hf ⟨oth x hx, (mem_filter.1 (hothmem x hx)).2.1⟩]
        exact Quotient.sound ((hs _ _).2 (hoth x hx).2.2)
    have h₁ : (LX.image f).card ≤ LX.card := card_image_le
    have h₂ : (A'X.image f).card ≤ A'X.card := card_image_le
    have h₄ : (AX.image f).card ≤ AX.card := card_image_le
    have hu := card_le_card hsub
    have hu₁ := card_union_le (LX.image f ∪ A'X.image f) (AX.image f)
    have hu₂ := card_union_le (LX.image f) (A'X.image f)
    obtain ⟨a, ha⟩ := hevenL
    obtain ⟨b, hb'⟩ := hevenA
    omega
  have hPb : ∀ u ∈ P, ∃ x, componentPerm₂ m.changeEnd m.changeSide (cutPolygon m C) φ₀ x = x ∧
      Quotient.mk s x = u := fun u hu => by
    obtain ⟨x, hx, rfl⟩ := (mem_filter.1 hu).2
    exact ⟨x, Subtype.ext ((cutPolygon_eq_self_iff x.1).2 (.inl hx)), rfl⟩
  have hq : ∀ x : X, Nat.card {y // circleSetoid
      (componentPerm₀ m.changeEnd m.changeSide (cutPolygon m C) φ₀)
      (componentPerm₁ m.changeEnd m.changeSide (cutPolygon m C) φ₀) x y} = 8 := fun x => by
    rw [componentPerm₀, componentPerm₁, circleSetoid_subtypePerm, ← card_saddle_flags x.1]
    exact Nat.card_congr
      { toFun := fun y => ⟨y.1.1, y.2⟩
        invFun := fun y => ⟨⟨y.1, Setoid.trans' _ x.2
          ((le_sup_left : circleSetoid m.changeEnd m.changeSide ≤ S) y.2)⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  obtain ⟨⟨x, hxX⟩, hxP, hlight⟩ := exists_light_of_quads hb hq (by omega) P hP hPb
  -- a point off the cuts
  have hno : ∀ z, circleSetoid m.changeSide (cutPolygon m C) x z → ¬ IsCut C z := fun z e g => by
    have hz : S φ₀ z := Setoid.trans' _ hxX
      ((le_sup_right : circleSetoid m.changeSide (cutPolygon m C) ≤ S) e)
    exact hxP (mem_filter.2 ⟨mem_univ _, ⟨z, hz⟩, g,
      Quotient.sound ((hs _ _).2 (Setoid.symm' _ e))⟩)
  obtain ⟨p, hxp⟩ : ∃ p, x.1.2.1 = p := ⟨_, rfl⟩
  have hall : ∀ z : m.Flag, z.1.2.1 = p → S φ₀ z ∧ ¬ IsCut C z := fun z hz =>
    have e := (circleSetoid_cut_iff_of_forall hno).2 (hxp.trans hz.symm)
    ⟨Setoid.trans' _ hxX ((le_sup_right : circleSetoid m.changeSide (cutPolygon m C) ≤ S) e),
      hno z e⟩
  have hcard : 2 * m.degree p + 2 * Nat.card {z : m.Flag // z.1.2.1 = p ∧ m.changePolygon z = z} <
      8 := by
    refine lt_of_eq_of_lt ?_ hlight
    rw [← card_point_flags p]
    refine congrArg₂ (fun a b => a + 2 * b) (Nat.card_congr
      { toFun := fun z => ⟨⟨z.1, (hall z.1 z.2).1⟩, (hs _ _).2
          ((circleSetoid_cut_iff_of_forall hno).2 (hxp.trans z.2.symm))⟩
        invFun := fun z => ⟨z.1.1, ((circleSetoid_cut_iff_of_forall hno).1
          ((hs _ _).1 z.2)).symm.trans hxp⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }) (Nat.card_congr
      { toFun := fun z => ⟨⟨z.1, (hall z.1 z.2.1).1⟩, (hs _ _).2
          ((circleSetoid_cut_iff_of_forall hno).2 (hxp.trans z.2.1.symm)),
          Subtype.ext ((cutPolygon_eq_self_iff z.1).2 (.inr z.2.2))⟩
        invFun := fun z => ⟨z.1.1, ((circleSetoid_cut_iff_of_forall hno).1
          ((hs _ _).1 z.2.1)).symm.trans hxp, ((cutPolygon_eq_self_iff _).1
            (congrArg Subtype.val z.2.2)).resolve_left
              (hno _ ((hs _ _).1 z.2.1))⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl })
  by_cases hp : p ∈ m.interior
  · left
    have h2' := two_le_degree hp (hd p)
    refine ⟨p, hp, by omega, hC₀ p (eq_empty_of_forall_notMem fun t ht => ?_) (by omega)⟩
    exact (hall ⟨(t, p, true), mem_saddleSteps.1 (mem_filter.1 (hC p ht)).1⟩ rfl).2
      (.inr (.inl ⟨hp, ht⟩))
  right
  have hpL := notMem_interior_iff.1 hp
  obtain ⟨z, hz, hzfix⟩ := exists_fixed_flag hpL (hd p)
  obtain ⟨z', ⟨hz'ne, hz'fix, hz'z⟩, -⟩ := existsUnique_other_fixed m.isBorderedSurface.invol₁
    m.isBorderedSurface.ne₁ m.isBorderedSurface.invol₂ hzfix
  have htwo : 2 ≤ Nat.card {z : m.Flag // z.1.2.1 = p ∧ m.changePolygon z = z} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    exact one_lt_card.2 ⟨z, by simp [hz, hzfix], z',
      by simp [hz'fix, ← circleSetoid_point_iff.1 hz'z, hz], hz'ne.symm⟩
  obtain ⟨t, ht⟩ := card_eq_one.1 (show (m.saddleSteps p).card = 1 by
    have h₀ := hd p
    simp only [Movie.degree] at h₀ hcard
    omega)
  obtain ⟨hst, htc⟩ := mem_saddleSteps.1 (ht ▸ mem_singleton_self t)
  have honly : ∀ s : {s // p ∈ m.changedAt s}, m.IsSaddleAt s → (s : ZMod T) = t := fun s hs =>
    mem_singleton.1 (ht ▸ mem_saddleSteps.2 ⟨hs, s.2⟩)
  have hne : ∀ u : {s // p ∈ m.changedAt s}, m.nextChange p u = u → False := fun u hu => by
    have := mate_nextChange u
    rw [hu] at this
    exact mem_changed.1 u.2 this
  -- the two chords at the saddle come from the boundary
  have hfixF : m.changePolygon ⟨(t, p, false), hst, htc⟩ = ⟨(t, p, false), hst, htc⟩ :=
    Subtype.ext (by
      rw [changePolygon_false, if_neg]
      intro g
      have e : (m.nextChange p).symm ⟨t, htc⟩ = ⟨t, htc⟩ := Subtype.ext (honly _ g)
      refine hne ⟨t, htc⟩ ?_
      conv_lhs => rw [← e, apply_symm_apply])
  have hfixT : m.changePolygon ⟨(t, p, true), hst, htc⟩ = ⟨(t, p, true), hst, htc⟩ :=
    Subtype.ext (by
      rw [changePolygon_true, if_neg]
      exact fun g => hne ⟨t, htc⟩ (Subtype.ext (honly _ g)))
  have hLof : ∀ y : m.Flag, m.changePolygon y = y → y.1.2.1 ∈ m.linkPts := fun y e =>
    notMem_interior_iff.1 fun g => changePolygon_ne_self g e
  have hu₁L : m.mate t p ∈ m.linkPts := hLof _ (m.isBorderedSurface.fixed_apply₀ hfixF)
  have hu₂L : m.mate (t + 1) p ∈ m.linkPts := hLof _ (m.isBorderedSurface.fixed_apply₀ hfixT)
  refine ⟨p, hpL, t, ht, hu₁L, hu₂L, ?_⟩
  obtain ⟨hset, hy, hne₁₂⟩ := IsSaddle.changed_eq hst (m.involutive t) (m.involutive (t + 1)) htc
  obtain ⟨hu₁, hu₂⟩ := apply_mem_changedAt htc
  by_cases hyI : m.mate (t + 1) (m.mate t p) ∈ m.interior
  · exact .inl hyI
  right
  by_cases hF₁ : m.changePolygon ⟨(t, m.mate t p, true), hst, hu₁⟩ =
      ⟨(t, m.mate t p, true), hst, hu₁⟩
  · refine .inl ⟨hu₁, ?_⟩
    set n := m.nextChange (m.mate t p) ⟨t, hu₁⟩
    have hn : ¬ m.IsSaddleAt n := fun g => by
      have := congrArg Subtype.val hF₁
      rw [changePolygon_true, if_pos g] at this
      simp at this
    rcases event_of_mem_changedAt n.2 with ⟨-, g, -⟩ | ⟨g, -⟩ | ⟨g, -⟩
    · exact absurd ((mate_nextChange _).symm.trans g) (hst.2 _ hu₁).2
    · exact g
    · exact absurd g hn
  by_cases hF₂ : m.changePolygon ⟨(t, m.mate (t + 1) p, false), hst, hu₂⟩ =
      ⟨(t, m.mate (t + 1) p, false), hst, hu₂⟩
  · refine .inr ⟨hu₂, ?_⟩
    set n := (m.nextChange (m.mate (t + 1) p)).symm ⟨t, hu₂⟩ with hndef
    have hn : ¬ m.IsSaddleAt n := fun g => by
      have := congrArg Subtype.val hF₂
      rw [changePolygon_false, if_pos g] at this
      simp at this
    rcases event_of_mem_changedAt n.2 with ⟨g, -⟩ | ⟨-, -, g⟩ | ⟨g, -⟩
    · exact g
    · have := mate_nextChange n
      rw [hndef, apply_symm_apply] at this
      exact absurd (this.trans g) (hst.2 _ hu₂).1
    · exact absurd g hn
  -- otherwise both chords at the fourth corner are cut
  exfalso
  have hyc := (apply_mem_changedAt hu₁).2
  let f₁ : m.Flag := ⟨(t, m.mate t p, true), hst, hu₁⟩
  let f₂ : m.Flag := ⟨(t, m.mate (t + 1) p, false), hst, hu₂⟩
  have hm₁ : ∀ f : m.Flag, f.1.1 = t → S φ₀ f := fun f hf =>
    Setoid.trans' _ (hall ⟨(t, p, false), hst, htc⟩ rfl).1
      ((le_sup_left : circleSetoid m.changeEnd m.changeSide ≤ S)
        (circleSetoid_saddle_iff.2 hf.symm))
  have hyL : m.mate (t + 1) (m.mate t p) ∈ m.linkPts := notMem_interior_iff.1 hyI
  have hyL' : (m.changeEnd f₂).1.2.1 ∈ m.linkPts := by
    change m.mate t (m.mate (t + 1) p) ∈ m.linkPts
    rw [← hy]
    exact hyL
  have hL₁ : IsLinkCut f₁ := ⟨hu₁L, hyL, hF₁⟩
  have hL₂ : IsLinkCut f₂ := ⟨hu₂L, hyL', hF₂⟩
  have hL₃ : ∀ f : m.Flag, IsLinkCut f → IsLinkCut (m.changeEnd f) := fun f g =>
    ⟨g.2.1, by rw [changeEnd_changeEnd]; exact g.1,
      fun e => g.2.2 (by simpa using m.isBorderedSurface.fixed_apply₀ e)⟩
  have hfour : ({f₁, m.changeEnd f₁, f₂, m.changeEnd f₂} : Finset m.Flag) ⊆ LX := by
    simp only [insert_subset_iff, singleton_subset_iff, hLX, mem_filter, mem_univ, true_and]
    exact ⟨⟨hm₁ _ rfl, hL₁⟩, ⟨hm₁ _ rfl, hL₃ _ hL₁⟩, ⟨hm₁ _ rfl, hL₂⟩, ⟨hm₁ _ rfl, hL₃ _ hL₂⟩⟩
  have hcard4 : ({f₁, m.changeEnd f₁, f₂, m.changeEnd f₂} : Finset m.Flag).card = 4 := by
    have hb₁ : ∀ f g : m.Flag, f.1.2.2 ≠ g.1.2.2 → f ≠ g := fun f g hfg e => hfg (e ▸ rfl)
    rw [card_insert_of_notMem, card_insert_of_notMem, card_pair]
    · exact (m.isBorderedSurface.ne₀ f₂).symm
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨hb₁ _ _ (by simp [f₁, f₂, changeEnd_val]), hb₁ _ _ (by simp [f₁, f₂, changeEnd_val])⟩
    · simp only [mem_insert, mem_singleton, not_or]
      exact ⟨(m.isBorderedSurface.ne₀ f₁).symm, hb₁ _ _ (by simp [f₁, f₂]),
        hb₁ _ _ (by simp [f₁, f₂, changeEnd_val])⟩
  have := card_le_card hfour
  omega

end LowDimensionalTopology.Movie
