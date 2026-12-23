import Canon.Other.Proofs.Lemmas.Combinatorics.TriangleSurface.BoundaryWalk
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.RimRuns
import Canon.Other.Proofs.Lemmas.Knot.Flyping.SystemChain
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.ConnectedEdges

/-!
# The halves of a system on the boundary of a cut surface

When the steps of a trace are segments cut by a surface and made of its boundary edges, each half
of the system of its marks is a boundary edge at one end, next to its point. Going along the
boundary passes the halves as the link passes them in the system.

## Main definitions

* `Canon.Flyping.FrameCells.Trace.dart`: the place of a half on the boundary.

## Main results

* `Canon.Flyping.FrameCells.Trace.isFirstReturn_dart`
-/

noncomputable section

namespace Canon.Flyping.FrameCells

open Finset TriangleSurface PLDisc Function

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- A trace whose steps are cut segments of boundary edges of a surface. -/
structure IsCutRim [DecidableEq E] {C : Type} {F : Frame C} {S : FrameCells F E}
    {T : Finset (Finset E)} {M : Marks F} (R : Finset (Finset E)) (Tr : S.Trace T M) : Prop where
  isEmbedded : IsEmbedded R id
  isSurface : IsSurface R
  isEmbedded_base : IsEmbedded T id
  isSurface_base : IsSurface T
  isCutSegment : ∀ k i, i < Tr.rimLength k → IsCutSegment R (Tr.rim k i) (Tr.rim k (i + 1))
  mem_boundary : ∀ k i, i < Tr.rimLength k →
    subedges R (Tr.rim k i) (Tr.rim k (i + 1)) ⊆ boundary R

variable [DecidableEq E] {C : Type} {F : Frame C} {S : FrameCells F E} {T R : Finset (Finset E)}
  {A : ArcSystem F} {Tr : S.Trace T A.toMarks}

namespace Trace

variable (hR : IsCutRim R Tr) {k k' : C × Bool} {i j : ℕ}

include hR in
/-- Two steps share no edge. -/
theorem step_eq (hi : i < Tr.rimLength k) (hj : j < Tr.rimLength k') {g : Finset E}
    (hg : g ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)))
    (hg' : g ∈ subedges R (Tr.rim k' j) (Tr.rim k' (j + 1))) : k = k' ∧ i = j := by
  classical
  have hedge : ∀ {k : C × Bool} {i}, i < Tr.rimLength k →
      ({Tr.rim k i, Tr.rim k (i + 1)} : Finset E) ∈ edges T := fun hi =>
    boundary_subset_edges ((Tr.mem_boundary _).2 ⟨_, Tr.step_mem hi⟩)
  have hsub : ∀ {k : C × Bool} {i}, g ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)) →
      (g : Set E) ⊆ convexHull ℝ (↑({Tr.rim k i, Tr.rim k (i + 1)} : Finset E) : Set E) :=
    fun hg => by rw [coe_pair, convexHull_pair]; exact (mem_subedges.1 hg).2
  have heq : ({Tr.rim k i, Tr.rim k (i + 1)} : Finset E) = {Tr.rim k' j, Tr.rim k' (j + 1)} := by
    by_contra hne
    have hboth : g ⊆ {Tr.rim k i, Tr.rim k (i + 1)} ∩ {Tr.rim k' j, Tr.rim k' (j + 1)} :=
      fun v hv => mem_inter.2
        ⟨hR.isEmbedded_base.mem_of_mem_two_edges (hedge hi) (hedge hj) hne (hsub hg hv)
            (hsub hg' hv),
          hR.isEmbedded_base.mem_of_mem_two_edges (hedge hj) (hedge hi) (Ne.symm hne) (hsub hg' hv)
            (hsub hg hv)⟩
    have hg2 := (mem_edges.1 (mem_subedges.1 hg).1).1
    have h1 := eq_of_subset_of_card_le (hboth.trans inter_subset_left)
      (by rw [hg2, (mem_edges.1 (hedge hi)).1])
    have h2 := eq_of_subset_of_card_le (hboth.trans inter_subset_right)
      (by rw [hg2, (mem_edges.1 (hedge hj)).1])
    exact hne (h1.symm.trans h2)
  obtain rfl : k = k' := Tr.eq_of_mem_chainEdges (Tr.step_mem hi) (heq ▸ Tr.step_mem hj)
  refine ⟨rfl, ?_⟩
  have h1 : Tr.rim k i ∈ ({Tr.rim k j, Tr.rim k (j + 1)} : Finset E) := heq ▸ mem_insert_self _ _
  have h2 : Tr.rim k j ∈ ({Tr.rim k i, Tr.rim k (i + 1)} : Finset E) :=
    heq.symm ▸ mem_insert_self _ _
  simp only [Finset.mem_insert, Finset.mem_singleton] at h1 h2
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;>
    have e1 := Tr.rim_injOn k (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h1 <;>
    have e2 := Tr.rim_injOn k (Set.mem_Iic.2 (by omega)) (Set.mem_Iic.2 (by omega)) h2 <;> omega

include hR in
/-- The first edge of a step at its first point. -/
theorem exists_fwd (hi : i < Tr.rimLength k) : ∃ g, g ∈ boundary R ∧
    g ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)) ∧ Tr.rim k i ∈ g := by
  classical
  obtain ⟨g, hg⟩ := card_pos.1
    ((hR.isCutSegment k i hi).card_subedges_at_end hR.isEmbedded ▸ Nat.one_pos)
  obtain ⟨hg, hxg⟩ := mem_filter.1 hg
  exact ⟨g, hR.mem_boundary k i hi hg, hg, hxg⟩

include hR in
/-- The last edge of a step at its last point. -/
theorem exists_bwd (hi : i < Tr.rimLength k) : ∃ g, g ∈ boundary R ∧
    g ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)) ∧ Tr.rim k (i + 1) ∈ g := by
  classical
  obtain ⟨g, hg⟩ := card_pos.1
    ((hR.isCutSegment k i hi).symm.card_subedges_at_end hR.isEmbedded ▸ Nat.one_pos)
  obtain ⟨hg, hxg⟩ := mem_filter.1 hg
  rw [subedges_comm] at hg
  exact ⟨g, hR.mem_boundary k i hi hg, hg, hxg⟩

/-- The dart at the first point of a step. -/
def fwdDart (hi : i < Tr.rimLength k) : BoundaryDart R :=
  ⟨(Tr.rim k i, (Tr.exists_fwd hR hi).choose), (Tr.exists_fwd hR hi).choose_spec.1,
    (Tr.exists_fwd hR hi).choose_spec.2.2⟩

/-- The dart at the last point of a step. -/
def bwdDart (hi : i < Tr.rimLength k) : BoundaryDart R :=
  ⟨(Tr.rim k (i + 1), (Tr.exists_bwd hR hi).choose), (Tr.exists_bwd hR hi).choose_spec.1,
    (Tr.exists_bwd hR hi).choose_spec.2.2⟩

theorem fwdDart_mem (hi : i < Tr.rimLength k) :
    (Tr.fwdDart hR hi).1.2 ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)) :=
  (Tr.exists_fwd hR hi).choose_spec.2.1

theorem bwdDart_mem (hi : i < Tr.rimLength k) :
    (Tr.bwdDart hR hi).1.2 ∈ subedges R (Tr.rim k i) (Tr.rim k (i + 1)) :=
  (Tr.exists_bwd hR hi).choose_spec.2.1

include hR in
/-- **Along some steps.** -/
theorem exists_walk_steps (hij : i ≤ j) (hj : j < Tr.rimLength k) :
    ∃ n, 0 < n ∧ (boundaryNext hR.isSurface)^[n] (Tr.fwdDart hR (hij.trans_lt hj)) =
        boundaryTurn hR.isSurface (Tr.bwdDart hR hj) ∧
      ∀ m, 0 < m → m < n →
        (∃ l, i < l ∧ l ≤ j ∧ ((boundaryNext hR.isSurface)^[m]
            (Tr.fwdDart hR (hij.trans_lt hj))).1.1 = Tr.rim k l) ∨
          ∀ k' l, l ≤ Tr.rimLength k' → ((boundaryNext hR.isSurface)^[m]
            (Tr.fwdDart hR (hij.trans_lt hj))).1.1 ≠ Tr.rim k' l := by
  classical
  -- one step
  have one : ∀ {a}, ∀ ha : a < Tr.rimLength k,
      ∃ n, 0 < n ∧ (boundaryNext hR.isSurface)^[n] (Tr.fwdDart hR ha) =
          boundaryTurn hR.isSurface (Tr.bwdDart hR ha) ∧
        ∀ m, 0 < m → m < n → ∀ k' l, l ≤ Tr.rimLength k' →
          ((boundaryNext hR.isSurface)^[m] (Tr.fwdDart hR ha)).1.1 ≠ Tr.rim k' l := by
    intro a ha
    have hseg := hR.isCutSegment k a ha
    set B := subedges R (Tr.rim k a) (Tr.rim k (a + 1))
    have hdeg : ∀ u, (B.filter (u ∈ ·)).card ≤ 2 ∧
        ((B.filter (u ∈ ·)).card = 1 → u = Tr.rim k a ∨ u = Tr.rim k (a + 1)) := fun u => by
      by_cases h1 : u = Tr.rim k a
      · rw [h1, hseg.card_subedges_at_end hR.isEmbedded]
        exact ⟨one_le_two, fun _ => .inl rfl⟩
      by_cases h2 : u = Tr.rim k (a + 1)
      · rw [h2, show B = subedges R (Tr.rim k (a + 1)) (Tr.rim k a) from subedges_comm,
          hseg.symm.card_subedges_at_end hR.isEmbedded]
        exact ⟨one_le_two, fun _ => .inr rfl⟩
      rcases (B.filter (u ∈ ·)).eq_empty_or_nonempty with h0 | ⟨f, hf⟩
      · simp [h0]
      · obtain ⟨hf, huf⟩ := mem_filter.1 hf
        have := hseg.card_subedges_at_inner hR.isEmbedded hf huf h1 h2
        exact ⟨this.le, fun h => absurd (this.symm.trans h) (by norm_num)⟩
    obtain ⟨n, hn, hnext, hmid⟩ := exists_walk hR.isSurface (hR.mem_boundary k a ha)
      (fun u => (hdeg u).1) (Tr.rim_ne ha) (fun u => (hdeg u).2)
      (show (B.filter (Tr.rim k (a + 1) ∈ ·)).card = 1 by
        rw [show B = subedges R (Tr.rim k (a + 1)) (Tr.rim k a) from subedges_comm]
        exact hseg.symm.card_subedges_at_end hR.isEmbedded)
      (hseg.linked hR.isEmbedded) (za := Tr.fwdDart hR ha) (zb := Tr.bwdDart hR ha) rfl
      (Tr.fwdDart_mem hR ha) (hseg.card_subedges_at_end hR.isEmbedded) rfl
      (Tr.bwdDart_mem hR ha)
    refine ⟨n, hn, hnext, fun m hm hmn k' l hl e => ?_⟩
    obtain ⟨hv, hva, hvb⟩ := hmid m hm hmn
    obtain ⟨f, hf, hvf⟩ := mem_vertices.1 hv
    obtain ⟨h2, t, ht, hst⟩ :=
      mem_edges.1 (boundary_subset_edges ((Tr.mem_boundary _).2 ⟨k, Tr.step_mem ha⟩))
    have hlT : Tr.rim k' l ∈ vertices T := by
      rcases hl.eq_or_lt with rfl | hl
      · have := Tr.rimLength_pos (k := k')
        obtain ⟨q, hq⟩ : ∃ q, Tr.rimLength k' = q + 1 := ⟨Tr.rimLength k' - 1, by omega⟩
        exact vertices_boundary_subset (mem_vertices.2
          ⟨_, (Tr.mem_boundary _).2 ⟨k', Tr.step_mem (i := q) (by omega)⟩, by simp [hq]⟩)
      · exact vertices_boundary_subset
          (mem_vertices.2 ⟨_, (Tr.mem_boundary _).2 ⟨k', Tr.step_mem hl⟩, by simp⟩)
    have hin : Tr.rim k' l ∈ convexHull ℝ
        (↑({Tr.rim k a, Tr.rim k (a + 1)} : Finset E) : Set E) := by
      rw [coe_pair, convexHull_pair, ← e]
      exact (mem_subedges.1 hf).2 hvf
    have := hR.isEmbedded_base.mem_of_mem_face ht hst hlT hin
    simp only [Finset.mem_insert, Finset.mem_singleton, ← e] at this
    exact this.elim hva hvb
  obtain ⟨d, rfl⟩ : ∃ d, j = i + d := ⟨j - i, by omega⟩
  induction d with
  | zero =>
    obtain ⟨n, hn, hnext, hmid⟩ := one hj
    exact ⟨n, hn, hnext, fun m hm hmn => .inr (hmid m hm hmn)⟩
  | succ d ih =>
    obtain ⟨n₁, hn₁, hnext₁, hmid₁⟩ := ih (Nat.le_add_right i d) (by omega)
    obtain ⟨n₂, hn₂, hnext₂, hmid₂⟩ := one hj
    have hturn : boundaryTurn hR.isSurface (Tr.bwdDart hR (show i + d < Tr.rimLength k by omega)) =
        Tr.fwdDart hR hj := boundaryTurn_eq hR.isSurface rfl fun e => by
      have := (Tr.step_eq hR (show i + d < Tr.rimLength k by omega) hj
        (e ▸ Tr.bwdDart_mem hR _) (Tr.fwdDart_mem hR hj)).2
      omega
    rw [hturn] at hnext₁
    refine ⟨n₂ + n₁, by omega, by rw [iterate_add_apply, hnext₁, hnext₂], fun m hm hmn => ?_⟩
    rcases lt_trichotomy m n₁ with hlt | rfl | hgt
    · exact (hmid₁ m hm hlt).imp (fun ⟨l, h1, h2, h3⟩ => ⟨l, h1, by omega, h3⟩) id
    · exact .inl ⟨i + (d + 1), by omega, le_rfl, by rw [hnext₁]; rfl⟩
    · refine .inr ?_
      have := hmid₂ (m - n₁) (by omega) (by omega)
      rwa [← hnext₁, ← iterate_add_apply, Nat.sub_add_cancel hgt.le] at this

/-- The place where a gap starts. -/
def gapFrom (Tr : S.Trace T A.toMarks) (e : C × Bool) (a : Fin (A.numEnds e + 1)) : ℕ :=
  if h : (a : ℕ) = 0 then 0 else Tr.endPlace ⟨e, ⟨a - 1, by omega⟩⟩

/-- The place where a gap ends. -/
def gapTo (Tr : S.Trace T A.toMarks) (e : C × Bool) (a : Fin (A.numEnds e + 1)) : ℕ :=
  if h : (a : ℕ) = A.numEnds e then Tr.rimLength e else Tr.endPlace ⟨e, ⟨a, by omega⟩⟩

/-- A gap has steps, and no endpoint inside. -/
theorem gap_places (e : C × Bool) (a : Fin (A.numEnds e + 1)) :
    Tr.gapFrom e a < Tr.gapTo e a ∧ Tr.gapTo e a ≤ Tr.rimLength e ∧
      ∀ q : Fin (A.numEnds e), Tr.endPlace ⟨e, q⟩ ≤ Tr.gapFrom e a ∨
        Tr.gapTo e a ≤ Tr.endPlace ⟨e, q⟩ := by
  have hmono := Tr.endPlace_strictMono e
  have hmem := fun q : Fin (A.numEnds e) => Tr.endPlace_mem ⟨e, q⟩
  refine ⟨?_, ?_, fun q => ?_⟩
  · simp only [gapFrom, gapTo]
    split_ifs with h1 h2 h2
    · exact Tr.rimLength_pos
    · exact (hmem _).1
    · exact (hmem _).2
    · exact hmono (show (⟨a - 1, by omega⟩ : Fin (A.numEnds e)) < ⟨a, by omega⟩ from
        Fin.mk_lt_mk.2 (by omega))
  · simp only [gapTo]
    split_ifs
    exacts [le_rfl, (hmem _).2.le]
  · simp only [gapFrom, gapTo]
    rcases lt_or_ge (q : ℕ) a with h | h
    · left
      rw [dif_neg (by omega)]
      exact hmono.monotone (show q ≤ (⟨a - 1, by omega⟩ : Fin _) from by
        rw [Fin.le_def]; simp only; omega)
    · right
      rw [dif_neg (by omega)]
      exact hmono.monotone (show (⟨a, by omega⟩ : Fin _) ≤ q from h)

/-- **The place of a half on the boundary.** -/
def dart (h : A.Half) : BoundaryDart R :=
  bif (A.dartEquiv h).2 then
    Tr.bwdDart hR (k := (A.dartEquiv h).1.1)
      (i := Tr.gapTo (A.dartEquiv h).1.1 (A.dartEquiv h).1.2 - 1) (by
        have := Tr.gap_places (A.dartEquiv h).1.1 (A.dartEquiv h).1.2
        omega)
  else
    Tr.fwdDart hR (k := (A.dartEquiv h).1.1)
      (i := Tr.gapFrom (A.dartEquiv h).1.1 (A.dartEquiv h).1.2) (by
        have := Tr.gap_places (A.dartEquiv h).1.1 (A.dartEquiv h).1.2
        omega)

/-- The point of a half and its edge, by the end of its gap. -/
theorem dart_spec (h : A.Half) {e : C × Bool} {a : Fin (A.numEnds e + 1)} {b : Bool}
    (hh : A.dartEquiv h = (⟨e, a⟩, b)) :
    (Tr.dart hR h).1.1 = Tr.rim e (bif b then Tr.gapTo e a else Tr.gapFrom e a) ∧
      (Tr.dart hR h).1.2 ∈ subedges R
        (Tr.rim e (bif b then Tr.gapTo e a - 1 else Tr.gapFrom e a))
        (Tr.rim e ((bif b then Tr.gapTo e a - 1 else Tr.gapFrom e a) + 1)) := by
  have hpl := Tr.gap_places e a
  rw [dart]
  generalize_proofs p₁ p₂
  revert p₁ p₂
  rw [hh]
  intro p₁ p₂
  cases b
  · exact ⟨rfl, Tr.fwdDart_mem hR p₂⟩
  · refine ⟨?_, Tr.bwdDart_mem hR p₁⟩
    show Tr.rim e (Tr.gapTo e a - 1 + 1) = _
    rw [cond_true, Nat.sub_add_cancel (by omega)]

/-- The place and the edge of a half at an endpoint. -/
theorem dart_end (p : A.Endpoint) (b : Bool) :
    (Tr.dart hR (.inl (p, b))).1.1 = Tr.rim p.1 (Tr.endPlace p) ∧
      (Tr.dart hR (.inl (p, b))).1.2 ∈ subedges R
        (Tr.rim p.1 (bif b then Tr.endPlace p - 1 else Tr.endPlace p))
        (Tr.rim p.1 ((bif b then Tr.endPlace p - 1 else Tr.endPlace p) + 1)) := by
  obtain ⟨e, q⟩ := p
  cases b
  · obtain ⟨h1, h2⟩ := Tr.dart_spec hR (.inl (⟨e, q⟩, false)) (e := e) (a := q.succ) (b := false)
      rfl
    have hq : Tr.gapFrom e q.succ = Tr.endPlace ⟨e, q⟩ := by simp [gapFrom]
    rw [cond_false, hq] at h1 h2
    exact ⟨h1, h2⟩
  · obtain ⟨h1, h2⟩ := Tr.dart_spec hR (.inl (⟨e, q⟩, true)) (e := e) (a := q.castSucc) (b := true)
      rfl
    have hq : Tr.gapTo e q.castSucc = Tr.endPlace ⟨e, q⟩ := by
      simp [gapTo, q.isLt.ne]
    simp only [cond_true, hq] at h1 h2
    exact ⟨h1, h2⟩

include hR in
/-- Turning at a point is turning on the boundary. -/
theorem dart_halfTurn (h : A.Half) :
    Tr.dart hR (A.halfTurn h) = boundaryTurn hR.isSurface (Tr.dart hR h) := by
  refine (boundaryTurn_eq hR.isSurface ?_ fun heq => ?_).symm
  · rcases h with ⟨p, b⟩ | ⟨k, _ | _⟩
    · exact (Tr.dart_end hR p (!b)).1.trans (Tr.dart_end hR p b).1.symm
    · show (Tr.dart hR (.inr (Frame.flip k, false))).1.1 = _
      rw [(Tr.dart_spec hR (.inr (Frame.flip k, false)) (e := Frame.flip k) (a := 0) rfl).1,
        (Tr.dart_spec hR (.inr (k, false)) (e := k) (a := 0) rfl).1]
      simp [gapFrom, Tr.rim_zero, S.link_zero]
    · show (Tr.dart hR (.inr (Frame.flip k, true))).1.1 = _
      rw [(Tr.dart_spec hR (.inr (Frame.flip k, true)) (e := F.under.symm (Frame.flip k))
          (a := Fin.last _) rfl).1,
        (Tr.dart_spec hR (.inr (k, true)) (e := F.under.symm k) (a := Fin.last _) rfl).1]
      simp [gapTo, Tr.rim_last, S.link_last]
  rcases h with ⟨⟨e, q⟩, b⟩ | ⟨k, _ | _⟩
  · have h0 := (Tr.endPlace_mem ⟨e, q⟩).1
    have h1 : Tr.endPlace ⟨e, q⟩ < Tr.rimLength e := (Tr.endPlace_mem ⟨e, q⟩).2
    have := (Tr.step_eq hR (k := e) (k' := e) (by cases b <;> simp <;> omega)
      (by cases b <;> simp <;> omega) (Tr.dart_end hR ⟨e, q⟩ (!b)).2
      (heq ▸ (Tr.dart_end hR ⟨e, q⟩ b).2)).2
    cases b <;> simp at this <;> omega
  · have he₁ := (Tr.dart_spec hR (.inr (Frame.flip k, false)) (e := Frame.flip k) (a := 0) rfl).2
    have he₂ := (Tr.dart_spec hR (.inr (k, false)) (e := k) (a := 0) rfl).2
    have := (Tr.step_eq hR (by simp [gapFrom, Tr.rimLength_pos])
      (by simp [gapFrom, Tr.rimLength_pos]) he₁ (heq ▸ he₂ :)).1
    simp [Prod.ext_iff] at this
  · have he₁ := (Tr.dart_spec hR (.inr (Frame.flip k, true)) (e := F.under.symm (Frame.flip k))
      (a := Fin.last _) rfl).2
    have he₂ := (Tr.dart_spec hR (.inr (k, true)) (e := F.under.symm k) (a := Fin.last _) rfl).2
    have := (Tr.step_eq hR (by simp [gapTo, Tr.rimLength_pos]) (by simp [gapTo, Tr.rimLength_pos])
      he₁ (heq ▸ he₂ :)).1
    simp [Prod.ext_iff] at this

include hR in
/-- **The halves follow each other on the boundary as on the link.** -/
theorem isFirstReturn_dart : IsFirstReturn (boundaryNext hR.isSurface) (Tr.dart hR)
    (A.halfLink.trans A.halfTurn) := by
  have hrange : ∀ h : A.Half, ∀ m, m ≤ Tr.rimLength (A.dartEquiv h).1.1 →
      (Tr.dart hR h).1.1 = Tr.rim (A.dartEquiv h).1.1 m →
      (∃ q, m = Tr.endPlace ⟨(A.dartEquiv h).1.1, q⟩) ∨ m = 0 ∨
        m = Tr.rimLength (A.dartEquiv h).1.1 := by
    intro h m hm e
    obtain ⟨⟨⟨e₀, a⟩, b⟩, hh⟩ : ∃ z, A.dartEquiv h = z := ⟨_, rfl⟩
    have hpl := Tr.gap_places e₀ a
    rw [hh] at hm e ⊢
    rw [(Tr.dart_spec hR h hh).1] at e
    have := Tr.rim_injOn e₀ (Set.mem_Iic.2 (by cases b <;> simp <;> omega)) (Set.mem_Iic.2 hm) e
    subst this
    cases b
    · simp only [cond_false, gapFrom]
      split_ifs
      exacts [.inr (.inl rfl), .inl ⟨_, rfl⟩]
    · simp only [cond_true, gapTo]
      split_ifs
      exacts [.inr (.inr rfl), .inl ⟨_, rfl⟩]
  refine ⟨fun h h' hhh => ?_, fun h => ?_⟩
  · obtain ⟨⟨⟨e, a⟩, b⟩, hh⟩ : ∃ z, A.dartEquiv h = z := ⟨_, rfl⟩
    obtain ⟨⟨⟨e', a'⟩, b'⟩, hh'⟩ : ∃ z, A.dartEquiv h' = z := ⟨_, rfl⟩
    obtain ⟨hv, hg⟩ := Tr.dart_spec hR h hh
    obtain ⟨hv', hg'⟩ := Tr.dart_spec hR h' hh'
    have hpl := Tr.gap_places e a
    have hpl' := Tr.gap_places e' a'
    rw [hhh] at hv hg
    obtain ⟨rfl, hj⟩ := Tr.step_eq hR (by cases b <;> simp <;> omega)
      (by cases b' <;> simp <;> omega) hg hg'
    have hvv := Tr.rim_injOn e (Set.mem_Iic.2 (by cases b <;> simp <;> omega))
      (Set.mem_Iic.2 (by cases b' <;> simp <;> omega)) (hv.symm.trans hv')
    have hmono := Tr.endPlace_strictMono e
    refine A.dartEquiv.injective (hh.trans (Eq.trans ?_ hh'.symm))
    have key : ∀ {c c' : Fin (A.numEnds e + 1)}, (c : ℕ) < c' → Tr.gapTo e c ≤ Tr.gapFrom e c' := by
      intro c c' hlt'
      rw [gapTo, gapFrom, dif_neg (by omega), dif_neg (by omega)]
      exact hmono.monotone (show (⟨c, by omega⟩ : Fin (A.numEnds e)) ≤ ⟨c' - 1, by omega⟩ from
        Fin.mk_le_mk.2 (by omega))
    have h1 := hpl.1
    have h1' := hpl'.1
    have hab : b = b' ∧ a = a' := by
      cases b <;> cases b' <;> simp only [cond_false, cond_true] at hj hvv
      · refine ⟨rfl, Fin.ext (le_antisymm ?_ ?_)⟩ <;> by_contra! hlt' <;>
          have := key hlt' <;> omega
      · omega
      · omega
      · refine ⟨rfl, Fin.ext (le_antisymm ?_ ?_)⟩ <;> by_contra! hlt' <;>
          have := key hlt' <;> omega
    rw [hab.1, hab.2]
  obtain ⟨⟨⟨e, a⟩, b⟩, hh⟩ : ∃ z, A.dartEquiv h = z := ⟨_, rfl⟩
  obtain ⟨hfr, hto, hfree⟩ := Tr.gap_places e a
  have hlt : Tr.gapTo e a - 1 < Tr.rimLength e := by omega
  obtain ⟨n, hn, hnext, hmid⟩ := Tr.exists_walk_steps hR (k := e) (i := Tr.gapFrom e a)
    (j := Tr.gapTo e a - 1) (by omega) hlt
  have hend : ∀ m, 0 < m → m < n →
      ((boundaryNext hR.isSurface)^[m] (Tr.fwdDart hR (show Tr.gapFrom e a < Tr.rimLength e by omega))).1.1 ∉
        Set.range fun h' => (Tr.dart hR h').1.1 := by
    rintro m hm hmn ⟨h', he'⟩
    obtain ⟨⟨⟨e', a'⟩, b'⟩, hh'⟩ : ∃ z, A.dartEquiv h' = z := ⟨_, rfl⟩
    have hpl' := Tr.gap_places e' a'
    have hv := (Tr.dart_spec hR h' hh').1
    rcases hmid m hm hmn with ⟨l, hl0, hl1, hl⟩ | hne
    · obtain ⟨rfl, -⟩ := Tr.eq_of_rim_eq hR.isSurface_base (k := e) (i := l) (by omega) (by omega)
        (k' := e') (j := bif b' then Tr.gapTo e' a' else Tr.gapFrom e' a')
        (by cases b' <;> simp <;> omega) (hl.symm.trans (he'.symm.trans hv))
      have hr := hrange h' l
      rw [hh'] at hr
      rcases hr (show l ≤ Tr.rimLength e by omega) (he'.trans hl) with
        ⟨q, hq⟩ | hq | hq
      · have hq' : l = Tr.endPlace ⟨e, q⟩ := hq
        have := hfree q
        omega
      · omega
      · change l = Tr.rimLength e at hq
        omega
    · exact hne e' _ (by cases b' <;> simp <;> omega) (he'.symm.trans hv)
  have hdart : ∀ {b}, A.dartEquiv h = (⟨e, a⟩, b) → Tr.dart hR h =
      bif b then Tr.bwdDart hR hlt else Tr.fwdDart hR (show Tr.gapFrom e a < Tr.rimLength e by omega) := by
    intro b hb
    rw [dart]
    generalize_proofs p₁ p₂
    revert p₁ p₂
    rw [hb]
    intros
    rfl
  have hdart' : ∀ {b}, A.dartEquiv h = (⟨e, a⟩, b) → Tr.dart hR (A.halfLink h) =
      bif !b then Tr.bwdDart hR hlt else Tr.fwdDart hR (show Tr.gapFrom e a < Tr.rimLength e by omega) := by
    intro b hb
    rw [dart]
    generalize_proofs p₁ p₂
    revert p₁ p₂
    rw [A.dartEquiv_halfLink, hb]
    intros
    rfl
  have hgoal : Tr.dart hR ((A.halfLink.trans A.halfTurn) h) =
      boundaryTurn hR.isSurface (Tr.dart hR (A.halfLink h)) := Tr.dart_halfTurn hR _
  refine ⟨n, hn, ?_, fun m hm hmn ⟨h', he'⟩ => ?_⟩
  · rw [hgoal, hdart hh, hdart' hh]
    cases b
    · exact hnext
    · have := iterate_reverse hR.isSurface hnext n le_rfl
      rwa [Nat.sub_self, iterate_zero, id_eq] at this
  · cases b
    · exact hend m hm hmn ⟨h', by rw [hdart hh] at he'; exact congrArg (fun z => z.1.1) he'⟩
    · refine hend (n - m) (by omega) (by omega) ⟨h', ?_⟩
      rw [hdart hh, cond_true, iterate_reverse hR.isSurface hnext m (by omega)] at he'
      exact (congrArg (fun z => z.1.1) he').trans (boundaryTurn_fst _ _)

end Trace

end Canon.Flyping.FrameCells
