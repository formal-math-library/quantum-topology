import Canon.Other.Proofs.Knot.Diagram.Plane
import Canon.Other.Proofs.Knot.Virtual.Basic
import Canon.Other.Proofs.Lemmas.Knot.GaussMoves
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.CircleGap
import Canon.Other.Proofs.Lemmas.Knot.Reidemeister.Triangle

/-!
# Gauss diagrams of crossings placed on circles

Crossings whose visits have places on parametrised circles, together with a sign for each, give a
Gauss diagram, and two such placings that keep the order of the places give isomorphic diagrams.
Visits that are neighbours on their circles give the three moves.
-/

noncomputable section

open Set

namespace Canon.GaussDiagram

variable {n : ℕ}

/-- The ends of the arrows sit at the distinct places `v` on `n` circles, each followed by the
first one forwards from it, and the circles without places are counted. -/
structure FollowsParameters (G : GaussDiagram) (v : Fin G.numArrows × Bool → Fin n × ℝ) : Prop where
  eq_of_sameParam : ∀ x y, SameParam (v x) (v y) → x = y
  next_component : ∀ x, (v (G.next x)).1 = (v x).1
  next_le : ∀ x z, (v z).1 = (v x).1 →
    circleGap (v x).2 (v (G.next x)).2 ≤ circleGap (v x).2 (v z).2
  numEmptyCircles_eq : G.numEmptyCircles = Nat.card {i : Fin n // ∀ x, (v x).1 ≠ i}

/-- The diagram has an arrow for each crossing, with the sign `s` and the ends at the places
`P`, the upper one first. -/
def IsReadFrom (G : GaussDiagram) {C : Type*} (P : C × Bool → Fin n × ℝ) (s : C → Bool) : Prop :=
  ∃ e : Fin G.numArrows ≃ C, (∀ a, G.isPositive a = s (e a)) ∧
    G.FollowsParameters (P ∘ Prod.map e id)

/-- Two visits are neighbours: a short window on their circle holds both and no other visit. -/
def IsNeighbourPair {α : Type*} (P : α → Fin n × ℝ) (x y : α) : Prop :=
  (P y).1 = (P x).1 ∧ ∃ l r : ℝ, r < l + 1 ∧ (P x).2 ∈ Icc l r ∧ (P y).2 ∈ Icc l r ∧
    (P x).2 ≠ (P y).2 ∧
    ∀ z, z ≠ x → z ≠ y → (P z).1 = (P x).1 → ∀ k : ℤ, (P z).2 + k ∉ Icc l r

namespace FollowsParameters

variable {G : GaussDiagram} {v : Fin G.numArrows × Bool → Fin n × ℝ}

lemma component_iterate (h : G.FollowsParameters v) (x : Fin G.numArrows × Bool) (k : ℕ) :
    (v (G.next^[k] x)).1 = (v x).1 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', h.next_component, ih]

lemma next_lt (h : G.FollowsParameters v) {x z : Fin G.numArrows × Bool}
    (hz : (v z).1 = (v x).1) (hne : z ≠ G.next x) :
    circleGap (v x).2 (v (G.next x)).2 < circleGap (v x).2 (v z).2 :=
  (h.next_le x z hz).lt_of_ne fun he => hne (h.eq_of_sameParam _ _
    ⟨hz.trans (h.next_component x).symm, exists_eq_add_of_circleGap_eq he⟩)

/-- A place nearer than all others is the next one. -/
lemma next_eq_of_lt (h : G.FollowsParameters v) {x y : Fin G.numArrows × Bool}
    (hy : ∀ z, (v z).1 = (v x).1 → z ≠ y →
      circleGap (v x).2 (v y).2 < circleGap (v x).2 (v z).2) (hc : (v y).1 = (v x).1) :
    G.next x = y := by
  by_contra hne
  exact (hy _ (h.next_component x) hne).not_ge (h.next_le x y hc)

/-- Every place on the circle of `x` is reached from `x`, the places in between being nearer. -/
lemma exists_iterate (h : G.FollowsParameters v) {x z : Fin G.numArrows × Bool}
    (hz : (v z).1 = (v x).1) :
    ∃ k : ℕ, 0 < k ∧ G.next^[k] x = z ∧
      ∀ j : ℕ, 0 < j → j < k →
        circleGap (v x).2 (v (G.next^[j] x)).2 < circleGap (v x).2 (v z).2 := by
  classical
  let B : Fin G.numArrows × Bool → Finset (Fin G.numArrows × Bool) := fun w =>
    Finset.univ.filter fun u => (v u).1 = (v w).1 ∧
      circleGap (v w).2 (v u).2 < circleGap (v w).2 (v z).2
  suffices key : ∀ (m : ℕ) (w : Fin G.numArrows × Bool), (B w).card ≤ m → (v z).1 = (v w).1 →
      ∃ k : ℕ, 0 < k ∧ G.next^[k] w = z ∧ ∀ j : ℕ, 0 < j → j < k →
        circleGap (v w).2 (v (G.next^[j] w)).2 < circleGap (v w).2 (v z).2 from
    key _ x le_rfl hz
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro w hm hw
    by_cases hu : G.next w = z
    · exact ⟨1, one_pos, hu, fun j hj hj' => absurd hj (by omega)⟩
    set u := G.next w
    have hlt := h.next_lt hw (Ne.symm hu)
    have hadd : ∀ {q}, circleGap (v u).2 (v q).2 < circleGap (v u).2 (v z).2 →
        circleGap (v w).2 (v q).2 < circleGap (v w).2 (v z).2 := fun {q} hq => by
      rw [circleGap_sub hlt] at hq
      rw [circleGap_add (b := (v u).2)]
      · linarith
      · linarith [circleGap_le_one (v w).2 (v z).2]
    have hmem : u ∈ B w := Finset.mem_filter.2 ⟨Finset.mem_univ _, h.next_component w, hlt⟩
    have hsub : B u ⊆ (B w).erase u := fun q hq => by
      obtain ⟨hq₁, hq₂⟩ := (Finset.mem_filter.1 hq).2
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_filter.2
        ⟨Finset.mem_univ _, hq₁.trans (h.next_component w), hadd hq₂⟩⟩
      rintro rfl
      rw [circleGap_self] at hq₂
      exact (circleGap_le_one _ _).not_gt hq₂
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hmem] at hcard
    have := Finset.card_pos.2 ⟨u, hmem⟩
    obtain ⟨k, -, hkz, hkb⟩ := ih (m - 1) (by omega) u (by omega)
      (hw.trans (h.next_component w).symm)
    refine ⟨k + 1, by omega, hkz, fun j hj hjk => ?_⟩
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    rw [Function.iterate_succ_apply]
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact hlt
    · exact hadd (hkb i hi (by omega))

/-- A diagram of places on `n` circles has `n` circles. -/
lemma numCircles_eq (h : G.FollowsParameters v) : G.numCircles = n := by
  classical
  rw [numCircles_eq_card_quotient, h.numEmptyCircles_eq]
  let f : Quotient G.circleSetoid → {i : Fin n // ∃ x, (v x).1 = i} :=
    Quotient.lift (fun x => ⟨(v x).1, x, rfl⟩) fun x y hxy => by
      obtain ⟨k, rfl⟩ := circleSetoid_iff.1 hxy
      exact Subtype.ext (h.component_iterate x k).symm
  have hf : Function.Bijective f := by
    refine ⟨fun p q => ?_, fun ⟨i, x, hx⟩ => ⟨Quotient.mk _ x, Subtype.ext hx⟩⟩
    induction p using Quotient.ind with
    | _ x => induction q using Quotient.ind with
      | _ y =>
        intro hxy
        obtain ⟨k, -, hk, -⟩ := h.exists_iterate (x := x) (z := y)
          (Subtype.ext_iff.1 hxy).symm
        exact Quotient.sound (circleSetoid_iff.2 ⟨k, hk⟩)
  rw [Nat.card_congr (Equiv.ofBijective f hf),
    Nat.card_congr (Equiv.subtypeEquivRight fun i =>
      (not_exists (p := fun x => (v x).1 = i)).symm), ← Nat.card_sum,
    Nat.card_congr (Equiv.sumCompl _), Nat.card_fin]

/-- Neighbours follow each other directly. -/
lemma next_eq_of_isNeighbourPair (h : G.FollowsParameters v) {x y : Fin G.numArrows × Bool}
    (hxy : IsNeighbourPair v x y) (hlt : (v x).2 < (v y).2) : G.next x = y := by
  obtain ⟨hc, l, r, hlr, hx, hy, -, hout⟩ := hxy
  refine h.next_eq_of_lt (fun z hz hzy => circleGap_lt_of_eq_or_notMem hx.1 hlt hy.2 hlr ?_) hc
  rcases eq_or_ne z x with rfl | hzx
  exacts [.inl rfl, .inr (hout z hzx hzy hz)]

/-- Places that keep their circles and the whole parts of their differences keep their order. -/
lemma gap_lt_of_floor {α : Type*} {w : α → Fin n × ℝ}
    (hw : ∀ x y, SameParam (w x) (w y) → x = y) {w' : α → Fin n × ℝ}
    (hw' : ∀ x y, SameParam (w' x) (w' y) → x = y) (hcomp : ∀ x, (w' x).1 = (w x).1)
    (hfloor : ∀ x y, (w x).1 = (w y).1 → x ≠ y →
      ⌊(w y).2 - (w x).2⌋ = ⌊(w' y).2 - (w' x).2⌋)
    {x y z : α} (hy : (w y).1 = (w x).1) (hz : (w z).1 = (w x).1)
    (h : circleGap (w x).2 (w y).2 < circleGap (w x).2 (w z).2) :
    circleGap (w' x).2 (w' y).2 < circleGap (w' x).2 (w' z).2 := by
  have hxy : x ≠ y := by
    rintro rfl
    rw [circleGap_self] at h
    exact h.not_ge (circleGap_le_one _ _)
  have hn : ∀ {u : α → Fin n × ℝ}, (∀ a b, SameParam (u a) (u b) → a = b) → ∀ {q},
      (u q).1 = (u x).1 → x ≠ q → ¬ ∃ k : ℤ, (u x).2 = (u q).2 + k :=
    fun {u} hu {q} hq hne hk => hne (hu q x ⟨hq, hk⟩).symm
  have hy' := hn hw' (q := y) (by rw [hcomp, hcomp, hy]) hxy
  rcases eq_or_ne x z with rfl | hxz
  · rw [circleGap_self]
    exact circleGap_lt_one hy'
  have hz' := hn hw' (q := z) (by rw [hcomp, hcomp, hz]) hxz
  rw [circleGap_lt_iff (hn hw hy hxy) (hn hw hz hxz)] at h
  rw [circleGap_lt_iff hy' hz']
  have hyz : z ≠ y := fun e => by simp [e] at h
  rwa [← hfloor x y hy.symm hxy, ← hfloor x z hz.symm hxz, ← hfloor z y (hz.trans hy.symm) hyz]

variable {G' : GaussDiagram} {v' : Fin G'.numArrows × Bool → Fin n × ℝ}

/-- Keeping the order of a part of the places erases the rest. -/
lemma isErasure_of_floor (h : G.FollowsParameters v) (h' : G'.FollowsParameters v')
    (e : Fin G'.numArrows ↪ Fin G.numArrows) {S : Finset (Fin G.numArrows)}
    (hS : ∀ a, a ∈ range e ↔ a ∉ S) (hsign : ∀ a, G'.isPositive a = G.isPositive (e a))
    (hcomp : ∀ x, (v (Prod.map e id x)).1 = (v' x).1)
    (hfloor : ∀ x y, (v' x).1 = (v' y).1 → x ≠ y →
      ⌊(v' y).2 - (v' x).2⌋ = ⌊(v (Prod.map e id y)).2 - (v (Prod.map e id x)).2⌋) :
    G.IsErasure G' S := by
  refine ⟨h'.numCircles_eq.trans h.numCircles_eq.symm, e, hS, hsign, fun x => ?_⟩
  set y := G'.next x
  have hinj := e.injective.prodMap (Function.injective_id (α := Bool))
  have hy : (v (Prod.map e id y)).1 = (v (Prod.map e id x)).1 := by
    rw [hcomp, hcomp, h'.next_component]
  obtain ⟨k, hk, hky, hbefore⟩ := h.exists_iterate hy
  refine ⟨k, hk, hky, fun j hj hjk => by_contra fun hmem => ?_⟩
  obtain ⟨a, ha⟩ := (hS _).2 hmem
  set q := G.next^[j] (Prod.map e id x) with hq_def
  have hq : Prod.map e id (a, q.2) = q := Prod.ext ha rfl
  have hlt := hbefore j hj hjk
  rw [← hq_def, ← hq] at hlt
  have hzc : (v' (a, q.2)).1 = (v' x).1 := by
    rw [← hcomp, ← hcomp, hq]
    exact h.component_iterate _ j
  refine hlt.not_gt (gap_lt_of_floor (w := v') (w' := v ∘ Prod.map e id) h'.eq_of_sameParam
    (fun p q hpq => hinj (h.eq_of_sameParam _ _ hpq)) hcomp hfloor (h'.next_component x) hzc
    (h'.next_lt hzc fun he => ?_))
  rw [he] at hlt
  exact lt_irrefl _ hlt

/-- Keeping the order of all places gives an isomorphic diagram. -/
lemma isIso_of_floor (h : G.FollowsParameters v) (h' : G'.FollowsParameters v')
    (e : Fin G.numArrows ≃ Fin G'.numArrows) (hsign : ∀ a, G'.isPositive (e a) = G.isPositive a)
    (hcomp : ∀ x, (v' (Prod.map e id x)).1 = (v x).1)
    (hfloor : ∀ x y, (v x).1 = (v y).1 → x ≠ y →
      ⌊(v y).2 - (v x).2⌋ = ⌊(v' (Prod.map e id y)).2 - (v' (Prod.map e id x)).2⌋) :
    G.IsIso G' := by
  have hinj := e.injective.prodMap (Function.injective_id (α := Bool))
  refine ⟨?_, e, hsign, fun x => h'.next_eq_of_lt (fun z hz hne => ?_) ?_⟩
  · rw [h.numEmptyCircles_eq, h'.numEmptyCircles_eq]
    refine Nat.card_congr (Equiv.subtypeEquivRight fun i => ⟨fun hi x => ?_, fun hi x => ?_⟩)
    · simpa [← hcomp (e.symm x.1, x.2)] using hi (e.symm x.1, x.2)
    · rw [← hcomp x]
      exact hi _
  · obtain ⟨u, rfl⟩ : ∃ u, Prod.map e id u = z := ⟨(e.symm z.1, z.2), by simp⟩
    rw [hcomp, hcomp] at hz
    exact gap_lt_of_floor (w := v) (w' := v' ∘ Prod.map e id) h.eq_of_sameParam
      (fun p q hpq => hinj (h'.eq_of_sameParam _ _ hpq)) hcomp hfloor (h.next_component x) hz
      (h.next_lt hz fun he => hne (by rw [he]))
  · rw [hcomp, hcomp, h.next_component]

end FollowsParameters

section ReadFrom

variable {C : Type*} {G G' : GaussDiagram} {P : C × Bool → Fin n × ℝ} {s : C → Bool}

/-- Separate places of finitely many crossings are read as a diagram. -/
theorem exists_isReadFrom [Finite C] (P : C × Bool → Fin n × ℝ) (s : C → Bool)
    (hP : ∀ x y, SameParam (P x) (P y) → x = y) : ∃ G : GaussDiagram, G.IsReadFrom P s := by
  obtain ⟨m, ⟨e⟩⟩ := Finite.exists_equiv_fin C
  set v := P ∘ Prod.map e.symm (id : Bool → Bool)
  have hv : ∀ x y, SameParam (v x) (v y) → x = y := fun x y h =>
    (e.symm.injective.prodMap Function.injective_id) (hP _ _ h)
  obtain ⟨σ, hσ⟩ := exists_equiv_next v fun x y h ⟨k, hk⟩ => (hv y x ⟨h.symm, k, hk⟩).symm
  exact ⟨⟨m, Nat.card {i : Fin n // ∀ x, (v x).1 ≠ i}, σ, fun a => s (e.symm a)⟩, e.symm,
    fun _ => rfl, hv, fun x => (hσ x).1, fun x z hz => (hσ x).2 z hz, rfl⟩

/-- Other representatives of the same places read the same diagram. -/
lemma IsReadFrom.congr (h : G.IsReadFrom P s) {P' : C × Bool → Fin n × ℝ}
    (hP : ∀ x, SameParam (P x) (P' x)) : G.IsReadFrom P' s := by
  obtain ⟨e, hs, h₁, h₂, h₃, h₄⟩ := h
  have hc : ∀ x, ((P' ∘ Prod.map e id) x).1 = ((P ∘ Prod.map e id) x).1 := fun x => (hP _).1.symm
  have hgap : ∀ x y, circleGap ((P' ∘ Prod.map e id) x).2 ((P' ∘ Prod.map e id) y).2 =
      circleGap ((P ∘ Prod.map e id) x).2 ((P ∘ Prod.map e id) y).2 := fun x y => by
    obtain ⟨-, k, hk⟩ := hP (Prod.map e id x)
    obtain ⟨-, l, hl⟩ := hP (Prod.map e id y)
    simp only [Function.comp_apply, hk, hl, circleGap_add_int_left, circleGap_add_int_right]
  refine ⟨e, hs, fun x y hxy => h₁ x y ((hP _).trans (hxy.trans (hP _).symm)), fun x => ?_,
    fun x z hz => ?_, ?_⟩
  · rw [hc, hc]
    exact h₂ x
  · rw [hgap, hgap]
    exact h₃ x z (by rwa [hc, hc] at hz)
  · rw [h₄]
    exact Nat.card_congr (Equiv.subtypeEquivRight fun i => by simp only [hc])

/-- Renumbering the crossings reads the same diagram. -/
lemma IsReadFrom.reindex (h : G.IsReadFrom P s) {C' : Type*} (f : C ≃ C')
    {P' : C' × Bool → Fin n × ℝ} {s' : C' → Bool} (hP : ∀ c b, P' (f c, b) = P (c, b))
    (hs : ∀ c, s' (f c) = s c) : G.IsReadFrom P' s' := by
  obtain ⟨e, hse, hv⟩ := h
  refine ⟨e.trans f, fun a => (hse a).trans (hs _).symm, ?_⟩
  rwa [show P' ∘ Prod.map (e.trans f) id = P ∘ Prod.map e id from funext fun x => hP _ _]

/-- Crossings with one sign and one order of places read isomorphic diagrams. -/
theorem IsReadFrom.isIso_of_floor {P' : C × Bool → Fin n × ℝ} (h : G.IsReadFrom P s)
    (h' : G'.IsReadFrom P' s) (hcomp : ∀ x, (P' x).1 = (P x).1)
    (hfloor : ∀ x y, (P x).1 = (P y).1 → x ≠ y →
      ⌊(P y).2 - (P x).2⌋ = ⌊(P' y).2 - (P' x).2⌋) : G.IsIso G' := by
  obtain ⟨e, hs, hv⟩ := h
  obtain ⟨e', hs', hv'⟩ := h'
  refine hv.isIso_of_floor hv' (e.trans e'.symm) (fun a => by simp [hs, hs'])
    (fun x => ?_) fun x y hxy hne => ?_
  · simpa [Prod.map] using hcomp (Prod.map e id x)
  · simpa [Prod.map] using hfloor _ _ hxy fun he =>
      hne ((e.injective.prodMap Function.injective_id) he)

/-- A further crossing whose two visits are neighbours gives a first move. -/
theorem IsReadFrom.isFirstMove {Q : Option C × Bool → Fin n × ℝ} {t : Option C → Bool}
    (h : G.IsReadFrom Q t) (h' : G'.IsReadFrom P s) (hs : ∀ c, t (some c) = s c)
    (hcomp : ∀ c b, (Q (some c, b)).1 = (P (c, b)).1)
    (hfloor : ∀ x y : C × Bool, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(Q (Prod.map some id y)).2 - (Q (Prod.map some id x)).2⌋)
    {b : Bool} (hpair : IsNeighbourPair Q (none, b) (none, !b))
    (hlt : (Q (none, b)).2 < (Q (none, !b)).2) : G.IsFirstMove G' := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨e', he', hv'⟩ := h'
  let ι : Fin G'.numArrows ↪ Fin G.numArrows :=
    ⟨fun a => e.symm (some (e' a)),
      e.symm.injective.comp ((Option.some_injective C).comp e'.injective)⟩
  have hι : ∀ a, e (ι a) = some (e' a) := fun a => e.apply_symm_apply _
  have hrange : ∀ a, a ∈ range ι ↔ a ∉ ({e.symm none} : Finset _) := fun a => by
    rw [Finset.mem_singleton]
    refine ⟨fun ⟨c, hc⟩ he => by simp [← hc, ι] at he, fun ha => ?_⟩
    obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.1 fun h0 => ha (e.eq_symm_apply.2 h0)
    exact ⟨e'.symm c, by simp [ι, ← hc]⟩
  refine ⟨e.symm none, b, hv.next_eq_of_isNeighbourPair ?_ (by simpa using hlt),
    hv.isErasure_of_floor hv' ι hrange (fun a => by rw [he, he', hι, hs])
      (fun x => ?_) fun x y hxy hne => ?_⟩
  · obtain ⟨hc, l, r, hlr, hx, hy, hne, hout⟩ := hpair
    exact ⟨by simpa using hc, l, r, hlr, by simpa using hx, by simpa using hy, by simpa using hne,
      fun z hzx hzy hz => hout _ (fun h0 => hzx (by simpa [Prod.map, Prod.ext_iff,
        e.eq_symm_apply] using h0)) (fun h0 => hzy (by simpa [Prod.map, Prod.ext_iff,
        e.eq_symm_apply] using h0)) (by simpa using hz)⟩
  · simpa [Prod.map, hι] using hcomp (e' x.1) x.2
  · simpa [Prod.map, hι] using hfloor _ _ hxy fun h0 =>
      hne ((e'.injective.prodMap Function.injective_id) h0)

/-- Two further crossings of opposite signs whose upper visits and whose lower visits are
neighbours give a second move. -/
theorem IsReadFrom.isSecondMove {Q : (C ⊕ Bool) × Bool → Fin n × ℝ} {t : C ⊕ Bool → Bool}
    (h : G.IsReadFrom Q t) (h' : G'.IsReadFrom P s) (hs : ∀ c, t (.inl c) = s c)
    (hcomp : ∀ c b, (Q (.inl c, b)).1 = (P (c, b)).1)
    (hfloor : ∀ x y : C × Bool, (P x).1 = (P y).1 → x ≠ y → ⌊(P y).2 - (P x).2⌋ =
      ⌊(Q (Prod.map .inl id y)).2 - (Q (Prod.map .inl id x)).2⌋)
    (hsign : t (.inr false) ≠ t (.inr true))
    (hpair : ∀ β, IsNeighbourPair Q (.inr false, β) (.inr true, β)) : G.IsSecondMove G' := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨e', he', hv'⟩ := h'
  let ι : Fin G'.numArrows ↪ Fin G.numArrows :=
    ⟨fun a => e.symm (.inl (e' a)),
      e.symm.injective.comp ((Sum.inl_injective (β := Bool)).comp e'.injective)⟩
  have hι : ∀ a, e (ι a) = .inl (e' a) := fun a => e.apply_symm_apply _
  have hrange : ∀ a, a ∈ range ι ↔
      a ∉ ({e.symm (.inr false), e.symm (.inr true)} : Finset _) := fun a => by
    simp only [Finset.mem_insert, Finset.mem_singleton, e.eq_symm_apply]
    refine ⟨fun ⟨c, hc⟩ => by simp [← hc, hι], fun ha => ?_⟩
    rcases hc : e a with c | b
    · exact ⟨e'.symm c, by simp [ι, ← hc]⟩
    · cases b <;> simp [hc] at ha
  have hadj : ∀ β, G.AreAdjacent (e.symm (.inr false), β) (e.symm (.inr true), β) := fun β => by
    obtain ⟨hc, l, r, hlr, hx, hy, hne, hout⟩ := hpair β
    have hz : ∀ z : Fin G.numArrows × Bool, ∀ b, z ≠ (e.symm (.inr b), β) →
        Prod.map e id z ≠ (.inr b, β) := fun z b hz h0 => hz (by
      simpa [Prod.map, Prod.ext_iff, e.eq_symm_apply] using h0)
    rcases hne.lt_or_gt with hlt | hlt
    · exact .inl (hv.next_eq_of_isNeighbourPair ⟨by simpa using hc, l, r, hlr, by simpa using hx,
        by simpa using hy, by simpa using hne, fun z hzx hzy hzc =>
          hout _ (hz z _ hzx) (hz z _ hzy) (by simpa using hzc)⟩ (by simpa using hlt))
    · exact .inr (hv.next_eq_of_isNeighbourPair ⟨by simpa using hc.symm, l, r, hlr,
        by simpa using hy, by simpa using hx, by simpa using hne.symm, fun z hzx hzy hzc =>
          hout _ (hz z _ hzy) (hz z _ hzx) ((by simpa using hzc : _ = _).trans hc)⟩
        (by simpa using hlt))
  refine ⟨_, _, e.symm.injective.ne (by simp), by simpa [he] using hsign, hadj true, hadj false,
    hv.isErasure_of_floor hv' ι hrange (fun a => by rw [he, he', hι, hs])
      (fun x => ?_) fun x y hxy hne => ?_⟩
  · simpa [Prod.map, hι] using hcomp (e' x.1) x.2
  · simpa [Prod.map, hι] using hfloor _ _ hxy fun h0 =>
      hne ((e'.injective.prodMap Function.injective_id) h0)

open LinkDiagram in
/-- Three crossings whose visits are neighbours in pairs on three strands, placed as those of
three straight lines, give a third move when the pairs change places. -/
theorem IsReadFrom.isThirdMove [DecidableEq C] {P' : C × Bool → Fin n × ℝ}
    (h : G.IsReadFrom P s) (h' : G'.IsReadFrom P' s) {c₁ c₂ c₃ : C} (h₁₂ : c₁ ≠ c₂)
    (h₂₃ : c₂ ≠ c₃) (h₁₃ : c₁ ≠ c₃) (hT : IsNeighbourPair P (c₁, true) (c₂, true))
    (hM : IsNeighbourPair P (c₁, false) (c₃, true))
    (hB : IsNeighbourPair P (c₂, false) (c₃, false))
    (hMB : decide ((P (c₁, false)).2 < (P (c₃, true)).2) =
      decide ((P (c₂, false)).2 < (P (c₃, false)).2) ↔ s c₁ = s c₂)
    (hTM : decide ((P (c₁, true)).2 < (P (c₂, true)).2) =
      decide ((P (c₁, false)).2 < (P (c₃, true)).2) ↔ s c₂ = s c₃)
    (hcomp : ∀ x, (P' x).1 = (P (triangleVisits c₁ c₂ c₃ x)).1)
    (hfloor : ∀ x y, (P' x).1 = (P' y).1 → x ≠ y → ⌊(P' y).2 - (P' x).2⌋ =
      ⌊(P (triangleVisits c₁ c₂ c₃ y)).2 - (P (triangleVisits c₁ c₂ c₃ x)).2⌋) :
    G.IsThirdMove G' := by
  obtain ⟨e, he, hv⟩ := h
  obtain ⟨e', he', hv'⟩ := h'
  set a := e.symm c₁
  set b := e.symm c₂
  set c := e.symm c₃
  have hab : a ≠ b := e.symm.injective.ne h₁₂
  have hbc : b ≠ c := e.symm.injective.ne h₂₃
  have hac : a ≠ c := e.symm.injective.ne h₁₃
  -- neighbours follow each other in the order of their places
  have hnext : ∀ x y : C × Bool, IsNeighbourPair P x y →
      if decide ((P x).2 < (P y).2) then G.next (e.symm x.1, x.2) = (e.symm y.1, y.2)
      else G.next (e.symm y.1, y.2) = (e.symm x.1, x.2) := fun x y hxy => by
    obtain ⟨hcy, l, r, hlr, hx, hy, hne, hout⟩ := hxy
    have hz : ∀ (z : Fin G.numArrows × Bool) (u : C × Bool), z ≠ (e.symm u.1, u.2) →
        Prod.map e id z ≠ u := fun z u hz h0 => hz (by simp [← h0])
    by_cases hlt : (P x).2 < (P y).2
    · simp only [hlt, decide_true, if_true]
      exact hv.next_eq_of_isNeighbourPair ⟨by simpa using hcy, l, r, hlr, by simpa using hx,
        by simpa using hy, by simpa using hne, fun z hzx hzy hzc =>
          hout _ (hz z x hzx) (hz z y hzy) (by simpa using hzc)⟩ (by simpa using hlt)
    · simp only [hlt, decide_false, Bool.false_eq_true, if_false]
      exact hv.next_eq_of_isNeighbourPair ⟨by simpa using hcy.symm, l, r, hlr, by simpa using hy,
        by simpa using hx, by simpa using hne.symm, fun z hzx hzy hzc =>
          hout _ (hz z x hzy) (hz z y hzx) ((by simpa using hzc : _ = _).trans hcy)⟩
        (by simpa using (not_lt.1 hlt).lt_of_ne hne.symm)
  have hinj : Function.Injective (Prod.map e (id : Bool → Bool)) :=
    e.injective.prodMap Function.injective_id
  have hmap : ∀ x, Prod.map e id (G.triangleSwap a b c x) =
      triangleVisits c₁ c₂ c₃ (Prod.map e id x) := fun x => by
    have hsw := fun y z w => (hinj.swap_apply y z w).symm
    simp [triangleSwap, triangleVisits, Equiv.Perm.mul_apply, hsw, a, b, c]
  have hσσ : ∀ x, G.triangleSwap a b c (G.triangleSwap a b c x) = x :=
    G.triangleSwap_involutive hab hbc hac
  -- the swapped diagram has the places of the swapped visits
  set H : GaussDiagram :=
    { G with next := G.triangleSwap a b c * G.next * G.triangleSwap a b c }
  have hH : H.FollowsParameters (P ∘ triangleVisits c₁ c₂ c₃ ∘ Prod.map e id) := by
    have hval : ∀ x, (P ∘ triangleVisits c₁ c₂ c₃ ∘ Prod.map e id) x =
        (P ∘ Prod.map e id) (G.triangleSwap a b c x) := fun x => by simp [← hmap]
    refine ⟨fun x y hxy => ?_, fun x => ?_, fun x z hz => ?_, ?_⟩
    · rw [hval, hval] at hxy
      exact (G.triangleSwap a b c).injective (hv.eq_of_sameParam _ _ hxy)
    · rw [hval, hval]
      simpa [H, hσσ] using hv.next_component (G.triangleSwap a b c x)
    · simp only [hval] at hz ⊢
      simpa [H, hσσ] using hv.next_le _ _ hz
    · show G.numEmptyCircles = _
      rw [hv.numEmptyCircles_eq]
      refine Nat.card_congr (Equiv.subtypeEquivRight fun i =>
        ⟨fun hi x => ?_, fun hi x => ?_⟩)
      · rw [hval]
        exact hi _
      · have := hi (G.triangleSwap a b c x)
        rwa [hval, hσσ] at this
  refine ⟨a, b, c, hab, hbc, hac, decide ((P (c₁, true)).2 < (P (c₂, true)).2),
    decide ((P (c₁, false)).2 < (P (c₃, true)).2), decide ((P (c₂, false)).2 < (P (c₃, false)).2),
    hnext _ _ hT, hnext _ _ hM, hnext _ _ hB, by simpa [a, b, he] using hMB,
    by simpa [b, c, he] using hTM,
    hH.isIso_of_floor hv' (e.trans e'.symm) (fun d => by simp [H, he, he']) (fun x => ?_)
      fun x y hxy hne => ?_⟩
  · simpa [Prod.map] using hcomp (Prod.map e id x)
  · have := hfloor (Prod.map e id x) (Prod.map e id y) (by rw [hcomp, hcomp]; exact hxy)
      fun h0 => hne (hinj h0)
    simpa [Prod.map] using this.symm

end ReadFrom

end Canon.GaussDiagram
