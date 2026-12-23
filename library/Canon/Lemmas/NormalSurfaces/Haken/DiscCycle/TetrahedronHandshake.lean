/-
Values on the chords of a regluing, counted in a tetrahedron.
-/
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.InnerSides
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Pairing
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingChords
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.TraceChain

/-!
# Values on chords

Let the segments of the layers have values that are equal along chords, round the points and on
both sides of a face.  In a tetrahedron the segments of one value have two ends each, so among
the places where a layer ends there are evenly many of one value, with any weight of the regions
that is constant along the layer.  When the regluing is tight this holds for every trace curve
alone: there evenly many ends of the kept layer have one value.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.IsSegmentValue`: the values.
* `NormalSurfaces.Haken.Naming.Regluing.markValue`: the segments of one value.
* `NormalSurfaces.Haken.Naming.Regluing.endsIn`, `endMark`: the ends in a tetrahedron.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.IsSegmentValue.sum_endsIn`: the handshake.
* `NormalSurfaces.Haken.Naming.Regluing.IsSegmentValue.sum_endsIn_class`: one curve.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming.Regluing

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2}

/-- Values of the segments, equal along chords, round points and on both sides of a face. -/
structure IsSegmentValue (R : N.Regluing u) {A : Type*} (c : Bool × CellFlag x × ℕ → A) :
    Prop where
  /-- Linked segments have one value. -/
  link : ∀ a b, R.Link a b → c a = c b
  /-- The two faces at a point have one value. -/
  side : ∀ n : R.Node, c (R.nodeSeg (R.sidePerm n)) = c (R.nodeSeg n)
  /-- The two sides of a face have one value. -/
  sheet : ∀ ℓ φ h, Surrounds φ N.arc N.point h → R.mem ℓ (φ, h) = true →
    c (ℓ, g.sheetFlip hx φ, h) = c (ℓ, φ, h)

variable {A : Type*} [DecidableEq A] {R : N.Regluing u} {c : Bool × CellFlag x × ℕ → A}

/-- The segments of a layer with one value. -/
def markValue (R : N.Regluing u) (c : Bool × CellFlag x × ℕ → A) (ℓ : Bool) (a : A)
    (p : CellFlag x × ℕ) : ZMod 2 :=
  if R.mem ℓ p = true ∧ c (ℓ, p) = a then 1 else 0

/-- Whether the segment at an end has one value. -/
def endMark (R : N.Regluing u) (c : Bool × CellFlag x × ℕ → A) (ℓ : Bool) (a : A)
    (p : CellFlag x × ℕ) : ZMod 2 :=
  if c (ℓ, traceSide p (presentSide (R.mem ℓ) p)) = a then 1 else 0

/-- The places in a tetrahedron between arcs and points where a layer ends. -/
theorem finite_endsIn (R : N.Regluing u) (ℓ : Bool) (t : τ) :
    {p : CellFlag x × ℕ | p.1.tetrahedron = t ∧ N.CrossesKind 2 p ∧
      jumpsIn (R.mem ℓ) p}.Finite :=
  (finite_regions (N := N) (finite_setOf_tetrahedron_eq x t)).subset fun _ hp =>
    ⟨hp.1, hp.2.1.isTrace.isRegion.1⟩

/-- The places in a tetrahedron between arcs and points where a layer ends. -/
noncomputable def endsIn (R : N.Regluing u) (ℓ : Bool) (t : τ) : Finset (CellFlag x × ℕ) :=
  (R.finite_endsIn ℓ t).toFinset

/-- Membership in the places of a tetrahedron where a layer ends. -/
theorem mem_endsIn {ℓ : Bool} {t : τ} {p : CellFlag x × ℕ} :
    p ∈ R.endsIn ℓ t ↔ p.1.tetrahedron = t ∧ N.CrossesKind 2 p ∧ jumpsIn (R.mem ℓ) p :=
  Set.Finite.mem_toFinset _

omit R in
/-- A trace and the next number are its two sides. -/
theorem add_traceSide {M : Type*} [AddCommMonoid M] (F : CellFlag x × ℕ → M)
    (p : CellFlag x × ℕ) (j : Bool) :
    F p + F (p.1, p.2 + 1) = F (traceSide p j) + F (traceSide p (!j)) := by
  rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> cases j <;>
    simp [traceSide, h, add_comm]

/-- The twin of an end lies in the same tetrahedron and ends a layer of the same value. -/
theorem IsSegmentValue.twin_end (hc : R.IsSegmentValue c) {ℓ ℓ' : Bool} {p : CellFlag x × ℕ}
    (hk : N.CrossesKind 2 p) (hj : jumpsIn (R.mem ℓ) p) (hj' : jumpsIn (R.mem ℓ') (N.twin p))
    (a : A) :
    (N.twin p).1.tetrahedron = p.1.tetrahedron ∧ N.CrossesKind 2 (N.twin p) ∧
      R.endMark c ℓ' a (N.twin p) = R.endMark c ℓ a p := by
  refine ⟨(twin_face_eq p).1, ?_, ?_⟩
  · exact N.crossesSide_twin (s := 1) (t := 2) hk
  · have h : R.Link (ℓ, traceSide p (presentSide (R.mem ℓ) p))
        (ℓ', traceSide (N.twin p) (presentSide (R.mem ℓ') (N.twin p))) :=
      Or.inr (Or.inr ⟨p, hk, hj, hj', rfl, rfl⟩)
    unfold endMark
    rw [hc.link _ _ h]

/-- The segments of one value at a point, in both faces. -/
theorem IsSegmentValue.markValue_sideFlip (hc : R.IsSegmentValue c) (ℓ : Bool) (a : A)
    (φ : CellFlag x) :
    R.markValue c ℓ a (φ.sideFlip, flagHeight N.point φ.sideFlip) =
      R.markValue c ℓ a (φ, flagHeight N.point φ) := by
  have hm : R.mem ℓ (φ.sideFlip, flagHeight N.point φ.sideFlip) =
      R.mem ℓ (φ, flagHeight N.point φ) := by
    rw [(N.flagHeight_piece_sideFlip φ).2]
    exact (R.patch ℓ (φ, flagHeight N.point φ) _ (Relation.EqvGen.rel _ _
      (Or.inr (Or.inl ⟨(surrounds_self φ N.piece N.point).2, rfl⟩)))).symm
  unfold markValue
  rw [hm]
  by_cases h : R.mem ℓ (φ, flagHeight N.point φ) = true
  · have e : c (ℓ, φ.sideFlip, flagHeight N.point φ.sideFlip) =
        c (ℓ, φ, flagHeight N.point φ) := hc.side ⟨(ℓ, φ), h⟩
    rw [e]
  · rw [if_neg fun e => h e.1, if_neg fun e => h e.1]

/-- The segments of one value round the middle of an arc. -/
theorem IsSegmentValue.markValue_endFlip (hc : R.IsSegmentValue c) (ℓ : Bool) (a : A)
    (φ : CellFlag x) :
    R.markValue c ℓ a (φ.endFlip, flagHeight N.arc φ.endFlip) =
      R.markValue c ℓ a (φ, flagHeight N.arc φ) := by
  rw [(N.flagHeight_piece_endFlip φ).2]
  have hm : R.mem ℓ (φ.endFlip, flagHeight N.arc φ) = R.mem ℓ (φ, flagHeight N.arc φ) :=
    (R.patch ℓ (φ, flagHeight N.arc φ) _ (Relation.EqvGen.rel _ _
      (Or.inl ⟨(surrounds_self φ N.piece N.arc).2, rfl⟩))).symm
  unfold markValue
  rw [hm]
  by_cases h : R.mem ℓ (φ, flagHeight N.arc φ) = true
  · rw [hc.link (ℓ, φ, flagHeight N.arc φ) (ℓ, φ.endFlip, flagHeight N.arc φ)
      (Or.inr (Or.inl ⟨rfl, rfl, h⟩))]
  · rw [if_neg fun e => h e.1, if_neg fun e => h e.1]

/-- The segments of one value on both sides of a face. -/
theorem IsSegmentValue.markValue_sheetFlip (hc : R.IsSegmentValue c) (ℓ : Bool) (a : A)
    {φ : CellFlag x} {h : ℕ} (hs : Surrounds φ N.arc N.point h) :
    R.markValue c ℓ a (g.sheetFlip hx φ, h) = R.markValue c ℓ a (φ, h) := by
  unfold markValue
  rw [R.mem_sheetFlip_eq ℓ hs]
  by_cases hm : R.mem ℓ (φ, h) = true
  · rw [hc.sheet ℓ φ h hs hm]
  · rw [if_neg fun e => hm e.1, if_neg fun e => hm e.1]

open scoped Classical in
/-- The segments of one value change at ends alone. -/
theorem IsSegmentValue.markValue_change (hc : R.IsSegmentValue c) (ℓ : Bool) (a : A)
    {p : CellFlag x × ℕ} (hk : N.CrossesKind 2 p) (θ : CellFlag x × ℕ → ZMod 2)
    (hθ : ¬ jumpsIn (R.mem ℓ) p → R.mem ℓ p = true → θ p = θ (p.1, p.2 + 1)) :
    θ p * R.markValue c ℓ a p + θ (p.1, p.2 + 1) * R.markValue c ℓ a (p.1, p.2 + 1) =
      if jumpsIn (R.mem ℓ) p then
        θ (traceSide p (presentSide (R.mem ℓ) p)) * R.endMark c ℓ a p
      else 0 := by
  obtain ⟨φ, v⟩ := p
  split_ifs with hj
  · obtain ⟨hon, hoff⟩ := hj.mem_presentSide
    rw [add_traceSide (fun q => θ q * R.markValue c ℓ a q) (φ, v) (presentSide (R.mem ℓ) (φ, v))]
    simp only [markValue, endMark, hon, hoff, true_and, Bool.false_eq_true, false_and, if_false,
      mul_zero, add_zero]
  · have hm : R.mem ℓ (φ, v + 1) = R.mem ℓ (φ, v) := (not_not.1 hj).symm
    by_cases h : R.mem ℓ (φ, v) = true
    · rw [← hθ hj h]
      have e : c (ℓ, φ, v) = c (ℓ, φ, v + 1) :=
        hc.link _ _ (Or.inl ⟨rfl, hk, h, hm.trans h⟩)
      unfold markValue
      dsimp only
      rw [hm, e]
      exact CharTwo.add_self_eq_zero _
    · unfold markValue
      dsimp only
      rw [hm, if_neg fun e => h e.1, if_neg fun e => h e.1, mul_zero, mul_zero, add_zero]

omit R in
/-- A sum over a finite set that a free involution keeps is zero modulo two. -/
private theorem sum_eq_zero_of_free {X : Type*} (S : Finset X) (σ : X → X)
    (hmem : ∀ y ∈ S, σ y ∈ S) (hinv : ∀ y ∈ S, σ (σ y) = y) (hne : ∀ y ∈ S, σ y ≠ y)
    (F : X → ZMod 2) (hF : ∀ y ∈ S, F (σ y) = F y) : ∑ y ∈ S, F y = 0 :=
  Finset.sum_involution (fun y _ => σ y)
    (fun y hy => by rw [hF y hy]; exact CharTwo.add_self_eq_zero _)
    (fun y hy _ => hne y hy) hmem hinv

/-- **The handshake in a tetrahedron**: a weight of the regions that is constant along a layer
sums to zero over the ends of one value. -/
theorem IsSegmentValue.sum_endsIn (hc : R.IsSegmentValue c) (ℓ : Bool) (t : τ) (a : A)
    (θ : CellFlag x × ℕ → ZMod 2) (hpatch : ∀ p q, N.patchSetoid p q → θ p = θ q)
    (hθ : ∀ p, N.CrossesKind 2 p → ¬ jumpsIn (R.mem ℓ) p → R.mem ℓ p = true →
      θ p = θ (p.1, p.2 + 1)) :
    ∑ p ∈ R.endsIn ℓ t, θ (traceSide p (presentSide (R.mem ℓ) p)) * R.endMark c ℓ a p = 0 := by
  classical
  let G : CellFlag x × ℕ → ZMod 2 := fun p => θ p * R.markValue c ℓ a p
  let F : CellFlag x × ℕ → ZMod 2 := fun p =>
    if N.CrossesKind 2 p then G p + G (p.1, p.2 + 1) else 0
  let Y := (finite_setOf_tetrahedron_eq x t).toFinset
  have hY : ∀ y, y ∈ Y ↔ y.tetrahedron = t := fun y => Set.Finite.mem_toFinset _
  let U := Y.biUnion fun y => (Finset.range (2 * N.total y + 1)).image (Prod.mk y)
  have hU : ∀ p, p ∈ U ↔ p.1 ∈ Y ∧ p.2 ∈ Finset.range (2 * N.total p.1 + 1) := fun p => by
    simp only [U, Finset.mem_biUnion, Finset.mem_image]
    exact ⟨fun ⟨y, hy, v, hv, e⟩ => e ▸ ⟨hy, hv⟩, fun ⟨hy, hv⟩ => ⟨p.1, hy, p.2, hv, rfl⟩⟩
  have hsub : R.endsIn ℓ t ⊆ U := fun p hp => by
    obtain ⟨ht, hk, -⟩ := mem_endsIn.1 hp
    exact (hU p).2 ⟨(hY _).2 ht, Finset.mem_range.2 hk.lt⟩
  calc ∑ p ∈ R.endsIn ℓ t, θ (traceSide p (presentSide (R.mem ℓ) p)) * R.endMark c ℓ a p
      = ∑ p ∈ R.endsIn ℓ t, F p := Finset.sum_congr rfl fun p hp => by
        obtain ⟨-, hk, hj⟩ := mem_endsIn.1 hp
        simp only [F, G, if_pos hk, hc.markValue_change ℓ a hk θ (hθ p hk), if_pos hj]
    _ = ∑ p ∈ U, F p := Finset.sum_subset hsub fun p hp hne => by
        by_cases hk : N.CrossesKind 2 p
        · have hj : ¬ jumpsIn (R.mem ℓ) p := fun hj =>
            hne (mem_endsIn.2 ⟨(hY _).1 ((hU p).1 hp).1, hk, hj⟩)
          simp only [F, G, if_pos hk, hc.markValue_change ℓ a hk θ (hθ p hk), if_neg hj]
        · exact if_neg hk
    _ = ∑ y ∈ Y, N.sideCount (fun k p => if N.CrossesKind k p then G p + G (p.1, p.2 + 1) else 0)
          2 y := Finset.sum_finset_product U Y _ hU
    _ = ∑ y ∈ Y, (G (y, flagHeight N.point y) + G (y, flagHeight N.arc y)) :=
        Finset.sum_congr rfl fun y _ => by
          rw [sideCount_change, show Finset.univ.erase (2 : Fin 3) = {0, 1} by decide,
            Finset.sum_pair (by decide)]
          rfl
    _ = 0 := by
      have hs : ∀ y : CellFlag x, y.sideFlip.tetrahedron = y.tetrahedron := fun y =>
        tetrahedron_flagAt y.edge _ _ _ y.index y.index_lt_edgeCount
      have hpt : ∀ y : CellFlag x, θ (y.sideFlip, flagHeight N.point y.sideFlip) =
          θ (y, flagHeight N.point y) := fun y => by
        rw [(N.flagHeight_piece_sideFlip y).2]
        exact (hpatch (y, flagHeight N.point y) _ (Relation.EqvGen.rel _ _
          (Or.inr (Or.inl ⟨(surrounds_self y N.piece N.point).2, rfl⟩)))).symm
      have harc : ∀ y : CellFlag x, θ (y.endFlip, flagHeight N.arc y.endFlip) =
          θ (y, flagHeight N.arc y) := fun y => by
        rw [(N.flagHeight_piece_endFlip y).2]
        exact (hpatch (y, flagHeight N.arc y) _ (Relation.EqvGen.rel _ _
          (Or.inl ⟨(surrounds_self y N.piece N.arc).2, rfl⟩))).symm
      rw [Finset.sum_add_distrib]
      rw [sum_eq_zero_of_free Y CellFlag.sideFlip
          (fun y hy => (hY _).2 ((hs y).trans ((hY y).1 hy))) (fun y _ => y.sideFlip_sideFlip)
          (fun y _ => (g.isFlagSurface hx).ne₁ y) (fun y => G (y, flagHeight N.point y))
          (fun y _ => by simp only [G, hpt, hc.markValue_sideFlip]),
        sum_eq_zero_of_free Y CellFlag.endFlip (fun y hy => (hY _).2 ((hY y).1 hy :))
          (fun y _ => (g.isFlagSurface hx).invol₀ y)
          (fun y _ => (g.isFlagSurface hx).ne₀ y) (fun y => G (y, flagHeight N.arc y))
          (fun y _ => by simp only [G, harc, hc.markValue_endFlip]), add_zero]

open scoped Classical in
/-- The ends of a copy on one trace curve have one value evenly often. -/
theorem IsSegmentValue.sum_copy_class (hc : R.IsSegmentValue c) (hT : R.IsTight) (t : τ) (a : A)
    {q : CellFlag x × ℕ} (hq : N.IsTrace q.1 q.2) (hj : jumpsIn (R.mem true) q) :
    ∑ p ∈ (R.endsIn true t).filter (fun p => N.traceSetoid q p), R.endMark c true a p = 0 := by
  let r := traceSide q (presentSide (R.mem true) q)
  let θ : CellFlag x × ℕ → ZMod 2 := fun s => if R.componentSetoid true r s then 1 else 0
  have hcomp : ∀ s s', R.componentSetoid true s s' → θ s = θ s' := fun s s' h =>
    if_congr ⟨fun h' => Setoid.trans' _ h' h, fun h' => Setoid.trans' _ h' (Setoid.symm' _ h)⟩
      rfl rfl
  refine Eq.trans ?_ (hc.sum_endsIn true t a θ
    (fun p p' h => hcomp _ _ (Relation.EqvGen.rel _ _ (Or.inl h))) fun p hk hnj _ => ?_)
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun p hp => ?_
    obtain ⟨-, hk, hjp⟩ := mem_endsIn.1 hp
    by_cases hqp : N.traceSetoid q p
    · have hon : R.componentSetoid true r (traceSide p (presentSide (R.mem true) p)) := by
        rw [← (R.presentSide_congr hqp true)]
        exact Relation.EqvGen.rel _ _ (Or.inl (N.patchSetoid_traceSide hqp _))
      rw [if_pos hqp, show θ _ = 1 from if_pos hon, one_mul]
    · rw [if_neg hqp, show θ _ = 0 from if_neg fun h =>
        hqp (hT.copy_boundary q p hq hk.isTrace hj hjp h), zero_mul]
  · refine hcomp _ _ (Relation.EqvGen.rel _ _
      (Or.inr ⟨p, decide (p.2 % 2 = 1), hk.isTrace, hnj, ?_, ?_⟩))
    exacts [(traceSide_lower p.1 p.2).symm, (traceSide_upper p.1 p.2).symm]

open scoped Classical in
/-- The ends of the kept layer on a curve with a copy at the twin have one value evenly often. -/
theorem IsSegmentValue.sum_kept_of_copy (hc : R.IsSegmentValue c) (hT : R.IsTight) (t : τ) (a : A)
    {q : CellFlag x × ℕ} (hq : N.IsTrace q.1 q.2) (hj : jumpsIn (R.mem false) q)
    (hj' : jumpsIn (R.mem true) (N.twin q)) :
    ∑ p ∈ (R.endsIn false t).filter (fun p => N.traceSetoid q p), R.endMark c false a p = 0 := by
  refine Eq.trans ?_ (hc.sum_copy_class hT t a (N.isTrace_twin hq) hj')
  have hfwd : ∀ p ∈ (R.endsIn false t).filter (fun p => N.traceSetoid q p),
      N.twin p ∈ (R.endsIn true t).filter (fun p => N.traceSetoid (N.twin q) p) ∧
        R.endMark c true a (N.twin p) = R.endMark c false a p := fun p hp => by
    simp only [Finset.mem_filter, mem_endsIn] at hp ⊢
    obtain ⟨⟨ht, hk, hjp⟩, hqp⟩ := hp
    have hjp' := (R.jumpsIn_congr (N.twin_traceSetoid hqp) true).1 hj'
    obtain ⟨h₁, h₂, h₃⟩ := hc.twin_end hk hjp hjp' a
    exact ⟨⟨⟨h₁.trans ht, h₂, hjp'⟩, N.twin_traceSetoid hqp⟩, h₃⟩
  refine Finset.sum_nbij' N.twin N.twin (fun p hp => (hfwd p hp).1) (fun p hp => ?_)
    (fun p hp => N.twin_twin ?_) (fun p hp => N.twin_twin ?_) fun p hp => (hfwd p hp).2.symm
  · simp only [Finset.mem_filter, mem_endsIn] at hp ⊢
    obtain ⟨⟨ht, hk, -⟩, hqp⟩ := hp
    have hqp' : N.traceSetoid q (N.twin p) := by
      simpa only [N.twin_twin hq] using N.twin_traceSetoid hqp
    exact ⟨⟨(twin_face_eq p).1.trans ht, N.crossesSide_twin (s := 1) (t := 2) hk,
      (R.jumpsIn_congr hqp' false).1 hj⟩, hqp'⟩
  · exact (mem_endsIn.1 (Finset.mem_filter.1 hp).1).2.1.isTrace
  · exact (mem_endsIn.1 (Finset.mem_filter.1 hp).1).2.1.isTrace

open scoped Classical in
/-- A curve through its twins has evenly many ends of one value. -/
private theorem IsSegmentValue.sum_endsIn_self (hc : R.IsSegmentValue c) (t : τ) (a : A)
    {p₀ : CellFlag x × ℕ} (hj₀ : jumpsIn (R.mem false) p₀)
    (hself : N.traceSetoid p₀ (N.twin p₀)) :
    ∑ p ∈ (R.endsIn false t).filter (fun p => N.traceSetoid p₀ p),
      R.endMark c false a p = 0 := by
  have hclass : ∀ p, N.traceSetoid p₀ p → N.traceSetoid p₀ (N.twin p) := fun p h =>
    Setoid.trans' _ hself (N.twin_traceSetoid h)
  refine sum_eq_zero_of_free _ N.twin (fun p hp => ?_)
    (fun p hp => N.twin_twin (mem_endsIn.1 (Finset.mem_filter.1 hp).1).2.1.isTrace)
    (fun p hp e => twin_fst_ne (mem_endsIn.1 (Finset.mem_filter.1 hp).1).2.1.isTrace
      (congrArg Prod.fst e)) _ fun p hp => ?_
  all_goals
    obtain ⟨hp, hcl⟩ := Finset.mem_filter.1 hp
    obtain ⟨ht, hk, hjp⟩ := mem_endsIn.1 hp
    have hjp' := (R.jumpsIn_congr (hclass p hcl) false).1 hj₀
    obtain ⟨h₁, h₂, h₃⟩ := hc.twin_end hk hjp hjp' a
  · exact Finset.mem_filter.2 ⟨mem_endsIn.2 ⟨h₁.trans ht, h₂, hjp'⟩, hclass p hcl⟩
  · exact h₃

open scoped Classical in
/-- The parity of crossings with one curve, zero on a given side of it. -/
private theorem exists_classParity
    (hsurf : IsExactSurface (endPerm x) (TetrahedralGluing.sidePerm x) (g.sheetPerm hx))
    (p₀ : CellFlag x × ℕ) (i : Bool) :
    ∃ θ : CellFlag x × ℕ → ZMod 2, (∀ p p', N.patchSetoid p p' → θ p = θ p') ∧
      (∀ p j, θ (traceSide p j) + θ (traceSide p (!j)) = if N.traceSetoid p₀ p then 1 else 0) ∧
      θ (traceSide p₀ i) = 0 := by
  obtain ⟨q, hq, hqe, hqs, hqt⟩ := exists_crossingParity (C := N.traceClass p₀) hsurf
    fun p p' h hp => Setoid.trans' N.traceSetoid hp (Relation.EqvGen.rel p p' h)
  have hqpatch : ∀ p p', N.patchSetoid p p' → q p = q p' := by
    intro p p' h
    induction h with
    | rel p p' h =>
      rcases h with ⟨hs, rfl⟩ | ⟨hs, rfl⟩ | ⟨hs, rfl⟩
      exacts [(hqe _ _ hs).symm, (hqs _ _ hs).symm, (hqt _ _ hs).symm]
    | refl p => rfl
    | symm p p' _ ih => exact ih.symm
    | trans p p' p'' _ _ ih ih' => exact ih.trans ih'
  let θ : CellFlag x × ℕ → ZMod 2 := fun r => q r + q (traceSide p₀ i)
  refine ⟨θ, fun p p' h => by simp only [θ, hqpatch p p' h], fun p j => ?_,
    CharTwo.add_self_eq_zero _⟩
  rw [← add_traceSide θ p j]
  obtain ⟨φ, v⟩ := p
  simp only [θ, hq, traceClass, Set.mem_ofPred_eq]
  generalize q (φ, v) = b
  generalize q (traceSide p₀ i) = d
  by_cases h : N.traceSetoid p₀ (φ, v) <;> simp only [h, if_true, if_false] <;>
    revert b d <;> decide

open scoped Classical in
/-- The curves with a copy at the twin count nothing with a weight constant along patches. -/
private theorem IsSegmentValue.sum_weight_of_copy (hc : R.IsSegmentValue c) (hT : R.IsTight)
    (t : τ) (a : A) (p₀ : CellFlag x × ℕ) (θ : CellFlag x × ℕ → ZMod 2)
    (hθpatch : ∀ p p', N.patchSetoid p p' → θ p = θ p') :
    ∑ p ∈ ((R.endsIn false t).filter fun p => ¬ N.traceSetoid p₀ p).filter
        (fun p => jumpsIn (R.mem true) (N.twin p)),
      θ (traceSide p (presentSide (R.mem false) p)) * R.endMark c false a p = 0 := by
  let P : CellFlag x × ℕ → ZMod 2 := fun p => θ (traceSide p (presentSide (R.mem false) p))
  let W := (R.endsIn false t).filter fun p => ¬ N.traceSetoid p₀ p
  show ∑ p ∈ W.filter (fun p => jumpsIn (R.mem true) (N.twin p)), P p * R.endMark c false a p = 0
  set V := W.filter fun p => jumpsIn (R.mem true) (N.twin p) with hV
  rw [← Finset.sum_fiberwise_of_maps_to (g := Quotient.mk N.traceSetoid)
    (t := V.image (Quotient.mk N.traceSetoid)) fun p hp => Finset.mem_image_of_mem _ hp]
  refine Finset.sum_eq_zero fun K hK => ?_
  obtain ⟨q₁, hq₁, rfl⟩ := Finset.mem_image.1 hK
  simp only [hV, W, Finset.mem_filter, mem_endsIn] at hq₁
  obtain ⟨⟨⟨-, hk₁, hjq⟩, hout⟩, hjq'⟩ := hq₁
  have hfib : V.filter (fun p => Quotient.mk N.traceSetoid p = Quotient.mk N.traceSetoid q₁) =
      (R.endsIn false t).filter fun p => N.traceSetoid q₁ p := by
    ext p
    simp only [hV, W, Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1.1, Setoid.symm' _ (Quotient.exact h.2)⟩, fun h => ?_⟩
    exact ⟨⟨⟨h.1, fun e => hout (Setoid.trans' _ e (Setoid.symm' _ h.2))⟩,
      (R.jumpsIn_congr (N.twin_traceSetoid h.2) true).1 hjq'⟩,
      Quotient.sound (Setoid.symm' _ h.2)⟩
  rw [hfib, Finset.sum_congr rfl fun p hp => by
    show P p * R.endMark c false a p = P q₁ * R.endMark c false a p
    have h := (Finset.mem_filter.1 hp).2
    simp only [P]
    rw [← (R.presentSide_congr h false), hθpatch _ _ (N.patchSetoid_traceSide h _)],
    ← Finset.mul_sum, hc.sum_kept_of_copy hT t a hk₁.isTrace hjq hjq', mul_zero]

open scoped Classical in
/-- **On each trace curve evenly many ends of the kept layer have one value**, when the regluing
is tight. -/
theorem IsSegmentValue.sum_endsIn_class (hc : R.IsSegmentValue c) (hT : R.IsTight)
    (hsurf : IsExactSurface (endPerm x) (TetrahedralGluing.sidePerm x) (g.sheetPerm hx))
    (t : τ) (a : A)
    {p₀ : CellFlag x × ℕ} (hp₀ : N.IsTrace p₀.1 p₀.2) (hj₀ : jumpsIn (R.mem false) p₀) :
    ∑ p ∈ (R.endsIn false t).filter (fun p => N.traceSetoid p₀ p),
      R.endMark c false a p = 0 := by
  obtain ⟨ℓ₁, hj₁⟩ := R.twin false p₀ hp₀ hj₀
  cases ℓ₁ with
  | true => exact hc.sum_kept_of_copy hT t a hp₀ hj₀ hj₁
  | false =>
  have hne : ∀ p, N.IsTrace p.1 p.2 → N.twin p ≠ p := fun p hp e =>
    twin_fst_ne hp (congrArg Prod.fst e)
  by_cases hself : N.traceSetoid p₀ (N.twin p₀)
  · exact hc.sum_endsIn_self t a hj₀ hself
  -- the parity of crossings with the curve of `p₀`, zero on its absent side
  obtain ⟨θ, hθpatch, hjump, hθ₀⟩ :=
    exists_classParity hsurf p₀ (!presentSide (R.mem false) p₀)
  have hkept : ∀ r r', R.componentSetoid false r r' → θ r = θ r' := by
    intro r r' h
    induction h with
    | rel r r' h =>
      rcases h with h | ⟨p, j, -, hnj, rfl, rfl⟩
      · exact hθpatch r r' h
      · refine CharTwo.add_eq_zero.1 ((hjump p j).trans (if_neg fun h => hnj ?_))
        exact (R.jumpsIn_congr h false).1 hj₀
    | refl r => rfl
    | symm r r' _ ih => exact ih.symm
    | trans r r' r'' _ _ ih ih' => exact ih.trans ih'
  let P : CellFlag x × ℕ → ZMod 2 := fun p => θ (traceSide p (presentSide (R.mem false) p))
  have hside : ∀ p, ¬ N.traceSetoid p₀ p →
      P p = θ (traceSide p (!presentSide (R.mem false) p)) := fun p h =>
    CharTwo.add_eq_zero.1 ((hjump p _).trans (if_neg h))
  have hzero : ∀ p, N.traceSetoid p₀ p →
      θ (traceSide p (!presentSide (R.mem false) p)) = 0 := fun p h => by
    rw [← (R.presentSide_congr h false),
      ← hθpatch _ _ (N.patchSetoid_traceSide h (!presentSide (R.mem false) p₀))]
    exact hθ₀
  have hone : ∀ p, N.traceSetoid p₀ p → P p = 1 := fun p h => by
    have e := (hjump p (presentSide (R.mem false) p)).trans (if_pos h)
    rwa [hzero p h, add_zero] at e
  have hall := hc.sum_endsIn false t a θ hθpatch fun p hk hnj _ =>
    CharTwo.add_eq_zero.1 ((add_traceSide θ p true).trans
      ((hjump p true).trans (if_neg fun h => hnj ((R.jumpsIn_congr h false).1 hj₀))))
  let W := (R.endsIn false t).filter fun p => ¬ N.traceSetoid p₀ p
  have hW : ∑ p ∈ W, P p * R.endMark c false a p = 0 := by
    rw [← Finset.sum_filter_add_sum_filter_not W fun p => jumpsIn (R.mem true) (N.twin p)]
    rw [hc.sum_weight_of_copy hT t a p₀ θ hθpatch, zero_add]
    -- kept twins have one weight
    set V := W.filter fun p => ¬ jumpsIn (R.mem true) (N.twin p) with hV
    rw [← Finset.sum_filter_add_sum_filter_not V fun p => N.traceSetoid (N.twin p₀) p]
    have hdata : ∀ p ∈ V, p.1.tetrahedron = t ∧ N.CrossesKind 2 p ∧ jumpsIn (R.mem false) p ∧
        ¬ N.traceSetoid p₀ p ∧ jumpsIn (R.mem false) (N.twin p) ∧
        θ (traceSide (N.twin p) (!presentSide (R.mem false) (N.twin p))) = P p := by
      intro p hp
      simp only [hV, W, Finset.mem_filter, mem_endsIn] at hp
      obtain ⟨⟨⟨ht, hk, hjp⟩, hout⟩, hnc⟩ := hp
      obtain ⟨ℓ', hjp'⟩ := R.twin false p hk.isTrace hjp
      cases ℓ' with
      | true => exact absurd hjp' hnc
      | false =>
        exact ⟨ht, hk, hjp, hout, hjp',
          (hkept _ _ (hT.kept_twins p hk.isTrace hjp hjp')).symm.trans (hside p hout).symm⟩
    have hnear : ∑ p ∈ V.filter (fun p => N.traceSetoid (N.twin p₀) p),
        P p * R.endMark c false a p = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨hp, hcl⟩ := Finset.mem_filter.1 hp
      have h' : N.traceSetoid p₀ (N.twin p) := by
        simpa only [N.twin_twin hp₀] using N.twin_traceSetoid hcl
      rw [← (hdata p hp).2.2.2.2.2, hzero _ h', zero_mul]
    rw [hnear, zero_add]
    refine sum_eq_zero_of_free _ N.twin (fun p hp => ?_)
      (fun p hp => N.twin_twin (hdata p (Finset.mem_filter.1 hp).1).2.1.isTrace)
      (fun p hp => hne p (hdata p (Finset.mem_filter.1 hp).1).2.1.isTrace) _ fun p hp => ?_
    all_goals
      obtain ⟨hp, hfar⟩ := Finset.mem_filter.1 hp
      obtain ⟨ht, hk, hjp, hout, hjp', hP⟩ := hdata p hp
      obtain ⟨h₁, h₂, h₃⟩ := hc.twin_end hk hjp hjp' a
      have hout' : ¬ N.traceSetoid p₀ (N.twin p) := fun h => hfar (by
        simpa only [N.twin_twin hk.isTrace] using N.twin_traceSetoid h)
    · refine Finset.mem_filter.2 ⟨?_, fun h => hout ?_⟩
      · simp only [hV, W, Finset.mem_filter, mem_endsIn]
        refine ⟨⟨⟨h₁.trans ht, h₂, hjp'⟩, hout'⟩, fun h => ?_⟩
        rw [N.twin_twin hk.isTrace] at h
        exact Bool.false_ne_true (R.layer_unique hk.isTrace hjp h)
      · simpa only [N.twin_twin hp₀, N.twin_twin hk.isTrace] using N.twin_traceSetoid h
    · show P (N.twin p) * R.endMark c false a (N.twin p) = _
      rw [h₃, hside _ hout', hP]
  rw [← Finset.sum_filter_add_sum_filter_not (R.endsIn false t) fun p => N.traceSetoid p₀ p,
    hW, add_zero] at hall
  refine Eq.trans (Finset.sum_congr rfl fun p hp => ?_) hall
  rw [show θ (traceSide p (presentSide (R.mem false) p)) = 1 from
    hone p (Finset.mem_filter.1 hp).2, one_mul]

end NormalSurfaces.Haken.Naming.Regluing
