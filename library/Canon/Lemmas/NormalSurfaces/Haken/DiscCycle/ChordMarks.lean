/-
The marks of a chord of a regluing in a column.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TwinSheet
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.IntervalColour
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.RegluingState

/-!
# The marks of a chord

Along the stack of a column the two layers of a regluing lie one above the other.  A chord marks
the intervals on it.  Its marks are even round every curve between the arcs and the points, and
the marks at the points below a place of the column are its ends there.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.chordMark`, `positionMark`: the marks of one chord, and
  the same by the places of the layers in a column.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.isEvenAtCurves_positionMark`: even round the curves.
* `NormalSurfaces.Haken.Naming.Regluing.endsBelow_eq_sum`: the ends below a place.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The names of the arcs and of the points of a column. -/
def arcPointNames (C : Column τ) (s : Fin 2) : ℕ → Bool := N.columnNames C s.succ

/-- The arcs and the points of a column have its total. -/
theorem count_arcPointNames (C : Column τ) (s : Fin 2) :
    Nat.count (fun i => N.arcPointNames C s i = true) (edgeCount x C.edge) = N.columnTotal C :=
  N.count_columnNames C s.succ

/-- A curve between arcs and points crosses their side of the flag. -/
theorem crossesSide_of_arcPointNames {C : Column τ} {s t : Fin 2} {k h : ℕ}
    (hk : k < edgeCount x C.edge)
    (hc : ¬ (h < stackHeight (N.arcPointNames C s) k ↔ h < stackHeight (N.arcPointNames C t) k)) :
    CrossesSide (N.columnTrace C k hk h).1 N.arc N.point (N.columnTrace C k hk h).2 := by
  fin_cases s <;> fin_cases t
  · exact absurd Iff.rfl hc
  · exact N.crossesSide_columnTrace (a := 1) (b := 2) hk hc
  · exact N.crossesSide_columnTrace (a := 1) (b := 2) hk fun e => hc e.symm
  · exact absurd Iff.rfl hc

/-- The two sides of a trace in a column are the regions on both sides. -/
theorem traceSide_columnTrace (C : Column τ) {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hh : h < 2 * N.columnTotal C) (j : Bool) :
    traceSide (N.columnTrace C k hk h) j = N.columnRegion C k hk h ∨
      traceSide (N.columnTrace C k hk h) j = N.columnRegion C k hk (h + 1) := by
  simp only [traceSide, columnTrace, columnRegion, Prod.ext_iff, true_and]
  split_ifs <;> omega

/-- The sum over the regions on both sides of a trace in a column. -/
theorem add_columnRegion_succ (C : Column τ) {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hh : h < 2 * N.columnTotal C) (f : CellFlag x × ℕ → ZMod 2) :
    f (N.columnRegion C k hk h) + f (N.columnRegion C k hk (h + 1)) =
      f (N.columnTrace C k hk h) +
        f ((N.columnTrace C k hk h).1, (N.columnTrace C k hk h).2 + 1) := by
  simp only [columnTrace, columnRegion]
  split_ifs
  · rfl
  · rw [add_comm, show 2 * N.columnTotal C - (h + 1) + 1 = 2 * N.columnTotal C - h by omega]

namespace Regluing

variable {N} {u : τ → Fin 4 → ZMod 2} (R : N.Regluing u)

/-- A chord is in the layers along its whole length. -/
theorem mem_eq_of_chord {a b : Bool × CellFlag x × ℕ} (h : R.chordSetoid a b) :
    R.mem a.1 a.2 = R.mem b.1 b.2 := by
  induction h with
  | rel a b h =>
    rcases h with ⟨-, -, ha, hb⟩ | ⟨he, rfl, -⟩ | ⟨p, -, hja, hjb, ha, hb⟩
    · rw [ha, hb]
    · refine R.patch a.1 a.2 _ (Relation.EqvGen.rel _ _ (Or.inl ⟨?_, rfl⟩))
      rw [he]
      exact ⟨min_le_right _ _, le_max_right _ _⟩
    · rw [ha, hb, hja.mem_presentSide.1, hjb.mem_presentSide.1]
  | refl a => rfl
  | symm a b _ ih => exact ih.symm
  | trans a b c _ _ ih ih' => exact ih.trans ih'

open scoped Classical in
/-- The marks of the chord through the interval `r`. -/
noncomputable def chordMark (r s : Bool × CellFlag x × ℕ) : ZMod 2 :=
  if R.chordSetoid r s then 1 else 0

/-- The marks of a chord are constant along every chord. -/
theorem chordMark_congr (r : Bool × CellFlag x × ℕ) {a b : Bool × CellFlag x × ℕ}
    (h : R.chordSetoid a b) : R.chordMark r a = R.chordMark r b := by
  have e : R.chordSetoid r a ↔ R.chordSetoid r b :=
    ⟨fun ha => Setoid.trans' _ ha h, fun hb => Setoid.trans' _ hb (Setoid.symm' _ h)⟩
  classical
  simp only [chordMark, e]

variable {r : Bool × CellFlag x × ℕ} (hr : R.mem r.1 r.2 = true)

include hr

/-- Outside the layers nothing is marked. -/
theorem chordMark_eq_zero {ℓ : Bool} {p : CellFlag x × ℕ} (hs : R.mem ℓ p = false) :
    R.chordMark r (ℓ, p) = 0 := by
  rw [chordMark, if_neg]
  intro h
  have e := R.mem_eq_of_chord h
  rw [hr, hs] at e
  exact Bool.noConfusion e

/-- A layer that does not end at a curve is marked alike on both sides. -/
theorem chordMark_straight {p : CellFlag x × ℕ} (hp : CrossesSide p.1 N.arc N.point p.2)
    {ℓ : Bool} (hj : ¬ jumpsIn (R.mem ℓ) p) :
    R.chordMark r (ℓ, p.1, p.2) = R.chordMark r (ℓ, p.1, p.2 + 1) := by
  have e : R.mem ℓ (p.1, p.2) = R.mem ℓ (p.1, p.2 + 1) := not_not.1 hj
  cases hm : R.mem ℓ (p.1, p.2) with
  | false => rw [R.chordMark_eq_zero hr hm, R.chordMark_eq_zero hr (e ▸ hm)]
  | true =>
    exact R.chordMark_congr r (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, hp, hm, e ▸ hm⟩))

/-- A layer that ends at a curve is marked at most on its side. -/
theorem chordMark_jump {p : CellFlag x × ℕ} {ℓ : Bool} (hj : jumpsIn (R.mem ℓ) p) :
    R.chordMark r (ℓ, p.1, p.2) + R.chordMark r (ℓ, p.1, p.2 + 1) =
      R.chordMark r (ℓ, traceSide p (presentSide (R.mem ℓ) p)) := by
  have h0 := R.chordMark_eq_zero hr hj.mem_presentSide.2
  revert h0
  generalize presentSide (R.mem ℓ) p = j
  rcases Nat.mod_two_eq_zero_or_one p.2 with h | h <;> cases j <;>
    simp +contextual [traceSide, h]

/-- Round a trace and its twin a chord is marked evenly. -/
theorem chordMark_twin {p : CellFlag x × ℕ} (hp : CrossesSide p.1 N.arc N.point p.2) :
    (∑ ℓ : Bool, (R.chordMark r (ℓ, p.1, p.2) + R.chordMark r (ℓ, p.1, p.2 + 1))) +
      ∑ ℓ : Bool, (R.chordMark r (ℓ, (N.twin p).1, (N.twin p).2) +
        R.chordMark r (ℓ, (N.twin p).1, (N.twin p).2 + 1)) = 0 := by
  have ht : N.IsTrace p.1 p.2 := isTrace_of_crossesSide (a := 1) (b := 2) hp
  have hq := N.crossesSide_twin (s := 1) (t := 2) hp
  have ht' := N.isTrace_twin ht
  have key : ∀ {p : CellFlag x × ℕ} {ℓ : Bool}, CrossesSide p.1 N.arc N.point p.2 →
      N.IsTrace p.1 p.2 → jumpsIn (R.mem ℓ) p →
      (∑ ℓ : Bool, (R.chordMark r (ℓ, p.1, p.2) + R.chordMark r (ℓ, p.1, p.2 + 1))) =
        R.chordMark r (ℓ, traceSide p (presentSide (R.mem ℓ) p)) := by
    intro p ℓ hp ht hj
    rw [Finset.sum_eq_single ℓ (fun ℓ' _ hne => ?_) fun h => absurd (Finset.mem_univ ℓ) h]
    · exact R.chordMark_jump hr hj
    · rw [R.chordMark_straight hr hp fun hj' => hne (R.layer_unique ht hj' hj)]
      exact CharTwo.add_self_eq_zero _
  by_cases hj : ∃ ℓ, jumpsIn (R.mem ℓ) p
  · obtain ⟨ℓ, hj⟩ := hj
    obtain ⟨ℓ', hj'⟩ := R.twin ℓ p ht hj
    rw [key hp ht hj, key hq ht' hj', R.chordMark_congr r (Relation.EqvGen.rel
      (ℓ, traceSide p (presentSide (R.mem ℓ) p))
      (ℓ', traceSide (N.twin p) (presentSide (R.mem ℓ') (N.twin p)))
      (Or.inr (Or.inr ⟨p, hp, hj, hj', rfl, rfl⟩)))]
    exact CharTwo.add_self_eq_zero _
  · have hn : ∀ ℓ, ¬ jumpsIn (R.mem ℓ) (N.twin p) := fun ℓ hj' => hj <| by
      obtain ⟨ℓ', h⟩ := R.twin ℓ _ ht' hj'
      rw [N.twin_twin ht] at h
      exact ⟨ℓ', h⟩
    rw [Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero] <;> intro ℓ _
    · rw [R.chordMark_straight hr hq (hn ℓ)]
      exact CharTwo.add_self_eq_zero _
    · rw [R.chordMark_straight hr hp fun h => hj ⟨ℓ, h⟩]
      exact CharTwo.add_self_eq_zero _

omit hr

/-- The copy of the sheet `k` of a column lies above it. -/
def copyAbove (C : Column τ) (k : ℕ) : Bool :=
  decide (u C.edge.1.1 C.edge.1.2.1 + (k + 1 : ℕ) = R.side₀)

/-- The marks of a layer in a column. -/
noncomputable def layerMark (r : Bool × CellFlag x × ℕ) (C : Column τ) (k h : ℕ) (ℓ : Bool) :
    ZMod 2 :=
  if hk : k < edgeCount x C.edge then R.chordMark r (ℓ, N.columnRegion C k hk h) else 0

/-- The marks by the places of the layers: with `true` the upper one. -/
noncomputable def positionMark (r : Bool × CellFlag x × ℕ) (C : Column τ) (k h : ℕ) (b : Bool) :
    ZMod 2 :=
  R.layerMark r C k h (b == R.copyAbove C k)

/-- The parity of a region is the sum of its marks in the two layers. -/
theorem layerSum_positionMark (r : Bool × CellFlag x × ℕ) (C : Column τ) {k : ℕ}
    (hk : k < edgeCount x C.edge) (h : ℕ) :
    layerSum (R.positionMark r C) k h =
      ∑ ℓ : Bool, R.chordMark r (ℓ, N.columnRegion C k hk h) := by
  rw [layerSum, Fintype.sum_bool]
  simp only [positionMark, layerMark, dif_pos hk]
  cases R.copyAbove C k <;> simp [add_comm]

include hr in
/-- **The marks are even round the curves between arcs and points.** -/
theorem isEvenAtCurves_positionMark (C : Column τ) :
    IsEvenAtCurves (layerSum (R.positionMark r C)) (N.arcPointNames C) (edgeCount x C.edge) := by
  intro s t k c hk₁ hc
  have hk : k < edgeCount x C.edge := k.lt_succ_self.trans hk₁
  obtain ⟨-, hcT⟩ := N.lt_edgeCount_of_crosses (a := s.succ) (b := t.succ) hk₁.le hc
  have hp := N.crossesSide_of_arcPointNames hk (crosses_iff_two_mul_lt.1 hc)
  have key := R.chordMark_twin hr hp
  rw [N.twin_columnTrace (a := s.succ) (b := t.succ) hk hk₁ hc] at key
  simp only [Fintype.sum_bool] at key
  have hsum : ∀ (k : ℕ) (hk : k < edgeCount x C.edge) (h : ℕ) (ℓ : Bool),
      h < 2 * N.columnTotal C →
      R.chordMark r (ℓ, N.columnRegion C k hk h) + R.chordMark r (ℓ, N.columnRegion C k hk (h + 1))
        = R.chordMark r (ℓ, (N.columnTrace C k hk h).1, (N.columnTrace C k hk h).2) +
          R.chordMark r (ℓ, (N.columnTrace C k hk h).1, (N.columnTrace C k hk h).2 + 1) :=
    fun k hk h ℓ hh => N.add_columnRegion_succ C hk hh fun q => R.chordMark r (ℓ, q)
  rw [← hsum k hk _ true (by omega), ← hsum k hk _ false (by omega),
    ← hsum (k + 1) hk₁ _ true (by omega), ← hsum (k + 1) hk₁ _ false (by omega)] at key
  simp only [R.layerSum_positionMark r C hk, R.layerSum_positionMark r C hk₁, Fintype.sum_bool,
    ← key]
  abel

/-- The layer at the place of a layer. -/
theorem layer_position (ℓ a : Bool) : ((ℓ == a) == a) = ℓ := by
  cases ℓ <;> cases a <;> rfl

include hr in
/-- The marks at the height of an arc are alike at its two ends. -/
theorem chordMark_endFlip (ℓ : Bool) (ψ : CellFlag x) :
    R.chordMark r (ℓ, ψ.endFlip, flagHeight N.arc ψ) =
      R.chordMark r (ℓ, ψ, flagHeight N.arc ψ) := by
  cases hm : R.mem ℓ (ψ, flagHeight N.arc ψ) with
  | false =>
    rw [R.chordMark_eq_zero hr hm, R.chordMark_eq_zero hr]
    rw [← hm]
    exact (R.patch ℓ _ _ (Relation.EqvGen.rel (ψ, flagHeight N.arc ψ) _
      (Or.inl ⟨⟨min_le_right _ _, le_max_right _ _⟩, rfl⟩))).symm
  | true =>
    exact (R.chordMark_congr r (Relation.EqvGen.rel (ℓ, ψ, flagHeight N.arc ψ) _
      (Or.inr (Or.inl ⟨rfl, rfl, hm⟩)))).symm

include hr in
/-- Beside an end of the kept layer no copy is marked. -/
theorem chordMark_absent {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2)
    (hj : jumpsIn (R.mem false) p) (j : Bool) : R.chordMark r (true, traceSide p j) = 0 :=
  R.chordMark_eq_zero hr (R.absent p hp hj j)

variable (hu : IsVertexColour g x u)

include hu

/-- Read from the other end the copy changes its place. -/
theorem copyAbove_reverse (C : Column τ) {k : ℕ} (hk : k < edgeCount x C.edge) :
    R.copyAbove C.reverse (oppositeIndex (edgeCount x C.edge) k) = !R.copyAbove C k := by
  have e : oppositeIndex (edgeCount x C.edge) k + 1 = edgeCount x C.edge - k := by
    unfold oppositeIndex
    omega
  show decide (u C.edge.1.1 C.edge.1.2.2 +
    (oppositeIndex (edgeCount x C.edge) k + 1 : ℕ) = R.side₀) = !decide (_ = R.side₀)
  rw [e, Nat.cast_sub hk.le, Nat.cast_add, Nat.cast_one]
  have hE := hu.edge C.edge
  generalize (edgeCount x C.edge : ZMod 2) = m at hE ⊢
  generalize (k : ZMod 2) = i
  generalize u C.edge.1.1 C.edge.1.2.1 = p at hE ⊢
  generalize u C.edge.1.1 C.edge.1.2.2 = q at hE ⊢
  generalize R.side₀ = s
  revert m i p q s
  decide

omit hu

/-- The place of a point, from the side of its copy. -/
theorem columnSlot_eq (C : Column τ) (j : ℕ) (ℓ : Bool) :
    R.columnSlot C ℓ j =
      if ℓ then (if R.copyAbove C j then 3 * j + 2 else 3 * j) else 3 * j + 1 := by
  simp [columnSlot, copyAbove]

variable {e : Perm R.Node} (he : R.IsPairing e)

include he

open scoped Classical in
/-- At a point the marks of a chord are its two ends. -/
theorem chordMark_point (n : R.Node) (ℓ : Bool) (φ : CellFlag x) :
    R.chordMark (R.nodeSeg n) (ℓ, φ, flagHeight N.point φ) =
      (if n.1 = (ℓ, φ) then 1 else 0) + if (e n).1 = (ℓ, φ) then 1 else 0 := by
  unfold chordMark
  by_cases h : R.chordSetoid (R.nodeSeg n) (ℓ, φ, flagHeight N.point φ)
  · have hm : R.mem ℓ (φ, flagHeight N.point φ) = true := (R.mem_eq_of_chord h).symm.trans n.2
    rw [if_pos h]
    rcases he.eq_or_eq n ⟨(ℓ, φ), hm⟩ h with e' | e'
    · have h₁ : n.1 = (ℓ, φ) := congrArg Subtype.val e'.symm
      rw [if_pos h₁, if_neg fun h₂ => he.ne n (Subtype.ext (h₂.trans h₁.symm)), add_zero]
    · have h₂ : (e n).1 = (ℓ, φ) := congrArg Subtype.val e'.symm
      rw [if_pos h₂, if_neg fun h₁ => he.ne n (Subtype.ext (h₂.trans h₁.symm)), zero_add]
  · rw [if_neg h, if_neg, if_neg, add_zero]
    · intro h₂
      refine h ?_
      have h' := he.chord n
      simp only [nodeSeg, h₂] at h'
      exact h'
    · intro h₁
      refine h ?_
      simp only [nodeSeg, h₁]
      exact Setoid.refl' _ _

include hu in
/-- **The ends of a chord below a place of a column are the marks at the points there.** -/
theorem endsBelow_eq_sum (n : R.Node) (C : Column τ) (v : ℕ) :
    R.endsBelow e n C v = ∑ j ∈ Finset.range (edgeCount x C.edge), ∑ ℓ : Bool,
      if R.columnSlot C ℓ j < v then
        R.layerMark (R.nodeSeg n) C j (stackHeight (N.arcPointNames C 1) j) ℓ else 0 := by
  classical
  have one : ∀ m : R.Node, (∑ j ∈ (Finset.range (edgeCount x C.edge)).attach, ∑ ℓ : Bool,
      if R.columnSlot C ℓ j.1 < v then (if m.1 = (ℓ, flagAt x C.edge C.face C.face_ne_fst
        C.face_ne_snd j.1 (Finset.mem_range.1 j.2)) then (1 : ZMod 2) else 0) else 0) =
      if R.InColumn C m ∧ R.slotIn C m < v then 1 else 0 := by
    intro m
    by_cases hin : R.InColumn C m
    · obtain ⟨j₀, hj₀, hm⟩ := InColumn.exists_flagAt R hin
      have hs := R.slotIn_flagAt hu hj₀ hm
      rw [Finset.sum_eq_single ⟨j₀, Finset.mem_range.2 hj₀⟩, Finset.sum_eq_single m.1.1]
      · have hm' : m.1 = (m.1.1, flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd j₀ hj₀) :=
          Prod.ext rfl hm
        rw [if_pos hm', hs]
        simp [hin]
      · intro ℓ _ hne
        rw [if_neg fun h : m.1 = _ => hne (congrArg Prod.fst h).symm, ite_self]
      · exact fun h => absurd (Finset.mem_univ _) h
      · intro j _ hne
        refine Finset.sum_eq_zero fun ℓ _ => ?_
        rw [if_neg fun h : m.1 = _ => ?_, ite_self]
        have h' := R.slotIn_flagAt hu (Finset.mem_range.1 j.2) (congrArg Prod.snd h)
        rw [hs] at h'
        refine hne (Subtype.ext ?_)
        show j.1 = j₀
        exact (R.columnSlot_inj h'.symm).2
      · exact fun h => absurd (Finset.mem_attach _ _) h
    · rw [if_neg fun h => hin h.1]
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun ℓ _ => ?_
      rw [if_neg fun h : m.1 = _ => hin
        (R.inColumn_of_flagAt (Finset.mem_range.1 j.2) (congrArg Prod.snd h)), ite_self]
  rw [endsBelow, ← Finset.sum_attach (Finset.range _)]
  rw [← one n, ← one (e n), ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  have hj := Finset.mem_range.1 j.2
  have hreg : N.columnRegion C j.1 hj (stackHeight (N.arcPointNames C 1) j.1) =
      (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd j.1 hj,
        flagHeight N.point (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd j.1 hj)) :=
    Prod.ext rfl (N.flagHeight_flagAt C 2 hj).1.symm
  rw [layerMark, dif_pos hj, hreg, R.chordMark_point he n]
  split_ifs <;> simp

end Regluing

end Naming

end NormalSurfaces.Haken
