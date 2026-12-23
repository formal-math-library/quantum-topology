/-
Turns of a regluing.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.LastTwins
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TowardName
import Canon.Lemmas.NormalSurfaces.Haken.DiscCycle.Halves

/-!
# Turns of a regluing

The ends of layers are closed under twins.  So if a layer ends between an arc and a point, then in
that column two ends that are twins have no end nearer to the point.  From such an end a layer on
the point side runs on to the point.  So if both ends are on their point sides, one chord joins
the two points, and both lie on one edge in one face: the chord turns back.

## Main definitions

* `NormalSurfaces.Haken.Naming.Regluing.IsLastEnd`: an end with none nearer to the point.

## Main results

* `NormalSurfaces.Haken.Naming.Regluing.exists_lastEnds`: two last ends are twins.
* `NormalSurfaces.Haken.Naming.Regluing.IsLastEnd.isToward_presentSide`: a last end is on its
  point side if and only if its layer is at the point.
* `NormalSurfaces.Haken.Naming.Regluing.IsPairing.exists_turn`: last ends on their point sides
  give two paired points in one column.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}
  {u : τ → Fin 4 → ZMod 2}

namespace Regluing

variable (R : N.Regluing u)

/-- A layer ends at the trace, between arc and point, and none ends nearer to the point. -/
def IsLastEnd (p : CellFlag x × ℕ) : Prop :=
  CrossesSide p.1 N.arc N.point p.2 ∧ (∃ ℓ, jumpsIn (R.mem ℓ) p) ∧
    ∀ h ℓ, CrossesSide p.1 N.arc N.point h → jumpsIn (R.mem ℓ) (p.1, h) →
      if p.2 < flagHeight N.point p.1 then h ≤ p.2 else p.2 ≤ h

variable {R}

/-- A last trace of the ends in a column is a last end. -/
theorem isLastEnd_columnTrace {C : Column τ} {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hl : IsLastTrace (N.columnNames C 2) (N.columnNames C 1)
      (fun k h => ∃ hk, N.columnTrace C k hk h ∈ {q | ∃ ℓ, jumpsIn (R.mem ℓ) q}) k h) :
    R.IsLastEnd (N.columnTrace C k hk h) := by
  obtain ⟨hs, ⟨_, hj⟩, hlast⟩ := hl
  refine ⟨fun e => N.crossesSide_columnTrace (a := 2) (b := 1) hk hs e.symm, hj,
    fun v ℓ hv hjv => ?_⟩
  have ha : stackHeight (N.columnNames C 2) k ≤ 2 * N.columnTotal C := N.stackHeight_le C 2 hk
  have hb : stackHeight (N.columnNames C 1) k ≤ 2 * N.columnTotal C := N.stackHeight_le C 1 hk
  have hA : flagHeight N.arc (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) =
      (N.columnRegion C k hk (stackHeight (N.columnNames C 1) k)).2 :=
    (N.flagHeight_flagAt C 1 hk).1
  have hP : flagHeight N.point (flagAt x C.edge C.face C.face_ne_fst C.face_ne_snd k hk) =
      (N.columnRegion C k hk (stackHeight (N.columnNames C 2) k)).2 :=
    (N.flagHeight_flagAt C 2 hk).1
  have hcol : ∀ w, IsSideTrace (N.columnNames C 2) (N.columnNames C 1) k w →
      (N.columnTrace C k hk w).2 = v → if h < stackHeight (N.columnNames C 2) k then w ≤ h
        else h ≤ w := fun w hw hwv => hlast w hw ⟨hk, ℓ, by
    simp only [columnTrace] at hwv hjv ⊢
    rwa [hwv]⟩
  clear hlast hj hjv
  simp only [CrossesSide, columnTrace, IsSideTrace, hA, hP, columnRegion] at hs hv hcol ⊢
  generalize stackHeight (N.columnNames C 2) k = S at ha hs hv hcol ⊢
  generalize stackHeight (N.columnNames C 1) k = A at hb hs hv hcol
  generalize N.columnTotal C = T at ha hb hv hcol ⊢
  by_cases hα : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · simp only [if_pos hα] at hv hcol ⊢
    have := hcol v (by omega) rfl
    split_ifs at this ⊢ <;> omega
  · simp only [if_neg hα] at hv hcol ⊢
    have := hcol (2 * T - (v + 1)) (by omega) (by omega)
    split_ifs at this ⊢ <;> omega

/-- **Where a layer ends between arc and point, two last ends are twins.** -/
theorem exists_lastEnds (R : N.Regluing u) {p₀ : CellFlag x × ℕ} {ℓ₀ : Bool}
    (hc : CrossesSide p₀.1 N.arc N.point p₀.2) (hj : jumpsIn (R.mem ℓ₀) p₀) :
    ∃ p, R.IsLastEnd p ∧ R.IsLastEnd (N.twin p) := by
  obtain ⟨k, c, hk, hk₁, -, htwin, h₁, h₂⟩ := N.exists_lastTwins (flagColumn p₀.1) 2 1
    (J := {q | ∃ ℓ, jumpsIn (R.mem ℓ) q})
    (fun p hp ⟨ℓ, hℓ⟩ => R.twin ℓ p hp hℓ) (k₀ := p₀.1.index) (h₀ := p₀.2)
    p₀.1.index_lt_edgeCount (fun e => hc e.symm)
    (by rw [N.columnTrace_flagColumn]; exact ⟨ℓ₀, hj⟩)
  exact ⟨_, isLastEnd_columnTrace hk h₁, htwin ▸ isLastEnd_columnTrace hk₁ h₂⟩

/-- **From a last end every layer is constant to the point.** -/
theorem IsLastEnd.mem_eq {p : CellFlag x × ℕ} (hp : R.IsLastEnd p) (ℓ : Bool) {h : ℕ}
    (hh : if p.2 < flagHeight N.point p.1 then p.2 < h ∧ h ≤ flagHeight N.point p.1
      else flagHeight N.point p.1 ≤ h ∧ h ≤ p.2) :
    R.mem ℓ (p.1, h) = R.mem ℓ (p.1, flagHeight N.point p.1) := by
  obtain ⟨hc, -, hlast⟩ := hp
  have step : ∀ v, (if p.2 < flagHeight N.point p.1 then p.2 < v ∧ v < flagHeight N.point p.1
      else flagHeight N.point p.1 ≤ v ∧ v < p.2) →
      R.mem ℓ (p.1, v) = R.mem ℓ (p.1, v + 1) := fun v hv => by
    by_contra hne
    have hcv : CrossesSide p.1 N.arc N.point v := by
      simp only [CrossesSide] at hc ⊢
      split_ifs at hv <;> omega
    have := hlast v ℓ hcv hne
    split_ifs at hv this <;> omega
  split_ifs at hh step with hlt
  · obtain ⟨h₁, h₂⟩ := hh
    induction h₂ using Nat.decreasingInduction with
    | self => rfl
    | of_succ v hv ih => exact (step v ⟨h₁, hv⟩).trans (ih (h₁.trans v.lt_succ_self))
  · obtain ⟨h₁, h₂⟩ := hh
    induction h₁ with
    | refl => rfl
    | step hv ih =>
      exact (step _ ⟨hv, h₂⟩).symm.trans (ih (Nat.le_of_succ_le h₂))

/-- Segments between an arc and a point on which a layer is present form one chord. -/
theorem chordSetoid_straight {ℓ : Bool} {φ : CellFlag x} {a b : ℕ} (hab : a ≤ b)
    (hmem : ∀ v, a ≤ v → v ≤ b → R.mem ℓ (φ, v) = true)
    (hc : ∀ v, a ≤ v → v < b → CrossesSide φ N.arc N.point v) :
    R.chordSetoid (ℓ, φ, a) (ℓ, φ, b) := by
  induction hab with
  | refl => exact Setoid.refl' _ _
  | @step b hb ih =>
    exact Setoid.trans' _
      (ih (fun v h₁ h₂ => hmem v h₁ (Nat.le_succ_of_le h₂))
        fun v h₁ h₂ => hc v h₁ (Nat.lt_succ_of_lt h₂))
      (Relation.EqvGen.rel _ _ (Or.inl ⟨rfl, hc b hb b.lt_succ_self,
        hmem b hb b.le_succ, hmem (b + 1) hb.step le_rfl⟩))

/-- The side of a trace towards the point. -/
theorem traceSide_of_isToward {p : CellFlag x × ℕ} {j : Bool} (hs : N.IsToward 2 p j) :
    traceSide p j = (p.1, if p.2 < flagHeight N.point p.1 then p.2 + 1 else p.2) := by
  change p.2 < flagHeight N.point p.1 ↔ _ at hs
  refine Prod.ext rfl ?_
  have : (traceSide p j).2 = p.2 ∨ (traceSide p j).2 = p.2 + 1 := by
    unfold traceSide
    dsimp only
    split_ifs <;> omega
  dsimp only
  split_ifs <;> omega

/-- **At the point of a last end a layer is as beside it, towards the point.** -/
theorem IsLastEnd.mem_point {p : CellFlag x × ℕ} (hp : R.IsLastEnd p) (ℓ : Bool) {j : Bool}
    (hs : N.IsToward 2 p j) :
    R.mem ℓ (p.1, flagHeight N.point p.1) = R.mem ℓ (traceSide p j) := by
  rw [traceSide_of_isToward hs]
  refine (hp.mem_eq ℓ ?_).symm
  split_ifs <;> omega

/-- The present side of a last end is towards the point if and only if the layer is at the
point. -/
theorem IsLastEnd.isToward_presentSide {p : CellFlag x × ℕ} (hp : R.IsLastEnd p) {ℓ : Bool}
    (hj : jumpsIn (R.mem ℓ) p) :
    N.IsToward 2 p (presentSide (R.mem ℓ) p) ↔ R.mem ℓ (p.1, flagHeight N.point p.1) = true := by
  refine ⟨fun hs => (hp.mem_point ℓ hs).trans hj.mem_presentSide.1, fun h => ?_⟩
  by_contra hn
  rw [hp.mem_point ℓ ((N.isToward_not 2 p _).2 hn), hj.mem_presentSide.2] at h
  exact Bool.false_ne_true h

/-- The chord of a last end on its point side reaches the point. -/
theorem IsLastEnd.exists_node {p : CellFlag x × ℕ} (hp : R.IsLastEnd p) {ℓ : Bool}
    (hj : jumpsIn (R.mem ℓ) p)
    (hs : N.IsToward 2 p (presentSide (R.mem ℓ) p)) :
    ∃ n : R.Node, n.1 = (ℓ, p.1) ∧
      R.chordSetoid (ℓ, traceSide p (presentSide (R.mem ℓ) p)) (R.nodeSeg n) := by
  have hmem := (hp.isToward_presentSide hj).1 hs
  have hc := hp.1
  have hside := traceSide_of_isToward hs
  refine ⟨⟨(ℓ, p.1), hmem⟩, rfl, ?_⟩
  show R.chordSetoid _ (ℓ, p.1, flagHeight N.point p.1)
  rw [hside]
  by_cases hlt : p.2 < flagHeight N.point p.1
  · rw [if_pos hlt]
    refine chordSetoid_straight hlt (fun v h₁ h₂ => ?_) fun v h₁ h₂ => ?_
    · rw [hp.mem_eq ℓ (h := v) (by rw [if_pos hlt]; omega), hmem]
    · simp only [CrossesSide] at hc ⊢
      omega
  · rw [if_neg hlt]
    refine Setoid.symm' _
      (chordSetoid_straight (not_lt.1 hlt) (fun v h₁ h₂ => ?_) fun v h₁ h₂ => ?_)
    · rw [hp.mem_eq ℓ (h := v) (by rw [if_neg hlt]; omega), hmem]
    · simp only [CrossesSide] at hc ⊢
      omega

end Regluing

/-- The twin of a trace is in its column. -/
theorem flagColumn_twin {p : CellFlag x × ℕ} (hp : N.IsTrace p.1 p.2) :
    flagColumn (N.twin p).1 = flagColumn p.1 ∨
      flagColumn (N.twin p).1 = (flagColumn p.1).reverse := by
  obtain ⟨φ, v⟩ := p
  obtain ⟨c, rfl | rfl⟩ := v.even_or_odd'
  · have h := N.index_add_one_lt hp
    rw [N.twin_even hp]
    show flagColumn (upperFlag φ h) = _ ∨ flagColumn (upperFlag φ h) = _
    rcases upperFlag_cases φ h with ⟨_, e, -⟩ | ⟨-, _, e⟩ <;> rw [e]
    exacts [Or.inl rfl, Or.inr rfl]
  · rw [N.twin_odd]
    exact Or.inl rfl

namespace Regluing

variable {R : N.Regluing u}

/-- **Twin last ends on their point sides give a chord that turns back in one column.** -/
theorem IsPairing.exists_turn {e : Perm R.Node} (he : R.IsPairing e) {p : CellFlag x × ℕ}
    (hp : R.IsLastEnd p) (hp' : R.IsLastEnd (N.twin p)) {ℓ ℓ' : Bool}
    (hj : jumpsIn (R.mem ℓ) p) (hj' : jumpsIn (R.mem ℓ') (N.twin p))
    (hs : N.IsToward 2 p (presentSide (R.mem ℓ) p))
    (hs' : N.IsToward 2 (N.twin p) (presentSide (R.mem ℓ') (N.twin p))) :
    ∃ n : R.Node, n.1 = (ℓ, p.1) ∧ (e n).1 = (ℓ', (N.twin p).1) ∧
      R.InColumn (flagColumn n.1.2) (e n) := by
  obtain ⟨n, hn, hnc⟩ := hp.exists_node hj hs
  obtain ⟨m, hm, hmc⟩ := hp'.exists_node hj' hs'
  have hchord : R.chordSetoid (R.nodeSeg n) (R.nodeSeg m) :=
    Setoid.trans' _ (Setoid.symm' _ hnc) (Setoid.trans' _
      (Relation.EqvGen.rel _ _ (Or.inr (Or.inr ⟨p, hp.1, hj, hj', rfl, rfl⟩))) hmc)
  have ht := isTrace_of_crossesSide (a := 1) (b := 2) hp.1
  rcases he.eq_or_eq n m hchord with rfl | rfl
  · exact absurd (congrArg Prod.snd (hm.symm.trans hn)) (twin_fst_ne ht)
  refine ⟨n, hn, hm, ?_⟩
  show flagColumn (e n).1.2 = _ ∨ flagColumn (e n).1.2 = _
  rw [hm, hn]
  exact flagColumn_twin ht

end Regluing

end NormalSurfaces.Haken.Naming
