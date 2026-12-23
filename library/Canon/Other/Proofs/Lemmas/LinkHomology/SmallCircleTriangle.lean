import Canon.Other.Proofs.Lemmas.LinkHomology.Transport

/-!
# A small circle at the triangle of a third Reidemeister move

In one resolution of the last three crossings of a diagram the sides of the triangle form a small
circle, which meets each of the three crossings on one side. Changing any of them merges that
circle into another one, or undoes its splitting off, and the labels of the other circles are kept.
-/

namespace Canon.LinkHomology

open UnorientedDiagram KhovanovGenerator

/-- Three crossings, the last ones, such that the `1`-smoothing of `p` and the `0`-smoothings of
`q` and `r` cut off a small circle, with each of the three on one side. -/
structure SmallCircleTriangle (D : UnorientedDiagram) where
  /-- The crossing with the `1`-smoothing in the small-circle resolution. -/
  p : Fin D.numCrossings
  /-- The crossing that takes the small circle into the resolution of two `1`-smoothings. -/
  q : Fin D.numCrossings
  /-- The last crossing. -/
  r : Fin D.numCrossings
  /-- A point of the small circle. -/
  small : MarkedPoint D
  /-- The points of the small circle. -/
  inner : MarkedPoint D → Prop
  p_ne_q : p ≠ q
  p_lt_r : p < r
  q_lt_r : q < r
  old_lt : ∀ x, x ≠ p → x ≠ q → x ≠ r → x < p ∧ x < q
  markedCircle_small : ∀ B, p ∈ B → q ∉ B → r ∉ B → ∀ u,
    markedCircle u B = markedCircle small B ↔ inner u
  old_not_inner : ∀ x i, inner (.inl (x, i)) → x = p ∨ x = q ∨ x = r
  corner : ∀ x, x = p ∨ x = q ∨ x = r → (inner (.inl (x, 0)) ↔ ¬ inner (.inl (x, 2)))

namespace SmallCircleTriangle

variable {D : UnorientedDiagram} (T : SmallCircleTriangle D)

/-- The three crossings. -/
def crossings : Finset (Fin D.numCrossings) := {T.p, T.q, T.r}

/-- The state `B₀` comes from the small-circle state `B` by changing the crossing `x`, so that the
small circle is absorbed. -/
def Absorbs (x : Fin D.numCrossings) (B B₀ : Finset (Fin D.numCrossings)) : Prop :=
  (T.p ∈ B ∧ T.q ∉ B ∧ T.r ∉ B) ∧
    (x = T.p ∧ T.p ∉ B₀ ∧ B = insert T.p B₀ ∨ (x = T.q ∨ x = T.r) ∧ B₀ = insert x B)

theorem Absorbs.corner_mem {T : SmallCircleTriangle D} {x : Fin D.numCrossings}
    {B B₀ : Finset (Fin D.numCrossings)} (h : T.Absorbs x B B₀) :
    x = T.p ∨ x = T.q ∨ x = T.r :=
  h.2.imp (fun h => h.1) fun h => h.1

theorem q_ne_r : T.q ≠ T.r := T.q_lt_r.ne

theorem p_ne_r : T.p ≠ T.r := T.p_lt_r.ne

variable {T}
variable {x : Fin D.numCrossings} {B B₀ : Finset (Fin D.numCrossings)}

theorem not_mem_small {u : MarkedPoint D} (h : T.Absorbs x B B₀) (hu : ¬ T.inner u)
    {v : MarkedPoint D} (hv : T.inner v) : markedCircle u B ≠ markedCircle v B := fun e =>
  hu ((T.markedCircle_small B h.1.1 h.1.2.1 h.1.2.2 u).1
    (e.trans ((T.markedCircle_small B h.1.1 h.1.2.1 h.1.2.2 v).2 hv)))

theorem Absorbs.ne_circle (h : T.Absorbs x B B₀) :
    markedCircle (.inl (x, 0)) B ≠ markedCircle (.inl (x, 2)) B := by
  have hc := T.corner x h.corner_mem
  by_cases h0 : T.inner (.inl (x, 0))
  · exact (not_mem_small h (hc.1 h0) h0).symm
  · exact not_mem_small h h0 (not_not.1 (mt hc.2 h0))

/-- Absorbing the small circle is a merge. -/
theorem Absorbs.isMerge (h : T.Absorbs x B B₀) (hD : D.IsPlanar) :
    IsMerge (D.circleSetoid B) (D.circleSetoid B₀) (.inl (x, 0)) (.inl (x, 2)) := by
  have hne : ¬ D.stateSetoid B (x, 0) (x, 2) := fun e =>
    h.ne_circle ((markedCircle_inl_eq_iff B).2 e)
  obtain ⟨⟨-, hq, hr⟩, ⟨rfl, hp, rfl⟩ | ⟨hx, rfl⟩⟩ := h
  · exact isMerge_circleSetoid ((hD.isMerge_or_isMerge hp).resolve_left fun h' => hne h'.2.rel).2
  · have hxB : x ∉ B := by rcases hx with rfl | rfl <;> assumption
    exact isMerge_circleSetoid ((hD.isMerge_or_isMerge hxB).resolve_right fun h' => hne h'.1).2

/-- The two sides of the crossing lie on one circle after the change. -/
theorem Absorbs.circle_eq (h : T.Absorbs x B B₀) (hD : D.IsPlanar) :
    markedCircle (.inl (x, 0)) B₀ = markedCircle (.inl (x, 2)) B₀ :=
  (h.isMerge hD).rel

theorem Absorbs.circle_le (h : T.Absorbs x B B₀) (hD : D.IsPlanar) {u v : MarkedPoint D}
    (e : markedCircle u B = markedCircle v B) : markedCircle u B₀ = markedCircle v B₀ :=
  (h.isMerge hD).le e

/-- Off the small circle the two states have the same circles. -/
theorem Absorbs.circle_iff (h : T.Absorbs x B B₀) (hD : D.IsPlanar) {u v : MarkedPoint D}
    (hu : ¬ T.inner u) (hv : ¬ T.inner v) :
    markedCircle u B₀ = markedCircle v B₀ ↔ markedCircle u B = markedCircle v B := by
  refine ⟨fun e => ?_, h.circle_le hD⟩
  rcases (h.isMerge hD).rel_iff.1 e with e' | ⟨hu', hv'⟩
  · exact e'
  have hc := T.corner x h.corner_mem
  by_cases h0 : T.inner (.inl (x, 0))
  · exact (hu'.resolve_left (not_mem_small h hu h0)).trans
      (hv'.resolve_left (not_mem_small h hv h0)).symm
  · have h2 := not_not.1 (mt hc.2 h0)
    exact (hu'.resolve_right (not_mem_small h hu h2)).trans
      (hv'.resolve_right (not_mem_small h hv h2)).symm

/-- After the change every circle passes through a point off the small circle. -/
theorem Absorbs.exists_not_inner (h : T.Absorbs x B B₀) (hD : D.IsPlanar) (u : MarkedPoint D) :
    ∃ v, ¬ T.inner v ∧ markedCircle v B₀ = markedCircle u B₀ := by
  by_cases hu : T.inner u
  swap
  · exact ⟨u, hu, rfl⟩
  have hsame : ∀ v, T.inner v → markedCircle u B₀ = markedCircle v B₀ := fun v hv =>
    h.circle_le hD (((T.markedCircle_small B h.1.1 h.1.2.1 h.1.2.2 u).2 hu).trans
      ((T.markedCircle_small B h.1.1 h.1.2.1 h.1.2.2 v).2 hv).symm)
  have hc := T.corner x h.corner_mem
  by_cases h0 : T.inner (.inl (x, 0))
  · exact ⟨_, hc.1 h0, (h.circle_eq hD).symm.trans (hsame _ h0).symm⟩
  · exact ⟨_, h0, (h.circle_eq hD).trans (hsame _ (not_not.1 (mt hc.2 h0))).symm⟩

variable (T) in
/-- The generators have the same labels off the small circle. -/
def Restricts (k z : KhovanovGenerator D) : Prop :=
  ∀ u, ¬ T.inner u → z.label (markedCircle u z.state) = k.label (markedCircle u k.state)

/-- A generator before absorption determines one after it. -/
theorem exists_restricts (hD : D.IsPlanar) (k : KhovanovGenerator D)
    (h : T.Absorbs x k.state B₀) : ∃ z, z.state = B₀ ∧ T.Restricts k z := by
  choose v hv hv' using h.exists_not_inner hD
  obtain ⟨z, rfl, hl⟩ := exists_generator B₀ (fun u => k.label (markedCircle (v u) k.state))
    fun a b hab => congrArg k.label
      ((h.circle_iff hD (hv a) (hv b)).1 ((hv' a).trans (hab.trans (hv' b).symm)))
  exact ⟨z, rfl, fun u hu =>
    (hl u).trans (congrArg k.label ((h.circle_iff hD (hv u) hu).1 (hv' u)))⟩

theorem Restricts.eq_right (hD : D.IsPlanar) {k z z' : KhovanovGenerator D}
    (h : T.Absorbs x k.state z.state) (hs : z'.state = z.state) (hz : T.Restricts k z)
    (hz' : T.Restricts k z') : z = z' := by
  refine generator_ext hs.symm fun u => ?_
  obtain ⟨v, hv, e⟩ := h.exists_not_inner hD u
  obtain ⟨B', l'⟩ := z'
  obtain rfl : B' = z.state := hs
  exact ((congrArg z.label e).symm.trans (hz v hv)).trans
    ((hz' v hv).symm.trans (congrArg l' e))

theorem Restricts.eq_left {k k' z : KhovanovGenerator D} (hs : k.state = k'.state)
    (hB : T.p ∈ k.state ∧ T.q ∉ k.state ∧ T.r ∉ k.state) (hz : T.Restricts k z)
    (hz' : T.Restricts k' z)
    (hl : k.label (markedCircle T.small k.state) = k'.label (markedCircle T.small k'.state)) :
    k = k' := by
  refine generator_ext hs fun u => ?_
  by_cases hu : T.inner u
  · rw [(T.markedCircle_small _ hB.1 hB.2.1 hB.2.2 u).2 hu,
      (T.markedCircle_small _ (hs ▸ hB.1) (hs ▸ hB.2.1) (hs ▸ hB.2.2) u).2 hu, hl]
  · exact (hz u hu).symm.trans (hz' u hu)

/-- A generator after absorption and a label for the small circle determine one before it. -/
theorem exists_lift (hD : D.IsPlanar) (z : KhovanovGenerator D) (h : T.Absorbs x B z.state)
    (ℓ : KhovanovLabel) :
    ∃ k, k.state = B ∧ k.label (markedCircle T.small k.state) = ℓ ∧ T.Restricts k z := by
  have hin := T.markedCircle_small B h.1.1 h.1.2.1 h.1.2.2
  classical
  obtain ⟨k, rfl, hl⟩ := exists_generator B
    (fun u => if T.inner u then ℓ else z.label (markedCircle u z.state)) fun a b hab => by
      by_cases ha : T.inner a
      · have hb : T.inner b := (hin b).1 (hab.symm.trans ((hin a).2 ha))
        rw [if_pos ha, if_pos hb]
      · have hb : ¬ T.inner b := fun hb => ha ((hin a).1 (hab.trans ((hin b).2 hb)))
        rw [if_neg ha, if_neg hb]
        exact congrArg z.label (h.circle_le hD hab)
  exact ⟨k, rfl, (hl _).trans (if_pos ((hin _).1 rfl)),
    fun u hu => ((hl u).trans (if_neg hu)).symm⟩

variable {R : Type*} [CommRing R] {η τ : R}

theorem label_eq_of_restricts (h : T.Absorbs x B B₀) (hD : D.IsPlanar) {k z : KhovanovGenerator D}
    (hz : z.state = B₀) (hr : T.Restricts k z) {i : Fin 4} (hi : i = 0 ∨ i = 2)
    (hout : ¬ T.inner (.inl (x, i))) :
    z.label (markedCircle (.inl (x, 0)) z.state) =
      k.label (markedCircle (.inl (x, i)) k.state) := by
  subst hz
  rcases hi with rfl | rfl
  · exact hr _ hout
  · exact (congrArg z.label (h.circle_eq hD)).trans (hr _ hout)

/-- The label on the outer side of the crossing and agreement away from it amount to agreement
off the small circle. -/
theorem Absorbs.restricts_iff {k z : KhovanovGenerator D} (h : T.Absorbs x k.state z.state)
    (hD : D.IsPlanar) {i : Fin 4} (hi : i = 0 ∨ i = 2) (hout : ¬ T.inner (.inl (x, i))) :
    T.Restricts k z ↔
      z.label (markedCircle (.inl (x, 0)) z.state) = k.label (markedCircle (.inl (x, i)) k.state) ∧
        ∀ u, ¬ T.inner u → markedCircle u k.state ≠ markedCircle (.inl (x, i)) k.state →
          z.label (markedCircle u z.state) = k.label (markedCircle u k.state) := by
  refine ⟨fun hr => ⟨label_eq_of_restricts h hD rfl hr hi hout, fun u hu _ => hr u hu⟩, ?_⟩
  rintro ⟨h0, hoff⟩ u hu
  by_cases e : markedCircle u k.state = markedCircle (.inl (x, i)) k.state
  · have e' : markedCircle u z.state = markedCircle (.inl (x, 0)) z.state := by
      refine (h.circle_le hD e).trans ?_
      rcases hi with rfl | rfl
      · rfl
      · exact (h.circle_eq hD).symm
    rw [e', h0, e]
  · exact hoff u hu e

open Classical in
/-- The small circle with the label `1` is absorbed by a merge as the unit. -/
theorem edgeCoeff_merge (hD : D.IsPlanar) {k z : KhovanovGenerator D}
    (hB : T.p ∈ k.state ∧ T.q ∉ k.state ∧ T.r ∉ k.state) (hx : x = T.q ∨ x = T.r)
    (hz : z.state = insert x k.state) (hone : k.label (markedCircle T.small k.state) = .one) :
    edgeCoeff η τ x k z = if T.Restricts k z then 1 else 0 := by
  have h : T.Absorbs x k.state z.state := ⟨hB, Or.inr ⟨hx, hz⟩⟩
  have hc := T.corner x h.corner_mem
  have hsm : ∀ u, markedCircle u k.state = markedCircle T.small k.state ↔ T.inner u :=
    T.markedCircle_small _ hB.1 hB.2.1 hB.2.2
  have hne : D.circleThrough k.state (x, 0) ≠ D.circleThrough k.state (x, 2) := h.ne_circle
  simp only [edgeCoeff, if_pos hne]
  by_cases h0 : T.inner (.inl (x, 0))
  · have hl : k.label (D.circleThrough k.state (x, 0)) = .one :=
      (congrArg k.label ((hsm _).2 h0)).trans hone
    simp only [hl, frobeniusMul, agreeAwayFrom_iff,
      h.restricts_iff hD (Or.inr rfl) (hc.1 h0)]
    rw [← ite_and]
    refine if_congr ⟨fun ⟨ha, hl'⟩ => ⟨hl'.symm, fun u hu hu' => (ha u ?_ hu').symm⟩,
      fun ⟨hl', ha⟩ => ⟨fun u hu hu' => (ha u ?_ hu').symm, hl'.symm⟩⟩ rfl rfl
    · exact fun e => hu ((hsm u).1 (e.trans ((hsm _).2 h0)))
    · exact fun e => hu (((hsm u).2 e).trans ((hsm _).2 h0).symm)
  · have h2 := not_not.1 (mt hc.2 h0)
    have hl : k.label (D.circleThrough k.state (x, 2)) = .one :=
      (congrArg k.label ((hsm _).2 h2)).trans hone
    have hmul : ∀ u v, frobeniusMul η τ u .one v = if u = v then 1 else 0 := by
      intro u v; cases u <;> cases v <;> simp [frobeniusMul]
    simp only [hl, hmul, agreeAwayFrom_iff, h.restricts_iff hD (Or.inl rfl) h0]
    rw [← ite_and]
    refine if_congr ⟨fun ⟨ha, hl'⟩ => ⟨hl'.symm, fun u hu hu' => (ha u hu' ?_).symm⟩,
      fun ⟨hl', ha⟩ => ⟨fun u hu' hu => (ha u ?_ hu').symm, hl'.symm⟩⟩ rfl rfl
    · exact fun e => hu ((hsm u).1 (e.trans ((hsm _).2 h2)))
    · exact fun e => hu (((hsm u).2 e).trans ((hsm _).2 h2).symm)

open Classical in
/-- The small circle splits off with the label `x` exactly once. -/
theorem edgeCoeff_split (hD : D.IsPlanar) {k z : KhovanovGenerator D}
    (hB : T.p ∉ z.state ∧ T.q ∉ z.state ∧ T.r ∉ z.state)
    (hk : k.state = insert T.p z.state) (hx : k.label (markedCircle T.small k.state) = .x) :
    edgeCoeff η τ T.p z k = if T.Restricts k z then 1 else 0 := by
  have hB' : T.p ∈ k.state ∧ T.q ∉ k.state ∧ T.r ∉ k.state := by
    simp [hk, hB, T.p_ne_q.symm, T.p_ne_r.symm]
  have h : T.Absorbs T.p k.state z.state := ⟨hB', Or.inl ⟨rfl, hB.1, hk⟩⟩
  have hc := T.corner T.p h.corner_mem
  have hsm : ∀ u, markedCircle u k.state = markedCircle T.small k.state ↔ T.inner u :=
    T.markedCircle_small _ hB'.1 hB'.2.1 hB'.2.2
  have hne : D.circleThrough k.state (T.p, 0) ≠ D.circleThrough k.state (T.p, 2) := h.ne_circle
  have he : D.circleThrough z.state (T.p, 0) = D.circleThrough z.state (T.p, 2) := h.circle_eq hD
  simp only [edgeCoeff, if_neg (not_not.2 he), if_pos hne]
  have key : ∀ i, (i = 0 ∨ i = 2) → ¬ T.inner (.inl (T.p, i)) →
      (AgreeAwayFrom T.p z k ∧
        z.label (markedCircle (.inl (T.p, 0)) z.state) =
          k.label (markedCircle (.inl (T.p, i)) k.state) ↔ T.Restricts k z) := by
    intro i hi hout
    rw [agreeAwayFrom_iff, h.restricts_iff hD hi hout]
    refine ⟨fun ⟨ha, hl⟩ => ⟨hl, fun u hu hu' => ?_⟩, fun ⟨hl, ha⟩ => ⟨fun u h₀ h₂ => ?_, hl⟩⟩
    · have e0 : markedCircle u z.state ≠ markedCircle (.inl (T.p, 0)) z.state := fun e => by
        have e' : markedCircle u z.state = markedCircle (.inl (T.p, i)) z.state := by
          rcases hi with rfl | rfl
          exacts [e, e.trans he]
        exact hu' ((h.circle_iff hD hu hout).1 e')
      exact ha u e0 fun e => e0 (e.trans he.symm)
    · have hu : ¬ T.inner u := fun hu => by
        by_cases hz0 : T.inner (.inl (T.p, 0))
        · exact h₀ (h.circle_le hD (((hsm u).2 hu).trans ((hsm _).2 hz0).symm))
        · exact h₂ (h.circle_le hD (((hsm u).2 hu).trans
            ((hsm _).2 (not_not.1 (mt hc.2 hz0))).symm))
      refine ha u hu fun e => ?_
      rcases hi with rfl | rfl
      exacts [h₀ (h.circle_le hD e), h₂ (h.circle_le hD e)]
  by_cases h0 : T.inner (.inl (T.p, 0))
  · have hl : k.label (D.circleThrough k.state (T.p, 0)) = .x :=
      (congrArg k.label ((hsm _).2 h0)).trans hx
    have hco : ∀ u v, frobeniusComul η τ u .x v = if u = v then 1 else 0 := by
      intro u v; cases u <;> cases v <;> simp [frobeniusComul]
    simp only [hl, hco, ← ite_and]
    exact if_congr (key 2 (Or.inr rfl) (hc.1 h0)) rfl rfl
  · have hl : k.label (D.circleThrough k.state (T.p, 2)) = .x :=
      (congrArg k.label ((hsm _).2 (not_not.1 (mt hc.2 h0)))).trans hx
    have hco : ∀ u v, frobeniusComul η τ u v .x = if u = v then 1 else 0 := by
      intro u v; cases u <;> cases v <;> simp [frobeniusComul]
    simp only [hl, hco, ← ite_and]
    exact if_congr (key 0 (Or.inl rfl) h0) rfl rfl

/-- An old edge keeps the label of the small circle. -/
theorem label_small_of_edgeCoeff_ne_zero {k k' : KhovanovGenerator D}
    (hB : T.p ∈ k.state ∧ T.q ∉ k.state ∧ T.r ∉ k.state) (hx : x ≠ T.p ∧ x ≠ T.q ∧ x ≠ T.r)
    (hne : edgeCoeff η τ x k k' ≠ 0) :
    k'.label (markedCircle T.small k'.state) = k.label (markedCircle T.small k.state) := by
  have hagree : AgreeAwayFrom x k k' := by
    by_contra hn
    exact hne (by simp [edgeCoeff, hn])
  have hout : ∀ i, markedCircle T.small k.state ≠ markedCircle (.inl (x, i)) k.state :=
    fun i e => by
    rcases T.old_not_inner x i ((T.markedCircle_small _ hB.1 hB.2.1 hB.2.2 _).1 e.symm) with
      h | h | h
    exacts [hx.1 h, hx.2.1 h, hx.2.2 h]
  exact ((agreeAwayFrom_iff x k k').1 hagree T.small (hout 0) (hout 2)).symm

end SmallCircleTriangle

end Canon.LinkHomology
