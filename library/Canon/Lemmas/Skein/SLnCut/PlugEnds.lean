/-
The ends and times of the edges of a drawing plugged at a wall.
-/
import Canon.Lemmas.Skein.SLnCut.Plug

/-!
# The edges of a drawing plugged at a wall

Every time of an edge of the plugged drawing is an outer time of the old edge or a time of a
piece of the tangle, and every end is an end of the old web outside the windows or an end of the
tangle.

## Main results

* `Skein.WallTangle.IsBase.plug_time_cases`, `Skein.WallTangle.IsBase.plug_end_cases`.
* `Skein.WallTangle.IsBase.endFrame_plug_outer`, `endFrame_plug_inner`: the framed ends.
* `Skein.WallTangle.IsBase.outer_ne_core`: the old web misses the core of the tangle.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WallTangle

open WebPicture

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] {n k m nC nE : ℕ}

/-- The edge of the plugged drawing that carries a piece. -/
def pieceEdge (loc : Fin k → Fin nE × Bool) : Fin k ⊕ Fin m → Fin (nE + m) :=
  Sum.elim (fun i => Fin.castAdd m (loc i).1) (Fin.natAdd nE)

/-- The time of this edge at the time `τ` of the piece. -/
def pieceTime (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (a : Fin k ⊕ Fin m) (τ : ℝ) : ℝ :=
  a.elim (fun i => edgeTime (loc i).2 (δ i) τ) fun _ => τ

/-- The speed of this edge at the times of the piece, relative to the piece. -/
def pieceRate (δ : Fin k → ℝ) (a : Fin k ⊕ Fin m) : ℝ :=
  a.elim (fun i => (δ i)⁻¹) fun _ => 1

/-- The time `τ` of a piece is in the box, away from the dangling part of a leg. -/
def IsCore (loc : Fin k → Fin nE × Bool) : Fin k ⊕ Fin m → ℝ → Prop
  | Sum.inl i, τ => τ ∈ Icc (0 : ℝ) 1 ∧ depth (loc i).2 τ < 3 / 4
  | Sum.inr _, τ => τ ∈ Icc (0 : ℝ) 1

namespace IsBase

variable {o : Manifold.Orientation I S} {ψ : EuclideanHalfSpace 2 → S} {f : ℝ → ℝ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Fin nE → Bool → Fin n}
  {loc : Fin k → Fin nE × Bool} {δ : Fin k → ℝ} {line : Fin k → ℝ} {T : Data n k m}

omit [FiniteDimensional ℝ E] in
/-- The speeds of the pieces are positive. -/
theorem pieceRate_pos (hB : IsBase o ψ f n c e loc δ line) (a : Fin k ⊕ Fin m) :
    0 < pieceRate δ a := by
  rcases a with i | a
  · exact inv_pos.2 (hB.pos i)
  · exact one_pos

/-- Core times lie in the unit interval. -/
theorem isCore_mem {a : Fin k ⊕ Fin m} {τ : ℝ} (h : IsCore loc a τ) : τ ∈ Icc (0 : ℝ) 1 := by
  rcases a with i | a
  · exact h.1
  · exact h

/-- The inner ends are core times. -/
theorem isCore_endTime {x : (Fin k ⊕ Fin m) × Bool} (hx : InnerEnd (fun i => (loc i).2) x) :
    IsCore loc x.1 (endTime x.2) := by
  obtain ⟨i | a, b⟩ := x
  · obtain rfl : b = (loc i).2 := hx
    exact ⟨endTime_mem _, by rw [depth_endTime]; norm_num⟩
  · exact endTime_mem b

/-- At core times the tangle is in the box. -/
theorem pos_mem_box (hT : IsTangle (fun i => (loc i).2) line T) {a : Fin k ⊕ Fin m} {τ : ℝ}
    (h : IsCore loc a τ) : T.pos a τ ∈ box := by
  rcases a with i | a
  · exact hT.mem_box_inl i τ h.1 h.2.le
  · exact hT.mem_box_inr a τ h

omit [FiniteDimensional ℝ E] in
/-- The time of a piece on its edge lies in the unit interval. -/
theorem pieceTime_mem (hB : IsBase o ψ f n c e loc δ line) (a : Fin k ⊕ Fin m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) : pieceTime loc δ a τ ∈ Icc (0 : ℝ) 1 := by
  rcases a with i | a
  · exact ((mem_windowSet (by linarith [hB.lt_half i])).1 (edgeTime_mem (hB.pos i) hτ)).1
  · exact hτ

omit [FiniteDimensional ℝ E] in
/-- An inner end of a piece is the same end of its edge. -/
theorem pieceTime_endTime (hB : IsBase o ψ f n c e loc δ line) {x : (Fin k ⊕ Fin m) × Bool}
    (hx : InnerEnd (fun i => (loc i).2) x) : pieceTime loc δ x.1 (endTime x.2) = endTime x.2 := by
  obtain ⟨i | a, b⟩ := x
  · obtain rfl : b = (loc i).2 := hx
    show edgeTime (loc i).2 (δ i) (endTime (loc i).2) = _
    conv_lhs => rw [← windowTime_endTime (b := (loc i).2) (hB.pos i),
      edgeTime_windowTime (hB.pos i)]
  · rfl

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- An old edge of the plugged drawing is the edge changed in its windows. -/
theorem plugEdge_castAdd (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (T : Data n k m) (j : Fin nE) :
    plugEdge ψ f e loc δ T (Fin.castAdd m j) = windowEdge ψ f e loc δ T j :=
  Fin.append_left _ _ j

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- A new edge of the plugged drawing is an arc of the tangle in the chart. -/
theorem plugEdge_natAdd (ψ : EuclideanHalfSpace 2 → S) (f : ℝ → ℝ)
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (loc : Fin k → Fin nE × Bool) (δ : Fin k → ℝ) (T : Data n k m) (a : Fin m) :
    plugEdge ψ f e loc δ T (Fin.natAdd nE a) = pieceCurve ψ f T (.inr a) :=
  Fin.append_right _ _ a

/-- At the times of a piece the plugged edge runs along the piece. -/
theorem plugEdge_pieceEdge (hB : IsBase o ψ f n c e loc δ line) (a : Fin k ⊕ Fin m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    plugEdge ψ f e loc δ T (pieceEdge loc a) (pieceTime loc δ a τ) = pieceCurve ψ f T a τ := by
  rcases a with i | a
  · show plugEdge ψ f e loc δ T (Fin.castAdd m (loc i).1) (edgeTime (loc i).2 (δ i) τ) = _
    rw [plugEdge_castAdd, hB.windowEdge_of_le
      ((mem_windowSet (by linarith [hB.lt_half i])).1 (edgeTime_mem (hB.pos i) hτ)).2,
      windowTime_edgeTime (hB.pos i)]
  · show plugEdge ψ f e loc δ T (Fin.natAdd nE a) τ = _
    rw [plugEdge_natAdd]

/-- The velocity of the plugged edge along a piece, scaled by the speed. -/
theorem curveVelocity_pieceEdge (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) (a : Fin k ⊕ Fin m) {τ : ℝ}
    (hτ : τ ∈ Icc (0 : ℝ) 1) :
    (curveVelocity (plugEdge ψ f e loc δ T (pieceEdge loc a)) (Icc 0 1)
        (pieceTime loc δ a τ) : E × ℝ) =
      pieceRate δ a • (curveVelocity (pieceCurve (I := I) ψ f T a) (Icc 0 1) τ : E × ℝ) := by
  rcases a with i | a
  · show (curveVelocity (plugEdge ψ f e loc δ T (Fin.castAdd m (loc i).1)) (Icc 0 1)
        (edgeTime (loc i).2 (δ i) τ) : E × ℝ) = (δ i)⁻¹ • _
    rw [plugEdge_castAdd, hB.curveVelocity_windowEdge_of_le hT (edgeTime_mem (hB.pos i) hτ),
      windowTime_edgeTime (hB.pos i)]
    rfl
  · show (curveVelocity (plugEdge ψ f e loc δ T (Fin.natAdd nE a)) (Icc 0 1) τ : E × ℝ) =
      (1 : ℝ) • _
    rw [plugEdge_natAdd, one_smul]

omit [FiniteDimensional ℝ E] in
/-- A time of a plugged edge is an outer time or a core time of a piece. -/
theorem plug_time_cases (hB : IsBase o ψ f n c e loc δ line) (J : Fin (nE + m)) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ j, J = Fin.castAdd m j ∧ IsOuterTime loc δ j t) ∨
      ∃ a τ, IsCore loc a τ ∧ J = pieceEdge loc a ∧ t = pieceTime (m := m) loc δ a τ := by
  induction J using Fin.addCases with
  | left j =>
    rcases outerTime_or loc δ j t with h | ⟨i, hi, hd⟩
    · exact .inl ⟨j, rfl, h⟩
    · refine .inr ⟨.inl i, windowTime (loc i).2 (δ i) t, ⟨windowTime_mem (hB.pos i)
        ((mem_windowSet (by linarith [hB.lt_half i])).2 ⟨ht, by linarith [hB.pos i]⟩), ?_⟩,
        by simp [pieceEdge, hi], (edgeTime_windowTime (hB.pos i)).symm⟩
      rw [depth_windowTime (hB.pos i), div_lt_iff₀ (hB.pos i)]
      linarith
  | right a => exact .inr ⟨.inr a, t, ht, rfl, rfl⟩

/-- An end of the plugged drawing is an end of the old web outside the windows or an end of the
tangle. -/
theorem plug_end_cases (loc : Fin k → Fin nE × Bool) (x : Fin (nE + m) × Bool) :
    (∃ y : Fin nE × Bool, (∀ i, loc i ≠ y) ∧ x = (Fin.castAdd m y.1, y.2)) ∨
      ∃ z, InnerEnd (fun i => (loc i).2) z ∧ x = (pieceEdge (m := m) loc z.1, z.2) := by
  obtain ⟨J, b⟩ := x
  induction J using Fin.addCases with
  | left j =>
    by_cases h : ∃ i, loc i = (j, b)
    · obtain ⟨i, hi⟩ := h
      refine .inr ⟨(.inl i, b), ?_, ?_⟩
      · show b = (loc i).2
        rw [hi]
      · simp [pieceEdge, hi]
    · exact .inl ⟨(j, b), fun i hi => h ⟨i, hi⟩, rfl⟩
  | right a => exact .inr ⟨(.inr a, b), trivial, rfl⟩

omit [FiniteDimensional ℝ E] in
/-- An end outside the windows is an outer time. -/
theorem isOuterTime_endTime (hB : IsBase o ψ f n c e loc δ line) {y : Fin nE × Bool}
    (hy : ∀ i, loc i ≠ y) : IsOuterTime loc δ y.1 (endTime y.2) := by
  intro i b hi
  obtain ⟨j, b'⟩ := y
  have hb : b ≠ b' := fun h => hy i (h ▸ hi)
  cases b <;> cases b' <;> simp [depth, endTime] at hb ⊢ <;> linarith [hB.lt_half i, hB.pos i]

/-- Ends outside the windows keep their frames. -/
theorem endFrame_plug_outer (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {y : Fin nE × Bool} (hy : ∀ i, loc i ≠ y) :
    endFrame (plugEdge ψ f e loc δ T) (Fin.castAdd m y.1, y.2) = endFrame e y := by
  unfold endFrame
  rw [plugEdge_castAdd, hB.windowEdge_of_outer hT (endTime_mem y.2) (hB.isOuterTime_endTime hy)]

/-- The inner ends carry the frames of the tangle. -/
theorem endFrame_plug_inner (hB : IsBase o ψ f n c e loc δ line) {z : (Fin k ⊕ Fin m) × Bool}
    (hz : InnerEnd (fun i => (loc i).2) z) :
    endFrame (plugEdge ψ f e loc δ T) (pieceEdge loc z.1, z.2) =
      pieceCurve ψ f T z.1 (endTime z.2) := by
  unfold endFrame
  rw [← hB.plugEdge_pieceEdge z.1 (endTime_mem z.2), hB.pieceTime_endTime hz]

/-- Ends outside the windows keep their velocities. -/
theorem endVelocity_plug_outer (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {y : Fin nE × Bool} (hy : ∀ i, loc i ≠ y) :
    endVelocity (plugEdge ψ f e loc δ T) (Fin.castAdd m y.1, y.2) = endVelocity e y := by
  unfold endVelocity
  rw [plugEdge_castAdd]
  exact hB.curveVelocity_windowEdge_of_outer hT (endTime_mem y.2) (hB.isOuterTime_endTime hy)

/-- The velocities at the inner ends are those of the tangle, scaled. -/
theorem endVelocity_plug_inner (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {z : (Fin k ⊕ Fin m) × Bool}
    (hz : InnerEnd (fun i => (loc i).2) z) :
    endVelocity (plugEdge ψ f e loc δ T) (pieceEdge loc z.1, z.2) =
      pieceRate δ z.1 • (mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (I.prod 𝓘(ℝ, ℝ)) (Prod.map ψ f)
        (modelPoint (T.endPos z)) (T.endVelocity z) : E × ℝ) := by
  have h := hB.curveVelocity_pieceEdge hT z.1 (endTime_mem z.2)
  rw [hB.pieceTime_endTime hz] at h
  refine h.trans (congrArg (fun v : E × ℝ => pieceRate δ z.1 • v) ?_)
  refine (curveVelocity_tangentMap
    ((contMDiff_wallChart hB.halfDisc hB.height).mdifferentiableAt (by simp))
    (((hT.isFramedCurve z.1).1 _ (endTime_mem z.2)).mdifferentiableWithinAt (by simp))
    (uniqueMDiffOn_Icc one_pos _ (endTime_mem z.2))).trans ?_
  rw [hT.curveVelocity_endTime z]
  rfl

/-- The old web outside the windows does not pass through the images of the core of the tangle. -/
theorem outer_ne_core (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {j : Fin nE} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (ho : IsOuterTime loc δ j t) {a : Fin k ⊕ Fin m} {τ : ℝ} (h : IsCore loc a τ) :
    (e j t).proj ≠ (pieceCurve (I := I) ψ f T a τ).proj := by
  intro he
  obtain ⟨i, b, hl, hd⟩ := hB.edge_mem_box j t ht _ (pos_mem_box hT h) he
  obtain ⟨rfl, rfl⟩ : j = (loc i).1 ∧ b = (loc i).2 := by simp [hl]
  have hd' : depth (loc i).2 t = 3 * δ i / 4 := le_antisymm hd (ho i _ rfl)
  have hle : depth (loc i).2 t ≤ δ i := by linarith [hB.pos i]
  have hw : windowTime (loc i).2 (δ i) t ∈ Icc (0 : ℝ) 1 :=
    windowTime_mem (hB.pos i) ((mem_windowSet (by linarith [hB.lt_half i])).2 ⟨ht, hle⟩)
  have h34 : depth (loc i).2 (windowTime (loc i).2 (δ i) t) = 3 / 4 := by
    rw [depth_windowTime (hB.pos i), hd']
    field_simp [(hB.pos i).ne']
  rw [← hB.windowEdge_of_outer hT ht ho, hB.windowEdge_of_le hle] at he
  have hp := wallChart_injOn hB.halfDisc hB.height (hT.mem_box_inl i _ hw h34.le)
    (pos_mem_box hT h) he
  rcases hT.injective _ _ _ hw _ (isCore_mem h) hp with ⟨ha, hτ⟩ | ⟨h01, -⟩
  · subst ha
    rw [← hτ] at h
    exact h34.not_lt h.2
  · rcases h01 with h0 | h0 <;> rw [h0] at h34 <;> cases hb : (loc i).2 <;>
      rw [hb] at h34 <;> norm_num [depth] at h34

omit [FiniteDimensional ℝ E] in
/-- No outer end lies in the image of the box. -/
theorem outer_end_notMem_box (hB : IsBase o ψ f n c e loc δ line) {y : Fin nE × Bool}
    (hy : ∀ i, loc i ≠ y) {x : ModelVec} (hx : x ∈ box) :
    (endFrame e y).proj ≠ Prod.map ψ f (modelPoint x) := by
  intro he
  obtain ⟨j, b'⟩ := y
  obtain ⟨i, b, hl, hd⟩ := hB.edge_mem_box j _ (endTime_mem b') x hx he
  have hb : b ≠ b' := fun h => hy i (h ▸ hl)
  cases b <;> cases b' <;> simp [depth, endTime] at hb hd <;>
    linarith [hB.lt_half i, hB.pos i]

omit [FiniteDimensional ℝ E] in
/-- Different inner ends of the tangle give different ends of the plugged drawing. -/
theorem pieceEdge_injOn (hB : IsBase o ψ f n c e loc δ line) :
    InjOn (fun z : (Fin k ⊕ Fin m) × Bool => (pieceEdge loc z.1, z.2))
      {z | InnerEnd (fun i => (loc i).2) z} := by
  rintro ⟨a, b⟩ hz ⟨a', b'⟩ hw h
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
  simp only at h1 h2
  subst h2
  rcases a with i | a <;> rcases a' with i' | a' <;>
    simp only [pieceEdge, Sum.elim_inl, Sum.elim_inr] at h1
  · obtain rfl := hB.loc_injective (Prod.ext (Fin.castAdd_injective _ _ h1)
      ((show b = (loc i).2 from hz).symm.trans hw))
    rfl
  · exact absurd h1 (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))
  · exact absurd h1.symm (Fin.ne_of_lt (by simp [Fin.lt_def]; omega))
  · obtain rfl := Fin.natAdd_injective _ _ h1
    rfl

omit [FiniteDimensional ℝ E] in
/-- A point of the chart is interior exactly when it is off the wall. -/
theorem wallChart_interior_iff (hB : IsBase o ψ f n c e loc δ line) {x : ModelVec}
    (hx : 0 ≤ x.1 0) :
    (Prod.map ψ f (modelPoint x)).1 ∈ I.interior S ↔ 0 < x.1 0 := by
  rw [← I.compl_boundary, mem_compl_iff, wallChart_mem_boundary_iff hB.halfDisc hx]
  exact ⟨fun h => lt_of_le_of_ne hx (Ne.symm h), fun h => h.ne'⟩

/-- The ends at the point of an outer end are the outer ends at this point. -/
theorem endFrame_plug_eq_outer_iff (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {y : Fin nE × Bool} (hy : ∀ i, loc i ≠ y)
    (w : Fin (nE + m) × Bool) :
    (endFrame (plugEdge ψ f e loc δ T) w).proj = (endFrame e y).proj ↔
      ∃ y', (endFrame e y').proj = (endFrame e y).proj ∧ w = (Fin.castAdd m y'.1, y'.2) := by
  constructor
  · intro h
    rcases plug_end_cases loc w with ⟨y', hy', rfl⟩ | ⟨z, hz, rfl⟩
    · exact ⟨y', by rw [← hB.endFrame_plug_outer hT hy']; exact h, rfl⟩
    · rw [hB.endFrame_plug_inner hz] at h
      exact absurd h.symm (hB.outer_end_notMem_box hy (pos_mem_box hT (isCore_endTime hz)))
  · rintro ⟨y', h, rfl⟩
    have hy' : ∀ i, loc i ≠ y' := by
      rintro i rfl
      obtain ⟨x, hx, hp⟩ := hB.window_mem_box i
      exact hB.outer_end_notMem_box hy hx (h.symm.trans hp)
    rw [hB.endFrame_plug_outer hT hy']
    exact h

/-- The ends at the point of an inner end are the inner ends at this point. -/
theorem endFrame_plug_eq_inner_iff (hB : IsBase o ψ f n c e loc δ line)
    (hT : IsTangle (fun i => (loc i).2) line T) {z : (Fin k ⊕ Fin m) × Bool}
    (hz : InnerEnd (fun i => (loc i).2) z) (w : Fin (nE + m) × Bool) :
    (endFrame (plugEdge ψ f e loc δ T) w).proj =
        Prod.map ψ f (modelPoint (T.endPos z)) ↔
      ∃ z', (InnerEnd (fun i => (loc i).2) z' ∧ T.endPos z' = T.endPos z) ∧
        w = (pieceEdge loc z'.1, z'.2) := by
  constructor
  · intro h
    rcases plug_end_cases loc w with ⟨y', hy', rfl⟩ | ⟨z', hz', rfl⟩
    · rw [hB.endFrame_plug_outer hT hy'] at h
      exact absurd h (hB.outer_end_notMem_box hy' (pos_mem_box hT (isCore_endTime hz)))
    · rw [hB.endFrame_plug_inner hz'] at h
      exact ⟨z', ⟨hz', wallChart_injOn hB.halfDisc hB.height (pos_mem_box hT (isCore_endTime hz'))
        (pos_mem_box hT (isCore_endTime hz)) h⟩, rfl⟩
  · rintro ⟨z', ⟨hz', h⟩, rfl⟩
    rw [hB.endFrame_plug_inner hz', ← h]
    rfl

end IsBase

end WallTangle

end Skein
