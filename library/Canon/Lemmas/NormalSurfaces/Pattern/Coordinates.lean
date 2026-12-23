/-
The coordinates of a state that is closed and open.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellHomology
import Canon.Lemmas.NormalSurfaces.Pattern.CornerArcs
import Canon.Lemmas.NormalSurfaces.Pattern.CurveClasses
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Pattern.FaceArcs

/-!
# Coordinates of a normal state

In a state that is closed and open every curve on the boundary of a tetrahedron meets each edge at
most once, so its curves are triangles and squares.  Their numbers are coordinates with the arcs
of the state (`NormalSurfaces.State.exists_hasArcs`).  For coordinates with the arcs of a state
without returns the crossings are the flags of the cells
(`NormalSurfaces.State.HasArcs.flagEquiv`): the Euler characteristic and the number of components
of the state are those of the cells, and the switches of an edge are its crossing number.

This file contains lemmas and auxiliary definitions only.
-/

open NormalSurface StateCircles TetrahedralGluing

namespace NormalSurfaces.State

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {Q : State g N}

/-- Two crossings of one curve on one edge of a closed open state have one number. -/
theorem switchIndex_eq_of_sameCurve (hc : Q.IsClosed) (ho : Q.IsOpen) {φ ψ : Q.Crossing}
    (h : circleSetoid Q.endPerm Q.sidePerm φ ψ) {p q : Fin 4} (hφ : φ.OnEdge p q)
    (hψ : ψ.OnEdge p q) : φ.switchIndex p q = ψ.switchIndex p q := by
  obtain ⟨ht, hn, hf⟩ := conn_of_sameCurve h
  have btw : ∀ {x y z : Point N}, x.OnEdge p q → y.OnEdge p q → z.OnEdge p q → x.1 q ≤ y.1 q →
      y.1 q ≤ z.1 q → Point.Between x y z := fun hx hy hz h₁ h₂ =>
    ⟨p, q, hφ.1, fun c hp hq => ⟨hx c hp hq, hy c hp hq, hz c hp hq⟩, h₁, h₂⟩
  have hψX : ψ.far ∉ Q.pts φ.tetrahedron := ht ▸ ψ.far_notMem
  have hψY : ψ.near ∈ Q.pts φ.tetrahedron := ht ▸ ψ.near_mem
  have k₁ : ¬(φ.near.1 q ≤ φ.far.1 q ∧ φ.far.1 q ≤ ψ.near.1 q) := fun ⟨h₁, h₂⟩ =>
    φ.far_notMem (hc _ _ _ _ hn (btw hφ.2.1 hφ.2.2 hψ.2.1 h₁ h₂))
  have k₂ : ¬(ψ.near.1 q ≤ φ.far.1 q ∧ φ.far.1 q ≤ φ.near.1 q) := fun ⟨h₁, h₂⟩ =>
    φ.far_notMem (hc _ _ _ _ hn.symm (btw hψ.2.1 hφ.2.2 hφ.2.1 h₁ h₂))
  have k₃ : ¬(φ.near.1 q ≤ ψ.far.1 q ∧ ψ.far.1 q ≤ ψ.near.1 q) := fun ⟨h₁, h₂⟩ =>
    hψX (hc _ _ _ _ hn (btw hφ.2.1 hψ.2.2 hψ.2.1 h₁ h₂))
  have k₄ : ¬(ψ.near.1 q ≤ ψ.far.1 q ∧ ψ.far.1 q ≤ φ.near.1 q) := fun ⟨h₁, h₂⟩ =>
    hψX (hc _ _ _ _ hn.symm (btw hψ.2.1 hψ.2.2 hφ.2.1 h₁ h₂))
  have k₅ : ¬(φ.far.1 q ≤ φ.near.1 q ∧ φ.near.1 q ≤ ψ.far.1 q) := fun ⟨h₁, h₂⟩ =>
    (ho _ _ _ _ hf (btw hφ.2.2 hφ.2.1 hψ.2.2 h₁ h₂)) φ.near_mem
  have k₆ : ¬(ψ.far.1 q ≤ φ.near.1 q ∧ φ.near.1 q ≤ φ.far.1 q) := fun ⟨h₁, h₂⟩ =>
    (ho _ _ _ _ hf.symm (btw hψ.2.2 hφ.2.1 hφ.2.2 h₁ h₂)) φ.near_mem
  have k₇ : ¬(φ.far.1 q ≤ ψ.near.1 q ∧ ψ.near.1 q ≤ ψ.far.1 q) := fun ⟨h₁, h₂⟩ =>
    (ho _ _ _ _ hf (btw hφ.2.2 hψ.2.1 hψ.2.2 h₁ h₂)) hψY
  have k₈ : ¬(ψ.far.1 q ≤ ψ.near.1 q ∧ ψ.near.1 q ≤ φ.far.1 q) := fun ⟨h₁, h₂⟩ =>
    (ho _ _ _ _ hf.symm (btw hψ.2.2 hψ.2.1 hφ.2.2 h₁ h₂)) hψY
  have h₁ := hφ.step
  have h₂ := hψ.step
  have hpos : φ.position q = ψ.position q := by
    unfold Crossing.position
    omega
  rw [Crossing.switchIndex, Crossing.switchIndex, hpos, ht]

/-- **A closed open state has no returning arcs.** -/
theorem hasNoReturn_of_isClosed_of_isOpen (hc : Q.IsClosed) (ho : Q.IsOpen) : Q.HasNoReturn :=
  fun φ _ _ hφ hψ => φ.isOtherEnd_endFlip.1
    (hψ.eq_of_switchIndex hφ φ.isOtherEnd_endFlip.2.1 φ.isOtherEnd_endFlip.2.2.1
      (switchIndex_eq_of_sameCurve hc ho
        (circleSetoid_apply_left Q.endPerm Q.sidePerm φ) hφ hψ).symm)

/-- The numbers of arcs are balanced at every edge. -/
theorem HasNoReturn.isArcBalanced (h : Q.HasNoReturn) (t : τ) : IsArcBalanced (Q.arcCount t) :=
  ⟨fun a => by simp [arcCount], fun p q c d hpq hcp hcq hdp hdq => by
    rw [← h.switchCount_eq hpq hcp hcq, ← h.switchCount_eq hpq hdp hdq]⟩

namespace Crossing

/-- The crossing ends an arc at the corner `b`, on the edge from `b` to `c`. -/
def IsArcEnd (φ : Q.Crossing) (b c : Fin 4) : Prop :=
  φ.OnEdge b c ∧ φ.switchIndex b c < Q.arcCount φ.tetrahedron φ.face b

/-- Every crossing ends an arc at a corner. -/
theorem exists_isArcEnd (h : Q.HasNoReturn) (φ : Q.Crossing) : ∃ b c, φ.IsArcEnd b c := by
  obtain ⟨p, q, he⟩ := φ.exists_onEdge
  by_cases hlt : φ.switchIndex p q < Q.arcCount φ.tetrahedron φ.face p
  · exact ⟨p, q, he, hlt⟩
  · refine ⟨q, p, he.symm, ?_⟩
    have := he.switchIndex_reverse
    have := h.switchCount_eq (t := φ.tetrahedron) he.1 he.face_ne.1 he.face_ne.2
    omega

/-- A crossing ends an arc at one corner only. -/
theorem IsArcEnd.unique (h : Q.HasNoReturn) {φ : Q.Crossing} {b c b' c' : Fin 4}
    (h₁ : φ.IsArcEnd b c) (h₂ : φ.IsArcEnd b' c') : b' = b ∧ c' = c := by
  rcases h₁.1.edge_eq h₂.1 with e | ⟨rfl, rfl⟩
  · exact e
  · have := h₁.1.switchIndex_reverse
    have := h.switchCount_eq (t := φ.tetrahedron) h₁.1.1 h₁.1.face_ne.1 h₁.1.face_ne.2
    have := h₁.2
    have := h₂.2
    omega

/-- The other end of the arc cuts off the same corner and has the same number. -/
theorem IsArcEnd.endFlip (h : Q.HasNoReturn) {φ : Q.Crossing} {b c d : Fin 4}
    (hφ : φ.IsArcEnd b c) (hd : φ.face ≠ d) (hbd : b ≠ d) (hcd : c ≠ d) :
    φ.endFlip.IsArcEnd b d ∧ φ.endFlip.switchIndex b d = φ.switchIndex b c := by
  obtain ⟨he, hi⟩ := h.endFlip_onEdge hd hbd hcd hφ.1 hφ.2
  refine ⟨⟨he, ?_⟩, hi⟩
  rw [hi, φ.isOtherEnd_endFlip.2.1, φ.isOtherEnd_endFlip.2.2.1]
  exact hφ.2

/-- The two ends of one arc lie on one curve. -/
theorem IsArcEnd.sameCurve (h : Q.HasNoReturn) {φ ψ : Q.Crossing} {b c c' : Fin 4}
    (hφ : φ.IsArcEnd b c) (hψ : ψ.IsArcEnd b c') (ht : ψ.tetrahedron = φ.tetrahedron)
    (hf : ψ.face = φ.face) (hi : ψ.switchIndex b c' = φ.switchIndex b c) :
    circleSetoid Q.endPerm Q.sidePerm φ ψ := by
  by_cases hc : c' = c
  · subst hc
    exact (hψ.1.eq_of_switchIndex hφ.1 ht hf hi) ▸ Setoid.refl' _ _
  · obtain ⟨he, he'⟩ := hφ.endFlip h (hf ▸ hψ.1.face_ne.2) hψ.1.1 (Ne.symm hc)
    have : φ.endFlip = ψ := he.1.eq_of_switchIndex hψ.1 (φ.isOtherEnd_endFlip.2.1.trans ht.symm)
      (φ.isOtherEnd_endFlip.2.2.1.trans hf.symm) (he'.trans hi.symm)
    exact this ▸ circleSetoid_apply_left Q.endPerm Q.sidePerm φ

/-- Two crossings at one position of a tetrahedron lie on one curve. -/
theorem OnEdge.sameCurve {φ ψ : Q.Crossing} {p q : Fin 4} (hφ : φ.OnEdge p q) (hψ : ψ.OnEdge p q)
    (ht : ψ.tetrahedron = φ.tetrahedron) (hi : φ.switchIndex p q = ψ.switchIndex p q) :
    circleSetoid Q.endPerm Q.sidePerm φ ψ := by
  by_cases hf : ψ.face = φ.face
  · exact (hψ.eq_of_switchIndex hφ ht hf hi.symm) ▸ Setoid.refl' _ _
  · have hface : φ.sideFlip.face = ψ.face :=
      (eq_fourthCorner φ.face p q φ.sideFlip.face hφ.face_ne.1 hφ.face_ne.2 hφ.1
        φ.sideFlip_face_ne hφ.sideFlip.1.face_ne.1 hφ.sideFlip.1.face_ne.2).trans
        (eq_fourthCorner φ.face p q ψ.face hφ.face_ne.1 hφ.face_ne.2 hφ.1
          hf hψ.face_ne.1 hψ.face_ne.2).symm
    have : φ.sideFlip = ψ :=
      hφ.sideFlip.1.eq_of_switchIndex hψ ht.symm hface (hφ.sideFlip.2.trans hi)
    exact this ▸ circleSetoid_apply_right Q.endPerm Q.sidePerm φ

end Crossing

namespace Crossing

variable (hn : Q.HasNoReturn)

/-- The arc that ends at a crossing, in the numbering from the corners of its tetrahedron. -/
noncomputable def arc {t : τ} (φ : Q.Crossing) (ht : φ.tetrahedron = t) :
    CornerArc (Q.arcCount t) :=
  ⟨φ.face, (φ.exists_isArcEnd hn).choose,
    φ.switchIndex (φ.exists_isArcEnd hn).choose (φ.exists_isArcEnd hn).choose_spec.choose,
    ht ▸ (φ.exists_isArcEnd hn).choose_spec.choose_spec.2⟩

include hn in
/-- The arc is read from the corner that it cuts off. -/
theorem IsArcEnd.arc_eq {t : τ} {φ : Q.Crossing} {b c : Fin 4} (h : φ.IsArcEnd b c)
    (ht : φ.tetrahedron = t) :
    φ.arc hn ht = ⟨φ.face, b, φ.switchIndex b c, ht ▸ h.2⟩ := by
  obtain ⟨e₁, e₂⟩ := h.unique hn (φ.exists_isArcEnd hn).choose_spec.choose_spec
  refine CornerArc.ext rfl e₁ ?_
  simp only [arc]
  rw [e₂, e₁]

include hn in
/-- The arc has an end at the crossing. -/
theorem OnEdge.arc_endsOn {t : τ} {φ : Q.Crossing} {p q : Fin 4} (h : φ.OnEdge p q)
    (ht : φ.tetrahedron = t) :
    (φ.arc hn ht).EndsOn p q ∧ (φ.arc hn ht).indexFrom p q = φ.switchIndex p q := by
  obtain ⟨b, c, hbc⟩ := φ.exists_isArcEnd hn
  rw [hbc.arc_eq hn]
  subst ht
  refine ⟨⟨h.1, h.face_ne.1, h.face_ne.2, ?_⟩, ?_⟩
  · rcases hbc.1.edge_eq h with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rcases hbc.1.edge_eq h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact if_pos rfl
    · have := hbc.1.switchIndex_reverse
      have := hn.switchCount_eq (t := φ.tetrahedron) hbc.1.1 hbc.1.face_ne.1 hbc.1.face_ne.2
      simp only [CornerArc.indexFrom, if_neg h.1.symm]
      omega

end Crossing

/-- **The curves in a tetrahedron as classes of arcs**: the arcs of one curve form a class, the
classes are the smallest that join common ends, and the ends of the classes are the crossings of
the curves. -/
theorem exists_arcSetoid (hn : Q.HasNoReturn) (t : τ) :
    ∃ (r : Setoid (CornerArc (Q.arcCount t))) (cr : CornerArc (Q.arcCount t) → Q.Crossing),
      JoinsEnds r ∧ (∀ s, JoinsEnds s → r ≤ s) ∧
      (∀ α β, r α β ↔ circleSetoid Q.endPerm Q.sidePerm (cr α) (cr β)) ∧
      ∀ (α : CornerArc (Q.arcCount t)) (p q : Fin 4), α.EndsOn p q →
        ∃ ψ : Q.Crossing, ψ.tetrahedron = t ∧ ψ.OnEdge p q ∧
          ψ.switchIndex p q = α.indexFrom p q ∧
          circleSetoid Q.endPerm Q.sidePerm (cr α) ψ := by
  have hA := hn.isArcBalanced t
  have hcr : ∀ α : CornerArc (Q.arcCount t), ∃ φ : Q.Crossing, φ.tetrahedron = t ∧
      φ.face = α.face ∧ φ.IsArcEnd α.corner (thirdCorner α.face α.corner) ∧
        φ.switchIndex α.corner (thirdCorner α.face α.corner) = α.index := by
    intro α
    have hab : α.face ≠ α.corner := fun e => by
      have := α.index_lt
      rw [← e, hA.1] at this
      exact absurd this (Nat.not_lt_zero _)
    have h₁ := thirdCorner_ne α.face α.corner
    obtain ⟨φ, hφt, hφf, hφe, hφi⟩ := Q.exists_crossing t (a := α.face) h₁.2.symm hab h₁.1.symm
      (i := α.index) (by
        rw [hn.switchCount_eq h₁.2.symm hab h₁.1.symm]
        exact lt_of_lt_of_le α.index_lt (Nat.le_add_right _ _))
    exact ⟨φ, hφt, hφf, ⟨hφe, by rw [hφi, hφt, hφf]; exact α.index_lt⟩, hφi⟩
  choose cr hcrt hcrf hcre hcri using hcr
  -- the end of an arc on an edge, as a crossing
  have hend : ∀ (α : CornerArc (Q.arcCount t)) (p q : Fin 4), α.EndsOn p q →
      ∃ ψ : Q.Crossing, ψ.tetrahedron = t ∧ ψ.face = α.face ∧ ψ.OnEdge p q ∧
        ψ.switchIndex p q = α.indexFrom p q ∧
        circleSetoid Q.endPerm Q.sidePerm (cr α) ψ := by
    rintro α p q ⟨hpq, hp, hq, hcor⟩
    have hlt := α.index_lt
    have hsum := hn.switchCount_eq (t := t) hpq hp hq
    obtain ⟨ψ, hψt, hψf, hψe, hψi⟩ := Q.exists_crossing t (a := α.face) hpq hp hq
      (i := α.indexFrom p q) (hsum ▸ CornerArc.indexFrom_lt ⟨hpq, hp, hq, hcor⟩)
    refine ⟨ψ, hψt, hψf, hψe, hψi, ?_⟩
    have hrev := hψe.switchIndex_reverse
    rw [hψt] at hrev
    unfold CornerArc.indexFrom at hψi
    rcases hcor with e | e
    · rw [e] at hlt
      rw [if_pos e] at hψi
      have he := hcre α
      have hi := hcri α
      generalize thirdCorner α.face α.corner = c at he hi
      rw [e] at he hi
      exact he.sameCurve hn ⟨hψe, by rw [hψt, hψf, hψi]; exact hlt⟩ (hψt.trans (hcrt α).symm)
        (hψf.trans (hcrf α).symm) (hψi.trans hi.symm)
    · rw [e] at hlt
      rw [if_neg (e ▸ hpq.symm)] at hψi
      have he := hcre α
      have hi := hcri α
      generalize thirdCorner α.face α.corner = c at he hi
      rw [e] at he hi
      exact he.sameCurve hn ⟨hψe.symm, by rw [hψt, hψf]; omega⟩ (hψt.trans (hcrt α).symm)
        (hψf.trans (hcrf α).symm) (by omega)
  have hjoin : JoinsEnds (Setoid.comap cr (circleSetoid Q.endPerm Q.sidePerm)) := by
    intro α β p q hα hβ hi
    obtain ⟨ψ, hψt, -, hψe, hψi, hψc⟩ := hend α p q hα
    obtain ⟨χ, hχt, -, hχe, hχi, hχc⟩ := hend β p q hβ
    exact Setoid.trans' (circleSetoid Q.endPerm Q.sidePerm) hψc
      (Setoid.trans' _ (hψe.sameCurve hχe (hχt.trans hψt.symm) (by omega)) (Setoid.symm' _ hχc))
  refine ⟨_, cr, hjoin, fun s hs α β hαβ => ?_, fun _ _ => Iff.rfl, fun α p q h => ?_⟩
  · -- what the crossings of the tetrahedron read in a coarser setoid
    classical
    let f : Q.Crossing → Option (Quotient s) := fun φ =>
      if h : φ.tetrahedron = t then some (Quotient.mk s (φ.arc hn h)) else none
    have hf : circleSetoid Q.endPerm Q.sidePerm ≤ Setoid.ker f := by
      refine circleSetoid_le (fun φ => ?_) fun φ => ?_ <;> rw [Setoid.ker_def] <;>
        by_cases ht : φ.tetrahedron = t
      · obtain ⟨b, c, hbc⟩ := φ.exists_isArcEnd hn
        obtain ⟨hd, hbd, hcd⟩ :=
          fourthCorner_ne φ.face b c hbc.1.face_ne.1 hbc.1.face_ne.2 hbc.1.1
        obtain ⟨he, hi⟩ := hbc.endFlip hn hd.symm hbd.symm hcd.symm
        have ht' : φ.endFlip.tetrahedron = t := φ.isOtherEnd_endFlip.2.1.trans ht
        change f φ = f φ.endFlip
        simp only [f, dif_pos ht, dif_pos ht', hbc.arc_eq hn, he.arc_eq hn]
        refine congrArg some (congrArg (Quotient.mk s) ?_)
        exact CornerArc.ext φ.isOtherEnd_endFlip.2.2.1.symm rfl hi.symm
      · change f φ = f φ.endFlip
        have ht' : φ.endFlip.tetrahedron ≠ t := φ.isOtherEnd_endFlip.2.1.symm ▸ ht
        simp only [f, dif_neg ht, dif_neg ht']
      · obtain ⟨b, c, hbc⟩ := φ.exists_isArcEnd hn
        obtain ⟨he, hi⟩ := hbc.1.sideFlip
        have ht' : φ.sideFlip.tetrahedron = t := ht
        have hone := hbc.1.arc_endsOn hn ht
        have htwo := he.arc_endsOn hn ht'
        change f φ = f φ.sideFlip
        simp only [f, dif_pos ht, dif_pos ht']
        exact congrArg some (Quotient.sound
          (hs _ _ b c hone.1 htwo.1 (hone.2.trans (hi.symm.trans htwo.2.symm))))
      · change f φ = f φ.sideFlip
        have ht' : φ.sideFlip.tetrahedron ≠ t := ht
        simp only [f, dif_neg ht, dif_neg ht']
    have hcr' : ∀ γ, f (cr γ) = some (Quotient.mk s γ) := fun γ => by
      simp only [f, dif_pos (hcrt γ)]
      refine congrArg some (congrArg (Quotient.mk s) ?_)
      rw [(hcre γ).arc_eq hn]
      exact CornerArc.ext (hcrf γ) rfl (hcri γ)
    have h := hf hαβ
    rw [Setoid.ker_def, hcr', hcr', Option.some.injEq] at h
    exact Quotient.exact h
  · obtain ⟨ψ, h₁, -, h₂, h₃, h₄⟩ := hend α p q h
    exact ⟨ψ, h₁, h₂, h₃, h₄⟩

/-- The arcs in one tetrahedron of a closed open state are those of triangles and squares of one
kind. -/
theorem exists_localCoordinates (hc : Q.IsClosed) (ho : Q.IsOpen) (t : τ) :
    ∃ x : Fin 10 → ℕ, (∀ a b, ∑ k, arcNumber k a b * x k = Q.arcCount t a b) ∧
      (∀ k, 7 ≤ k.val → x k = 0) ∧
      ∀ k l, IsMiddleType k → IsMiddleType l → k ≠ l → x k = 0 ∨ x l = 0 := by
  have hn := hasNoReturn_of_isClosed_of_isOpen hc ho
  obtain ⟨r, cr, hjoin, -, hr, hend⟩ := exists_arcSetoid hn t
  have hone : CrossesAtMostOnce r := by
    intro α β p q hαβ hα hβ
    obtain ⟨ψ, -, hψe, hψi, hψc⟩ := hend α p q hα
    obtain ⟨χ, -, hχe, hχi, hχc⟩ := hend β p q hβ
    rw [← hψi, ← hχi]
    exact switchIndex_eq_of_sameCurve hc ho
      (Setoid.trans' _ (Setoid.symm' _ hψc) (Setoid.trans' _ ((hr α β).1 hαβ) hχc)) hψe hχe
  obtain ⟨x, hx, hx7, hxc, -⟩ :=
    exists_coordinates_of_crossing_le_one (hn.isArcBalanced t) hjoin hone
  exact ⟨x, hx, hx7, hxc⟩

/-- The coordinates leave the arcs of the state. -/
def HasArcs (Q : State g N) (x : τ × Fin 10 → ℕ) : Prop :=
  ∀ f b, arcSum x f b = Q.arcCount f.1 f.2 b

/-- **A closed open state has coordinates**: compatible, without octagons, and with its arcs. -/
theorem exists_hasArcs (hc : Q.IsClosed) (ho : Q.IsOpen) :
    ∃ x : τ × Fin 10 → ℕ, Q.HasArcs x ∧ IsCompatible x ∧ ∀ t k, 7 ≤ k.val → x (t, k) = 0 := by
  choose x hx hx7 hxc using exists_localCoordinates hc ho
  exact ⟨fun p => x p.1 p.2, fun f b => hx f.1 f.2 b, fun t => hxc t, hx7⟩

namespace HasArcs

variable {x : τ × Fin 10 → ℕ} (hx : Q.HasArcs x) (hn : Q.HasNoReturn)

include hx in
/-- The coordinates solve the matching equations. -/
theorem matching (f : τ × Fin 4) (b : Fin 4) :
    arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b) := by
  rw [hx, hx, arcCount_map]

include hx hn in
/-- **The switches of an edge are its crossing number.** -/
theorem edgeCount_eq (o : OrientedEdge τ) :
    edgeCount x o = Q.switchCount o.1.1 o.1.2.1 o.1.2.2 := by
  rw [edgeCount, hx, hx, hn.switchCount_eq o.2 (thirdCorner_ne _ _).1 (thirdCorner_ne _ _).2]

/-- The flag of a crossing. -/
noncomputable def toFlag (φ : Q.Crossing) : CellFlag x where
  tetrahedron := φ.tetrahedron
  face := φ.face
  corner := (φ.exists_isArcEnd hn).choose
  far := (φ.exists_isArcEnd hn).choose_spec.choose
  index := φ.switchIndex (φ.exists_isArcEnd hn).choose (φ.exists_isArcEnd hn).choose_spec.choose
  face_ne_corner := (φ.exists_isArcEnd hn).choose_spec.choose_spec.1.face_ne.1
  face_ne_far := (φ.exists_isArcEnd hn).choose_spec.choose_spec.1.face_ne.2
  corner_ne_far := (φ.exists_isArcEnd hn).choose_spec.choose_spec.1.1
  index_lt := (hx _ _).symm ▸ (φ.exists_isArcEnd hn).choose_spec.choose_spec.2

/-- The flag is read from the arc that ends at the crossing. -/
theorem toFlag_eq {φ : Q.Crossing} {b c : Fin 4} (h : φ.IsArcEnd b c) :
    toFlag hx hn φ = ⟨φ.tetrahedron, φ.face, b, c, φ.switchIndex b c, h.1.face_ne.1, h.1.face_ne.2,
      h.1.1, (hx _ _).symm ▸ h.2⟩ := by
  obtain ⟨e₁, e₂⟩ := h.unique hn (φ.exists_isArcEnd hn).choose_spec.choose_spec
  refine CellFlag.ext rfl rfl e₁ e₂ ?_
  simp only [toFlag]
  rw [e₂, e₁]

/-- The flag of a crossing is the flag at its position. -/
theorem toFlag_eq_flagAt {φ : Q.Crossing} {p q : Fin 4} (h : φ.OnEdge p q) :
    toFlag hx hn φ = flagAt x ⟨(φ.tetrahedron, p, q), h.1⟩ φ.face h.face_ne.1 h.face_ne.2
      (φ.switchIndex p q) ((edgeCount_eq hx hn _).symm ▸ h.switchIndex_lt) := by
  by_cases hlt : φ.switchIndex p q < Q.arcCount φ.tetrahedron φ.face p
  · rw [flagAt_of_lt _ _ _ _ _ _ ((hx _ _).symm ▸ hlt), toFlag_eq hx hn ⟨h, hlt⟩]
  · obtain ⟨h', e⟩ := flagAt_of_not_lt (x := x) ⟨(φ.tetrahedron, p, q), h.1⟩ φ.face h.face_ne.1
      h.face_ne.2 (φ.switchIndex p q) ((edgeCount_eq hx hn _).symm ▸ h.switchIndex_lt)
      (by rw [hx]; exact hlt)
    have hr := h.switchIndex_reverse
    have hs := hn.switchCount_eq (t := φ.tetrahedron) h.1 h.face_ne.1 h.face_ne.2
    rw [e, toFlag_eq hx hn ⟨h.symm, by omega⟩]
    refine CellFlag.ext rfl rfl rfl rfl ?_
    simp only [oppositeIndex, edgeCount_eq hx hn]
    omega

/-- Different crossings have different flags, and every flag occurs. -/
theorem toFlag_bijective : Function.Bijective (toFlag hx hn) := by
  constructor
  · intro φ ψ e
    obtain ⟨b, c, hφ⟩ := φ.exists_isArcEnd hn
    obtain ⟨b', c', hψ⟩ := ψ.exists_isArcEnd hn
    rw [toFlag_eq hx hn hφ, toFlag_eq hx hn hψ] at e
    simp only [CellFlag.mk.injEq] at e
    obtain ⟨ht, hf, rfl, rfl, hi⟩ := e
    exact hφ.1.eq_of_switchIndex hψ.1 ht hf hi
  · rintro ⟨t, a, b, c, i, hab, hac, hbc, hi⟩
    rw [hx] at hi
    obtain ⟨φ, rfl, rfl, he, rfl⟩ := Q.exists_crossing t (a := a) hbc hab hac (i := i)
      (by rw [hn.switchCount_eq hbc hab hac]; exact lt_of_lt_of_le hi (Nat.le_add_right _ _))
    exact ⟨φ, toFlag_eq hx hn ⟨he, hi⟩⟩

/-- **The crossings are the flags of the cells.** -/
noncomputable def flagEquiv : Q.Crossing ≃ CellFlag x :=
  Equiv.ofBijective _ (toFlag_bijective hx hn)

/-- The flags change their end as the crossings do. -/
theorem flagEquiv_endPerm (φ : Q.Crossing) :
    flagEquiv hx hn (Q.endPerm φ) = TetrahedralGluing.endPerm x (flagEquiv hx hn φ) := by
  obtain ⟨b, c, hφ⟩ := φ.exists_isArcEnd hn
  have h4 := fourthCorner_ne φ.face b c hφ.1.face_ne.1 hφ.1.face_ne.2 hφ.1.1
  obtain ⟨he, hi⟩ := hφ.endFlip hn h4.1.symm h4.2.1.symm h4.2.2.symm
  change toFlag hx hn φ.endFlip = (toFlag hx hn φ).endFlip
  rw [toFlag_eq hx hn he, toFlag_eq hx hn hφ]
  exact CellFlag.ext φ.isOtherEnd_endFlip.2.1 φ.isOtherEnd_endFlip.2.2.1 rfl rfl hi

/-- The flags change their face as the crossings do. -/
theorem flagEquiv_sidePerm (φ : Q.Crossing) :
    flagEquiv hx hn (Q.sidePerm φ) = TetrahedralGluing.sidePerm x (flagEquiv hx hn φ) := by
  obtain ⟨b, c, hφ⟩ := φ.exists_isArcEnd hn
  have hface : φ.sideFlip.face = fourthCorner φ.face b c :=
    eq_fourthCorner _ _ _ _ hφ.1.face_ne.1 hφ.1.face_ne.2 hφ.1.1 φ.sideFlip_face_ne
      hφ.1.sideFlip.1.face_ne.1 hφ.1.sideFlip.1.face_ne.2
  change toFlag hx hn φ.sideFlip = (toFlag hx hn φ).sideFlip
  rw [toFlag_eq_flagAt hx hn hφ.1.sideFlip.1, toFlag_eq hx hn hφ]
  simp only [CellFlag.sideFlip, CellFlag.edge, hface, hφ.1.sideFlip.2]
  rfl

/-- The flags change their tetrahedron as the crossings do. -/
theorem flagEquiv_sheetPerm (φ : Q.Crossing) :
    flagEquiv hx hn (Q.sheetPerm φ) = g.sheetPerm (matching hx) (flagEquiv hx hn φ) := by
  obtain ⟨b, c, hφ⟩ := φ.exists_isArcEnd hn
  obtain ⟨he, hi⟩ := hφ.1.sheetFlip
  have hlt : φ.sheetFlip.IsArcEnd (g.vertexMap (φ.tetrahedron, φ.face) b)
      (g.vertexMap (φ.tetrahedron, φ.face) c) :=
    ⟨he, by rw [hi]; exact (Q.arcCount_map (φ.tetrahedron, φ.face) b).symm ▸ hφ.2⟩
  change toFlag hx hn φ.sheetFlip = g.sheetFlip (matching hx) (toFlag hx hn φ)
  rw [toFlag_eq hx hn hlt, toFlag_eq hx hn hφ]
  exact CellFlag.ext rfl rfl rfl rfl hi

include hx hn in
/-- The Euler characteristic of a state is that of the cells. -/
theorem chi_eq :
    Q.chi = FlagSurface.eulerChar (TetrahedralGluing.endPerm x) (TetrahedralGluing.sidePerm x)
      (g.sheetPerm (matching hx)) := by
  simp only [State.chi, FlagSurface.eulerChar]
  rw [numCircles_congr (flagEquiv hx hn) (flagEquiv_sidePerm hx hn) (flagEquiv_sheetPerm hx hn),
    numCircles_congr (flagEquiv hx hn) (flagEquiv_endPerm hx hn) (flagEquiv_sheetPerm hx hn),
    numCircles_congr (flagEquiv hx hn) (flagEquiv_endPerm hx hn) (flagEquiv_sidePerm hx hn)]

include hx hn in
/-- The components of a state are those of the cells. -/
theorem numComponents_eq :
    Q.numComponents = Nat.card (Quotient (FlagSurface.flagSetoid (TetrahedralGluing.endPerm x)
      (TetrahedralGluing.sidePerm x) (g.sheetPerm (matching hx)))) :=
  card_flagSetoid_congr (flagEquiv hx hn) (flagEquiv_endPerm hx hn) (flagEquiv_sidePerm hx hn)
    (flagEquiv_sheetPerm hx hn)

include hx hn in
/-- **The Euler characteristic of a state is that of its coordinates.** -/
theorem hasEulerCharacteristic [Fintype τ] (hc : IsCompatible x)
    (hoct : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1) (hrev : g.HasNoReversedEdge) :
    g.HasEulerCharacteristic x Q.chi := by
  obtain ⟨χ, hχ⟩ := g.exists_hasEulerCharacteristic (matching hx)
  rwa [chi_eq hx hn, ← HasEulerCharacteristic.eq_eulerChar g (matching hx) hc hoct hrev hχ]

end HasArcs

end NormalSurfaces.State
