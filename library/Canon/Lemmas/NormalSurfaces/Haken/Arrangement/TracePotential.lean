/-
Values along the traces of a naming.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Lines
import Canon.Lemmas.NormalSurfaces.Haken.LinePotential

/-!
# Values along traces

A trace crosses two sides of its flag.  When no trace closes up, values given to the crossings
of the changes of the end, and none to the others, are the differences along every trace curve of
a function of the traces.

## Main definitions

* `NormalSurfaces.Haken.summandRegion`: the region of the first summand beside a trace.

## Main results

* `NormalSurfaces.Haken.Naming.TraceStep.symm`: steps go back.
* `NormalSurfaces.Haken.Naming.exists_tracePotential`: values along traces are differences.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- The odd one of the two regions beside the trace `j`. -/
def summandRegion (j : ℕ) : ℕ := 2 * (j / 2) + 1

/-- The odd region beside a trace is odd. -/
theorem odd_summandRegion (j : ℕ) : Odd (summandRegion j) := ⟨j / 2, rfl⟩

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- A crossed side has both heights about the regions of the trace. -/
theorem surrounds_of_crossesSide {φ : CellFlag x} {a b : CellFlag x → Bool} {j : ℕ}
    (h : CrossesSide φ a b j) : Surrounds φ a b j ∧ Surrounds φ a b (j + 1) := by
  unfold CrossesSide at h
  unfold Surrounds
  omega

/-- Two regions about a side have the trace between them on it. -/
theorem crossesSide_of_surrounds {φ : CellFlag x} {a b : CellFlag x → Bool} {j : ℕ}
    (h : Surrounds φ a b j) (h' : Surrounds φ a b (j + 1)) : CrossesSide φ a b j := by
  unfold CrossesSide
  unfold Surrounds at h h'
  omega

/-- The odd region beside a trace is about the sides that it crosses. -/
theorem surrounds_summandRegion {φ : CellFlag x} {a b : CellFlag x → Bool} {j : ℕ}
    (h : CrossesSide φ a b j) : Surrounds φ a b (summandRegion j) := by
  unfold CrossesSide at h
  unfold Surrounds summandRegion
  omega

/-- The total does not see the face. -/
theorem total_sideFlip (φ : CellFlag x) : N.total φ.sideFlip = N.total φ := by
  have hd := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  have hface : Nat.count (fun i => edgeStack N.point φ.edge (fourthCorner φ.face φ.corner φ.far)
      hd.2.1 hd.2.2 i = true) (edgeCount x φ.edge) = N.total φ :=
    count_congr fun i hi => by
      unfold edgeStack
      rw [dif_pos hi, dif_pos hi]
      exact (congrArg N.point
        (sideFlip_flagAt φ.edge φ.face φ.face_ne_corner φ.face_ne_far i hi)).symm.trans
          (N.point_sideFlip _)
  by_cases hlt : φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
  · rw [← hface, show φ.sideFlip = ⟨φ.tetrahedron, fourthCorner φ.face φ.corner φ.far, φ.corner,
      φ.far, φ.index, hd.2.1, hd.2.2, φ.corner_ne_far, hlt⟩ from
        flagAt_of_lt φ.edge _ _ _ φ.index φ.index_lt_edgeCount hlt]
    rfl
  · obtain ⟨h', e⟩ := flagAt_of_not_lt φ.edge (fourthCorner φ.face φ.corner φ.far) hd.2.1
      hd.2.2 φ.index φ.index_lt_edgeCount hlt
    rw [← hface, show φ.sideFlip = _ from e]
    show Nat.count (fun i => edgeStack N.point φ.edge.reverse _ hd.2.2 hd.2.1 i = true)
      (edgeCount x φ.edge.reverse) = _
    rw [edgeCount_reverse, count_congr fun i hi =>
      edgeStack_reverse N.point φ.edge _ hd.2.1 hd.2.2 hi]
    have h := count_reverseStack (u := edgeStack N.point φ.edge (fourthCorner φ.face φ.corner φ.far)
      hd.2.1 hd.2.2) (le_refl (edgeCount x φ.edge))
    rwa [Nat.sub_self, Nat.count_zero, add_zero] at h

variable {N}

/-- Reading a trace back across the change of the face gives it again. -/
theorem traceHeight_sideFlip {φ : CellFlag x} {j : ℕ} (hj : N.IsTrace φ j) :
    traceHeight φ.sideFlip (N.total φ.sideFlip) (traceHeight φ (N.total φ) j) = j := by
  have hle := hj.isRegion.2.le_total N
  rw [N.total_sideFlip]
  unfold traceHeight
  rw [φ.sideFlip_sideFlip]
  by_cases hc : φ.sideFlip.corner = φ.corner
  · rw [if_pos hc, if_pos hc.symm]
  · rw [if_neg hc, if_neg (Ne.symm hc)]
    omega

/-- **Steps of traces go back.** -/
theorem TraceStep.symm {p q : CellFlag x × ℕ} (h : N.TraceStep p q) : N.TraceStep q p := by
  have ht := h.isTrace.1
  rcases h with ⟨hc, rfl⟩ | ⟨hc, rfl⟩ | ⟨hc, rfl⟩
  · refine Or.inl ⟨?_, ?_⟩
    · simpa only [CrossesSide, N.flagHeight_piece_endFlip] using hc
    · exact Prod.ext ((g.isFlagSurface hx).invol₀ p.1).symm rfl
  · refine Or.inr (Or.inl ⟨?_, ?_⟩)
    · have hP : flagHeight N.piece p.1 ≤ 2 * N.total p.1 := N.flagHeight_le 0 p.1
      have hQ : flagHeight N.point p.1 ≤ 2 * N.total p.1 := N.flagHeight_le 2 p.1
      simp only [CrossesSide, N.flagHeight_piece_sideFlip, sideHeight, traceHeight] at hc ⊢
      split_ifs <;> omega
    · obtain ⟨φ, j⟩ := p
      dsimp only at ht ⊢
      rw [traceHeight_sideFlip ht, φ.sideFlip_sideFlip]
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · simpa only [CrossesSide, N.flagHeight_arc_sheetFlip] using hc
    · exact Prod.ext (g.sheetFlip_sheetFlip hx p.1).symm rfl

/-- A step changes the flag. -/
theorem TraceStep.ne {p q : CellFlag x × ℕ} (h : N.TraceStep p q) : p ≠ q := by
  intro e
  have e := congrArg Prod.fst e
  rcases h with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩
  · exact (g.isFlagSurface hx).ne₀ p.1 e.symm
  · exact (g.isFlagSurface hx).ne₁ p.1 e.symm
  · exact (g.isFlagSurface hx).ne₂ p.1 e.symm

/-- A trace has at most two neighbours. -/
theorem TraceStep.eq_or_eq {p a b c : CellFlag x × ℕ} (ha : N.TraceStep p a)
    (hb : N.TraceStep p b) (hc : N.TraceStep p c) : a = b ∨ a = c ∨ b = c := by
  let cross : Fin 3 → Prop := ![CrossesSide p.1 N.piece N.arc p.2,
    CrossesSide p.1 N.piece N.point p.2, CrossesSide p.1 N.arc N.point p.2]
  let next : Fin 3 → CellFlag x × ℕ := ![(p.1.endFlip, p.2),
    (p.1.sideFlip, traceHeight p.1 (N.total p.1) p.2), (g.sheetFlip hx p.1, p.2)]
  have key : ∀ q, N.TraceStep p q → ∃ k, cross k ∧ next k = q := fun q hq => by
    rcases hq with ⟨h, e⟩ | ⟨h, e⟩ | ⟨h, e⟩
    exacts [⟨0, h, e.symm⟩, ⟨1, h, e.symm⟩, ⟨2, h, e.symm⟩]
  obtain ⟨i, hi, rfl⟩ := key a ha
  obtain ⟨j, hj, rfl⟩ := key b hb
  obtain ⟨k, hk, rfl⟩ := key c hc
  have hijk : ∀ i j k : Fin 3, i = j ∨ i = k ∨ j = k ∨ ∀ m, m = i ∨ m = j ∨ m = k := by decide
  rcases hijk i j k with e | e | e | hm
  · exact Or.inl (congrArg next e)
  · exact Or.inr (Or.inl (congrArg next e))
  · exact Or.inr (Or.inr (congrArg next e))
  · have hall : ∀ m, cross m := fun m => by
      rcases hm m with rfl | rfl | rfl
      exacts [hi, hj, hk]
    have h₀ : CrossesSide p.1 N.piece N.arc p.2 := hall 0
    have h₁ : CrossesSide p.1 N.piece N.point p.2 := hall 1
    have h₂ : CrossesSide p.1 N.arc N.point p.2 := hall 2
    exfalso
    unfold CrossesSide at h₀ h₁ h₂
    omega

variable (N)

/-- **Values along traces are differences**, when no trace closes up: `e` gives the values on
the changes of the end, at the odd region beside the trace. -/
theorem exists_tracePotential {H : Type*} [Group H]
    (hinf : ∀ p, N.IsTrace p.1 p.2 → {q | N.traceSetoid p q}.Infinite)
    (e : CellFlag x → ℕ → H)
    (he : ∀ φ j, CrossesSide φ N.piece N.arc j →
      e φ.endFlip (summandRegion j) = (e φ (summandRegion j))⁻¹) :
    ∃ μ : CellFlag x → ℕ → H,
      (∀ φ j, CrossesSide φ N.piece N.arc j →
        μ φ.endFlip j = μ φ j * e φ (summandRegion j)) ∧
      (∀ φ j, CrossesSide φ N.piece N.point j →
        μ φ.sideFlip (traceHeight φ (N.total φ) j) = μ φ j) ∧
      ∀ φ j, CrossesSide φ N.arc N.point j → μ (g.sheetFlip hx φ) j = μ φ j := by
  classical
  let w : CellFlag x × ℕ → CellFlag x × ℕ → H := fun p q =>
    if CrossesSide p.1 N.piece N.arc p.2 ∧ q = (p.1.endFlip, p.2) then e p.1 (summandRegion p.2)
    else 1
  have hback : ∀ p q, CrossesSide p.1 N.piece N.arc p.2 → q = (p.1.endFlip, p.2) →
      CrossesSide q.1 N.piece N.arc q.2 ∧ p = (q.1.endFlip, q.2) := by
    rintro p q hc rfl
    exact ⟨by simpa only [CrossesSide, N.flagHeight_piece_endFlip] using hc,
      Prod.ext ((g.isFlagSurface hx).invol₀ p.1).symm rfl⟩
  obtain ⟨μ, hμ⟩ := exists_stepPotential N.TraceStep (fun _ _ h => h.symm)
    (fun p h => h.ne rfl) (fun _ _ _ _ => TraceStep.eq_or_eq)
    (fun p q h => hinf p h.isTrace.1) w fun p q h => by
      by_cases hq : CrossesSide p.1 N.piece N.arc p.2 ∧ q = (p.1.endFlip, p.2)
      · have hp := hback p q hq.1 hq.2
        obtain ⟨hc, rfl⟩ := hq
        simp only [w, if_pos hp, if_pos (And.intro hc rfl)]
        exact he _ _ hc
      · simp only [w, if_neg hq, if_neg fun h : _ ∧ _ => hq (hback q p h.1 h.2), inv_one]
  refine ⟨fun φ j => μ (φ, j), fun φ j hc => ?_, fun φ j hc => ?_, fun φ j hc => ?_⟩
  · exact (hμ (φ, j) (φ.endFlip, j) (Or.inl ⟨hc, rfl⟩)).trans
      (congrArg (μ (φ, j) * ·) (if_pos ⟨hc, rfl⟩))
  · refine (hμ (φ, j) _ (Or.inr (Or.inl ⟨hc, rfl⟩))).trans
      ((congrArg (μ (φ, j) * ·) (if_neg fun h => ?_)).trans (mul_one _))
    have hface : φ.sideFlip.face = φ.endFlip.face :=
      congrArg CellFlag.face (congrArg Prod.fst h.2)
    exact (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).1
      ((flagAt_face φ.edge _ _ _ φ.index φ.index_lt_edgeCount).symm.trans hface)
  · refine (hμ (φ, j) _ (Or.inr (Or.inr ⟨hc, rfl⟩))).trans
      ((congrArg (μ (φ, j) * ·) (if_neg fun h => ?_)).trans (mul_one _))
    exact g.partner_ne (φ.tetrahedron, φ.face)
      (congrArg (fun ψ : CellFlag x => (ψ.tetrahedron, ψ.face)) (congrArg Prod.fst h.2))

end Naming

end NormalSurfaces.Haken
