/-
One sheet of the summand runs beside both traces of a curve.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.CurveTraces
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.SummandFlags
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TracePotential

/-!
# The sheet of the summand at a crossing curve

In a column the trace `2 c` below a gap and its twin `2 c + 1` above it have beside them the one
sheet `c` of the first summand, so the odd regions at the two traces belong to one flag of it.

## Main results

* `NormalSurfaces.Haken.Naming.summandFlag_twin`: one sheet of `y` is beside both traces.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The flag of `y` beside a trace of a column. -/
theorem summandFlag_columnTrace {y : τ × Fin 10 → ℕ} (hy : N.IsSummand y) {C : Column τ}
    {k j : ℕ} (hk : k < edgeCount x C.edge) (hj : j < 2 * N.columnTotal C)
    (h₁ : summandRegion (N.columnTrace C k hk j).2 / 2 <
      edgeCount y (N.columnTrace C k hk j).1.edge) (h₂ : j / 2 < edgeCount y C.edge) :
    summandFlag (N.columnTrace C k hk j).1 (summandRegion (N.columnTrace C k hk j).2) h₁ =
      flagAt y C.edge C.face C.face_ne_fst C.face_ne_snd (j / 2) h₂ := by
  have hT : N.columnTotal C = edgeCount y C.edge :=
    hy.count_names 2 C.edge C.face C.face_ne_fst C.face_ne_snd
  unfold summandFlag
  by_cases hlt : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · have e : N.columnTrace C k hk j =
        (⟨C.edge.1.1, C.face, C.edge.1.2.1, C.edge.1.2.2, k, C.face_ne_fst, C.face_ne_snd,
          C.edge.2, hlt⟩, j) :=
      Prod.ext (flagAt_of_lt C.edge C.face _ _ k hk hlt) (if_pos hlt)
    refine flagAt_congr ((congrArg (fun p => p.1.edge) e).trans rfl)
      ((congrArg (fun p => p.1.face) e).trans rfl) ?_
    rw [e]
    unfold summandRegion
    omega
  · obtain ⟨h', e'⟩ := flagAt_of_not_lt C.edge C.face C.face_ne_fst C.face_ne_snd k hk hlt
    have e : N.columnTrace C k hk j =
        (⟨C.edge.1.1, C.face, C.edge.1.2.2, C.edge.1.2.1, oppositeIndex (edgeCount x C.edge) k,
          C.face_ne_snd, C.face_ne_fst, C.edge.2.symm, h'⟩, 2 * edgeCount y C.edge - (j + 1)) :=
      Prod.ext e' ((if_neg hlt).trans (by rw [hT]))
    refine Eq.trans ?_ (flagAt_reverse C.edge C.face C.face_ne_fst C.face_ne_snd (j / 2) h₂)
    refine flagAt_congr ((congrArg (fun p => p.1.edge) e).trans rfl)
      ((congrArg (fun p => p.1.face) e).trans rfl) ?_
    rw [hT] at hj
    rw [e]
    unfold summandRegion oppositeIndex
    omega

/-- **The two traces of a curve have one sheet of `y` beside them.** -/
theorem summandFlag_twin {y : τ × Fin 10 → ℕ} (hy : N.IsSummand y) {φ : CellFlag x} {j : ℕ}
    (ht : N.IsTrace φ j) (h₁ : summandRegion j / 2 < edgeCount y φ.edge)
    (h₂ : summandRegion (N.twin (φ, j)).2 / 2 < edgeCount y (N.twin (φ, j)).1.edge) :
    summandFlag (N.twin (φ, j)).1 (summandRegion (N.twin (φ, j)).2) h₂ =
      summandFlag φ (summandRegion j) h₁ := by
  obtain ⟨s, t, hst⟩ := (N.isTrace_iff φ j).1 ht
  have hh : ∀ s, flagHeight (N.names s) φ =
      stackHeight (N.columnNames (flagColumn φ) s) φ.index := fun s => rfl
  rw [hh, hh] at hst
  have hk : φ.index < edgeCount x (flagColumn φ).edge := φ.index_lt_edgeCount
  have hp : N.columnTrace (flagColumn φ) φ.index hk j = (φ, j) := N.columnTrace_flagColumn φ j
  have hjT := N.lt_two_mul_columnTotal hk hst
  obtain ⟨k, i, hk', htw, hi, hiT⟩ : ∃ k i, ∃ hk' : k < edgeCount x (flagColumn φ).edge,
      N.twin (φ, j) = N.columnTrace (flagColumn φ) k hk' i ∧ i / 2 = j / 2 ∧
        i < 2 * N.columnTotal (flagColumn φ) := by
    obtain ⟨c, rfl | rfl⟩ := j.even_or_odd'
    · have hc := crosses_iff_two_mul_lt.2 hst
      obtain ⟨hlt, -⟩ := N.lt_edgeCount_of_crosses hk hc
      exact ⟨φ.index + 1, 2 * c + 1, hlt, hp ▸ N.twin_columnTrace hk hlt hc, by omega, by omega⟩
    · have hc := crosses_iff_two_mul_succ_lt.2 hst
      obtain ⟨k, hke⟩ : ∃ k, φ.index = k + 1 := Nat.exists_eq_succ_of_ne_zero fun h0 => by
        rw [h0] at hc
        exact not_crosses_of_count_eq (by simp) c hc
      have hk₀ : k < edgeCount x (flagColumn φ).edge := by omega
      have hk₁ : k + 1 < edgeCount x (flagColumn φ).edge := hke ▸ hk
      rw [hke] at hc
      refine ⟨k, 2 * c, hk₀, ?_, by omega, by omega⟩
      have e := N.twin_columnTrace hk₀ hk₁ hc
      have hp' : N.columnTrace (flagColumn φ) (k + 1) hk₁ (2 * c + 1) = (φ, 2 * c + 1) := by
        simp only [← hke]
        exact hp
      rw [hp'] at e
      rw [← e, N.twin_twin (N.isTrace_columnTrace hk₀ (crosses_iff_two_mul_lt.1 hc))]
  have hr : summandRegion j / 2 = j / 2 := by
    unfold summandRegion
    omega
  have hlt : i / 2 < edgeCount y (flagColumn φ).edge := by
    have : edgeCount y (flagColumn φ).edge = edgeCount y φ.edge := rfl
    omega
  have key := summandFlag_columnTrace N hy hk' hiT (by rw [← htw]; exact h₂) hlt
  refine Eq.trans ?_ (key.trans (flagAt_congr rfl rfl (hi.trans hr.symm)))
  unfold summandFlag
  exact flagAt_congr (congrArg (fun p => p.1.edge) htw) (congrArg (fun p => p.1.face) htw)
    (congrArg (fun p : CellFlag x × ℕ => summandRegion p.2 / 2) htw)

end Naming

end NormalSurfaces.Haken
