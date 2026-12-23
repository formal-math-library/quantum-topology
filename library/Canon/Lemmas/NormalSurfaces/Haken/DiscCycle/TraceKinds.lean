/-
The three sides of a flag and the traces across them.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.TracePotential
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Translate

/-!
# The sides crossed by traces

The three changes of a flag go across its three sides: piece to arc, piece to point, arc to point.
A trace crossing a side is seen from the other flag of the side, and translations keep this.

## Main definitions

* `NormalSurfaces.Haken.Naming.flips`: the three changes of flags.
* `NormalSurfaces.Haken.Naming.CrossesKind`, `kindFlip`: a trace across a side.

## Main results

* `NormalSurfaces.Haken.Naming.exists_kind_of_traceStep`: steps go across sides.
* `NormalSurfaces.Haken.Naming.crossesKind_translate`, `kindFlip_translate`: translations.
-/

open Equiv NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken.Naming

variable {τ : Type} {x : τ × Fin 10 → ℕ} {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} {N : Naming g hx}

/-- The two names of a side: of the changes of the end, of the face and of the tetrahedron. -/
def sideNames : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (0, 2), (1, 2)]

variable (N) in
/-- The trace `p` crosses the side `k` of its flag. -/
def CrossesKind (k : Fin 3) (p : CellFlag x × ℕ) : Prop :=
  CrossesSide p.1 (N.names (sideNames k).1) (N.names (sideNames k).2) p.2

variable (N) in
/-- The trace `p` seen across the side `k`. -/
def kindFlip (k : Fin 3) (p : CellFlag x × ℕ) : CellFlag x × ℕ :=
  ![(p.1.endFlip, p.2), (p.1.sideFlip, traceHeight p.1 (N.total p.1) p.2),
    (g.sheetFlip hx p.1, p.2)] k

variable (g hx) in
/-- The three changes of flags. -/
def flips : Fin 3 → Perm (CellFlag x) := ![endPerm x, sidePerm x, g.sheetPerm hx]

/-- The three changes of a flag. -/
theorem flips_apply (y : CellFlag x) :
    flips g hx 0 y = y.endFlip ∧ flips g hx 1 y = y.sideFlip ∧
      flips g hx 2 y = g.sheetFlip hx y :=
  ⟨endPerm_apply y, sidePerm_apply y, sheetPerm_apply g hx y⟩

/-- The three changes of a place on a trace. -/
theorem kindFlip_apply (p : CellFlag x × ℕ) :
    N.kindFlip 0 p = (p.1.endFlip, p.2) ∧
      N.kindFlip 1 p = (p.1.sideFlip, traceHeight p.1 (N.total p.1) p.2) ∧
      N.kindFlip 2 p = (g.sheetFlip hx p.1, p.2) :=
  ⟨rfl, rfl, rfl⟩

/-- The sides that the three kinds of steps cross. -/
theorem crossesKind_apply (p : CellFlag x × ℕ) :
    (N.CrossesKind 0 p ↔ CrossesSide p.1 N.piece N.arc p.2) ∧
      (N.CrossesKind 1 p ↔ CrossesSide p.1 N.piece N.point p.2) ∧
      (N.CrossesKind 2 p ↔ CrossesSide p.1 N.arc N.point p.2) :=
  ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩

/-- The flag changes as its kind says. -/
theorem kindFlip_fst (k : Fin 3) (p : CellFlag x × ℕ) :
    (N.kindFlip k p).1 = flips g hx k p.1 := by
  fin_cases k <;> rfl

/-- Crossing a side is a step of the trace. -/
theorem traceStep_kindFlip {k : Fin 3} {p : CellFlag x × ℕ} (h : N.CrossesKind k p) :
    N.TraceStep p (N.kindFlip k p) := by
  fin_cases k
  exacts [Or.inl ⟨h, rfl⟩, Or.inr (Or.inl ⟨h, rfl⟩), Or.inr (Or.inr ⟨h, rfl⟩)]

/-- Every step of a trace crosses a side of one of the three kinds. -/
theorem exists_kind_of_traceStep {p q : CellFlag x × ℕ} (h : N.TraceStep p q) :
    ∃ k, N.CrossesKind k p ∧ N.kindFlip k p = q := by
  rcases h with ⟨h, rfl⟩ | ⟨h, rfl⟩ | ⟨h, rfl⟩
  exacts [⟨0, h, rfl⟩, ⟨1, h, rfl⟩, ⟨2, h, rfl⟩]

/-- Only traces cross sides. -/
theorem CrossesKind.isTrace {k : Fin 3} {p : CellFlag x × ℕ} (h : N.CrossesKind k p) :
    N.IsTrace p.1 p.2 :=
  isTrace_of_crossesSide h

/-- A crossing lies below the top of the stack. -/
theorem CrossesKind.lt {k : Fin 3} {p : CellFlag x × ℕ} (h : N.CrossesKind k p) :
    p.2 < 2 * N.total p.1 + 1 :=
  Nat.lt_succ_of_le ((Nat.le_succ _).trans (h.isTrace.isRegion.2.le_total N))

/-- The other flag of a crossed side. -/
theorem CrossesKind.kindFlip {k : Fin 3} {p : CellFlag x × ℕ} (h : N.CrossesKind k p) :
    N.CrossesKind k (N.kindFlip k p) ∧ N.kindFlip k (N.kindFlip k p) = p := by
  obtain ⟨φ, v⟩ := p
  obtain rfl | rfl | rfl := (by decide : ∀ k : Fin 3, k = 0 ∨ k = 1 ∨ k = 2) k
  · refine ⟨?_, ?_⟩
    · rw [(kindFlip_apply _).1, (crossesKind_apply _).1]
      rw [(crossesKind_apply _).1] at h
      simp only [CrossesSide, N.flagHeight_piece_endFlip] at h ⊢
      exact h
    · rw [(kindFlip_apply _).1, (kindFlip_apply _).1]
      exact Prod.ext ((g.isFlagSurface hx).invol₀ φ) rfl
  · have hv : N.IsTrace φ v := h.isTrace
    refine ⟨?_, ?_⟩
    · rw [(kindFlip_apply _).2.1, (crossesKind_apply _).2.1]
      rw [(crossesKind_apply _).2.1] at h
      have hP : flagHeight N.piece φ ≤ 2 * N.total φ := N.flagHeight_le 0 φ
      have hQ : flagHeight N.point φ ≤ 2 * N.total φ := N.flagHeight_le 2 φ
      simp only [CrossesSide, N.flagHeight_piece_sideFlip, sideHeight, traceHeight] at h ⊢
      split_ifs <;> omega
    · rw [(kindFlip_apply _).2.1, (kindFlip_apply _).2.1]
      simp only [φ.sideFlip_sideFlip, traceHeight_sideFlip hv]
  · refine ⟨?_, ?_⟩
    · rw [(kindFlip_apply _).2.2, (crossesKind_apply _).2.2]
      rw [(crossesKind_apply _).2.2] at h
      simp only [CrossesSide, N.flagHeight_arc_sheetFlip] at h ⊢
      exact h
    · rw [(kindFlip_apply _).2.2, (kindFlip_apply _).2.2]
      exact Prod.ext (g.sheetFlip_sheetFlip hx φ) rfl

/-- A trace does not cross all three sides of its flag. -/
theorem not_crossesKind_all (p : CellFlag x × ℕ) : ∃ k, ¬ N.CrossesKind k p := by
  by_contra h
  push Not at h
  have h₀ : CrossesSide p.1 N.piece N.arc p.2 := h 0
  have h₁ : CrossesSide p.1 N.piece N.point p.2 := h 1
  have h₂ : CrossesSide p.1 N.arc N.point p.2 := h 2
  unfold CrossesSide at h₀ h₁ h₂
  omega

variable {G : Type} [Group G] {κ : τ × Fin 4 → G} (hκ : ∀ f, κ f * κ (g.partner f) = 1)

/-- The flips commute with translations. -/
theorem flips_translate (k : G) (j : Fin 3) (ψ : CellFlag (liftCoordinates G x)) :
    flips (liftGluing g κ hκ) (lift_matching hκ hx) j (Haken.translate k ψ) =
      Haken.translate k (flips (liftGluing g κ hκ) (lift_matching hκ hx) j ψ) := by
  obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
  · rw [(flips_apply _).1, (flips_apply _).1]
    rfl
  · rw [(flips_apply _).2.1, (flips_apply _).2.1, translate_sideFlip]
  · rw [(flips_apply _).2.2, (flips_apply _).2.2, translate_sheetFlip hκ (hx := hx)]

/-- Crossed sides go to crossed sides. -/
theorem crossesKind_translate (k : G) (j : Fin 3) (p : CellFlag (liftCoordinates G x) × ℕ) :
    (N.lift hκ).CrossesKind j (translateRegion k p) ↔ (N.lift hκ).CrossesKind j p := by
  simp only [CrossesKind, CrossesSide, translateRegion, N.flagHeight_translate hκ]

/-- The other flags of crossed sides commute with translations. -/
theorem kindFlip_translate (k : G) (j : Fin 3) (p : CellFlag (liftCoordinates G x) × ℕ) :
    (N.lift hκ).kindFlip j (translateRegion k p) =
      translateRegion k ((N.lift hκ).kindFlip j p) := by
  obtain rfl | rfl | rfl := (by decide : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2) j
  · rw [(kindFlip_apply _).1, (kindFlip_apply _).1]
    rfl
  · rw [(kindFlip_apply _).2.1, (kindFlip_apply _).2.1]
    refine Prod.ext (translate_sideFlip k p.1) ?_
    simp only [translateRegion, N.total_lift hκ, (sideHeight_flagBelow _ _ _).2,
      flagBelow_translate]
  · rw [(kindFlip_apply _).2.2, (kindFlip_apply _).2.2]
    exact Prod.ext (translate_sheetFlip hκ (hx := hx) k p.1) rfl

end NormalSurfaces.Haken.Naming
