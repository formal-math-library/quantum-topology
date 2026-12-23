/-
Patches: the regions of the flags joined across the sides of the flags.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Traces

/-!
# Patches of a naming

A region of a flag goes on across each of the three sides whose two heights surround it, and
everywhere into a region of the same summand.  The classes of regions under these steps are the
patches; they are what is left of the surface of `x` when it is cut along all traces.

## Main definitions

* `NormalSurfaces.Haken.Naming.EndStep`, `SideStep`, `SheetStep`: a region across a side.
* `NormalSurfaces.Haken.Naming.patchSetoid`: the patches.

## Main results

* `NormalSurfaces.Haken.sideHeight_sideFlip`: reading back across the change of the face.
* `NormalSurfaces.Haken.Naming.isRegion_of_endStep`, `isRegion_of_sideStep`,
  `isRegion_of_sheetStep`: steps lead to regions.
* `NormalSurfaces.Haken.Naming.odd_iff_of_patch`: a patch has one summand.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- Reading a height back across the change of the face gives it again. -/
theorem sideHeight_sideFlip (φ : CellFlag x) {Y h : ℕ} (hh : h ≤ 2 * Y) :
    sideHeight φ.sideFlip Y (sideHeight φ Y h) = h := by
  unfold sideHeight
  rw [φ.sideFlip_sideFlip]
  by_cases hc : φ.sideFlip.corner = φ.corner
  · rw [if_pos hc, if_pos hc.symm]
  · rw [if_neg hc, if_neg (Ne.symm hc)]
    omega

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The heights of an edge are at most twice its total. -/
theorem flagHeight_le (s : Fin 3) (φ : CellFlag x) :
    flagHeight (N.names s) φ ≤ 2 * N.total φ := by
  have hlt := φ.index_lt_edgeCount
  have hmono := Nat.count_monotone fun i =>
    edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true
  have h₁ := hmono hlt.le
  have h₂ := hmono (show φ.index + 1 ≤ edgeCount x φ.edge by omega)
  simp only [N.count_names] at h₁ h₂
  unfold flagHeight stackHeight
  omega

/-- A region is at most twice the total. -/
theorem IsRegion.le_total {φ : CellFlag x} {h : ℕ} (hr : N.IsRegion φ h) : h ≤ 2 * N.total φ :=
  hr.2.choose_spec.trans (N.flagHeight_le _ φ)

/-- The number `h` lies between the heights of `φ` under the names `a` and `b`. -/
def Surrounds (φ : CellFlag x) (a b : CellFlag x → Bool) (h : ℕ) : Prop :=
  min (flagHeight a φ) (flagHeight b φ) ≤ h ∧ h ≤ max (flagHeight a φ) (flagHeight b φ)

/-- The region `q` is the region `p` seen across the change of the end. -/
def EndStep (p q : CellFlag x × ℕ) : Prop :=
  Surrounds p.1 N.piece N.arc p.2 ∧ q = (p.1.endFlip, p.2)

/-- The region `q` is the region `p` seen across the change of the face. -/
def SideStep (p q : CellFlag x × ℕ) : Prop :=
  Surrounds p.1 N.piece N.point p.2 ∧ q = (p.1.sideFlip, sideHeight p.1 (N.total p.1) p.2)

/-- The region `q` is the region `p` seen across the change of the tetrahedron. -/
def SheetStep (p q : CellFlag x × ℕ) : Prop :=
  Surrounds p.1 N.arc N.point p.2 ∧ q = (g.sheetFlip hx p.1, p.2)

variable {N}

/-- A surrounded number is a region. -/
theorem isRegion_of_surrounds {φ : CellFlag x} {a b : Fin 3} {h : ℕ}
    (hs : Surrounds φ (N.names a) (N.names b) h) : N.IsRegion φ h := by
  obtain ⟨h₁, h₂⟩ := hs
  refine ⟨?_, ?_⟩
  · rcases min_le_iff.1 h₁ with h' | h'
    exacts [⟨a, h'⟩, ⟨b, h'⟩]
  · rcases le_max_iff.1 h₂ with h' | h'
    exacts [⟨a, h'⟩, ⟨b, h'⟩]

/-- Across the change of the end the heights of the piece and the arc still surround. -/
theorem EndStep.surrounds {p q : CellFlag x × ℕ} (h : N.EndStep p q) :
    Surrounds q.1 N.piece N.arc q.2 := by
  obtain ⟨hs, rfl⟩ := h
  have := N.flagHeight_piece_endFlip p.1
  simpa only [Surrounds, this.1, this.2] using hs

/-- Across the change of the tetrahedron the heights of the arc and the point still surround. -/
theorem SheetStep.surrounds {p q : CellFlag x × ℕ} (h : N.SheetStep p q) :
    Surrounds q.1 N.arc N.point q.2 := by
  obtain ⟨hs, rfl⟩ := h
  have := N.flagHeight_arc_sheetFlip p.1
  simpa only [Surrounds, this.1, this.2] using hs

/-- Across the change of the face the heights of the piece and the point still surround. -/
theorem SideStep.surrounds {p q : CellFlag x × ℕ} (h : N.SideStep p q) :
    Surrounds q.1 N.piece N.point q.2 := by
  obtain ⟨hs, rfl⟩ := h
  obtain ⟨h₁, h₂⟩ := N.flagHeight_piece_sideFlip p.1
  have hP := N.flagHeight_le 0 p.1
  have hQ := N.flagHeight_le 2 p.1
  simp only [Surrounds, h₁, h₂] at hs ⊢
  simp only [sideHeight]
  change flagHeight N.piece p.1 ≤ _ at hP
  change flagHeight N.point p.1 ≤ _ at hQ
  split_ifs <;> omega

/-- A step across the change of the end joins regions. -/
theorem isRegion_of_endStep {p q : CellFlag x × ℕ} (h : N.EndStep p q) :
    N.IsRegion p.1 p.2 ∧ N.IsRegion q.1 q.2 :=
  ⟨isRegion_of_surrounds (a := 0) (b := 1) h.1,
    isRegion_of_surrounds (a := 0) (b := 1) h.surrounds⟩

/-- A step across the change of the face joins regions. -/
theorem isRegion_of_sideStep {p q : CellFlag x × ℕ} (h : N.SideStep p q) :
    N.IsRegion p.1 p.2 ∧ N.IsRegion q.1 q.2 :=
  ⟨isRegion_of_surrounds (a := 0) (b := 2) h.1,
    isRegion_of_surrounds (a := 0) (b := 2) h.surrounds⟩

/-- A step across the change of the tetrahedron joins regions. -/
theorem isRegion_of_sheetStep {p q : CellFlag x × ℕ} (h : N.SheetStep p q) :
    N.IsRegion p.1 p.2 ∧ N.IsRegion q.1 q.2 :=
  ⟨isRegion_of_surrounds (a := 1) (b := 2) h.1,
    isRegion_of_surrounds (a := 1) (b := 2) h.surrounds⟩

variable (N)

/-- The regions with the same patch. -/
def patchSetoid : Setoid (CellFlag x × ℕ) :=
  Relation.EqvGen.setoid fun p q => N.EndStep p q ∨ N.SideStep p q ∨ N.SheetStep p q

/-- **A patch has one summand.** -/
theorem odd_iff_of_patch {p q : CellFlag x × ℕ} (h : N.patchSetoid p q) :
    Odd p.2 ↔ Odd q.2 := by
  induction h with
  | rel p q h =>
    rcases h with ⟨-, rfl⟩ | ⟨hs, rfl⟩ | ⟨-, rfl⟩
    · rfl
    · have hle := (isRegion_of_surrounds (a := 0) (b := 2) hs).le_total N
      show Odd p.2 ↔ Odd (sideHeight p.1 (N.total p.1) p.2)
      unfold sideHeight
      split_ifs
      · rfl
      · simp only [Nat.odd_iff]
        omega
    · rfl
  | refl p => rfl
  | symm p q _ ih => exact ih.symm
  | trans p q r _ _ ih ih' => exact ih.trans ih'

end Naming

end NormalSurfaces.Haken
