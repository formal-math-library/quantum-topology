/-
The bit between the labels of two flags over their common cells.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.Bundle.BasePoints

/-!
# Shifts of the sides of a twisted product

Two flags with a common cell read its labels with the ends alike or exchanged.  Where corners are
unique the bit does not depend on the common cell.

## Main definitions

* `LowDimensionalTopology.Tower.Bundle.ProductLabels.shift`.

## Main results

* `LowDimensionalTopology.Tower.Bundle.ProductLabels.lab_shift`, `shift_trans`, `shift_comm`.
-/

namespace LowDimensionalTopology.Tower.Bundle

theorem flipLevel_flipLevel (ε δ : Bool) (l : Level) :
    flipLevel ε (flipLevel δ l) = flipLevel (xor ε δ) l := by
  rcases l with _ | b <;> simp [flipLevel]

@[simp] theorem flipLevel_false (l : Level) : flipLevel false l = l := by
  rcases l with _ | b <;> simp [flipLevel]

namespace ProductLabels

variable {Φ : Type} {B : FlagSurface Φ} {n : ℕ} (L : ProductLabels B n)

/-- The labels over a cell move by the bit. -/
def IsShiftAt (k : Fin 3) (φ ψ : Φ) (δ : Bool) : Prop :=
  ∀ l, L.lab ψ k (flipLevel δ l) = L.lab φ k l

variable {L}

theorem IsShiftAt.symm {k : Fin 3} {φ ψ : Φ} {δ : Bool} (h : L.IsShiftAt k φ ψ δ) :
    L.IsShiftAt k ψ φ δ := fun l => by
  rw [← h (flipLevel δ l), flipLevel_flipLevel, Bool.xor_self, flipLevel_false]

theorem IsShiftAt.trans {k : Fin 3} {φ ψ χ : Φ} {δ ε : Bool} (h : L.IsShiftAt k φ ψ δ)
    (h' : L.IsShiftAt k ψ χ ε) : L.IsShiftAt k φ χ (xor δ ε) := fun l => by
  rw [Bool.xor_comm, ← flipLevel_flipLevel, h', h]

theorem IsShiftAt.unique {k : Fin 3} {φ ψ : Φ} {δ ε : Bool} (h : L.IsShiftAt k φ ψ δ)
    (h' : L.IsShiftAt k φ ψ ε) : δ = ε := by
  have h1 := @L.lab_injective ψ (k, flipLevel δ (some false)) (k, flipLevel ε (some false))
    ((h (some false)).trans (h' (some false)).symm)
  simpa [flipLevel] using congrArg Prod.snd h1

theorem isShiftAt_sv {k : Fin 3} (hk : k ≠ 0) (φ : Φ) : L.IsShiftAt k φ (B.sv φ) false :=
  fun l => by rw [L.lab_sv φ k hk, flipLevel_false]

theorem isShiftAt_se {k : Fin 3} (hk : k ≠ 1) (φ : Φ) : L.IsShiftAt k φ (B.se φ) false :=
  fun l => by rw [L.lab_se φ k hk, flipLevel_false]

theorem isShiftAt_sf {k : Fin 3} (hk : k ≠ 2) (φ : Φ) :
    L.IsShiftAt k φ (B.sf φ) (L.twist φ) := fun l => by
  rw [L.lab_sf φ k hk, flipLevel_flipLevel, Bool.xor_self, flipLevel_false]

variable (L) in
theorem exists_isShiftAt {k : Fin 3} {φ ψ : Φ} (h : B.cellOf k φ = B.cellOf k ψ) :
    ∃ δ, L.IsShiftAt k φ ψ δ := by
  induction B.cellOf_eq_iff.1 h with
  | rel a b e =>
    rcases e with ⟨hk, rfl⟩ | ⟨hk, rfl⟩ | ⟨hk, rfl⟩
    exacts [⟨_, isShiftAt_sv hk a⟩, ⟨_, isShiftAt_se hk a⟩, ⟨_, isShiftAt_sf hk a⟩]
  | refl a => exact ⟨false, fun l => by rw [flipLevel_false]⟩
  | symm _ _ e ih =>
    obtain ⟨δ, hδ⟩ := ih (B.cellOf_eq_iff.2 e)
    exact ⟨δ, hδ.symm⟩
  | trans _ _ _ e e' ih ih' =>
    obtain ⟨δ, hδ⟩ := ih (B.cellOf_eq_iff.2 e)
    obtain ⟨ε, hε⟩ := ih' (B.cellOf_eq_iff.2 e')
    exact ⟨_, hδ.trans hε⟩

variable (L) in
open Classical in
/-- A bit by which the labels over a common cell move. -/
noncomputable def shift (φ ψ : Φ) : Bool :=
  if h : ∃ k, B.cellOf k φ = B.cellOf k ψ then (L.exists_isShiftAt h.choose_spec).choose
  else false

/-- **The bit serves for every common cell.** -/
theorem lab_shift (hc : B.HasUniqueCorners) {k : Fin 3} {φ ψ : Φ}
    (h : B.cellOf k φ = B.cellOf k ψ) : L.IsShiftAt k φ ψ (L.shift φ ψ) := by
  have hex : ∃ k, B.cellOf k φ = B.cellOf k ψ := ⟨k, h⟩
  unfold shift
  rw [dif_pos hex]
  set i := hex.choose with hi
  have hδ := (L.exists_isShiftAt hex.choose_spec).choose_spec
  set δ := (L.exists_isShiftAt hex.choose_spec).choose
  by_cases hik : k = i
  · exact hik ▸ hδ
  -- two common cells make the flags partners
  have key : ψ = φ ∨ (ψ = B.sv φ ∧ k ≠ 0 ∧ i ≠ 0) ∨ (ψ = B.se φ ∧ k ≠ 1 ∧ i ≠ 1) ∨
      (ψ = B.sf φ ∧ k ≠ 2 ∧ i ≠ 2) := by
    have hi' := hex.choose_spec
    rw [← hi] at hi'
    rcases (show (k = 0 ∧ i = 1) ∨ (k = 1 ∧ i = 0) ∨ (k = 0 ∧ i = 2) ∨ (k = 2 ∧ i = 0) ∨
      (k = 1 ∧ i = 2) ∨ (k = 2 ∧ i = 1) by omega) with e | e | e | e | e | e <;>
      (obtain ⟨rfl, e⟩ := e; rw [e] at hi' ⊢)
    · exact (B.eq_or_sf_of_cellOf h hi').imp id fun e => .inr (.inr ⟨e, by decide, by decide⟩)
    · exact (B.eq_or_sf_of_cellOf hi' h).imp id fun e => .inr (.inr ⟨e, by decide, by decide⟩)
    · exact (hc φ ψ h hi').imp id fun e => .inr (.inl ⟨e, by decide, by decide⟩)
    · exact (hc φ ψ hi' h).imp id fun e => .inr (.inl ⟨e, by decide, by decide⟩)
    · exact (B.eq_or_sv_of_cellOf h hi').imp id fun e => .inl ⟨e, by decide, by decide⟩
    · exact (B.eq_or_sv_of_cellOf hi' h).imp id fun e => .inl ⟨e, by decide, by decide⟩
  rcases key with rfl | ⟨rfl, hk, hj⟩ | ⟨rfl, hk, hj⟩ | ⟨rfl, hk, hj⟩
  · have : δ = false := hδ.unique fun l => by rw [flipLevel_false]
    intro l
    rw [this, flipLevel_false]
  · exact hδ.unique (isShiftAt_sv hj φ) ▸ isShiftAt_sv hk φ
  · exact hδ.unique (isShiftAt_se hj φ) ▸ isShiftAt_se hk φ
  · exact hδ.unique (isShiftAt_sf hj φ) ▸ isShiftAt_sf hk φ

theorem shift_eq (hc : B.HasUniqueCorners) {k : Fin 3} {φ ψ : Φ} {δ : Bool}
    (h : B.cellOf k φ = B.cellOf k ψ) (hδ : L.IsShiftAt k φ ψ δ) : L.shift φ ψ = δ :=
  (lab_shift hc h).unique hδ

theorem shift_trans (hc : B.HasUniqueCorners) {k : Fin 3} {φ ψ χ : Φ}
    (h : B.cellOf k φ = B.cellOf k ψ) (h' : B.cellOf k ψ = B.cellOf k χ) :
    L.shift φ χ = xor (L.shift φ ψ) (L.shift ψ χ) :=
  shift_eq hc (h.trans h') ((lab_shift hc h).trans (lab_shift hc h'))

theorem shift_comm (hc : B.HasUniqueCorners) {k : Fin 3} {φ ψ : Φ}
    (h : B.cellOf k φ = B.cellOf k ψ) : L.shift ψ φ = L.shift φ ψ :=
  shift_eq hc h.symm (lab_shift hc h).symm

end ProductLabels

end LowDimensionalTopology.Tower.Bundle
