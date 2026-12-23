/-
The flags of a part of coordinates.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.FlagComponent
import Canon.Lemmas.NormalSurfaces.Pattern.DualFlags
import Canon.Lemmas.NormalSurfaces.Pattern.PartSum

/-!
# Flags of parts

The flags of the part of coordinates given by a closed set of pieces are the flags of these pieces
with the same three involutions.

## Main results

* `NormalSurfaces.IsPieceSet.flagEquiv`: the flags of a part.

This file contains lemmas and auxiliary definitions only.
-/

open Equiv StateCircles

namespace NormalSurfaces

open TetrahedralGluing NormalSurface FlagSurface

variable {τ : Type} {g : TetrahedralGluing τ} {x : τ × Fin 10 → ℕ} {R : Set (τ × Fin 10 × ℕ)}
  (hc : IsCompatible x) (ho : ∀ t k, 7 ≤ k.val → x (t, k) ≤ 1)

/-- The flags on the pieces of the set. -/
abbrev flagsIn (R : Set (τ × Fin 10 × ℕ)) : Set (CellFlag x) := {φ | φ.pieceOf hc ∈ R}

/-- Changing the end keeps the piece. -/
theorem endPerm_mem_flagsIn (φ : CellFlag x) :
    endPerm x φ ∈ flagsIn hc R ↔ φ ∈ flagsIn hc R := by
  show (endPerm x φ).pieceOf hc ∈ R ↔ _
  rw [(φ.endPerm_pieceOf hc).1]
  rfl

include ho in
/-- Changing the face at the end keeps the piece. -/
theorem sidePerm_mem_flagsIn (φ : CellFlag x) :
    sidePerm x φ ∈ flagsIn hc R ↔ φ ∈ flagsIn hc R := by
  show (sidePerm x φ).pieceOf hc ∈ R ↔ _
  rw [(φ.sidePerm_pieceOf hc ho).1]
  rfl

variable (hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b))
  (hR : IsPieceSet g x R)

include hR in
/-- Changing the tetrahedron keeps the set. -/
theorem sheetPerm_mem_flagsIn (φ : CellFlag x) :
    g.sheetPerm hx φ ∈ flagsIn hc R ↔ φ ∈ flagsIn hc R :=
  (hR.mem_sheetPerm_iff hc hx φ).symm

/-- A piece of the set is told by its number in the part. -/
theorem eq_of_partPiece_eq {p q : τ × Fin 10 × ℕ} (hp : p ∈ R) (hq : q ∈ R)
    (h : partPiece R p = partPiece R q) : p = q := by
  classical
  obtain ⟨t, k, i⟩ := p
  obtain ⟨t', k', j⟩ := q
  simp only [partPiece, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, h⟩ := h
  exact Prod.ext rfl (Prod.ext rfl (Nat.count_injective (p := fun l => (t, k, l) ∈ R) hp hq h))

/-- Renumbering is a bijection from the flags on the set to the flags of the part. -/
theorem bijective_partFlag (R : Set (τ × Fin 10 × ℕ)) :
    Function.Bijective fun φ : flagsIn hc R => partFlag hc φ.1 φ.2 := by
  classical
  refine ⟨fun φ ψ e => Subtype.ext (CellFlag.eq_of_pieceOf hc ?_ ?_), fun ψ => ?_⟩
  · obtain ⟨h₁, -⟩ := partFlag_spec hc φ.1 φ.2
    obtain ⟨h₂, -⟩ := partFlag_spec hc ψ.1 ψ.2
    have h := congrArg (fun χ : CellFlag (piecePart x R) => χ.pieceOf (hc.mono piecePart_le)) e
    simp only [h₁, h₂] at h
    exact eq_of_partPiece_eq φ.2 ψ.2 h
  · exact (partFlag_spec hc φ.1 φ.2).2.symm.trans
      ((congrArg CellFlag.seat e).trans (partFlag_spec hc ψ.1 ψ.2).2)
  · have hcy := hc.mono (piecePart_le (x := x) (R := R))
    obtain ⟨⟨t, k, r⟩, hp⟩ : ∃ p, ψ.pieceOf hcy = p := ⟨_, rfl⟩
    have hr := (ψ.pieceOf_spec hcy).2.1
    have hs := ψ.isFlagSeat_seat hcy
    rw [hp] at hr hs
    obtain ⟨j, hj, hjR, hjr⟩ :=
      NormalSurfaces.exists_count_eq (P := fun i => (t, k, i) ∈ R) _ _ hr
    obtain ⟨φ, hφ, hφs⟩ := CellFlag.exists_flag hc (p := (t, k, j)) hj hs
    have h : φ.pieceOf hc ∈ R := hφ ▸ hjR
    obtain ⟨k₁, k₂⟩ := partFlag_spec hc φ h
    refine ⟨⟨φ, h⟩, CellFlag.eq_of_pieceOf hcy ?_ (k₂.trans hφs)⟩
    rw [k₁, hφ, hp, partPiece, hjr]

/-- The flags on the pieces of the set are the flags of the part. -/
noncomputable def IsPieceSet.flagEquiv (R : Set (τ × Fin 10 × ℕ)) :
    flagsIn hc R ≃ CellFlag (piecePart x R) :=
  Equiv.ofBijective _ (bijective_partFlag hc R)

/-- The flag of the part of a flag on the set. -/
theorem IsPieceSet.flagEquiv_apply (φ : flagsIn hc R) :
    IsPieceSet.flagEquiv hc R φ = partFlag hc φ.1 φ.2 :=
  rfl

/-- The flags of the part change their end as those on the set do. -/
theorem IsPieceSet.flagEquiv_endPerm (φ : flagsIn hc R) :
    IsPieceSet.flagEquiv hc R ((endPerm x).subtypePerm (endPerm_mem_flagsIn hc) φ) =
      endPerm (piecePart x R) (IsPieceSet.flagEquiv hc R φ) := by
  rw [IsPieceSet.flagEquiv_apply, IsPieceSet.flagEquiv_apply]
  exact partFlag_endPerm hc φ.1 φ.2 ((endPerm_mem_flagsIn hc φ.1).2 φ.2)

include ho in
/-- The flags of the part change their face as those on the set do. -/
theorem IsPieceSet.flagEquiv_sidePerm (φ : flagsIn hc R) :
    IsPieceSet.flagEquiv hc R ((sidePerm x).subtypePerm (sidePerm_mem_flagsIn hc ho) φ) =
      sidePerm (piecePart x R) (IsPieceSet.flagEquiv hc R φ) := by
  rw [IsPieceSet.flagEquiv_apply, IsPieceSet.flagEquiv_apply]
  exact partFlag_sidePerm hc ho φ.1 φ.2 ((sidePerm_mem_flagsIn hc ho φ.1).2 φ.2)

include hR in
/-- The flags of the part change their tetrahedron as those on the set do. -/
theorem IsPieceSet.flagEquiv_sheetPerm (φ : flagsIn hc R) :
    IsPieceSet.flagEquiv hc R
        ((g.sheetPerm hx).subtypePerm (sheetPerm_mem_flagsIn hc hx hR) φ) =
      g.sheetPerm (arcSum_piecePart_eq hc hx hR) (IsPieceSet.flagEquiv hc R φ) := by
  rw [IsPieceSet.flagEquiv_apply, IsPieceSet.flagEquiv_apply]
  exact partFlag_sheetPerm hc hx hR φ.1 φ.2 ((sheetPerm_mem_flagsIn hc hx hR φ.1).2 φ.2)

end NormalSurfaces
