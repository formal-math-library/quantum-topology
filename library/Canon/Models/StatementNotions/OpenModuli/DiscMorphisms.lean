/-
Discs as morphisms in the category of chains.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Existence
import Canon.Lemmas.StatementNotions.OpenModuli.ModuliChains.DiscChains
import Canon.Models.StatementNotions.OpenModuli.StripsAndDiscs
import Canon.StatementNotions.OpenModuli.ModuliChains

/-!
# Discs as morphisms

Discs with at most one outgoing boundary, such as strips, are morphisms in the category of chains on
the moduli spaces of open surfaces.

## Main definitions

* `StatementNotions.OpenModuli.ModuliChains.discHom`: discs as morphisms.
* `StatementNotions.OpenModuli.ModuliChains.stripHom`: strips of given length.
* `StatementNotions.OpenModuli.ModuliChains.halfDiscHom`: a half-disc without smaller half-discs.
-/

open CategoryTheory ChainFactorization

universe u

noncomputable section

namespace StatementNotions.OpenModuli.ModuliChains

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- A disc with at most one outgoing boundary, as a morphism. -/
def discHom {X Y : ModuliChains K d L} (D : SurfaceFamily X.boundary.1 Y.boundary.1 0)
    (hD : SimplyConnectedSpace D.carrier) (h : Y.boundary.1.numOpen ≤ 1) : X ⟶ Y :=
  have : SimplyConnectedSpace D.toOpenClosed.carrier := hD
  SurfaceChains.disc K d D.toOpenClosed h

variable (K d)

/-- An interval from `s` to `t`. -/
abbrev interval (s t : L) : ModuliChains K d L := ⟨⟨.interval s t, rfl⟩⟩

/-- The strip of length `log R`, the half-annulus `1 < |z| < 8 R`. -/
def stripHom (s t : L) (R : ℝ) (hR : 1 ≤ R) : interval K d s t ⟶ interval K d s t :=
  discHom (strip s t R hR 0) (HalfDiscs.concentric R hR).simplyConnectedSpace_region le_rfl

/-- Intervals between neighbours in a list of D-branes. -/
abbrev intervals {k : ℕ} (a : Fin (k + 1) → L) : ModuliChains K d L :=
  ⟨⟨⟨0, k, fun i => a i.castSucc, fun i => a i.succ⟩, rfl⟩⟩

/-- A half-disc without smaller half-discs, the free boundary labelled `a` from left to right. -/
def halfDiscHom {k : ℕ} (a : Fin (k + 1) → L) (D : HalfDiscs k) :
    intervals K d a ⟶ interval K d (a 0) (a (Fin.last k)) :=
  discHom (D.family (α := (intervals K d a).boundary.1) rfl a (fun _ => rfl) (fun _ => rfl) 0)
    D.simplyConnectedSpace_region le_rfl

end StatementNotions.OpenModuli.ModuliChains

end
