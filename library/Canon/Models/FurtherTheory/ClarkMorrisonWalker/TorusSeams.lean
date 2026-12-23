/-
A torus with two parallel seams.
-/
import Canon.Models.FurtherTheory.ClarkMorrisonWalker.FringeCriterion

/-!
# Two parallel seams on a torus

Two parallel essential seams cut a torus into two annuli.  Fringe moves remove the seams if their
fringes both point into one annulus, but not if they point the same way round.
-/

noncomputable section

open Sum ClarkMorrisonWalker DisorientedSurface

namespace FurtherTheory.Fringe

/-- The annulus on a side of a seam of a torus with two parallel seams. -/
def torusSide (around : Bool) : BoundaryPiece .empty .empty Bool → Bool
  | inl c => c.elim
  | inr (inl c) => c.elim
  | inr (inr (z, side)) => if around then z == side else side

/-- The torus with two parallel seams, with fringes that point the same way round if `around`
holds, and into one annulus if not. -/
def seamedTorus (around : Bool) : DisorientedSurface .empty .empty :=
  ofGenus (torusSide around) 0

/-- The torus without seams. -/
def torus : DisorientedSurface .empty .empty :=
  ofGenus (Z := PEmpty) (fun _ => ()) 1

/-- Each annulus is bounded by both seams. -/
theorem natCard_torusSide (around r : Bool) : Nat.card {p // torusSide around p = r} = 2 := by
  refine (Nat.card_eq_of_bijective (fun z : Bool => ⟨inr (inr (z, if around then z == r else r)), by
    revert around r z; decide⟩) ⟨fun z z' h => ?_, ?_⟩).symm.trans (by simp)
  · exact congrArg Prod.fst (inr_injective (inr_injective (congrArg Subtype.val h)))
  · rintro ⟨c | c | ⟨z, side⟩, h⟩
    · exact c.elim
    · exact c.elim
    · refine ⟨z, Subtype.ext (congrArg (fun i => inr (inr (z, i))) ?_)⟩
      subst h
      revert around z side
      decide

/-- All these tori have Euler characteristic zero. -/
theorem eulerChar_seamedTorus (around : Bool) :
    (seamedTorus around).eulerChar = torus.eulerChar := by
  have h : ∀ r : Bool, 2 - 2 * ((0 : ℕ) : ℤ) - Nat.card {p // torusSide around p = r} = 0 :=
    fun r => by rw [natCard_torusSide]; rfl
  have h' : ∀ r : Unit, 2 - 2 * ((1 : ℕ) : ℤ) -
      Nat.card {p : BoundaryPiece .empty .empty PEmpty // () = r} = 0 := fun r => by
    have : IsEmpty {p : BoundaryPiece .empty .empty PEmpty // () = r} :=
      ⟨fun p => p.1.elim PEmpty.elim fun p => p.elim PEmpty.elim fun p => p.1.elim⟩
    rw [Nat.card_of_isEmpty]
    rfl
  exact congrArg (· - _) ((finsum_eq_zero_of_forall_eq_zero (f := (seamedTorus around).euler)
    h).trans (finsum_eq_zero_of_forall_eq_zero (f := torus.euler) h').symm)

/-- **Parallel seams on a torus** can be removed by fringe moves exactly if their fringes do not
point the same way round. -/
theorem related_torus_iff (around : Bool) :
    Related (DisorientedCobordism.mk (seamedTorus around)) (DisorientedCobordism.mk torus) ↔
      around = false := by
  let Y := seamedTorus around
  let _ : IsEmpty torus.Seam := inferInstanceAs (IsEmpty PEmpty)
  have hY : ∀ r, Y.compOf r = Y.compOf true := by
    rintro (_ | _)
    · exact (Quot.sound ⟨true, by cases around <;> rfl, by cases around <;> rfl⟩).symm
    · rfl
  refine (related_iff_of_isEmpty (Nat.card_eq_one_iff_exists.2 ⟨Y.compOf true, Quot.ind hY⟩)
    (Nat.card_eq_one_iff_exists.2 ⟨torus.compOf (), Quot.ind fun _ => rfl⟩) (fun _ => rfl)
      fun _ => rfl).trans ((and_iff_right (eulerChar_seamedTorus around)).trans ⟨?_, ?_⟩)
  · rintro ⟨h, hh, -⟩
    by_contra ha
    rw [Bool.not_eq_false] at ha
    subst ha
    have h₁ : h true = h false + 1 := hh true
    have h₂ : h false = h true + 1 := hh false
    omega
  · rintro rfl
    exact ⟨fun r : Bool => if r then 1 else 0, fun z => rfl, ⟨fun c => c.elim, fun m => m.elim
      PEmpty.elim PEmpty.elim⟩, fun c => c.elim, fun m => m.elim PEmpty.elim PEmpty.elim⟩

end FurtherTheory.Fringe
