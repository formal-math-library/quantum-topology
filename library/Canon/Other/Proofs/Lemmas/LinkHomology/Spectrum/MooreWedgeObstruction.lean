import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.MooreSpaceCohomology
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.StableSquare

/-!
# The second Steenrod square obstructs being a wedge of Moore spectra

Based homotopy equivalences preserve classes and non-zero squares, suspensions move them up, and
wedges of suspended Moore spaces have no non-zero squares. So a formal desuspension of a
well-pointed space with a non-zero second Steenrod square is not a wedge of Moore spectra.
-/

noncomputable section

open scoped unitInterval

namespace Canon.ModTwoCochain

open Canon.LinkHomology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}

/-- If the lower pair has no non-zero squares, nor has one that is shifted from it. -/
theorem IsShift.not_hasSquare {𝒜 : Set (Set X)} {ℬ : Set (Set Y)} {k : ℕ} (h : IsShift 𝒜 ℬ k)
    (hℬ : ∀ m, ¬ HasSquare ℬ m) (n : ℕ) : ¬ HasSquare 𝒜 n := by
  rcases lt_or_ge n k with hn | hn
  · exact IsAcyclic.not_hasSquare_self (h.below n hn)
  · obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [Nat.add_comm k e, h.hasSquare_iff]
    exact hℬ e

/-- No suspension of a wedge of suspended Moore spaces has a non-zero square. -/
theorem not_hasSquare_mooreWedge {s : ℕ} (m N : Fin s → ℕ) (d : ℤ) (M n : ℕ) :
    ¬ HasSquare ({{IteratedSuspension.base M (mooreWedge m N d).space (mooreWedge m N d).base}} :
      Set (Set (IteratedSuspension M (mooreWedge m N d).space (mooreWedge m N d).base))) n := by
  have hsum := fun a => suspension_shift (isWellPointed_mooreSpace (m a)) (N a)
  obtain ⟨-, hsq, hwp⟩ := wedge_cohomology
    (X := fun a => iteratedSuspension (N a) (mooreSpace (m a)) (mooreSpaceBase (m a)))
    (x₀ := fun a => IteratedSuspension.base (N a) (mooreSpace (m a)) (mooreSpaceBase (m a)))
    fun a => (hsum a).2
  refine (suspension_shift (X := (mooreWedge m N d).space) hwp M).1.not_hasSquare (fun k hk => ?_) n
  obtain ⟨a, ha⟩ := (hsq k).1 hk
  exact (hsum a).1.not_hasSquare (not_hasSquare_mooreSpace (m a)) k ha

/-- A non-zero second Steenrod square of a based space is a cocycle in a degree `m ≥ 0` whose
square is no coboundary. -/
theorem exists_hasSquare {a b : ℤ} {h : b = a + 2} (hne : steenrodSqTwo X x₀ h ≠ 0) :
    ∃ m : ℕ, HasSquare {{x₀}} m := by
  obtain ⟨m⟩ | m := a
  · exact ⟨_, (hasSquare_point_iff h).2 hne⟩
  · subst h
    exact absurd rfl hne

/-- A formal desuspension of a well-pointed space on which some second Steenrod square is non-zero
is not a wedge of Moore spectra. -/
theorem not_isWedgeOfMooreSpectra {P : DesuspendedSpace} (hP : IsWellPointed P.space P.base)
    {i : ℤ} (hne : P.steenrodSqTwo i ≠ 0) : ¬ IsWedgeOfMooreSpectra P := by
  rintro ⟨s, m, N, d, -, A, B, -, -, heq⟩
  obtain ⟨k, hk⟩ := exists_hasSquare hne
  have hA := (suspension_shift hP A).1
  refine not_hasSquare_mooreWedge m N d B (k + A) ?_
  exact ((isShift_of_basedEquivalence heq).hasSquare_iff (k + A)).1 ((hA.hasSquare_iff k).2 hk)

end Canon.ModTwoCochain

end
