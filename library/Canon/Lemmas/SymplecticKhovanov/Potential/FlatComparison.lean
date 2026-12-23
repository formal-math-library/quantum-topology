/-
The cohomology of a braid for a potential is that of flat data.
-/
import Canon.Lemmas.Supplements.SymplecticKhovanov.CochainCohomology
import Canon.Lemmas.SymplecticKhovanov.KahlerPotential.FloerDegrees
import Canon.Lemmas.SymplecticKhovanov.Potential.DataLinks
import Canon.Lemmas.SymplecticKhovanov.Potential.FloerComparison

/-!
# Flat data with the same cohomology

Data of a braid for an asymptotically homogeneous potential have the cohomology of flat data, over
the field with two elements and over every commutative ring.

## Main result

* `KahlerPotential.InvariantData.exists_flat`
-/

open Braid SymplecticKhovanov Supplements

namespace KahlerPotential.InvariantData

variable {n : ℕ} {α : ℝ} {φ : ℕ → ℂ → ℝ} {β : BraidGroup n}

/-- **Data for a potential have the cohomology of flat data.** -/
theorem exists_flat (hn : 1 ≤ n) (hφ : IsSlicePotential n α φ)
    (D : KahlerPotential.InvariantData φ n β) :
    D.floer.differential ∘ₗ D.floer.differential = 0 ∧
      ∃ D₀ : SymplecticKhovanov.InvariantData n β,
        (∀ k, Nonempty (D.cohomology k ≃ₗ[ZMod 2] D₀.cohomology k)) ∧
        ∀ (R : Type) [CommRing R] (V : ℤ → ModuleCat R),
          D.IsCohomologyOver R V ↔ D₀.IsCohomologyOver R V := by
  obtain ⟨D₀, x, p, hD, hp, h₀, h₁⟩ := D.exists_linkedAlong hn hφ
  obtain ⟨hd, h2, hR⟩ := FloerData.compare hn hp h₀ h₁ (by rw [hD]) D.floer
  refine ⟨hd, D₀, fun k => h2 _, fun R _ V => ?_⟩
  obtain ⟨⟨o⟩, ho⟩ := hR R
  obtain ⟨o₀⟩ := SeidelSmith.nonempty_orientations hn D₀
  rw [isCohomologyOver_iff D₀ o₀]
  constructor
  · rintro ⟨o', C, e, he, hV⟩ k
    obtain ⟨f⟩ := (ho o').2 o₀ (floerDegree β k)
    obtain ⟨g⟩ := nonempty_homology_equiv_gradedCohomology e he (floerDegree β k)
    exact (hV k).map fun i => f.symm.trans (g.symm.trans i.toLinearEquiv)
  · intro hV
    obtain ⟨C, e, he⟩ := exists_cochainComplex (ho o).1 (D.floer.map_differentialOver_le R o)
    refine ⟨o, C, e, he, fun k => ?_⟩
    obtain ⟨f⟩ := (ho o).2 o₀ (floerDegree β k)
    obtain ⟨g⟩ := nonempty_homology_equiv_gradedCohomology e he (floerDegree β k)
    exact (hV k).map fun i => LinearEquiv.toModuleIso (g.trans (f.trans i))

end KahlerPotential.InvariantData
