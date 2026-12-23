/-
Coordinates of a plane that one nilpotent direction moves and the other does not.
-/
import Canon.Lemmas.ShortProofs.QuiverReductionTests.PlaneVacuum

/-!
# Each nilpotent direction moves one coordinate of a plane

At `q = 1` every `K_μ` acts by one.  For an arrow from a line to a plane `F` kills the coordinate
`x₀` and `E` takes it to `-x₁`, while `E` kills `x₁` and `F` takes it to `-x₀`.  Neither coordinate
lies in the moment ideal at `ξ = 1`.  The file uses the moment ideal only, not the reduction built
on it.

## Main results

* `ShortProofs.QuiverReductionTests.planeCoord_fixed`, `ShortProofs.QuiverReductionTests.planeCoord_moved`:
  what fixes the coordinates and what moves them.
* `ShortProofs.QuiverReductionTests.planeCoord_notMem`: they are outside the ideal.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver QuiverFrobenius ReductiveDatum

namespace ShortProofs.QuiverReductionTests

/-- The coordinates of the matrix of an arrow from a line to a plane. -/
abbrev planeCoord (q : ℂˣ) (j : Fin 2) : DetLocalizedQuantumQuiverAlgebra q oneArrow ![1, 2] :=
  DetLocalizedQuantumQuiverAlgebra.gen q oneArrow ![1, 2] (.inl 0) (0 : Fin 1) j

/-- No coordinate of the plane lies in the moment ideal at `ξ = (1, q²)`. -/
theorem planeCoord_notMem (q : ℂˣ) (j : Fin 2) :
    planeCoord q j ∉ DetLocalizedQuantumQuiverAlgebra.momentIdeal q oneArrow ![1, 2]
      (fun v => ((![1, q ^ 2] : Fin 2 → ℂˣ) v : ℂ)) := by
  obtain ⟨φ, hX, hI⟩ := exists_plane_vacuum q
  intro h
  have h0 := hI _ h
  rw [hX, planeOp_single, Finsupp.single_eq_zero] at h0
  simp at h0

/-- At `q = 1` every `K_μ` fixes the coordinates of the plane, `F` kills `x₀` and `E` kills `x₁`. -/
theorem planeCoord_fixed (v : Fin 2) :
    let ρ := (DetLocalizedQuantumQuiverAlgebra.action oneArrow ![1, 2] 1).atVertex v
    (∀ μ j, ρ.act (RestrictedUq.K (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum ℂ 1 μ)
        (planeCoord 1 j) = planeCoord 1 j) ∧
      ∀ p, ρ.act (RestrictedUq.F (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum ℂ 1 p 1)
          (planeCoord 1 0) = 0 ∧
        ρ.act (RestrictedUq.E (gl ((![1, 2] : Fin 2 → ℕ) v)).latticeDatum ℂ 1 p 1)
          (planeCoord 1 1) = 0 := by
  have hst := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow ![1, 2] 1
  refine ⟨fun μ j => ?_, fun p => ⟨?_, ?_⟩⟩
  · refine (hst.act_K v (.inl 0) (0 : Fin 1) j μ).trans ?_
    rw [one_zpow, Units.val_one, one_smul]
  · refine (hst.act_F v (.inl 0) (0 : Fin 1) (0 : Fin 2) p).trans ?_
    fin_cases v
    · exact p.elim0
    · simp
  · refine (hst.act_E v (.inl 0) (0 : Fin 1) (1 : Fin 2) p).trans ?_
    fin_cases v
    · exact p.elim0
    · obtain rfl : p = (0 : Fin 1) := @Subsingleton.elim (Fin 1) _ p 0
      simp

set_option backward.isDefEq.respectTransparency false in
/-- At `q = 1` and at the plane `E` takes `x₀` to `-x₁` and `F` takes `x₁` to `-x₀`. -/
theorem planeCoord_moved :
    let ρ := (DetLocalizedQuantumQuiverAlgebra.action oneArrow ![1, 2] 1).atVertex (1 : Fin 2)
    ρ.act (RestrictedUq.E (gl 2).latticeDatum ℂ 1 0 1) (planeCoord 1 0) = -planeCoord 1 1 ∧
      ρ.act (RestrictedUq.F (gl 2).latticeDatum ℂ 1 0 1) (planeCoord 1 1) = -planeCoord 1 0 := by
  have hst := DetLocalizedQuantumQuiverAlgebra.isStandardAction_action oneArrow ![1, 2] 1
  exact ⟨(hst.act_E (1 : Fin 2) (.inl 0) (0 : Fin 1) (0 : Fin 2) (0 : Fin 1)).trans (by simp),
    (hst.act_F (1 : Fin 2) (.inl 0) (0 : Fin 1) (1 : Fin 2) (0 : Fin 1)).trans (by simp)⟩

end ShortProofs.QuiverReductionTests

end
