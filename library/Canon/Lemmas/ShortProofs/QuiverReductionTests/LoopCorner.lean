/-
An entry of the matrix of a loop that one nilpotent direction moves and the other does not.
-/
import Canon.Lemmas.ChainFactorization.Quiver.LocusPoints
import Canon.QuantumGroup.QuantumQuiver.HamiltonianLocus

/-!
# Both nilpotent directions move the corner of a loop on a plane

For a loop on a plane the corner entry `x₀₀` has weight zero.  Raising takes it to `-x₀₁` and
lowering to `x₁₀`, and neither of these lies in the ideal of the other.  So modulo one of the two
ideals only raising moves the corner, and modulo the other only lowering.  The file uses the action
on the coordinate ring only, not the semi-invariants built on it.

## Main results

* `ShortProofs.QuiverReductionTests.loopCorner_act`: the images of the corner.
* `ShortProofs.QuiverReductionTests.loopCoord_notMem_span`: they are independent.
-/

noncomputable section

open QuantumGroup SourceTargetQuiver ReductiveDatum QuiverFrobenius

namespace ShortProofs.QuiverReductionTests

/-- The coordinates of the matrix of a loop on a plane. -/
abbrev loopCoord (i j : Fin 2) : FramedLocusRing ℂ oneLoop (fun _ => 2) :=
  FramedLocusRing.gen ℂ oneLoop (fun _ => 2) (.inl 0) i j

/-- The corner entry has weight zero, raising takes it to `-x₀₁` and lowering to `x₁₀`. -/
theorem loopCorner_act :
    let ρ := (FramedLocusRing.action oneLoop fun _ => 2).atVertex (0 : Fin 1)
    (∀ μ, ρ.act (envelopingAlgebra.ι _ ℂ (lieAlgebra.h (gl 2) ℂ μ)) (loopCoord 0 0) = 0) ∧
      ρ.act (envelopingAlgebra.ι _ ℂ (lieAlgebra.e (gl 2) ℂ 0)) (loopCoord 0 0) = -loopCoord 0 1 ∧
      ρ.act (envelopingAlgebra.ι _ ℂ (lieAlgebra.f (gl 2) ℂ 0)) (loopCoord 0 0) = loopCoord 1 0 := by
  have hnat := isNaturalAction_locusAction (Q := oneLoop) (d := fun _ => 2)
  refine ⟨fun μ => ?_, ?_, ?_⟩
  · refine (hnat.act_h (0 : Fin 1) (.inl 0) (0 : Fin 2) (0 : Fin 2) μ).trans ?_
    simp [vertexWeight]
  · exact (hnat.act_e (0 : Fin 1) (.inl 0) (0 : Fin 2) (0 : Fin 2) (0 : Fin 1)).trans (by simp)
  · exact (hnat.act_f (0 : Fin 1) (.inl 0) (0 : Fin 2) (0 : Fin 2) (0 : Fin 1)).trans (by simp)

/-- No off-diagonal coordinate lies in the ideal of the other. -/
theorem loopCoord_notMem_span {i j : Fin 2} (h : i ≠ j) :
    loopCoord i j ∉ Ideal.span {loopCoord j i} := by
  obtain ⟨φ, hφ⟩ := exists_locusPoint (k := ℂ) (Q := oneLoop) (d := fun _ => 2) (B := ℂ)
    (Sum.rec (fun _ => (Matrix.single i j 1 : Matrix (Fin 2) (Fin 2) ℂ)) fun _ =>
      (0 : Matrix (Fin 2) (Fin 2) ℂ)) fun e => by simp [startDeterminant]
  intro hm
  have h0 : φ (loopCoord i j) = 0 := by
    have : Ideal.span {loopCoord j i} ≤ RingHom.ker φ := by
      rw [Ideal.span_le, Set.singleton_subset_iff]
      refine (hφ (.inl 0) j i).trans ?_
      simp [h]
    exact this hm
  have h1 : φ (loopCoord i j) = 1 := (hφ (.inl 0) i j).trans (by simp)
  exact zero_ne_one (h0.symm.trans h1)

end ShortProofs.QuiverReductionTests

end
