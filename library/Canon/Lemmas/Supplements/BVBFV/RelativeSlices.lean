/-
The planes of relative positions where the first coordinate is fixed.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.HiddenGraph
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.PolarModel
import Canon.Lemmas.FurtherNotions.TopologicalWedge
import Canon.FieldTheoryResults.BVBFV.BulkFace.RelativePositions

/-!
# Planes of relative positions

The relative positions of points that come together whose first coordinate is `ε` are those of a
collapse by slices: the first point lies at the origin and the second one at first coordinate `ε`.
The two descriptions list the coordinates in a different order, which does not change the
orientation.

## Main results

* `Supplements.exists_planeEquiv`: **the planes are the slices.**
-/

open MeasureTheory Module

noncomputable section

namespace Supplements

open _root_.BVBFV

variable {n j : ℕ}

/-- The coordinates of a configuration. -/
private theorem repr_configurationBasis (z : ConfigurationVector n j 1)
    (i : (Fin j × Fin (n + 1)) ⊕ (Fin 1 × Fin n)) :
    (configurationBasis n j 1).repr z ((coordinateIndex n j 1).symm i) =
      i.elim (fun a => z.1 a.1 a.2) fun a => z.2 a.1 a.2 := by
  rcases i with a | a <;> simp [configurationBasis]

/-- **The planes are the slices**, by a linear equivalence that preserves the volume and the
orientation. -/
theorem exists_planeEquiv (n j : ℕ) :
    ∃ (κ : EuclideanSpace ℝ (Fin (j * (n + 1) + n)) ≃L[ℝ] ConfigurationVector n j 1)
      (π : Equiv.Perm (Fin (j * (n + 1) + n))), Equiv.Perm.sign π = 1 ∧
      (∀ (ε : ℝ) (y : EuclideanSpace ℝ (Fin (j * (n + 1) + n))),
        relativePoints (n := n) (j := j) (WithLp.toLp 2 (Fin.cons ε y)) =
          interiorRelative ε (κ y)) ∧
      (∀ i, κ (EuclideanSpace.single (π i) 1) =
        interiorFrame n j (Fin.cast (by rw [one_mul]) i)) ∧
      MeasurePreserving κ volume volume := by
  have h1 : j * (n + 1) + 1 * n = j * (n + 1) + n := by rw [one_mul]
  let π : Equiv.Perm (Fin (j * (n + 1) + n)) :=
    (finAddFlip (m := j * (n + 1)) (n := n)).trans (finCongr (Nat.add_comm n (j * (n + 1))))
  let c := (configurationBasis n j 1).reindex ((finCongr h1).trans π)
  let κ : EuclideanSpace ℝ (Fin (j * (n + 1) + n)) ≃L[ℝ] ConfigurationVector n j 1 :=
    ((EuclideanSpace.basisFun (Fin (j * (n + 1) + n)) ℝ).toBasis.equiv c
      (Equiv.refl _)).toContinuousLinearEquiv
  have hκ : ∀ y k, (configurationBasis n j 1).repr (κ y) k = y (π (finCongr h1 k)) := fun y k => by
    have h2 : c.repr (κ y) (π (finCongr h1 k)) = (configurationBasis n j 1).repr (κ y) k :=
      (Basis.repr_reindex_apply _ _ _ _).trans
        (congrArg _ (Equiv.symm_apply_apply ((finCongr h1).trans π) k))
    rw [← h2]
    simp [κ, Basis.equiv]
  refine ⟨κ, π, ?_, fun ε y => ?_, fun i => ?_, ?_⟩
  · rw [FurtherNotions.TopologicalWedge.sign_finAddFlip, mul_assoc, mul_comm (n + 1)]
    exact ((Nat.even_mul_succ_self n).mul_left j).neg_one_pow
  · have hsucc : ∀ (k : Fin (j * (n + 1) + n + 1)) (l : Fin (j * (n + 1) + n)),
        k.1 = l.1 + 1 → (Fin.cons ε y : Fin (j * (n + 1) + n + 1) → ℝ) k = y l := fun k l h => by
      rw [show k = l.succ from Fin.ext h, Fin.cons_succ]
    funext a
    refine Fin.cases rfl (fun a => ?_) a
    refine Fin.cases ?_ (fun w => ?_) a
    · ext i
      refine Fin.cases ?_ (fun l => ?_) i
      · rfl
      · refine Eq.trans (hsucc (Fin.cast (Nat.succ_mul j (n + 1))
          (finProdFinEquiv (0, l.succ))) _ ?_)
            ((hκ y _).symm.trans (repr_configurationBasis (κ y) (Sum.inr (0, l))))
        have h2 : finCongr h1 ((coordinateIndex n j 1).symm (Sum.inr (0, l))) =
            Fin.natAdd (j * (n + 1)) l := Fin.ext (by simp [coordinateIndex])
        rw [h2]
        simp [π]
    · ext i
      refine Eq.trans (hsucc (Fin.cast (Nat.succ_mul j (n + 1)) (finProdFinEquiv (w.succ, i))) _ ?_)
        ((hκ y _).symm.trans (repr_configurationBasis (κ y) (Sum.inl (w, i))))
      simp [π, coordinateIndex]
      ring
  · have h2 : κ (EuclideanSpace.single (π i) 1) = c (π i) := by
      refine Eq.trans (congrArg κ ?_) (Basis.equiv_apply
        (EuclideanSpace.basisFun (Fin (j * (n + 1) + n)) ℝ).toBasis (π i) c (Equiv.refl _))
      simp
    rw [h2, Basis.reindex_apply]
    refine (congrFun coordinateBasis_eq_interiorFrame _).trans (congrArg (interiorFrame n j) ?_)
    rw [Equiv.symm_apply_eq]
    rfl
  · have hc : c.addHaar = volume := (Basis.addHaar_reindex _ _).trans addHaar_configurationBasis
    refine ⟨κ.continuous.measurable, ?_⟩
    rw [← hc, ← (EuclideanSpace.basisFun (Fin (j * (n + 1) + n)) ℝ).addHaar_eq_volume,
      Basis.map_addHaar]
    refine congrArg _ (Basis.eq_of_apply_eq fun i => ?_)
    simp [κ]

end Supplements
