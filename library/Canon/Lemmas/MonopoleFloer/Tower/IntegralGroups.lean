/-
Monopole Floer groups with signs if the gradient has a single reducible zero.
-/
import Canon.Lemmas.MonopoleFloer.Tower.CutSigns
import Canon.Lemmas.MonopoleFloer.Tower.FloerGroups
import Canon.Lemmas.MonopoleFloer.Tower.Orientations
import Canon.MonopoleFloer.IntegralHomology

/-!
# The Floer groups of a tower with signs

If the gradient has one zero up to gauge, then monopole Floer groups over a commutative ring are
those of a tower, as they are modulo two.

## Main results

* `MonopoleFloer.HasOneZero.isCheckHomology`: the “to” homology.
* `MonopoleFloer.HasOneZero.isHatCohomology`: the “from” cohomology.
-/

open scoped Manifold ContDiff Polynomial
open Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}
  (h : HasOneZero he u q a)

include h

/-- The signed counts of rigid trajectories vanish. -/
private theorem HasOneZero.integralRigid_eq_zero (d : OrientationData he u q)
    (A B : CriticalClass he u q) :
    integralRigid d A B = 0 ∧ integralRigidReducible d A B = 0 := by
  simp [integralRigid, integralRigidReducible, h.rigidTrajectories_eq_empty, signedCount]

variable {o : Manifold.Orientation (𝓡 3) Y} {s : Manifold.VectorFieldClass (𝓡 3) Y}
  (hd : IsFloerDatum o s he u q) (R : Type) [CommRing R]

include hd

/-- **The “to” homology** is that of a tower. -/
theorem HasOneZero.isCheckHomology :
    IsCheckHomology o s (.of R[X] (Module.AEval' (lower R))) := by
  obtain ⟨p⟩ : Nonempty Y := inferInstance
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  obtain ⟨d⟩ := h.nonempty_orientationData
  obtain ⟨σ, hσ, hl, h0⟩ := h.exists_linear_section p
  have hσ' := h.isGenericSection hl hσ h0
  have h1 := h.nonempty_checkHomology_equiv hN (R := R)
    (n := fun A B => integralRigid d A B) (nb := fun A B => integralRigidReducible d A B)
    (m := fun A B => integralCut d ⟨σ, hσ'⟩ A B)
    (mb := fun A B => integralCutReducible d ⟨σ, hσ'⟩ A B)
    (fun A B => by simp [h.integralRigid_eq_zero]) (fun A B => by simp [h.integralRigid_eq_zero])
    (fun n => (h.isUnit_integralCutReducible hN d ⟨σ, hσ'⟩ hl h0 n.cast_nonneg).map
      (Int.castRingHom R))
    fun i j hij => by
      simp [integralCutReducible, signedCount, (h.cutTrajectories_eq_empty (σ := σ) hN hij).2]
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact ⟨‹_›, e, he, u, q, hd, d, p, ⟨σ, hσ'⟩, h1⟩

/-- **The “from” cohomology** is that of a tower. -/
theorem HasOneZero.isHatCohomology : IsHatCohomology o s (.of R (ℕ →₀ R)) := by
  obtain ⟨F⟩ := h.nonempty_diracBasis
  obtain ⟨N, hN⟩ := h.exists_equiv F
  obtain ⟨d⟩ := h.nonempty_orientationData
  have h1 := h.nonempty_hatCohomology_equiv hN (R := R)
    (n := fun A B => integralRigid d A B) (nb := fun A B => integralRigidReducible d A B)
    (fun A B => by simp [h.integralRigid_eq_zero]) fun A B => by simp [h.integralRigid_eq_zero]
  obtain rfl : ‹MeasurableSpace Y› = borel Y := BorelSpace.measurable_eq
  exact ⟨‹_›, e, he, u, q, hd, d, h1⟩

end MonopoleFloer
