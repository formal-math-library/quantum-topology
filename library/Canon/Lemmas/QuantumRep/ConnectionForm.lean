/-
The equation of a connection in the Verlinde bundle, written with the types of the derivatives.
-/
import Canon.Lemmas.FurtherNotions.OperatorForm.Products

/-!
# The equation of a connection in the Verlinde bundle

The operators `u(v)` of a connection `∇̂ᵗ_v - u(v)` in the Verlinde bundle satisfy an equation at
the holomorphic sections, with the parts `∇¹·⁰` and `∇⁰·¹` of the covariant derivative.  This file
contains lemmas only.

## Main results

* `QuantumRep.SUn.QuantumModuli.isConnectionForm_iff_partOneZero`: the equation in this form.
-/

open FurtherTheory.Faithful FlatConnection FurtherNotions.OperatorForm
open scoped MatrixGroups

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (k : ℕ+)
  (u : (SurfaceGroupExtension g →* SL(2, ℝ)) → (Fin g × Fin 2 → Matrix (Fin 2) (Fin 2) ℝ) →
    (Q.CircleBundle → ℂ) →ₗ[ℂ] (Q.CircleBundle → ℂ))

variable {Q k u}

/-- The covariant derivative of a smooth section at a point is a covector of the moduli space. -/
private theorem exists_cov_eq {s : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    (p : Q.CircleBundle) : ∃ α : EuclideanSpace ℝ (Fin (moduliDim g n)) →L[ℝ] ℂ,
      (∀ v, Q.cov k s p v = α (Q.dproj p v)) ∧ Q.covAlong k s p = α := by
  let := Q.charted
  let := Q.isManifold
  obtain ⟨α, hα⟩ := FurtherNotions.HitchinFormula.exists_covector
    (isCircleConnection Q.toPrequantumModuli) rfl hs.1 (k := k) (fun t p => by
      rw [← hs.2 (Circle.exp t) p (rotation Q.toPrequantumModuli t p) rfl, Circle.coe_exp,
        ← Complex.exp_nat_mul, mul_assoc]) p
  exact ⟨α, hα, funext fun v => (hα _).trans
    (congrArg α (Function.surjInv_eq (Q.surjective_mfderiv_proj p) v))⟩

/-- The equation at a holomorphic section, written with the types of the derivatives. -/
private theorem satisfiesDeformationEquation_iff {h : SurfaceGroupExtension g →* SL(2, ℝ)}
    {hh : IsTeichmullerPoint h} {s s' : Q.CircleBundle → ℂ} (hs : s ∈ Q.smoothSections k)
    (hs' : s' ∈ Q.smoothSections k) {p : Q.CircleBundle} (hol : Q.IsHolomorphicAt h hh k s p)
    (J' : EuclideanSpace ℝ (Fin (moduliDim g n)) → EuclideanSpace ℝ (Fin (moduliDim g n))) :
    SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p)) J'
        (Q.cov k s p) (Q.cov k s' p) ↔ ∀ X,
      Complex.I / 2 * partOneZero (Q.complexStructure h hh (Q.projIrr p)) (Q.covAlong k s p)
          (J' X) + (Q.covAlong k s' p X -
            partOneZero (Q.complexStructure h hh (Q.projIrr p)) (Q.covAlong k s' p) X) = 0 := by
  obtain ⟨α, hα, hα'⟩ := exists_cov_eq hs p
  obtain ⟨β, hβ, hβ'⟩ := exists_cov_eq hs' p
  have hsurj : Function.Surjective (Q.dproj p) := Q.surjective_mfderiv_proj p
  have hJ (X) : α (Q.complexStructure h hh (Q.projIrr p) X) = Complex.I * α X := by
    obtain ⟨v, rfl⟩ := hsurj X
    obtain ⟨w, hw⟩ := hsurj (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v))
    rw [← hw, ← hα, ← hα]
    exact hol v w hw
  rw [hα', hβ']
  constructor
  · intro H X
    obtain ⟨w, rfl⟩ := hsurj X
    obtain ⟨w', hw'⟩ := hsurj (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p w))
    obtain ⟨w'', hw''⟩ := hsurj (J' (Q.dproj p w))
    have e := H w w' w'' hw' hw''
    rw [hα, hβ, hβ, hw', hw''] at e
    rw [partOneZero, partOneZero, hJ]
    linear_combination (Complex.I / 2) * e + (β (Q.dproj p w) / 2 - Complex.I *
      α (J' (Q.dproj p w)) / 4) * Complex.I_sq
  · intro H w w' w'' hw' hw''
    have e := H (Q.dproj p w)
    rw [partOneZero, partOneZero, hJ] at e
    rw [hα, hβ, hβ, hw', hw'']
    linear_combination (-2 * Complex.I) * e + (α (J' (Q.dproj p w)) * (1 - Complex.I ^ 2 / 2) +
      β (Q.complexStructure h hh (Q.projIrr p) (Q.dproj p w))) * Complex.I_sq

/-- **The equation of a connection in the Verlinde bundle.**  Let `∇¹·⁰` and `∇⁰·¹ = ∇ - ∇¹·⁰` be
the parts of the covariant derivative for the complex structure `J`, and `J'` the variation of `J`
along a path in Teichmüller space.  The operators `u` are those of a connection if and only if
`(√-1/2) ∇¹·⁰_{J'X} s + ∇⁰·¹_X (u(v) s) = 0` for all holomorphic sections `s` and tangent vectors
`X`. -/
theorem isConnectionForm_iff_partOneZero : Q.IsConnectionForm k u ↔ Q.IsOperatorForm k u ∧
    ∀ c, ∀ hc : IsSmoothMarkingCurve c, ∀ t, ∀ s ∈ Q.verlindeFibre k (c t) (hc.1 t),
      HasContinuousExtension Subtype.val (u (c t) (markingVelocity c t) s) ∧ ∀ p X,
        Complex.I / 2 * partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
            (Q.covAlong k s p) (Q.complexStructureVariation c hc t (Q.projIrr p) X) +
          (Q.covAlong k (u (c t) (markingVelocity c t) s) p X -
            partOneZero (Q.complexStructure (c t) (hc.1 t) (Q.projIrr p))
              (Q.covAlong k (u (c t) (markingVelocity c t) s) p) X) = 0 := by
  constructor
  · exact fun H => ⟨H.toIsOperatorForm, fun c hc t s hs => ⟨H.continuous_extension c hc t s hs,
      fun p => (satisfiesDeformationEquation_iff hs.1 (H.mem_smoothSections c hc t s hs.1)
        (hs.2.1 p) _).1 (H.dbar_eq c hc t s hs p)⟩⟩
  · exact fun H => ⟨H.1, fun c hc t s hs p => (satisfiesDeformationEquation_iff hs.1
      (H.1.mem_smoothSections c hc t s hs.1) (hs.2.1 p) _).2 ((H.2 c hc t s hs).2 p),
        fun c hc t s hs => (H.2 c hc t s hs).1⟩

end QuantumRep.SUn.QuantumModuli
