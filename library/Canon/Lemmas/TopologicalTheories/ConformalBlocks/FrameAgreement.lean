/-
The frame exponent of two Lagrangian subgroups compares the preferred frames of the ghost vacua.
-/
import Canon.Lemmas.FurtherNotions.Ghost.FrameLogarithm

/-!
# The frame exponent and the preferred sections of the ghost theory

The frame exponent of two Lagrangian subgroups is read off a matrix of periods.  There is exactly
one.  Here it is identified with the number that compares the preferred sections of the ghost
theory, and its imaginary part with the term in Souriau's explicit Maslov index.

## Main results

* `FarTopology.ConformalBlocks.existsUnique_isFrameExponent`: there is exactly one exponent.
* `FarTopology.ConformalBlocks.isFrameExponent_iff_isFrameLogarithm`,
  `FarTopology.ConformalBlocks.forall_isFrameExponent_iff`: the preferred sections.
* `FarTopology.ConformalBlocks.isFrameExponent_iff_souriau`: Souriau's term.
-/

open AlgebraicTopology BordismB FurtherNotions

namespace FarTopology.ConformalBlocks

/-- **Two Lagrangian subgroups have exactly one frame exponent**, on every curve, whatever bases,
loops and forms are taken. -/
theorem existsUnique_isFrameExponent {S : BordismB.ClosedOrientedManifold 2}
    (C : ComplexStructure S) {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}
    (hA : S.IsCupLagrangian A) (hB : S.IsCupLagrangian B) :
    ∃! Λ, @IsFrameExponent S C.chartedSpace A B Λ := by
  let := C.chartedSpace
  obtain ⟨n, R, hR⟩ := exists_isPeriodRatio C hA hB
  have h := hR.isFrameExponent C hA hB
  exact ⟨_, h, fun _ hΛ => hΛ.unique h⟩

/-- **The frame exponent compares the preferred sections of the ghost theory**: on every pointed
curve exactly one function on the pairs of Lagrangian subgroups gives the logarithms of the changes
of the preferred frames of the ghost vacua, and its values are the frame exponents. -/
theorem isFrameExponent_iff_isFrameLogarithm {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    (A B : LagrangianSubgroup S) (Λ : ℂ) :
    @IsFrameExponent S.surface c.complexStructure.chartedSpace A.1 B.1 Λ ↔
      ∃ F, IsFrameLogarithm c F ∧ F A B = Λ := by
  let := c.complexStructure.chartedSpace
  have h := isFrameExponent_frameLogarithm c A B
  refine ⟨fun hΛ => ⟨_, isFrameLogarithm_frameLogarithm c, h.unique hΛ⟩, ?_⟩
  rintro ⟨F, hF, rfl⟩
  rwa [hF.eq_frameLogarithm]

/-- **The frame exponents are the logarithms of the changes of the preferred sections of the ghost
theory.**  On a pointed curve the numbers `Λ A B` are the exponents of the Lagrangian subgroups
exactly when they compare the preferred frames of the ghost vacua and compose with Wall's index: for
subgroups which meet in corank `k` the frame of `A` is `i ^ k exp (Λ A B)` times that of `B`, up to
a sign, and the imaginary part of `Λ A B` is at most `k π / 2`. -/
theorem forall_isFrameExponent_iff {S : MarkedSurface} {m : ℕ} (c : PointedCurve S m)
    (Λ : LagrangianSubgroup S → LagrangianSubgroup S → ℂ) :
    (∀ A B, @IsFrameExponent S.surface c.complexStructure.chartedSpace A.1 B.1 (Λ A B)) ↔
      (∀ A B : LagrangianSubgroup S, ∀ k : ℕ,
        Module.finrank ℤ ↥(A.1 ⊓ B.1) + k = Module.finrank ℤ A.1 →
          |(Λ A B).im| ≤ k * (Real.pi / 2) ∧
            ∀ e e', Ghost.IsPreferredFrame c A.1 e → Ghost.IsPreferredFrame c B.1 e' →
              e = (Complex.I ^ k * Complex.exp (Λ A B)) • e' ∨
                e = -(Complex.I ^ k * Complex.exp (Λ A B)) • e') ∧
      ∀ A B D : LagrangianSubgroup S, Λ A B + Λ B D = Λ A D + Real.pi * Complex.I / 2 *
        S.wallIndex A.1 B.1 D.1 (A.2.apply_eq_zero S.isCupPairing_cupForm)
          (B.2.apply_eq_zero S.isCupPairing_cupForm) (D.2.apply_eq_zero S.isCupPairing_cupForm) :=
  ⟨isFrameLogarithm_of_isFrameExponent c, fun h A B =>
    (isFrameExponent_iff_isFrameLogarithm c A B _).2 ⟨Λ, h, rfl⟩⟩

/-- **The frame exponent is Souriau's**: its real part is the logarithm of `|det R|`, and its
imaginary part minus half the sum of the arguments of `-λ` over the eigenvalues `λ ≠ 1` of
`R⁻¹ R̄`, for every matrix `R` of periods. -/
theorem isFrameExponent_iff_souriau {S : BordismB.ClosedOrientedManifold 2} (C : ComplexStructure S)
    {A B : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)} (hA : S.IsCupLagrangian A)
    (hB : S.IsCupLagrangian B) {n : ℕ} {R : Matrix (Fin n) (Fin n) ℂ}
    (hR : @IsPeriodRatio S C.chartedSpace A B n R) (Λ : ℂ) :
    @IsFrameExponent S C.chartedSpace A B Λ ↔ Λ.re = Real.log ‖R.det‖ ∧
      Λ.im = -(1 / 2 : ℝ) * ((R⁻¹ * R.map (starRingEnd ℂ)).charpoly.roots.map
        fun z => if z = 1 then 0 else Complex.arg (-z)).sum := by
  let := C.chartedSpace
  have h := hR.isFrameExponent C hA hB
  have e : Λ = frameExponent R ↔ Λ.re = Real.log ‖R.det‖ ∧ Λ.im = frameArgument R := by
    rw [Complex.ext_iff]
    simp [frameExponent]
  exact ⟨fun hΛ => e.1 (hΛ.unique h), fun hΛ => e.2 hΛ ▸ h⟩

end FarTopology.ConformalBlocks
