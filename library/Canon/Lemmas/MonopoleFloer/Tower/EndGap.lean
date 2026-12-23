/-
The gap of the operators at the eigenvectors over a flat connection.
-/
import Canon.Lemmas.MonopoleFloer.Tower.ModelGap
import Canon.Lemmas.MonopoleFloer.Tower.ModelTerm
import Canon.Lemmas.FurtherProofs.InstantonKnot.Framings.SmoothEigenvector
import Canon.Lemmas.FurtherProofs.InstantonKnot.Linear.GapPaths

/-!
# The gap at the eigenvectors

The operators on the line from the symmetric model to the extended Hessian at an eigenvector of the
Dirac operator have no imaginary eigenvalue.  So the equations over the cylinder with these limits
are given by Fredholm operators.

## Main result

* `MonopoleFloer.HasOneZero.hasGap_zero`: the gap.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace
open Set Manifold MeasureTheory UniformSpace
open SeibergWitten (direction)
open FurtherProofs.MonopoleKnot FurtherProofs.InstantonKnot
open FurtherTheory (hasSmoothCore_of_frame)
open FarTopology.InstantonClosed (FrameFields)
open SpectralFlow (SolvableOperator)

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y] [ConnectedSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y} {a : Y → Fin 3 → ℝ}

/-- **The gap** on the line from the symmetric model to the extended Hessian. -/
theorem HasOneZero.hasGap_zero (h : HasOneZero he u q a)
    {hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)}
    {hT : SolvableOperator (freeOperator hn)} {ψ : Y → ℍ[ℝ]}
    (hψ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ψ) (h1 : ∫ y, ‖ψ y‖ ^ 2 ∂frameVolume e = 1) {μ ν l : ℝ}
    (hD : reducibleDirac he u q a ψ = μ • ψ) (hν : 0 < ν) (hl : l ∈ Icc (0 : ℝ) 1)
    (h0 : (1 - l) * ν + l * μ ≠ 0) {M Q : Module.End ℝ (FrameFields he SpinorPair)}
    (hM : M ∈ adjointableTerms hT) (hQ : Q ∈ adjointableTerms hT)
    (hM' : ∀ v : FrameFields he SpinorPair, extendedSection
      (modelHessian he u q a ψ μ ν (extendedSection.symm ⇑v)) = ⇑(M v - freeOperator hn v))
    (hQ' : ∀ v : FrameFields he SpinorPair, extendedSection
      (extendedHessian he u q ⟨a, 0, ψ⟩ (extendedSection.symm ⇑v)) = ⇑(Q v - freeOperator hn v))
    {B : Completion (FrameFields he SpinorPair) →L[ℝ] Completion (FrameFields he SpinorPair)}
    (hB : ∀ v : FrameFields he SpinorPair,
      B v = (((1 - l) • M + l • Q) v : FrameFields he SpinorPair)) :
    HasGap (freeOperator hn) 0 B := by
  obtain ⟨R, hR, hR'⟩ := add_mem ((adjointableTerms hT).smul_mem hM (1 - l))
    ((adjointableTerms hT).smul_mem hQ l)
  refine hasGap_of_inner_eq hB hR' fun m τ x y hm hxy => ?_
  obtain rfl : m = 0 := abs_nonpos_iff.1 hm
  obtain ⟨v, w, rfl, rfl, hv, hw⟩ := hxy.exists_coe_eq
    (hasSmoothCore_of_frame h.contMDiff_field h.field_ne_zero) (fun n => (hR n).1) hR'
  have key {v w : FrameFields he SpinorPair} {c : ℝ}
      (hvw : ((1 - l) • M + l • Q) v - freeOperator hn v = c • w) :
      (1 - l) • modelHessian he u q a ψ μ ν (extendedSection.symm ⇑v) +
        l • extendedHessian he u q ⟨a, 0, ψ⟩ (extendedSection.symm ⇑v) =
          c • extendedSection.symm ⇑w := by
    refine extendedSection.injective ?_
    rw [map_add, map_smul, map_smul, map_smul, hM', hQ', LinearEquiv.apply_symm_apply]
    refine Eq.trans ?_ (congrArg DFunLike.coe hvw)
    refine congrArg DFunLike.coe (?_ : (1 - l) • (M v - freeOperator hn v) +
      l • (Q v - freeOperator hn v) = _)
    rw [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply]
    module
  obtain ⟨h2, h3⟩ := h.eq_zero_of_eigenvector hψ h1 hD hν hl h0 (isSmoothExtended_symm v.contMDiff)
    (isSmoothExtended_symm w.contMDiff) (key (c := -τ) (by simpa using hv))
    (key (c := τ) (by simpa using hw))
  have h4 {v : FrameFields he SpinorPair} (hv : extendedSection.symm ⇑v = 0) : v = 0 :=
    FrameFields.ext' (extendedSection.symm.map_eq_zero_iff.1 hv)
  rw [h4 h2, h4 h3]
  exact ⟨Completion.coe_zero, Completion.coe_zero⟩

end MonopoleFloer
