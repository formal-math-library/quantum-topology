/-
Hitchin's equation at the local holomorphic sections determines the derivative of the complex
structure.
-/
import Canon.Lemmas.FurtherTheory.Faithful.GenusTwo.SolutionFrame
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Quantum

/-!
# Hitchin's equation determines the derivative of the complex structure

An operator on the sections of a power of the prequantum line bundle that solves Hitchin's equation
at the local holomorphic sections belongs to one derivative of the complex structure only, even
after a function on the moduli space is added to it.

## Main result

* `Supplements.eq_of_satisfiesDeformationEquation`
-/

open FurtherTheory.Faithful FlatConnection QuantumRep.SUn Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace Supplements

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) {k : ℕ+}
  {h : SurfaceGroupExtension g →* SL(2, ℝ)} (hh : IsTeichmullerPoint h)

/-- **Hitchin's equation determines the derivative of the complex structure**: if two operators
differ by the multiplication with a smooth function on the moduli space and solve the equation at
the local holomorphic sections for the derivatives `J₁` and `J₂`, then `J₁ = J₂`. -/
theorem eq_of_satisfiesDeformationEquation {D₁ D₂ : (IrrTotal Q → ℂ) → IrrTotal Q → ℂ}
    {J₁ J₂ : irreducibleModuli g n d → EuclideanSpace ℝ (Fin (moduliDim g n)) →
      EuclideanSpace ℝ (Fin (moduliDim g n))} {φ : irreducibleModuli g n d → ℂ}
    (hφ : letI := Q.charted; ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ φ)
    (hD : ∀ s ∈ Q.smoothSections k, D₁ s ∈ Q.smoothSections k)
    (hφD : ∀ s ∈ Q.smoothSections k, ∀ p, D₂ s p = D₁ s p + φ (Q.projIrr p) * s p)
    (h₁ : HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt h hh k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p))
        (J₁ (Q.projIrr p)) (Q.cov k s p) (Q.cov k (D₁ s) p))
    (h₂ : HoldsWhereLocally (Q.smoothSections k) (Q.IsHolomorphicAt h hh k) fun s p =>
      SatisfiesDeformationEquation (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p))
        (J₂ (Q.projIrr p)) (Q.cov k s p) (Q.cov k (D₂ s) p)) : J₁ = J₂ := by
  let := Q.charted
  have := Q.isManifold
  have : T2Space (SpecialUnitaryModuli g n d) := t2Space_moduli
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  -- the covariant derivative of the product with a function
  have hmul : ∀ {f : irreducibleModuli g n d → ℂ}, ContMDiff (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ f →
      ∀ {s : IrrTotal Q → ℂ}, s ∈ Q.smoothSections k → ∀ p v,
        Q.cov k (fun q => f (Q.projIrr q) * s q) p v =
          dComplex (𝓡 (moduliDim g n)) f (Q.projIrr p) (Q.dproj p v) * s p +
            f (Q.projIrr p) * Q.cov k s p v := fun {f} hf {s} hs p v =>
    covDeriv_mul_base Q.θ k ((hπ p).mdifferentiableAt (by simp))
      ((hf _).mdifferentiableAt (by simp)) ((hs.1 p).mdifferentiableAt (by simp)) v
  by_contra hne
  obtain ⟨m, hm⟩ := Function.ne_iff.1 hne
  obtain ⟨X, hX⟩ := Function.ne_iff.1 hm
  obtain ⟨f₀, hf₀, hf₀X⟩ := hasHolomorphicFunctionsAt_complexStructure Q hh m _ (sub_ne_zero.2 hX)
  obtain ⟨f, hf, hff₀⟩ := exists_contMDiff_eventuallyEq_of_eventually (hf₀.mono fun x hx => hx.1)
  obtain ⟨e, he, hev⟩ := exists_frame Q h hh k m
  obtain ⟨p, rfl⟩ := surjective_projIrr Q m
  have hsurj := Q.surjective_mfderiv_proj p
  obtain ⟨w, hw⟩ : ∃ w, Q.dproj p w = X := hsurj X
  obtain ⟨w', hw'⟩ : ∃ w', Q.dproj p w' = Q.complexStructure h hh (Q.projIrr p) X := hsurj _
  obtain ⟨w₁, hw₁⟩ : ∃ w₁, Q.dproj p w₁ = J₁ (Q.projIrr p) X := hsurj _
  obtain ⟨w₂, hw₂⟩ : ∃ w₂, Q.dproj p w₂ = J₂ (Q.projIrr p) X := hsurj _
  -- the difference of the two equations
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ s ∈ Q.smoothSections k,
      (∀ᶠ q in 𝓝 p, Q.IsHolomorphicAt h hh k s q) →
        Q.cov k s p w₂ - Q.cov k s p w₁ = a * s p := by
    refine ⟨-(dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p)
      (Q.complexStructure h hh (Q.projIrr p) X) - Complex.I *
        dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) X), fun s hs hol => ?_⟩
    obtain ⟨U, hU, hUo, hpU⟩ := eventually_nhds_iff.1 hol
    have e1 := h₁ s hs U hUo hU p hpU w w' w₁ (by rw [hw', hw]) (by rw [hw₁, hw])
    have e2 := h₂ s hs U hUo hU p hpU w w' w₂ (by rw [hw', hw]) (by rw [hw₂, hw])
    have e3 : Q.cov k s p w' = Complex.I * Q.cov k s p w := hU p hpU w w' (by rw [hw', hw])
    have e4 : ∀ v, Q.cov k (D₂ s) p v = Q.cov k (D₁ s) p v +
        (dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) (Q.dproj p v) * s p +
          φ (Q.projIrr p) * Q.cov k s p v) := fun v => by
      rw [← hmul hφ hs, ← Q.cov_add k (hD s hs).1 (complex_mul_mem_smoothSections Q hφ hs).1]
      exact congrArg (fun D => Q.cov k D p v) (funext fun q => hφD s hs q)
    rw [e4, e4, e3, hw, hw'] at e2
    linear_combination e2 - e1
  have hev' : ∀ᶠ q in 𝓝 p, e q ≠ 0 ∧ Q.IsHolomorphicAt h hh k e q :=
    hev.filter_mono hπ.continuous.continuousAt.tendsto.le_comap
  have hfe : ∀ᶠ q in 𝓝 p, Q.IsHolomorphicAt h hh k (fun q => f (Q.projIrr q) * e q) q := by
    filter_upwards [hev', hπ.continuous.continuousAt.eventually hf₀,
      hπ.continuous.continuousAt.eventually hff₀.eventuallyEq_nhds] with q hq h3 h4
    exact (isHolomorphicSectionAt_mul_iff Q.θ k ((hπ q).mdifferentiableAt (by simp))
      (Q.surjective_mfderiv_proj q) (hf _) ((he.1 q).mdifferentiableAt (by simp)) hq.1 hq.2).2
        (h3.congr_of_eventuallyEq h4)
  have h3 := ha e he (hev'.mono fun q hq => hq.2)
  have h4 := ha _ (complex_mul_mem_smoothSections Q hf he) hfe
  rw [hmul hf he, hmul hf he, hw₁, hw₂, dComplex_congr hff₀] at h4
  refine hf₀X ((mul_eq_zero.1 ?_).resolve_right hev'.self_of_nhds.1)
  rw [map_sub]
  linear_combination f (Q.projIrr p) * h3 - h4

end Supplements

end
