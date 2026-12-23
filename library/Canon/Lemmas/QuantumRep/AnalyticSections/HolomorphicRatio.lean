/-
Quotients of holomorphic sections are holomorphic functions on the moduli space.
-/
import Canon.Lemmas.FurtherTheory.Faithful.Rigidity.Coefficient

/-!
# Quotients of holomorphic sections

Sections of a power of the prequantum line bundle are functions on its circle bundle.  The quotient
of two of them that are holomorphic at a point is a function on the moduli space whose differential
is complex linear there, and the product of a holomorphic section with such a function is
holomorphic.

## Main results

* `QuantumRep.SUn.QuantumModuli.contMDiffAt_of_eq_mul`: the quotient is holomorphic.
* `QuantumRep.SUn.QuantumModuli.isHolomorphicAt_of_eq_mul`: the product is holomorphic.
-/

open Filter FurtherTheory.Faithful FlatConnection Disproofs
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} {Q : QuantumModuli g n d} {h : SurfaceGroupExtension g →* SL(2, ℝ)}
  {hh : IsTeichmullerPoint h} {k : ℕ+} {f e : IrrTotal Q → ℂ} {p : IrrTotal Q}
  {φ : irreducibleModuli g n d → ℂ}

/-- **The quotient of two holomorphic sections is a holomorphic function** on the moduli space:
it is smooth, with a differential that is complex linear for the complex structure of `h`. -/
theorem contMDiffAt_of_eq_mul
    (hf : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ f p) (hfh : Q.IsHolomorphicAt h hh k f p)
    (he : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ e p) (heh : Q.IsHolomorphicAt h hh k e p)
    (he0 : e p ≠ 0) (hfe : ∀ᶠ q in 𝓝 p, f q = φ (Q.projIrr q) * e q) :
    letI := Q.charted
    ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ φ (Q.projIrr p) ∧
      ∀ v, mvfderiv (𝓡 (moduliDim g n)) φ (Q.projIrr p) (Q.J h hh (Q.projIrr p) v) =
        Complex.I * mvfderiv (𝓡 (moduliDim g n)) φ (Q.projIrr p) v := by
  let := Q.charted
  have := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  have hsurj := Q.surjective_mfderiv_proj p
  obtain ⟨σ, hσp, hσ, hσπ⟩ :=
    Manifold.exists_contMDiffAt_section_of_surjective_mfderiv hπ (p := p) hsurj
  have hσ' := hσ.self_of_nhds
  have hσc : Tendsto σ (𝓝 (Q.projIrr p)) (𝓝 p) := by
    simpa only [hσp] using hσ'.continuousAt.tendsto
  -- `φ` is the quotient along a local section of the circle bundle
  have hφ : ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ φ (Q.projIrr p) := by
    rw [← hσp] at hf he he0
    have h1 : ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ (fun y => (e (σ y))⁻¹) (Q.projIrr p) :=
      (contDiffAt_inv ℝ he0).contMDiffAt.comp (Q.projIrr p) (he.comp (Q.projIrr p) hσ')
    refine ContMDiffAt.congr_of_eventuallyEq (contDiff_mul.contMDiff.contMDiffAt.comp (Q.projIrr p)
      ((hf.comp (Q.projIrr p) hσ').prodMk_space h1)) ?_
    filter_upwards [hσc.eventually hfe, hσπ,
      (he.continuousAt.comp hσ'.continuousAt).eventually_ne he0] with y h2 h3 h4
    change φ y = f (σ y) * (e (σ y))⁻¹
    rw [h2, h3]
    exact (mul_inv_cancel_right₀ h4 _).symm
  exact (isHolomorphicSectionAt_mul_iff Q.θ k (J := Q.complexStructure h hh)
    (hπ.mdifferentiableAt (by simp)) hsurj hφ (he.mdifferentiableAt (by simp)) he0 heh).1
    ((isHolomorphicSectionAt_congr hfe).1 hfh)

/-- **The product of a holomorphic section with a holomorphic function** on the moduli space is
holomorphic. -/
theorem isHolomorphicAt_of_eq_mul
    (he : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ e p) (heh : Q.IsHolomorphicAt h hh k e p)
    (hφ : letI := Q.charted
      ContMDiffAt (𝓡 (moduliDim g n)) 𝓘(ℝ, ℂ) ∞ φ (Q.projIrr p))
    (hφJ : letI := Q.charted
      ∀ v, mvfderiv (𝓡 (moduliDim g n)) φ (Q.projIrr p) (Q.J h hh (Q.projIrr p) v) =
        Complex.I * mvfderiv (𝓡 (moduliDim g n)) φ (Q.projIrr p) v)
    (hfe : ∀ᶠ q in 𝓝 p, f q = φ (Q.projIrr q) * e q) :
    ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ f p ∧ Q.IsHolomorphicAt h hh k f p := by
  let := Q.charted
  have := Q.isManifold
  have hπ : ContMDiff (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) ∞ Q.projIrr := Q.contMDiff_proj
  refine ⟨ContMDiffAt.congr_of_eventuallyEq (contDiff_mul.contMDiff.contMDiffAt.comp p
    ((hφ.comp p (hπ p)).prodMk_space he)) hfe, (isHolomorphicSectionAt_congr hfe).2 ?_⟩
  intro v w hvw
  have h1 := covDeriv_mul_base Q.θ k (hπ.mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp)) (he.mdifferentiableAt (by simp))
  have h2 : rawDeriv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p w =
    Q.complexStructure h hh (Q.projIrr p) (Q.dproj p v) := hvw
  have h3 := hφJ (Q.dproj p v)
  change dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p) (Q.complexStructure h hh (Q.projIrr p) _) =
    Complex.I * dComplex (𝓡 (moduliDim g n)) φ (Q.projIrr p)
      (rawDeriv (𝓡 (moduliDim g n + 1)) (𝓡 (moduliDim g n)) Q.projIrr p v) at h3
  rw [h1, h1, h2, h3, heh v w hvw]
  ring

end QuantumRep.SUn.QuantumModuli

end
