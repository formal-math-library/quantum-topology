/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.HolomorphicLines
import Canon.Lemmas.FurtherTheory.Faithful.Hormander.Quantum

/-!
# Frames of the powers of the prequantum line bundle

A holomorphic line bundle on the moduli space of flat connections is isomorphic to a power of the
prequantum line bundle if this power has holomorphic frames that change like those of the bundle.
Here the exponent is any integer.

## Main definitions

* `QuantumRep.SUn.QuantumModuli.IsHolomorphicLine`: holomorphic line bundles on the moduli space.
* `QuantumRep.SUn.QuantumModuli.IsPowerFrame`: frames of a power of the prequantum line bundle.

## Main results

* `QuantumRep.SUn.QuantumModuli.contMDiffAt_linear_of_zpow`: products of holomorphic functions and
  powers of frames of the line bundle are frames of its powers.
* `QuantumRep.SUn.QuantumModuli.isPowerFrame_of_isUnitAt`: frames of the powers of the positive line
  bundle are frames of the powers of the prequantum line bundle.
-/

open FlatConnection FurtherTheory.Faithful Disproofs QuantumRep.SUn
open scoped Manifold ContDiff MatrixGroups Topology

noncomputable section

namespace FurtherTheory.Faithful

variable {F E : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup E]
  [NormedSpace ℝ E] {P M : Type*} [TopologicalSpace P] [ChartedSpace F P]
  [TopologicalSpace M] [ChartedSpace E M] {π : P → M} {J : M → E → E} {φ : M → ℂ} {s w : P → ℂ}
  {p : P} {k : ℤ}

/-- The product of a smooth function and an integral power of a smooth function without zeros. -/
theorem contMDiffAt_mul_zpow {u : P → ℂ} (hu : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ u p)
    (hs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ s p) (h0 : s p ≠ 0) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ (fun q => u q * s q ^ k) p := by
  have h1 : ContDiffAt ℝ ∞ (fun c : ℂ × ℂ => c.1 * c.2 ^ k) (u p, s p) := by
    refine contDiffAt_fst.mul ?_
    rcases k with n | n
    · simpa using contDiffAt_snd.pow n
    · simp only [zpow_negSucc]
      exact (contDiffAt_snd.pow (n + 1)).inv (pow_ne_zero _ h0)
  exact ContMDiffAt.comp (g := fun c : ℂ × ℂ => c.1 * c.2 ^ k) p h1.contMDiffAt
    (hu.prodMk_space hs)

/-- **A holomorphic function times a power of a holomorphic frame** of a line bundle is a smooth and
holomorphic section of this power.  Here the exponent is any integer. -/
theorem contMDiffAt_linear_mul_zpow (θ : Π p : P, TangentSpace 𝓘(ℝ, F) p →L[ℝ] ℝ)
    (hπ : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ π p) (hφ : IsHolomorphicFunctionAt 𝓘(ℝ, E) J φ (π p))
    (hs : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ s p) (h0 : s p ≠ 0)
    (hlin : IsComplexLinearOver (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p) (J (π p))
      (covDeriv 𝓘(ℝ, F) θ 1 s p))
    (hw : w =ᶠ[𝓝 p] fun q => φ (π q) * s q ^ k) :
    ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ w p ∧
      IsComplexLinearOver (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p) (J (π p)) fun v =>
        rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) w p v + (k * θ p v : ℝ) * Complex.I * w p := by
  have hφπ := hφ.1.comp p hπ
  have hd : HasDerivAt (fun c : ℂ => c ^ k) (k * s p ^ (k - 1)) (s p) :=
    hasDerivAt_zpow k (s p) (Or.inl h0)
  have h1 := (hφ.1.mdifferentiableAt (by simp)).hasMFDerivAt.comp p
    (hπ.mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 := h1.mul ((hd.hasFDerivAt.restrictScalars ℝ).hasMFDerivAt.comp p
    (hs.mdifferentiableAt (by simp)).hasMFDerivAt)
  have h3 (v : F) : rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) w p v =
      φ (π p) * (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s p v * (k * s p ^ (k - 1))) +
        s p ^ k * dComplex 𝓘(ℝ, E) φ (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) :=
    congrArg (fun L : F →L[ℝ] ℂ => L v) (hw.mfderiv_eq.trans h2.mfderiv)
  refine ⟨(contMDiffAt_mul_zpow hφπ hs h0).congr_of_eventuallyEq hw, fun v v' hv => ?_⟩
  have h4 : ∀ v, rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) w p v + (k * θ p v : ℝ) * Complex.I * w p =
      k * φ (π p) * s p ^ (k - 1) * covDeriv 𝓘(ℝ, F) θ 1 s p v +
        s p ^ k * dComplex 𝓘(ℝ, E) φ (π p) (rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, E) π p v) := fun v => by
    have h5 : covDeriv 𝓘(ℝ, F) θ 1 s p v =
      rawDeriv 𝓘(ℝ, F) 𝓘(ℝ, ℂ) s p v + ((1 : ℕ) * θ p v : ℝ) * Complex.I * s p := rfl
    rw [h3, h5, hw.self_of_nhds, zpow_sub_one₀ h0]
    push_cast
    field_simp
    ring
  beta_reduce
  rw [h4, h4, hv, hφ.2, hlin v v' hv]
  ring

end FurtherTheory.Faithful

namespace QuantumRep.SUn.QuantumModuli

variable {g n : ℕ} {d : ZMod n} (Q : QuantumModuli g n d) (h : SurfaceGroupExtension g →* SL(2, ℝ))
  (hh : IsTeichmullerPoint h) {ι : Type*}

/-- The line bundle `E` on the moduli space is **holomorphic** for the complex structure of `h`: its
changes of frames, which are continuous, are holomorphic on the irreducible locus. -/
def IsHolomorphicLine (E : VectorBundleCore ℂ (SpecialUnitaryModuli g n d) ℂ ι) : Prop :=
  letI := Q.charted
  ∀ i j (m : irreducibleModuli g n d), m.1 ∈ E.baseSet i ∩ E.baseSet j →
    IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh)
      (fun m' : irreducibleModuli g n d => E.coordChange i j m'.1 1) m

/-- The function `w` on the circle bundle is a **holomorphic frame** over `S` of the power of the
prequantum line bundle with the exponent `k`, an integer. -/
structure IsPowerFrame (k : ℤ) (S : Set (SpecialUnitaryModuli g n d)) (w : Q.Total → ℂ) : Prop where
  continuousOn : ContinuousOn w (Q.proj ⁻¹' S)
  ne_zero : ∀ p, Q.proj p ∈ S → w p ≠ 0
  rotate : ∀ (c : Circle) (p), Q.proj p ∈ S → w (c • p) * (c : ℂ) ^ k = w p
  contMDiffAt : ∀ p : Q.CircleBundle, Q.proj p.1 ∈ S →
    ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Q.CircleBundle => w q.1) p
  linear : ∀ p : Q.CircleBundle, Q.proj p.1 ∈ S →
    IsComplexLinearOver (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p)) fun v =>
      (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : Q.CircleBundle => w q.1) p v) : ℂ) +
        (k * Q.θ p v : ℝ) * Complex.I * w p.1

variable {Q h hh} {k : ℤ} {w : Q.Total → ℂ} {m : ℕ}

/-- **Products of a holomorphic function and a power of a holomorphic section** without zeros of the
prequantum line bundle satisfy the conditions on frames of this power. -/
theorem contMDiffAt_linear_of_zpow {p : Q.CircleBundle} {φ : irreducibleModuli g n d → ℂ}
    {s : Q.CircleBundle → ℂ}
    (hφ : letI := Q.charted
      IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh) φ (Q.projIrr p))
    (hs : ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ s p) (h0 : s p ≠ 0)
    (hlin : Q.IsHolomorphicAt h hh 1 s p)
    (hw : ∀ᶠ q : Q.CircleBundle in 𝓝 p, w q.1 = φ (Q.projIrr q) * s q ^ k) :
    ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Q.CircleBundle => w q.1) p ∧
      IsComplexLinearOver (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p)) fun v =>
        (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : Q.CircleBundle => w q.1) p v) : ℂ) +
          (k * Q.θ p v : ℝ) * Complex.I * w p.1 := by
  let := Q.charted
  exact contMDiffAt_linear_mul_zpow Q.θ
    ((isCircleConnection Q.toPrequantumModuli).contMDiff_proj p) hφ hs h0 hlin hw

/-- **Frames of the powers of the positive line bundle** are frames of the powers of the prequantum
line bundle. -/
theorem isPowerFrame_of_isUnitAt (hirr : irreducibleModuli g n d = Set.univ)
    {L : letI := Q.charted
      PositiveLine (moduliDim g n) m (irreducibleModuli g n d) (IrrTotal Q)}
    (hL : IsPrequantumLine Q h hh L) {S : Set (SpecialUnitaryModuli g n d)}
    (hw : letI := Q.charted
      ∀ x : irreducibleModuli g n d, x.1 ∈ S →
        L.IsUnitAt x fun p : IrrTotal Q => w p.1 / L.frame x p ^ k) :
    Q.IsPowerFrame h hh k S w := by
  let := Q.charted
  have := Q.isManifold
  have hC := isCircleConnection Q.toPrequantumModuli
  have hproj : L.proj = Q.projIrr := PositiveLine.IsLineOf.proj_eq hL
  have key (p : Q.CircleBundle) (hp : Q.proj p.1 ∈ S) : w p.1 ≠ 0 ∧
      (∀ τ, w (Circle.exp τ • p.1) * Circle.exp τ ^ k = w p.1) ∧
      ContMDiffAt (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) ∞ (fun q : Q.CircleBundle => w q.1) p ∧
      IsComplexLinearOver (Q.dproj p) (Q.complexStructure h hh (Q.projIrr p)) fun v =>
        (id (mfderiv (𝓡 (moduliDim g n + 1)) 𝓘(ℝ, ℂ) (fun q : Q.CircleBundle => w q.1) p v) : ℂ) +
          (k * Q.θ p v : ℝ) * Complex.I * w p.1 := by
    obtain ⟨⟨G, hG, hGw⟩, h0⟩ := hw (Q.projIrr p) hp
    have hx := L.mem_source (Q.projIrr p)
    have hf := PositiveLine.IsLineOf.frame hL (Q.projIrr p)
    have hwf (q : IrrTotal Q) (hq : Q.projIrr q ∈ (L.chart (Q.projIrr p)).source)
        (hGq : w q.1 / L.frame (Q.projIrr p) q ^ k = G (L.chart (Q.projIrr p) (Q.projIrr q))) :
        w q.1 = G (L.chart (Q.projIrr p) (Q.projIrr q)) * L.frame (Q.projIrr p) q ^ k := by
      rw [← hGq, div_mul_cancel₀ _ (zpow_ne_zero k (hf.ne_zero q hq))]
    have hφ : IsHolomorphicFunctionAt (𝓡 (moduliDim g n)) (Q.complexStructure h hh)
        (fun y => G (L.chart (Q.projIrr p) y)) (Q.projIrr p) := by
      obtain ⟨U, hU, hUo, hmU⟩ := eventually_nhds_iff.1 hG
      exact .comp (StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn hUo
        (fun c hc => (hU c hc).differentiableWithinAt) _ hmU)
        ((PositiveLine.IsLineOf.chart hL _).holomorphic _ hx)
    refine ⟨(div_ne_zero_iff.1 (h0 p (by rw [hproj]))).1, fun τ => ?_,
      contMDiffAt_linear_of_zpow hφ (hf.contMDiffAt p hx) (hf.ne_zero p hx) (hf.linear p hx) ?_⟩
    · have h1 : Q.projIrr (rotation Q.toPrequantumModuli τ p) = Q.projIrr p :=
        ((hC.proj_eq_iff _ _).2 ⟨τ, rfl⟩).symm
      have h2 := hwf p hx (hGw.self_of_nhds p (by rw [hproj]))
      have h3 := hwf (rotation Q.toPrequantumModuli τ p) (by rwa [h1])
        (by rw [h1]; exact hGw.self_of_nhds _ (by rw [hproj, h1]))
      rw [h2, ← hf.rotation τ p hx, mul_zpow, ← mul_assoc, Circle.coe_exp]
      rw [h1] at h3
      exact congrArg (· * _) h3
    · have h1 := hC.contMDiff_proj.continuous.continuousAt (x := p)
      filter_upwards [h1.eventually hGw, h1.eventually ((L.chart _).open_source.mem_nhds hx)]
        with q h2 h3 using hwf q h3 (h2 q (congrFun hproj q))
  refine ⟨fun p hp => ?_, fun p hp => (key ⟨p, hirr ▸ trivial⟩ hp).1, fun c p hp => ?_,
    fun p hp => (key p hp).2.2.1, fun p hp => (key p hp).2.2.2⟩
  · have h1 := (key ⟨p, hirr ▸ trivial⟩ hp).2.2.1.continuousAt
    exact (ContinuousAt.comp (f := fun q : Q.Total => (⟨q, hirr ▸ trivial⟩ : Q.CircleBundle)) h1
      (continuous_id.subtype_mk _).continuousAt).continuousWithinAt
  · obtain ⟨τ, rfl⟩ := Circle.exp_surjective c
    exact (key ⟨p, hirr ▸ trivial⟩ hp).2.1 τ

end QuantumRep.SUn.QuantumModuli
