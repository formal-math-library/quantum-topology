/-
Orbits of fields tangent to a compact submanifold.
-/
import Canon.Lemmas.Manifold.FieldExtension
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# Orbits of fields tangent to a submanifold

A smooth retraction onto a submanifold carries a tangent field to a field on the submanifold, whose
orbits are orbits of the field.  So an orbit of a field tangent to a compact submanifold lies in it
as soon as it meets it.  The velocity of a curve in a submanifold is carried to itself by the
retraction and the inclusion, hence tangent.

## Main results

* `Manifold.IsEmbeddedSubmanifold.mem_range_mfderiv`: the velocity of a curve in a submanifold is
  tangent to it.
* `Manifold.IsEmbeddedSubmanifold.mem_range_of_isMIntegralCurve`: the orbits of a tangent field stay
  in the submanifold.
-/

open Set Topology Filter
open scoped ContDiff

noncomputable section

namespace Manifold.IsEmbeddedSubmanifold

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {M : Type*} [TopologicalSpace M] [ChartedSpace F M] [IsManifold 𝓘(ℝ, F) ∞ M] {i : M → X}
  {v : (x : X) → TangentSpace 𝓘(ℝ, E) x} {γ : ℝ → X} {t : ℝ}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A smooth embedding is an embedded submanifold. -/
theorem _root_.Manifold.IsSmoothEmbedding.isEmbeddedSubmanifold
    (hi : IsSmoothEmbedding 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ i) : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i :=
  ⟨hi.isEmbedding, hi.isImmersion.contMDiff, hi.isImmersion.injective_mfderiv (by simp)⟩

/-- The velocity of a curve in a submanifold is tangent to it. -/
theorem mem_range_mfderiv (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i) {u : E}
    (hγ : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, E) γ t ((1 : ℝ →L[ℝ] ℝ).smulRight u))
    (hr : ∀ᶠ s in 𝓝 t, γ s ∈ range i) {m : M} (hm : γ t = i m) :
    u ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m) := by
  obtain ⟨U, r, hU, hmU, hrU, hri⟩ := hi.exists_localRetraction m
  have hrm : HasMFDerivAt 𝓘(ℝ, E) 𝓘(ℝ, F) r (γ t) (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r (γ t)) :=
    ((hrU.contMDiffAt (hU.mem_nhds (hm ▸ hmU))).mdifferentiableAt (by simp)).hasMFDerivAt
  have him : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, E) i (r (γ t)) (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i (r (γ t))) :=
    (hi.contMDiff.mdifferentiableAt (by simp)).hasMFDerivAt
  have hev : γ =ᶠ[𝓝 t] i ∘ r ∘ γ := by
    filter_upwards [hr, hγ.continuousAt.preimage_mem_nhds (hU.mem_nhds (hm ▸ hmU))]
      with s ⟨m', hm'⟩ hs
    rw [mem_preimage, ← hm'] at hs
    simp only [Function.comp_apply, ← hm', hri m' hs]
  have h := DFunLike.congr_fun
    (hasMFDerivAt_unique hγ ((him.comp t (hrm.comp t hγ)).congr_of_eventuallyEq hev)) (1 : ℝ)
  change (1 : ℝ) • u = mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i (r (γ t))
    (mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r (γ t) ((1 : ℝ) • u)) at h
  rw [one_smul, hm, hri m hmU] at h
  exact ⟨_, h.symm⟩

/-- An orbit of a smooth field tangent to a compact submanifold stays in it once it meets it. -/
theorem mem_range_of_isMIntegralCurve [CompactSpace M] [T2Space X]
    (hi : IsEmbeddedSubmanifold 𝓘(ℝ, F) 𝓘(ℝ, E) i)
    (hv : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, E).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle 𝓘(ℝ, E) X))
    (htan : ∀ m, v (i m) ∈ range (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m))
    (hγ : IsMIntegralCurve γ v) (h : γ t ∈ range i) (s : ℝ) : γ s ∈ range i := by
  have hc : Continuous γ := continuous_iff_continuousAt.2 fun u => (hγ u).continuousAt
  suffices ho : IsOpen {u | γ u ∈ range i} by
    have hcl : IsClosed {u | γ u ∈ range i} :=
      (isCompact_range hi.contMDiff.continuous).isClosed.preimage hc
    exact (IsClopen.eq_univ ⟨hcl, ho⟩ ⟨t, h⟩ ▸ mem_univ s : s ∈ {u | γ u ∈ range i})
  refine isOpen_iff_mem_nhds.2 fun u ⟨m, hm⟩ => ?_
  obtain ⟨U, r, hU, hmU, hrU, hri⟩ := hi.exists_localRetraction m
  have hrd : ∀ x ∈ U, MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) r x := fun x hx =>
    (hrU.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp)
  let w : (m' : M) → TangentSpace 𝓘(ℝ, F) m' := fun m' =>
    mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r (i m') (v (i m'))
  have hiw : ∀ m', i m' ∈ U → mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i m' (w m') = v (i m') := fun m' hm' => by
    obtain ⟨a, ha⟩ := htan m'
    have hd : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, E) i m' := hi.contMDiff.mdifferentiableAt (by simp)
    have h1 : HasMFDerivAt 𝓘(ℝ, F) 𝓘(ℝ, F) (r ∘ i) m' (.id ℝ F) :=
      (hasMFDerivAt_id m').congr_of_eventuallyEq <| by
        filter_upwards [hd.continuousAt.preimage_mem_nhds (hU.mem_nhds hm')] with z hz
        exact hri z hz
    have h2 := DFunLike.congr_fun
      (hasMFDerivAt_unique h1 ((hrd _ hm').hasMFDerivAt.comp m' hd.hasMFDerivAt)) a
    have h3 : w m' = a := by
      change mfderiv 𝓘(ℝ, E) 𝓘(ℝ, F) r (i m') (v (i m')) = a
      rw [← ha]
      exact h2.symm
    rw [h3, ha]
  have hw : ContMDiffAt 𝓘(ℝ, F) 𝓘(ℝ, F).tangent 1
      (fun m' => (⟨m', w m'⟩ : TangentBundle 𝓘(ℝ, F) M)) m := by
    have h1 := (hrU.contMDiffOn_tangentMapWithin (m := 1)
      (WithTop.coe_le_coe.2 (le_top (a := (1 + 1 : ℕ∞)))) hU.uniqueMDiffOn).contMDiffAt
      (x := (⟨i m, v (i m)⟩ : TangentBundle 𝓘(ℝ, E) X))
      ((hU.preimage (FiberBundle.continuous_proj E _)).mem_nhds hmU)
    refine (h1.comp m ((hv.comp hi.contMDiff).contMDiffAt.of_le (by simp))).congr_of_eventuallyEq ?_
    filter_upwards [hi.contMDiff.continuous.continuousAt.preimage_mem_nhds (hU.mem_nhds hmU)]
      with m' hm'
    refine Bundle.TotalSpace.ext (hri m' hm').symm (heq_of_eq ?_)
    change w m' = mfderivWithin 𝓘(ℝ, E) 𝓘(ℝ, F) r U (i m') (v (i m'))
    rw [mfderivWithin_of_isOpen hU hm']
  obtain ⟨c, hcm, hcw⟩ := exists_isMIntegralCurveAt_of_contMDiffAt_boundaryless u hw
  have hic : IsMIntegralCurveAt (i ∘ c) v u := by
    have hcu : ContinuousAt c u := hcw.hasMFDerivAt.continuousAt
    have hmem : ∀ᶠ s in 𝓝 u, i (c s) ∈ U :=
      (hi.contMDiff.continuous.continuousAt.comp hcu).preimage_mem_nhds
        (hU.mem_nhds (by simpa [hcm] using hmU))
    filter_upwards [hcw, hmem] with s hs hsU
    have h1 := (hi.contMDiff.mdifferentiableAt (x := c s) (by simp)).hasMFDerivAt.comp s hs
    refine h1.congr_mfderiv ?_
    refine ContinuousLinearMap.ext_ring ?_
    change mfderiv 𝓘(ℝ, F) 𝓘(ℝ, E) i (c s) ((1 : ℝ) • w (c s)) = (1 : ℝ) • v (i (c s))
    rw [one_smul, one_smul, hiw _ hsU]
  have heq := isMIntegralCurveAt_eventuallyEq_of_contMDiffAt_boundaryless
    ((hv.of_le (by simp)).contMDiffAt) (hγ.isMIntegralCurveAt u) hic (by simp [hcm, hm])
  filter_upwards [heq] with s hs
  exact ⟨c s, hs.symm⟩

end Manifold.IsEmbeddedSubmanifold
