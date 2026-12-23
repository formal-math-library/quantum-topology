/-
Forms pulled back by a collar from their boundary values.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Propagator.Representatives
import Canon.Lemmas.Manifold.BoundaryKernel.Periods
import Canon.Lemmas.Manifold.CompactCutoff
import Canon.Lemmas.Manifold.Propagator.FormsOn
import Canon.Lemmas.Manifold.SubmanifoldRetraction
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.SpaceDifference.PairSum
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.GluingData

/-!
# Primitives constant along a collar

A retraction of a neighbourhood of the boundary onto the boundary factors through the boundary,
so a pull-back by it depends only on the values on the boundary.  A relative form has one which
near the boundary is this pull-back and which has the same values on the boundary, as have its
derivatives.

## Main results

* `QuantisationTheory.BVBFV.eventually_pullback_collar_eq`
* `QuantisationTheory.BVBFV.exists_collarPrimitive`
-/

open Set Filter Function
open scoped Manifold ContDiff Topology
open Manifold Manifold.BoundaryKernel BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {c : P.M → P.M} {U : Set P.M} (hU : IsOpen U)
  (hbU : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ U)
  (hc : ∀ x ∈ U, ContMDiffAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ c x)
  (hcb : ∀ x ∈ U, (𝓡∂ (n + 1)).IsBoundaryPoint (c x))
  (hfix : ∀ y, (𝓡∂ (n + 1)).IsBoundaryPoint y → c y = y)

include hU hbU hc hcb in
/-- The retraction factors through the boundary. -/
theorem exists_boundaryFactor [Nonempty P.N] : ∃ (π : P.M → P.N) (O : Set P.M),
    IsOpen O ∧ O ⊆ U ∧ (∀ z, P.incl z ∈ O) ∧ (∀ x ∈ O, ContMDiffAt (𝓡∂ (n + 1)) (𝓡 n) ∞ π x) ∧
      ∀ x ∈ O, P.incl (π x) = c x := by
  obtain ⟨V, p, hV, heV, hp, hpe⟩ := Manifold.exists_retraction_of_injective_immersion
    P.smooth_incl (injective_incl P) P.isBoundary.2.2.2.1
  have hcV : ∀ x ∈ U, c x ∈ range P.incl := fun x hx => by
    rw [P.isBoundary.2.2.1]
    exact hcb x hx
  refine ⟨p ∘ c, U, hU, Subset.rfl, fun z => hbU _ (isBoundaryPoint_incl P z),
    fun x hx => ?_, fun x hx => ?_⟩
  · exact (hp.contMDiffAt (hV.mem_nhds (heV (hcV x hx)))).comp x (hc x hx)
  · obtain ⟨w, hw⟩ := hcV x hx
    rw [comp_apply, ← hw, hpe]

include hbU hc hfix in
/-- The retraction does nothing to the values on the boundary. -/
theorem pullback_incl_pullback_collar {q : ℕ}
    (α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ) (z : P.N) :
    pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c α) z =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl α z := by
  have hz := hbU _ (isBoundaryPoint_incl P z)
  rw [← pullback_comp_apply ((hc _ hz).mdifferentiableAt (by simp))
    (P.smooth_incl.mdifferentiableAt (by simp)) α]
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [pullback_apply, pullback_apply,
    show c ∘ P.incl = P.incl from funext fun w => hfix _ (isBoundaryPoint_incl P w)]

include hU hbU hc hcb hfix in
/-- **A pull-back by the retraction depends only on the values on the boundary.** -/
theorem eventually_pullback_collar_eq {q : ℕ}
    {α β : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ} {t : Set P.N} (ht : IsOpen t)
    (h : ∀ w ∈ t, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl α w =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl β w) {z : P.N} (hz : z ∈ t) :
    ∀ᶠ y in 𝓝 (P.incl z), pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c α y =
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c β y := by
  have : Nonempty P.N := ⟨z⟩
  obtain ⟨π, O, hO, hOU, hbO, hπ, hπc⟩ := exists_boundaryFactor hU hbU hc hcb
  have hπz : π (P.incl z) = z :=
    injective_incl P ((hπc _ (hbO z)).trans (hfix _ (isBoundaryPoint_incl P z)))
  have h1 : ∀ᶠ y in 𝓝 (P.incl z), π y ∈ t :=
    (hπ _ (hbO z)).continuousAt.preimage_mem_nhds (ht.mem_nhds (hπz.symm ▸ hz))
  filter_upwards [h1, eventually_eventually_nhds.2 (hO.mem_nhds (hbO z))] with y hy hyO
  have hev : c =ᶠ[𝓝 y] P.incl ∘ π := hyO.mono fun x hx => (hπc x hx).symm
  have hcong : ∀ θ : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ,
      pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c θ y =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (P.incl ∘ π) θ y := fun θ => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [pullback_apply, pullback_apply, hev.mfderiv_eq]
    exact congrArg (fun x : P.M => (show EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin q]→L[ℝ] ℝ from θ x)
      fun i => mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (P.incl ∘ π) y (v i)) hev.self_of_nhds
  have hd : MDifferentiableAt (𝓡∂ (n + 1)) (𝓡 n) π y :=
    (hπ y hyO.self_of_nhds).mdifferentiableAt (by simp)
  rw [hcong, hcong, pullback_comp_apply (P.smooth_incl.mdifferentiableAt (by simp)) hd α,
    pullback_comp_apply (P.smooth_incl.mdifferentiableAt (by simp)) hd β]
  exact congrArg (fun f : EuclideanSpace ℝ (Fin n) [⋀^Fin q]→L[ℝ] ℝ =>
    f.compContinuousLinearMap (mfderiv (𝓡∂ (n + 1)) (𝓡 n) π y)) (h _ hy)

include hU hbU hc hfix in
/-- **A relative form has one pulled back by the retraction near the boundary with the same
values there, and so have its derivatives in every reading of the degree.** -/
theorem exists_collarPrimitive {s : Set P.N} {k : ℕ}
    (a : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s k) :
    ∃ a' : relativeForms (𝓡∂ (n + 1)) P.M (𝓡 n) P.incl s k,
      (∀ z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a'.1 z =
        pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a.1 z) ∧
      ∀ q z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
            (degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) a'.1)) z =
          pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl
            (degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) a.1)) z ∧
        ∀ᶠ y in 𝓝 (P.incl z), degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) a'.1) y =
          pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c
            (degreeCast q (Manifold.extDeriv (𝓡∂ (n + 1)) a.1)) y := by
  obtain ⟨ρ, hρ, -, hρU, hρ1, -⟩ := exists_contMDiff_eq_one_nhdsSet (𝓡∂ (n + 1))
    (isCompact_range P.smooth_incl.continuous) hU
    (range_subset_iff.2 fun z => hbU _ (isBoundaryPoint_incl P z))
  have hρ1' : ∀ z, ∀ᶠ y in 𝓝 (P.incl z), ρ y = 1 := fun z =>
    eventually_nhdsSet_iff_forall.1 hρ1 _ (mem_range_self z)
  set α : (x : P.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ := fun y =>
    a.1 y + ρ y • (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c a.1 - a.1) y with hα
  have has : IsSmoothForm (𝓡∂ (n + 1)) a.1 := a.2.1
  have hpc : IsSmoothFormOn (𝓡∂ (n + 1)) U (pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c a.1) :=
    (has.isSmoothFormOn univ).pullback hU hc (mapsTo_univ _ _)
  have hαs : IsSmoothForm (𝓡∂ (n + 1)) α := IsSmoothFormOn.isSmoothForm
    ((has.isSmoothFormOn univ).add (IsSmoothFormOn.fun_smul (W := univ) (U := U)
      ((hpc.sub (has.isSmoothFormOn U)).mono inter_subset_right) hρ hρU))
  have hev : ∀ z, ∀ᶠ y in 𝓝 (P.incl z),
      α y = pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c a.1 y := fun z => by
    filter_upwards [hρ1' z] with y hy
    simp [hα, hy]
  have hval : ∀ z, pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl α z =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl a.1 z := fun z => by
    rw [← pullback_incl_pullback_collar hbU hc hfix a.1 z]
    exact congrArg (fun f : EuclideanSpace ℝ (Fin (n + 1)) [⋀^Fin k]→L[ℝ] ℝ =>
      f.compContinuousLinearMap (mfderiv (𝓡 n) (𝓡∂ (n + 1)) P.incl z)) (hev z).self_of_nhds
  have hdval : pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (Manifold.extDeriv (𝓡∂ (n + 1)) α) =
      pullback (𝓡 n) (𝓡∂ (n + 1)) P.incl (Manifold.extDeriv (𝓡∂ (n + 1)) a.1) := by
    rw [← extDeriv_pullback hαs P.smooth_incl, ← extDeriv_pullback has P.smooth_incl,
      funext hval]
  refine ⟨⟨α, hαs, fun z hz => (hval z).trans (a.2.2 z hz)⟩, hval, fun q z => ⟨?_, ?_⟩⟩
  · by_cases h : k + 1 = q
    · subst h
      simp only [degreeCast_self]
      exact congrFun hdval z
    · simp only [degreeCast_of_ne h]
  · have hderiv : ∀ᶠ y in 𝓝 (P.incl z), Manifold.extDeriv (𝓡∂ (n + 1)) α y =
        pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) c (Manifold.extDeriv (𝓡∂ (n + 1)) a.1) y := by
      filter_upwards [eventually_eventually_nhds.2 (hev z),
        hU.mem_nhds (hbU _ (isBoundaryPoint_incl P z))] with y hy hyU
      rw [extDeriv_congr_of_eventuallyEq hy]
      exact extDeriv_pullback_apply (eventually_of_mem (hU.mem_nhds hyU) hc)
        (has.differentiableWithinAt (c y))
    by_cases h : k + 1 = q
    · subst h
      simpa only [degreeCast_self] using hderiv
    · refine Eventually.of_forall fun y => ?_
      rw [degreeCast_of_ne h, degreeCast_of_ne h, pullback_zero]

end QuantisationTheory.BVBFV

end
