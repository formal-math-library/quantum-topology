/-
Flat framings of the curves with ends after the marked points of a surface.
-/
import Canon.Lemmas.MixedLemmas.Skein.LevelSkein
import Canon.Lemmas.MixedLemmas.Skein.SectionFraming

/-!
# Flat framings of curves with ends after the marked points

A smooth relative multicurve of an oriented surface with its end points at the centres of the framed
points after the marked points (`MixedLemmas.Skein.levelEnds`), laid on the middle level of the
thickened surface `F × [0, 1]`, has a flat framing: a framed link on the middle level of which it is
the core.

## Main results

* `MixedLemmas.Skein.exists_flat_isRelFramingOf`: the flat framings.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein Skein.RelFibred

noncomputable section

namespace MixedLemmas.Skein

universe u

/-- The shift of the half-plane along its boundary is differentiable and preserves the
orientation. -/
theorem preservesAt_shiftChart_symm (c : ℝ) (z : EuclideanHalfSpace 2) :
    MDifferentiableAt (𝓡∂ 2) (𝓡∂ 2) (shiftChart c).symm z ∧
      (-HalfPlaneBand.halfPlaneOrientation).PreservesAt (-HalfPlaneBand.halfPlaneOrientation)
        (shiftChart c).symm z := by
  have hc : Continuous (shiftChart c).symm :=
    continuousOn_univ.1 ((shiftChart c).continuousOn_symm.mono fun _ _ => mem_univ _)
  have hg : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) => v + -!₂[0, c])
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) ((𝓡∂ 2) z) :=
    (hasFDerivAt_id _).add_const _
  have h := Manifold.mfderiv_modelSpace_of_eqOn (I := 𝓡∂ 2) hc.continuousAt
      hg.differentiableAt <| by
    rintro _ ⟨x, rfl⟩
    rw [(𝓡∂ 2).left_inv]
    ext i
    fin_cases i
    · show (1 : ℝ)⁻¹ * x.1 0 = x.1 0 + -0
      ring
    · show (1 : ℝ)⁻¹ * (x.1 1 + -c) = x.1 1 + -c
      ring
  exact ⟨h.1, Manifold.Orientation.preservesAt_of_det_mfderiv_pos rfl rfl (h.2.trans hg.fderiv)
    (by simp)⟩

variable {F : Type u} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {r k : ℕ} {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}
  {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

/-- The charts about the framed points after the marked points reverse the orientation. -/
theorem IsEndCharts.preservesAt_levelChart (hκ : IsEndCharts o B κ) (β : Fin k → Fin r) (i : Fin k)
    {x : F} (hx : x ∈ (levelChart κ β i).source) :
    o.PreservesAt (-HalfPlaneBand.halfPlaneOrientation) (levelChart κ β i) x := by
  have h1 : x ∈ (κ (β i)).source := hx.1.1
  have h2 := preservesAt_shiftChart_symm (Real.exp (i + 1)) (κ (β i) x)
  have h3 := Manifold.Orientation.PreservesAt.comp h2.2 (hκ.preservesAt (β i) x h1) h2.1
    (((hκ.isSmoothChart (β i)).1.contMDiffAt
      ((κ (β i)).open_source.mem_nhds h1)).mdifferentiableAt (by simp))
  exact h3

/-- **Flat framings on the middle level.**  Every smooth relative multicurve with its ends at the
centres of the framed points after the marked points, laid on the middle level, is the core of a
framed link on the middle level with these framed points. -/
theorem exists_flat_isRelFramingOf [T2Space F] (hκ : IsEndCharts o B κ) {β : Fin k → Fin r}
    {C : Set F} (hC : Surface.IsSmoothRelMulticurve (levelPoints κ β) C) :
    ∃ K : Set (F × unitInterval),
      Directed.IsRelFramingOf ((𝓡∂ 2).prod (𝓡∂ 1)) univ (levelEnds κ β) K
      ((fun x => (x, unitInterval.half)) '' C) ∧ K ⊆ univ ×ˢ {unitInterval.half} := by
  obtain ⟨K, hK, hKC⟩ := exists_isRelFramingOf_section isIBundleWithZeroSection_fst
    (hκ.isStandardEnds β) (fun i _ hx => hκ.preservesAt_levelChart β i hx) hC
  refine ⟨K, hKC, fun q hq => ?_⟩
  obtain ⟨x, rfl⟩ := hK hq
  exact ⟨mem_univ x, rfl⟩

end MixedLemmas.Skein
