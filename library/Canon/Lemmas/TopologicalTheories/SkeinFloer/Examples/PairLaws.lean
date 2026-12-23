/-
Data which are no pairs of Lagrangians.
-/
import Canon.TopologicalTheories.SkeinFloer.LagrangianPair
import Canon.Lemmas.TopologicalTheories.SkeinFloer.LineModel
import Mathlib.Analysis.Calculus.Deriv.Prod

/-!
# Data which violate one law of a pair of Lagrangians

In the plane a form with a jump at the origin is not holomorphic and a volume form with a jump is
not continuous; a point is no manifold of positive dimension.

## Main results

* `FarTopology.SkeinFloer.not_isSymplecticAt_jump`: holomorphy.
* `FarTopology.SkeinFloer.subsingleton_of_isParametrisation_singleton`: a parametrisation stays
  in the set.
* `FarTopology.SkeinFloer.not_continuousOn_jumpVolume`: continuity of the volume form.
-/

open Filter Topology Set

noncomputable section

namespace FarTopology.SkeinFloer

open LineModel

/-- A point is parametrised by the space of dimension zero only. -/
theorem subsingleton_of_isParametrisation_singleton {V E : Type} [NormedAddCommGroup V]
    [NormedSpace ℂ V] [NormedAddCommGroup E] [NormedSpace ℂ E] {x : V} {χ : E → V}
    (h : IsParametrisation {x} x χ) : Subsingleton E := by
  obtain ⟨-, -, hinj, hmem, -⟩ := h
  refine ⟨fun a b => hinj ?_⟩
  rw [Filter.EventuallyEq.fderiv_eq (f := fun _ : E => x) hmem, fderiv_fun_const]
  rfl

open scoped Classical in
/-- The weight `2` at the origin of the plane and `1` elsewhere. -/
def jumpWeight (z : ℂ × ℂ) : ℂ :=
  if z = 0 then 2 else 1

/-- **A two-form with a jump is not holomorphic.** -/
theorem not_isSymplecticAt_jump :
    ¬ IsSymplecticAt 1 univ (fun z => jumpWeight z • symplecticForm) 0 := by
  rintro ⟨χ, ⟨han, hx, hinj, -, -⟩, hcoef, -, hnd⟩
  set u : (Fin 1 → ℂ) × (Fin 1 → ℂ) := (fun _ => 1, 0) with hu
  obtain ⟨v, hv⟩ : ∃ v,
      pullbackCoeff (fun z => jumpWeight z • symplecticForm) χ u v 0 ≠ 0 := by
    by_contra h
    push Not at h
    exact one_ne_zero (congrFun (congrArg Prod.fst (hnd u h)) 0)
  let s : (Fin 1 → ℂ) × (Fin 1 → ℂ) → ℂ := fun z =>
    symplecticForm (fderiv ℂ χ z u) (fderiv ℂ χ z v)
  have hd : ∀ a, ContinuousAt (fun z => fderiv ℂ χ z a) 0 := fun a =>
    han.fderiv.continuousAt.clm_apply continuousAt_const
  have hs : ContinuousAt s 0 := by
    simpa [s, Pi.sub_def, Pi.mul_def, Function.comp_def] using
      ((continuous_snd.continuousAt.comp (hd u)).mul (continuous_fst.continuousAt.comp (hd v))).sub
      ((continuous_snd.continuousAt.comp (hd v)).mul (continuous_fst.continuousAt.comp (hd u)))
  have hne : fderiv ℂ χ 0 u ≠ 0 := fun h => by
    have h1 := hinj (h.trans (map_zero _).symm)
    exact one_ne_zero (congrFun (congrArg Prod.fst h1) 0)
  have hline : HasDerivAt (fun t : ℂ => χ (t • u)) (fderiv ℂ χ 0 u) 0 := by
    refine HasFDerivAt.comp_hasDerivAt (0 : ℂ) ?_ (by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const u)
    rw [zero_smul]
    exact han.differentiableAt.hasFDerivAt
  have hlim : Tendsto (fun t : ℂ => t • u) (𝓝[≠] 0) (𝓝 0) :=
    ((continuous_id.smul continuous_const).tendsto' 0 0 (zero_smul ℂ u)).mono_left
      nhdsWithin_le_nhds
  have h1 : Tendsto (fun t : ℂ => s (t • u)) (𝓝[≠] 0) (𝓝 (s 0)) := hs.tendsto.comp hlim
  have h2 : Tendsto (fun t : ℂ => s (t • u)) (𝓝[≠] 0) (𝓝 (2 * s 0)) := by
    have h : Tendsto (fun t : ℂ =>
        pullbackCoeff (fun z => jumpWeight z • symplecticForm) χ u v (t • u)) (𝓝[≠] 0)
        (𝓝 (2 * s 0)) := by
      have h0 := ((hcoef u v).continuousAt.tendsto.comp hlim)
      simpa [pullbackCoeff, jumpWeight, s, hx, Function.comp_def] using h0
    refine h.congr' ?_
    filter_upwards [hline.eventually_ne (c := 0) hne] with t ht
    simp [pullbackCoeff, jumpWeight, s, ht]
  have h3 := tendsto_nhds_unique h1 h2
  refine hv ?_
  have hs0 : s 0 = 0 := by linear_combination -h3
  simpa [pullbackCoeff, jumpWeight, s, hx] using hs0

/-- **A volume form with a jump is not continuous** on the zero section. -/
theorem not_continuousOn_jumpVolume :
    ¬ ContinuousOn (fun p : (ℂ × ℂ) × (Fin 1 → ℂ × ℂ) => (jumpWeight p.1 • coordForm) p.2)
      ({z : ℂ × ℂ | z.2 = 0} ×ˢ univ) := by
  intro h
  let p : ℂ → (ℂ × ℂ) × (Fin 1 → ℂ × ℂ) := fun t => ((t, 0), fun _ => (1, 0))
  have hc : Continuous fun t => (jumpWeight (p t).1 • coordForm) (p t).2 :=
    h.comp_continuous (f := p) (by fun_prop) fun t => ⟨rfl, trivial⟩
  have h1 : Tendsto (fun t => (jumpWeight (p t).1 • coordForm) (p t).2) (𝓝[≠] (0 : ℂ)) (𝓝 2) :=
    (hc.tendsto' 0 2 (by simp [p, jumpWeight, Prod.mk_eq_zero])).mono_left nhdsWithin_le_nhds
  have h2 : Tendsto (fun t => (jumpWeight (p t).1 • coordForm) (p t).2) (𝓝[≠] (0 : ℂ)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp [p, jumpWeight, Prod.mk_eq_zero, show t ≠ 0 from ht]
  exact absurd (tendsto_nhds_unique h1 h2) (by norm_num)

end FarTopology.SkeinFloer

end
