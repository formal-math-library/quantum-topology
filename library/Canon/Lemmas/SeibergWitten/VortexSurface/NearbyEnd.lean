/-
The limits of small variations of paths of pairs.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.ErrorSum
import Canon.Lemmas.SeibergWitten.VortexSurface.FlowLine
import Canon.Lemmas.SeibergWitten.VortexSurface.NearbyLine
import Canon.Lemmas.SeibergWitten.VortexSurface.UniformRules

/-!
# The ends of small variations

A path of pairs on a closed three-manifold is constant for large times. A variation of it that is
small at all times tends to a pair on the manifold. Then this pair is a small variation of the end
of the path.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearbyEnd`
-/

open Filter Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

/-- **The ends of small variations** are small variations of the ends. -/
theorem exists_isNearbyEnd {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
    [BorelSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {τ ρ s S : ℝ}
    (hs : s ∈ ({-1, 1} : Set ℝ)) {A φ : ℝ → Y → ℍ[ℝ]} {V : ℝ → Y → SpinorPair}
    {x : MonopoleFloer.Field Y}
    (hA : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => A p.1 p.2)
    (hφ : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ fun p : ℝ × Y => φ p.1 p.2)
    (hend : ∀ t, S ≤ t → A (s * t) = A (s * S) ∧ φ (s * t) = φ (s * S)) (hx : IsSmoothField x)
    (h1 : HasEnd e (fun y => imQ (x.1 y)) fun t y => A (s * t) y - 2 * star (V (s * t) y).fst)
    (h2 : HasEnd e x.2 fun t y => φ (s * t) y + (V (s * t) y).snd)
    (hV : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, SpinorPair) ∞ fun p : ℝ × Y => V p.1 p.2)
    (hVn : ∀ t y, ‖V t y‖ ≤ ρ ^ (1 / 2 + τ)) (hVm : ∀ t, windowMean e V t ≤ ρ ^ (τ - 1)) :
    ∃ V', IsNearbyEnd e τ ρ (A (s * S)) (φ (s * S)) V' x := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have := isFiniteMeasure_frameVolume he
  have hsl {f : ℝ → Y → ℍ[ℝ]} (hf : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞
      fun p : ℝ × Y => f p.1 p.2) (t : ℝ) : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (f t) :=
    hf.comp (contMDiff_const.prodMk contMDiff_id)
  have hxA : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => imQ (x.1 y) := imQCLM.contMDiff.comp hx.1
  have ht {σ : ℝ → Y → ℍ[ℝ]} {f : Y → ℍ[ℝ]} (h : HasEnd e f σ)
      (hσ : ∀ t, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (σ t)) (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f) (y : Y) :
      Tendsto (fun t => σ t y) atTop (𝓝 (f y)) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    filter_upwards [h.tendsSmoothly he hσ hf [] ε hε] with t ht
    rw [dist_eq_norm]
    exact ht y
  have h1 := ht h1 (fun t => hsl (f := fun t y => A t y - 2 * star (V t y).fst)
    (contMDiff_sub_two_mul_star_fst hA hV) (s * t)) hxA
  have h2 := ht h2 (fun t => hsl (f := fun t y => φ t y + (V t y).snd)
    (contMDiff_add_snd hφ hV) (s * t)) hx.2
  obtain ⟨V', hV'⟩ : ∃ V' : Y → SpinorPair, V' = fun y => WithLp.toLp 2
      ((1 / 2 : ℝ) • star (A (s * S) y - imQ (x.1 y)), x.2 y - φ (s * S) y) := ⟨_, rfl⟩
  have h2s (a : ℍ[ℝ]) : (1 / 2 : ℝ) • star (2 * star a) = a := by
    rw [two_mul, star_add, star_star, ← two_smul ℝ, smul_smul]
    norm_num
  have hlim (y : Y) : Tendsto (fun t => V (s * t) y) atTop (𝓝 (V' y)) := by
    have h3 := ((((tendsto_const_nhds (x := A (s * S) y)).sub (h1 y)).star).const_smul
      (1 / 2 : ℝ)).prodMk_nhds ((h2 y).sub_const (φ (s * S) y))
    rw [hV']
    refine (((WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.continuous.tendsto _).comp
      h3).congr' ?_
    filter_upwards [eventually_ge_atTop S] with t ht
    refine congrArg (WithLp.toLp 2) (a₂ := (V (s * t) y).ofLp) (Prod.ext ?_ ?_)
    · dsimp only
      rw [(hend t ht).1, sub_sub_cancel, h2s]
      rfl
    · dsimp only
      rw [(hend t ht).2, add_sub_cancel_left]
      rfl
  refine ⟨V', ?_, fun y => ?_, fun y => ?_, fun y => ?_, ?_⟩
  · have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y =>
        (1 / 2 : ℝ) • star (A (s * S) y - imQ (x.1 y)) :=
      (contDiff_const_smul (1 / 2 : ℝ)).comp_contMDiff
        (contMDiff_star_quaternion ((hsl hA (s * S)).sub hxA))
    rw [hV']
    exact (WithLp.prodContinuousLinearEquiv 2 ℝ ℍ[ℝ] ℍ[ℝ]).symm.contDiff.comp_contMDiff
      (h3.prodMk_space (hx.2.sub (hsl hφ _)))
  · have h3 : (V' y).fst = (1 / 2 : ℝ) • star (A (s * S) y - imQ (x.1 y)) := by rw [hV']; rfl
    rw [h3, Quaternion.star_smul, star_star, mul_smul_comm, two_mul, ← two_smul ℝ, smul_smul]
    norm_num
  · have h3 : (V' y).snd = x.2 y - φ (s * S) y := by rw [hV']; rfl
    rw [h3, add_sub_cancel]
  · exact le_of_tendsto (hlim y).norm (.of_forall fun t => hVn _ y)
  · have h3 : Tendsto (fun t : ℝ => windowMean e (fun r y => V (s * t + r) y) 0) atTop
        (𝓝 (windowMean e (fun _ => V') 0)) := by
      refine (Real.continuous_sqrt.tendsto _).comp ?_
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => (ρ ^ (1 / 2 + τ)) ^ 2)
        (.of_forall fun t => ?_) (.of_forall fun t => .of_forall fun p => ?_) ?_
        (.of_forall fun p => ?_)
      · exact ((hV.continuous.comp (by fun_prop :
          Continuous fun p : ℝ × Y => (s * t + p.1, p.2))).norm.pow 2).aestronglyMeasurable
      · rw [Real.norm_of_nonneg (by positivity)]
        exact pow_le_pow_left₀ (norm_nonneg _) (hVn _ _) 2
      · exact integrableOn_const (by simp [Measure.prod_prod])
      · have h4 := (hlim p.2).comp (tendsto_atTop_add_const_right atTop (s * p.1) tendsto_id)
        refine (Tendsto.congr (fun t => ?_) h4).norm.pow 2
        simp only [Function.comp_apply, id_eq]
        rw [mul_add, ← mul_assoc, hs2, one_mul]
    refine le_of_tendsto h3 (.of_forall fun t => ?_)
    rw [windowMean_comp_add he (s * t) V]
    exact hVm _

end SeibergWitten.VortexSurface
