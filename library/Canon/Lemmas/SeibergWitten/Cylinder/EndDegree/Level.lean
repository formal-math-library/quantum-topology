/-
The level of a field against a combination of angular forms is a combination of degrees.
-/
import Canon.Lemmas.InstantonFloer.Closed.HolonomyFrameBounds
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal

/-!
# The level in terms of the degrees

For maps `θ j` to the circle and real numbers `p j` the level of a field horizontal outside a
compact set, the pairing of the area form of its direction with `∑ p j dθ j / 2π`, is `4 π` times
the same combination of its degrees with the maps.

## Main results

* `SeibergWitten.Cylinder.frameCurl_sum_angularForm`: the combination is closed.
* `SeibergWitten.Cylinder.integral_areaComponent_mul_sum_angularForm`: the identity.
-/

open scoped Manifold ContDiff
open Set Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [SigmaCompactSpace M] [BoundarylessManifold I M] [MeasurableSpace M] [BorelSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}

omit [MeasurableSpace M] [BorelSpace M] in
/-- The combination is closed. -/
theorem frameCurl_sum_angularForm {ι : Type*} [Fintype ι]
    (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {θ : ι → M → ℂ}
    (hθ : ∀ j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (θ j)) (hθ1 : ∀ j x, ‖θ j x‖ = 1) (p : ι → ℝ)
    (k : Fin 3) (x : M) :
    frameCurl he (fun i y => ∑ j, p j * angularForm I (θ j) y fun _ => e i y) k x = 0 := by
  have hd : ∀ i l,
      frameDeriv e i (fun y => ∑ j, p j * angularForm I (θ j) y fun _ => e l y) x = ∑ j, p j *
      frameDeriv e i
        (fun y => angularForm I (θ j) y (fun _ => e l y)) x := fun i l => by
    have hj := fun j => contMDiff_angularForm_frame he (hθ j) l
    refine (frameDeriv_sum (e := e) Finset.univ i (fun j _ => contMDiff_const.mul (hj j))
      x).trans (Finset.sum_congr rfl fun j _ => ?_)
    exact
      frameDeriv_clm_apply e i (ContinuousLinearMap.mul ℝ ℝ (p j))
      ((hj j).mdifferentiableAt (by simp))
  have h0 := fun j => frameCurl_angularForm he (hθ j)
    (hθ1 j) k x
  simp only [frameCurl] at h0 ⊢
  rw [hd, hd]
  refine Eq.trans ?_ (Finset.sum_eq_zero (s := Finset.univ) fun j _ =>
    mul_eq_zero_of_right (p j) (h0 j))
  simp only [Fin.sum_univ_three, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- **The level is `4 π` times the degrees.** -/
theorem integral_areaComponent_mul_sum_angularForm {ι : Type*} [Fintype ι]
    (o : Manifold.Orientation I M) (he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    {θ : ι → M → ℂ} (hθ : ∀ j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (θ j)) (p : ι → ℝ)
    {u : (x : M) → TangentSpace I x}
    (hu : ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle I M))) (hu0 : ∀ x, u x ≠ 0)
    {K : Set M} (hK : IsCompact K) (hu2 : ∀ x ∉ K, direction he u x 2 = 0) :
    ∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x *
        (∑ j, p j * angularForm I (θ j) x fun _ => e k x) ∂frameVolume e =
      4 * Real.pi * ∑ j, p j * IsTuraevClass.degree o he (θ j) u := by
  have hn := contMDiff_direction he u hu hu0
  simp only [degree_eq_integral_of_horizontal o he ho he (hθ _) hu hu0 hK hu2]
  rw [Finset.mul_sum]
  calc _ = ∫ x, ∑ j, p j * ∑ k : Fin 3, angularForm I (θ j) x (fun _ => e k x) *
        areaComponent e (direction he u) (k + 1) (k + 2) x ∂frameVolume e := by
        congr 1
        funext x
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
    _ = _ := by
        rw [integral_finsetSum _ fun j _ => (integrable_sum_mul_areaComponent he
          (fun l => contMDiff_angularForm_frame he (hθ j) l) hn hK hu2).const_mul _]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [integral_const_mul]
        field_simp

end SeibergWitten.Cylinder

end
