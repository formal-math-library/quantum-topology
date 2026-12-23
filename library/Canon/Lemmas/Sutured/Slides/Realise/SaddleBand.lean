/-
A band across the circle in which the ascending disc of a saddle meets the middle level.
-/
import Canon.Lemmas.Sutured.DiagramOfField.Circle
import Canon.Lemmas.Sutured.DiagramOfField.SlabCoordinates
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The band of a saddle

Let the points of the middle level that descend to a saddle form a compact non-empty set.  Then
every point of a small circle of the expanding plane of the saddle flows up to the level, even if
there are other zeros in between, and so do the points near that circle.  They sweep out a band
of the level about the set, in which the orbits that pass close by the saddle cross the level.

## Main definitions

* `Sutured.saddlePoint k σ u`: the point over `u` in the plane at the coordinate `σ`.
* `Sutured.bandHit Φ g Θ k ρ`: the crossing points of the band.
* `Sutured.IsSaddleBand Φ g Θ k ρ η`: radius and width of a band.

## Main results

* `Sutured.IsSaddleChart.exists_isSaddleBand`: bands exist.
* `Sutured.IsSaddleChart.eventually_hit`: close to the saddle the orbits cross in the band.
* `Sutured.IsSaddleChart.exists_leftInverse_bandHit`: the band is immersed.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function Metric

noncomputable section

namespace Sutured

/-- The point of space over the point `u` of the plane at the coordinate `σ`. -/
def saddlePoint (k : Fin 3) (σ : ℝ) (u : ℂ) : EuclideanSpace ℝ (Fin 3) :=
  σ • EuclideanSpace.single k 1 + planeInclusion k u

/-- The coordinate of the point. -/
theorem saddlePoint_apply_self (k : Fin 3) (σ : ℝ) (u : ℂ) : saddlePoint k σ u k = σ := by
  simp [saddlePoint, planeInclusion_apply_self]

/-- The projection of the point to the plane. -/
theorem planeProjection_saddlePoint (k : Fin 3) (σ : ℝ) (u : ℂ) :
    planeProjection k (saddlePoint k σ u) = u := by
  have h : planeProjection k (EuclideanSpace.single k 1) = 0 := by
    fin_cases k <;> simp [planeProjection, Fin.succAbove]
  rw [saddlePoint, map_add, map_smul, planeProjection_planeInclusion, h, smul_zero, zero_add]

/-- Coordinate and projection determine a point. -/
theorem saddlePoint_eq (k : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    saddlePoint k (x k) (planeProjection k x) = x := by
  refine PiLp.ext fun i => ?_
  fin_cases k <;> fin_cases i <;>
    simp [saddlePoint, planeInclusion, planeProjection, Fin.succAbove]

/-- The linear flow on such a point. -/
theorem saddleFlow_saddlePoint (k : Fin 3) (t σ : ℝ) (u : ℂ) :
    saddleFlow k t (saddlePoint k σ u) =
      saddlePoint k (Real.exp (-t) * σ) (Real.exp t • u) := by
  refine PiLp.ext fun i => ?_
  rcases eq_or_ne i k with rfl | hi
  · simp [saddleFlow_apply, saddlePoint_apply_self, saddleSign]
  · simp [saddleFlow_apply, saddlePoint, saddleSign, hi, map_smul, -Complex.real_smul]

/-- The size of such a point. -/
theorem norm_saddlePoint_le (k : Fin 3) (σ : ℝ) (u : ℂ) : ‖saddlePoint k σ u‖ ≤ |σ| + ‖u‖ :=
  (norm_add_le _ _).trans_eq (by simp [norm_smul, norm_planeInclusion])

/-- The point depends smoothly on coordinate and projection. -/
theorem contDiff_saddlePoint (k : Fin 3) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun q : ℝ × ℂ => saddlePoint k q.1 q.2 :=
  (contDiff_fst.smul contDiff_const).add ((planeInclusion k).contDiff.comp contDiff_snd)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Where the orbit through the point of the band at `(z, σ)` crosses the middle level. -/
def bandHit (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (g : M → ℝ)
    (Θ : ℝ → M → M) (k : Fin 3) (ρ : ℝ) (q : Circle × ℝ) : M :=
  levelPoint g Θ 0 (Φ.symm (saddlePoint k q.2 (ρ • (q.1 : ℂ))))

/-- A radius and a width for which the band about the small circle lies in the chart below the
middle level, reaches the level along different orbits and has its two caps below the saddle. -/
structure IsSaddleBand (Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))) (g : M → ℝ)
    (Θ : ℝ → M → M) (k : Fin 3) (ρ η : ℝ) : Prop where
  /-- The width is positive. -/
  pos : 0 < η
  /-- The band is narrower than the circle is wide. -/
  le : η ≤ ρ
  /-- The box lies in the chart. -/
  mem_target : ∀ σ (u : ℂ), |σ| ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ → saddlePoint k σ u ∈ Φ.target
  /-- The box lies below the level. -/
  height_neg : ∀ σ (u : ℂ), |σ| ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ → g (Φ.symm (saddlePoint k σ u)) < 0
  /-- The caps lie below the saddle. -/
  height_lt : ∀ σ (u : ℂ), |σ| = ρ → ‖u‖ ≤ η → g (Φ.symm (saddlePoint k σ u)) < g (Φ.symm 0)
  /-- The band flows up to the level. -/
  exists_time : ∀ (z : Circle) σ, |σ| ≤ η →
    ∃ t, g (Θ t (Φ.symm (saddlePoint k σ (ρ • (z : ℂ))))) = 0
  /-- It does so along different orbits. -/
  injOn : InjOn (bandHit Φ g Θ k ρ) (univ ×ˢ Icc (-η) η)

omit [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] in
/-- The radius is positive. -/
theorem IsSaddleBand.radius_pos {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))}
    {g : M → ℝ} {Θ : ℝ → M → M} {k : Fin 3} {ρ η : ℝ} (H : IsSaddleBand Φ g Θ k ρ η) : 0 < ρ :=
  H.pos.trans_le H.le

namespace IsSaddleChart

variable {v : ∀ q : M, TangentSpace (𝓡∂ 3) q} {g : M → ℝ} {Θ : ℝ → M → M} {p : M} {k : Fin 3}
  {Φ : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3))} (hΦ : IsSaddleChart v p k Φ)
  (h : IsHeightFlow v g Θ) {ρ η σ t : ℝ} {u : ℂ}

include hΦ

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The field does not vanish at the other points of the box. -/
theorem field_saddlePoint_ne_zero (hm : saddlePoint k σ u ∈ Φ.target)
    (hne : σ ≠ 0 ∨ u ≠ 0) : v (Φ.symm (saddlePoint k σ u)) ≠ 0 := by
  refine hΦ.field_ne_zero (Φ.map_target hm) ?_
  rw [Φ.right_inv hm]
  intro h0
  rcases hne with hne | hne
  · exact hne (by rw [← saddlePoint_apply_self k σ u, h0]; rfl)
  · exact hne (by rw [← planeProjection_saddlePoint k σ u, h0, map_zero])

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The saddle of a band lies below the level. -/
theorem height_neg_of_band (H : IsSaddleBand Φ g Θ k ρ η) : g p < 0 := by
  have h1 := H.height_neg 0 0 (by simpa using H.radius_pos.le) (by simpa using H.radius_pos.le)
  rwa [show saddlePoint k 0 0 = 0 by simp [saddlePoint], hΦ.symm_zero] at h1

include h

variable [T2Space M]

/-- An orbit in the box follows the linear flow. -/
theorem flow_symm_saddlePoint {R : ℝ}
    (hbox : ∀ σ (u : ℂ), |σ| ≤ R → ‖u‖ ≤ R → saddlePoint k σ u ∈ Φ.target)
    (h1 : |σ| ≤ R) (h2 : ‖u‖ ≤ R) (h3 : Real.exp (-t) * |σ| ≤ R) (h4 : Real.exp t * ‖u‖ ≤ R) :
    Θ t (Φ.symm (saddlePoint k σ u)) =
      Φ.symm (saddlePoint k (Real.exp (-t) * σ) (Real.exp t • u)) := by
  rw [← saddleFlow_saddlePoint]
  refine hΦ.flow_symm h fun s hs => ?_
  rw [saddleFlow_saddlePoint]
  refine hbox _ _ ?_ ?_
  · rw [abs_mul, Real.abs_exp]
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact (mul_le_of_le_one_left (abs_nonneg σ)
        (Real.exp_le_one_iff.2 (neg_nonpos.2 hs.1))).trans h1
    · rw [uIcc_of_ge ht] at hs
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg hs.1))
        (abs_nonneg σ)).trans h3
  · rw [norm_smul, Real.norm_eq_abs, Real.abs_exp]
    rcases le_total 0 t with ht | ht
    · rw [uIcc_of_le ht] at hs
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 hs.2) (norm_nonneg u)).trans h4
    · rw [uIcc_of_ge ht] at hs
      exact (mul_le_of_le_one_left (norm_nonneg u) (Real.exp_le_one_iff.2 hs.2)).trans h2

/-- The field vanishes at the centre. -/
theorem field_centre : v p = 0 := by
  by_contra hne
  have h0 : ∀ s, saddleFlow k s (0 : EuclideanSpace ℝ (Fin 3)) = 0 := fun s =>
    PiLp.ext fun i => by simp [saddleFlow_apply]
  have h1 := hΦ.flow_symm h (x := 0) (t := 1) fun s _ => by
    rw [h0]; exact hΦ.zero_mem_target
  rw [h0, hΦ.symm_zero] at h1
  exact (h.strictMono_height hne one_pos).ne (by simp only [h.map_zero, h1])

/-- The orbits of the plane come from the saddle. -/
theorem tendsto_atBot_plane {R : ℝ}
    (hbox : ∀ σ (u : ℂ), |σ| ≤ R → ‖u‖ ≤ R → saddlePoint k σ u ∈ Φ.target) (hu : ‖u‖ ≤ R) :
    Tendsto (fun t => Θ t (Φ.symm (saddlePoint k 0 u))) atBot (𝓝 p) := by
  have h1 : Tendsto (fun t : ℝ => Φ.symm (saddlePoint k 0 (Real.exp t • u))) atBot (𝓝 p) := by
    rw [← hΦ.symm_zero]
    refine (Φ.continuousAt_symm hΦ.zero_mem_target).tendsto.comp ?_
    simpa [saddlePoint, comp_def, -Complex.real_smul] using
      ((planeInclusion k).continuous.tendsto _).comp (Real.tendsto_exp_atBot.smul_const u)
  refine h1.congr' ?_
  filter_upwards [eventually_le_atBot (0 : ℝ)] with t ht
  have hR := (norm_nonneg u).trans hu
  rw [hΦ.flow_symm_saddlePoint h hbox (by simpa using hR) hu (by simpa using hR)
    ((mul_le_of_le_one_left (norm_nonneg u) (Real.exp_le_one_iff.2 ht)).trans hu), mul_zero]

/-- The orbits of the axis run into the saddle, below its height. -/
theorem tendsto_atTop_axis {R : ℝ}
    (hbox : ∀ σ (u : ℂ), |σ| ≤ R → ‖u‖ ≤ R → saddlePoint k σ u ∈ Φ.target) (hσ : |σ| ≤ R) :
    Tendsto (fun t => Θ t (Φ.symm (saddlePoint k σ 0))) atTop (𝓝 p) ∧
      ∀ t, g (Θ t (Φ.symm (saddlePoint k σ 0))) ≤ g p := by
  have hR := (abs_nonneg σ).trans hσ
  have h1 : Tendsto (fun t : ℝ => Φ.symm (saddlePoint k (Real.exp (-t) * σ) 0)) atTop (𝓝 p) := by
    rw [← hΦ.symm_zero]
    refine (Φ.continuousAt_symm hΦ.zero_mem_target).tendsto.comp ?_
    simpa [saddlePoint] using ((Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const σ
      ).smul_const (EuclideanSpace.single k (1 : ℝ))
  have h2 : Tendsto (fun t => Θ t (Φ.symm (saddlePoint k σ 0))) atTop (𝓝 p) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    rw [hΦ.flow_symm_saddlePoint h hbox hσ (by simpa using hR)
      ((mul_le_of_le_one_left (abs_nonneg σ) (Real.exp_le_one_iff.2 (neg_nonpos.2 ht))).trans hσ)
      (by simpa using hR), smul_zero]
  exact ⟨h2, fun t =>
    (h.monotone_height _).ge_of_tendsto ((h.contMDiff_height.continuous.tendsto p).comp h2) t⟩

/-- An orbit that comes from the saddle to the middle level passes the small circle. -/
theorem exists_flow_eq_circle (hρ : 0 < ρ)
    (hbox : ∀ σ (u : ℂ), |σ| ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ → saddlePoint k σ u ∈ Φ.target) {q : M}
    (hp : g p < 0) (hq : g q = 0) (hlim : Tendsto (fun t => Θ t q) atBot (𝓝 p)) :
    ∃ (z : Circle) (t : ℝ), Θ t q = Φ.symm (saddlePoint k 0 (ρ • (z : ℂ))) := by
  have hev : ∀ᶠ t in atBot, Θ t q ∈ Φ.source ∧ ‖Φ (Θ t q)‖ < ρ :=
    (hlim.eventually (Φ.open_source.mem_nhds hΦ.mem)).and
      ((hΦ.apply_eq_zero ▸ (Φ.continuousAt hΦ.mem).tendsto.comp hlim :
        Tendsto (fun t => Φ (Θ t q)) atBot (𝓝 0)).norm.eventually
          (eventually_lt_nhds (by simpa using hρ)))
  obtain ⟨T, hT⟩ := eventually_atBot.1 hev
  set x := Φ (Θ T q)
  set w := planeProjection k x
  have hxk : x k = 0 :=
    hΦ.apply_eq_zero_of_backward h (fun t ht => (hT t ht).1) fun t ht => (hT t ht).2.le
  have hx : Φ.symm (saddlePoint k 0 w) = Θ T q := by
    rw [← hxk, saddlePoint_eq, Φ.left_inv (hT T le_rfl).1]
  have hw : ‖w‖ < ρ := by
    have h1 : planeInclusion k w = x := planeInclusion_planeProjection hxk
    rw [← norm_planeInclusion k w, h1]
    exact (hT T le_rfl).2
  have hw0 : w ≠ 0 := fun h0 => by
    have h1 : Θ T q = p := by rw [← hx, h0]; simp [saddlePoint, hΦ.symm_zero]
    have h2 := congrArg (Θ (-T)) h1
    rw [h.flow_neg_flow, h.flow_of_eq_zero (hΦ.field_centre h)] at h2
    rw [← h2, hq] at hp
    exact lt_irrefl _ hp
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  refine ⟨⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)⟩,
    Real.log (ρ / ‖w‖) + T, ?_⟩
  have he : Real.exp (Real.log (ρ / ‖w‖)) = ρ / ‖w‖ := Real.exp_log (div_pos hρ hwp)
  rw [h.map_add, ← hx, hΦ.flow_symm_saddlePoint h hbox (by simpa using hρ.le)
    (by linarith) (by simpa using hρ.le)
    (by rw [he, div_mul_cancel₀ _ hwp.ne']; linarith), mul_zero, he]
  show Φ.symm (saddlePoint k 0 ((ρ / ‖w‖) • w)) =
    Φ.symm (saddlePoint k 0 (ρ • (‖w‖⁻¹ • w)))
  rw [smul_smul, div_eq_mul_inv]

variable [CompactSpace M]

/-- Near a point of the band that reaches the level a smooth map of the manifold reads the band
back from the crossing points. -/
theorem exists_leftInverse_bandHit (hρ : 0 < ρ)
    (hbox : ∀ σ (u : ℂ), |σ| ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ → saddlePoint k σ u ∈ Φ.target)
    {q₀ : Circle × ℝ} (hσ : |q₀.2| < 2 * ρ)
    (hex : ∃ t, g (Θ t (Φ.symm (saddlePoint k q₀.2 (ρ • (q₀.1 : ℂ))))) = 0) :
    ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (bandHit Φ g Θ k ρ) q₀ ∧
      ∃ R : M → ℂ × ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) ∞ R (bandHit Φ g Θ k ρ q₀) ∧
        ∀ᶠ q in 𝓝 q₀, R (bandHit Φ g Θ k ρ q) = ((q.1 : ℂ), q.2) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  set Y : Circle × ℝ → M := fun q => Φ.symm (saddlePoint k q.2 (ρ • (q.1 : ℂ))) with hY
  have hn : ∀ z : Circle, ‖ρ • (z : ℂ)‖ = ρ := fun z => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  have hρ2 : ρ ≤ 2 * ρ := by linarith
  have hm : saddlePoint k q₀.2 (ρ • (q₀.1 : ℂ)) ∈ Φ.target :=
    hbox _ _ hσ.le ((hn _).trans_le hρ2)
  have hYi : Y q₀ ∈ (𝓡∂ 3).interior M := hΦ.subset_interior (Φ.map_target hm)
  have hYv : v (Y q₀) ≠ 0 := hΦ.field_saddlePoint_ne_zero hm
    (Or.inr (smul_ne_zero hρ.ne' (Circle.coe_ne_zero _)))
  have hYs : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ Y q₀ :=
    (hΦ.smooth_symm.contMDiffAt (Φ.open_target.mem_nhds hm)).comp q₀
      (f := fun q : Circle × ℝ => saddlePoint k q.2 (ρ • (q.1 : ℂ)))
      ((contDiff_saddlePoint k).contMDiff.contMDiffAt.comp q₀
        (f := fun q : Circle × ℝ => (q.2, ρ • (q.1 : ℂ)))
        (contMDiffAt_snd.prodMk_space ((contDiff_const_smul ρ).contMDiff.contMDiffAt.comp q₀
          (contMDiff_coe_sphere.contMDiffAt.comp q₀ contMDiffAt_fst))))
  refine ⟨(h.contMDiffAt_flow_levelTime hYi hYv hex).comp q₀ hYs, ?_⟩
  set τ₀ := levelTime g Θ 0 (Y q₀)
  set ξ : M → EuclideanSpace ℝ (Fin 3) := fun y => Φ (Θ (-τ₀) y)
  set R : M → ℂ × ℝ := fun y => (‖planeProjection k (ξ y)‖⁻¹ • planeProjection k (ξ y),
    ξ y k * ‖planeProjection k (ξ y)‖ / ρ)
  have hback : Θ (-τ₀) (bandHit Φ g Θ k ρ q₀) = Y q₀ := h.flow_neg_flow _ _
  refine ⟨R, ?_, ?_⟩
  · have hξ : ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ ξ (bandHit Φ g Θ k ρ q₀) :=
      (hΦ.smooth.contMDiffAt (hback.symm ▸ Φ.open_source.mem_nhds (Φ.map_target hm))).comp _
        (h.contMDiffAt_time _ ((h.mem_interior_iff _ _).2 hYi))
    have hne : planeProjection k (ξ (bandHit Φ g Θ k ρ q₀)) ≠ 0 := by
      simp only [ξ, hback, hY, Φ.right_inv hm, planeProjection_saddlePoint]
      exact smul_ne_zero hρ.ne' (Circle.coe_ne_zero _)
    refine ContMDiffAt.comp (g := fun x : EuclideanSpace ℝ (Fin 3) =>
      (‖planeProjection k x‖⁻¹ • planeProjection k x, x k * ‖planeProjection k x‖ / ρ))
      (bandHit Φ g Θ k ρ q₀) (ContDiffAt.contMDiffAt ?_) hξ
    have hp : ContDiffAt ℝ ∞ (fun x => planeProjection k x) (ξ (bandHit Φ g Θ k ρ q₀)) :=
      (planeProjection k).contDiff.contDiffAt
    have hnorm := hp.norm ℝ hne
    exact ((hnorm.inv (norm_ne_zero_iff.2 hne)).smul hp).prodMk
      (((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff.contDiffAt.mul
        hnorm).div_const ρ)
  · have hδ : ContinuousAt (fun q => -τ₀ + levelTime g Θ 0 (Y q)) q₀ :=
      continuousAt_const.add ((h.continuousAt_levelTime hYv hex).comp hYs.continuousAt)
    have hsmall : ∀ᶠ q in 𝓝 q₀, |q.2| < 2 * ρ ∧
        Real.exp (-(-τ₀ + levelTime g Θ 0 (Y q))) * |q.2| < 2 * ρ ∧
        Real.exp (-τ₀ + levelTime g Θ 0 (Y q)) * ρ < 2 * ρ := by
      have hc : ContinuousAt (fun q : Circle × ℝ => |q.2|) q₀ :=
        (continuous_abs.comp continuous_snd).continuousAt
      refine (hc.eventually (eventually_lt_nhds hσ)).and
        (((hδ.neg.rexp.mul hc).eventually (eventually_lt_nhds ?_)).and
          ((hδ.rexp.mul continuousAt_const).eventually (eventually_lt_nhds ?_)))
      · simpa [τ₀] using hσ
      · simp [τ₀]; linarith
    filter_upwards [hsmall] with q ⟨hq1, hq2, hq3⟩
    set δ := -τ₀ + levelTime g Θ 0 (Y q)
    have hq : Θ (-τ₀) (bandHit Φ g Θ k ρ q) =
        Φ.symm (saddlePoint k (Real.exp (-δ) * q.2) (Real.exp δ • (ρ • (q.1 : ℂ)))) := by
      rw [show Θ (-τ₀) (bandHit Φ g Θ k ρ q) = Θ δ (Y q) from (h.map_add _ _ _).symm]
      exact hΦ.flow_symm_saddlePoint h hbox hq1.le ((hn _).trans_le hρ2) hq2.le
        (by rw [hn]; exact hq3.le)
    have hξ : ξ (bandHit Φ g Θ k ρ q) =
        saddlePoint k (Real.exp (-δ) * q.2) (Real.exp δ • (ρ • (q.1 : ℂ))) := by
      show Φ (Θ (-τ₀) _) = _
      rw [hq, Φ.right_inv (hbox _ _ ?_ ?_)]
      · rw [abs_mul, Real.abs_exp]; exact hq2.le
      · rw [norm_smul, hn, Real.norm_eq_abs, Real.abs_exp]; exact hq3.le
    have hrn : ‖Real.exp δ • (ρ • (q.1 : ℂ))‖ = Real.exp δ * ρ := by
      rw [norm_smul, hn, Real.norm_eq_abs, Real.abs_exp]
    simp only [R, hξ, planeProjection_saddlePoint, saddlePoint_apply_self, hrn]
    refine Prod.ext ?_ ?_
    · rw [smul_smul, smul_smul]
      convert one_smul ℝ (q.1 : ℂ) using 2
      field_simp
    · field_simp
      rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]

/-- **A band exists.**  If the points of the middle level that come from a saddle below it form a
compact non-empty set, the saddle has bands in every neighbourhood. -/
theorem exists_isSaddleBand (hp : g p < 0) {K : Set M} (hK : IsCompact K) (hKne : K.Nonempty)
    (hKeq : K = {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧
      Tendsto (fun t => Θ t q) atBot (𝓝 p)}) {U : Set M} (hU : U ∈ 𝓝 p) :
    ∃ ρ η, IsSaddleBand Φ g Θ k ρ η ∧
      ∀ σ (u : ℂ), |σ| ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ → Φ.symm (saddlePoint k σ u) ∈ U := by
  have hgc := h.contMDiff_height.continuous
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (Φ.open_target.mem_nhds hΦ.zero_mem_target)
    ((Φ.continuousAt_symm hΦ.zero_mem_target).preimage_mem_nhds (hΦ.symm_zero.symm ▸
      inter_mem hU (hgc.continuousAt.preimage_mem_nhds (Iio_mem_nhds hp)))))
  set ρ := ε / 6
  have hρ : 0 < ρ := by positivity
  have hall : ∀ σ (u : ℂ), |σ| ≤ 2 * ρ → ‖u‖ ≤ 2 * ρ → saddlePoint k σ u ∈
      Φ.target ∩ Φ.symm ⁻¹' (U ∩ g ⁻¹' Iio 0) := fun σ u h1 h2 => hball <|
    mem_ball_zero_iff.2 ((norm_saddlePoint_le k σ u).trans_lt
      (by linarith [show ρ = ε / 6 from rfl]))
  have hbox := fun σ u h1 h2 => (hall σ u h1 h2).1
  have hn : ∀ z : Circle, ‖ρ • (z : ℂ)‖ = ρ := fun z => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hρ]
  set Y : Circle × ℝ → M := fun q => Φ.symm (saddlePoint k q.2 (ρ • (q.1 : ℂ))) with hY
  have hYc : ∀ q : Circle × ℝ, |q.2| ≤ 2 * ρ → ContinuousAt Y q := fun q hq =>
    (Φ.continuousAt_symm (hbox _ _ hq (by rw [hn]; linarith))).comp
      (f := fun q : Circle × ℝ => saddlePoint k q.2 (ρ • (q.1 : ℂ)))
      ((contDiff_saddlePoint k (n := 1)).continuous.comp
        (continuous_snd.prodMk ((continuous_const_smul ρ).comp
          (continuous_subtype_val.comp continuous_fst)))).continuousAt
  have hYv : ∀ q : Circle × ℝ, |q.2| ≤ 2 * ρ → v (Y q) ≠ 0 := fun q hq =>
    hΦ.field_saddlePoint_ne_zero (hbox _ _ hq (by rw [hn]; linarith))
      (Or.inr (smul_ne_zero hρ.ne' (Circle.coe_ne_zero _)))
  have h02 : |(0 : ℝ)| ≤ 2 * ρ := by simpa using hρ.le
  set S : Circle → M := fun z => Y (z, 0)
  have hSc : Continuous S := continuous_iff_continuousAt.2 fun z =>
    (hYc (z, 0) h02).comp (f := fun z : Circle => (z, (0 : ℝ)))
      (continuous_id.prodMk continuous_const).continuousAt
  have hSlim : ∀ z, Tendsto (fun t => Θ t (S z)) atBot (𝓝 p) := fun z =>
    hΦ.tendsto_atBot_plane h hbox (by rw [hn]; linarith)
  have hSp : ∀ z, g p < g (S z) := fun z => by
    have h1 : g (Θ (-1) (S z)) < g (Θ 0 (S z)) :=
      h.strictMono_height (hYv (z, 0) h02) (by norm_num)
    rw [h.map_zero] at h1
    exact ((h.monotone_height (S z)).le_of_tendsto
      ((hgc.tendsto p).comp (hSlim z)) (-1)).trans_lt h1
  obtain ⟨z₁, -, hz₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty
    (hgc.comp hSc).continuousOn
  -- a time after which every orbit from the level is below the small circle
  obtain ⟨n, hn'⟩ : ∃ n : ℕ, ∀ q ∈ K, g (Θ (-(n : ℝ)) q) < g (S z₁) := by
    obtain ⟨n, hn'⟩ := hK.elim_directed_cover (fun n : ℕ => {q | g (Θ (-(n : ℝ)) q) < g (S z₁)})
      (fun n => isOpen_lt (hgc.comp (h.continuous_time _)) continuous_const)
      (fun q hq => by
        rw [hKeq] at hq
        obtain ⟨T, hT⟩ := eventually_atBot.1 (((hgc.tendsto p).comp hq.2.2).eventually
          (eventually_lt_nhds (hSp z₁)))
        obtain ⟨n, hn'⟩ := exists_nat_ge (-T)
        exact mem_iUnion.2 ⟨n, hT _ (by linarith)⟩)
      (directed_of_isDirected_le fun a b hab q hq => lt_of_le_of_lt
        (h.monotone_height q (neg_le_neg (Nat.cast_le.2 hab))) hq)
    exact ⟨n, hn'⟩
  set A := {z | ∃ t, g (Θ t (S z)) = 0}
  have hSK : ∀ z ∈ A, levelPoint g Θ 0 (S z) ∈ K := fun z hz => by
    rw [hKeq]
    refine ⟨h.levelPoint_mem_interior (hΦ.subset_interior (Φ.map_target (hbox _ _ h02
      (by rw [hn]; linarith)))), IsHeightFlow.height_levelPoint hz, ?_⟩
    simpa [levelPoint, comp_def, h.map_add] using (hSlim z).comp
      (tendsto_atBot_add_const_right atBot (levelTime g Θ 0 (S z)) tendsto_id)
  have hAeq : A = {z | 0 ≤ g (Θ n (S z))} := by
    ext z
    refine ⟨fun hz => ?_, fun hz => ?_⟩
    · set τ := levelTime g Θ 0 (S z)
      have h1 : g (Θ (-(n : ℝ) + τ) (S z)) < g (Θ 0 (S z)) := by
        rw [h.map_add, h.map_zero]
        exact (hn' _ (hSK z hz)).trans_le (hz₁ (mem_univ z))
      have h2 := (h.strictMono_height (hYv (z, 0) h02)).lt_iff_lt.1 h1
      exact ((IsHeightFlow.apply_levelTime (g := g) (Θ := Θ) hz).symm.trans_le
        (h.monotone_height _ (show τ ≤ n by linarith)))
    · obtain ⟨t, -, ht⟩ := intermediate_value_Icc (Nat.cast_nonneg (α := ℝ) n)
        (hgc.comp (h.continuous_orbit (S z))).continuousOn
        ⟨by simpa [h.map_zero] using (hall 0 _ h02 (by rw [hn]; linarith)).2.2.le, hz⟩
      exact ⟨t, ht⟩
  have hAu : A = univ := by
    refine IsClopen.eq_univ ⟨?_, ?_⟩ ?_
    · rw [hAeq]
      exact isClosed_le continuous_const (hgc.comp ((h.continuous_time _).comp hSc))
    · exact isOpen_iff_mem_nhds.2 fun z hz => (hSc.continuousAt.eventually
        (h.eventually_levelTime_mem (hYv (z, 0) h02) hz one_pos)).mono fun z hz => hz.1
    · obtain ⟨q, hq⟩ := hKne
      rw [hKeq] at hq
      obtain ⟨z, t, hzt⟩ := hΦ.exists_flow_eq_circle h hρ hbox hp hq.2.1 hq.2.2
      exact ⟨z, -t, by rw [show S z = Θ t q from hzt.symm, h.flow_neg_flow]; exact hq.2.1⟩
  have hAall : ∀ z, ∃ t, g (Θ t (S z)) = 0 := fun z => hAu.symm.subset (mem_univ z)
  -- the band is one-to-one about the small circle
  obtain ⟨V, hV, hVinj⟩ : ∃ V ∈ 𝓝ˢ (univ ×ˢ ({0} : Set ℝ) : Set (Circle × ℝ)),
      InjOn (bandHit Φ g Θ k ρ) V := by
    have hloc : ∀ z : Circle,
        ContMDiffAt ((𝓡 1).prod 𝓘(ℝ, ℝ)) (𝓡∂ 3) ∞ (bandHit Φ g Θ k ρ) (z, 0) ∧
        ∃ R : M → ℂ × ℝ, ContMDiffAt (𝓡∂ 3) 𝓘(ℝ, ℂ × ℝ) ∞ R (bandHit Φ g Θ k ρ (z, 0)) ∧
          ∀ᶠ q in 𝓝 (z, (0 : ℝ)), R (bandHit Φ g Θ k ρ q) = ((q.1 : ℂ), q.2) := fun z =>
      hΦ.exists_leftInverse_bandHit h hρ hbox (by simpa using mul_pos two_pos hρ) (hAall z)
    refine InjOn.exists_mem_nhdsSet ?_ (isCompact_univ.prod isCompact_singleton) ?_ ?_
    · rintro ⟨z, a⟩ ⟨-, ha : a = 0⟩ ⟨z', b⟩ ⟨-, hb : b = 0⟩ he
      subst ha hb
      replace he : levelPoint g Θ 0 (S z) = levelPoint g Θ 0 (S z') := he
      -- two points of the small circle on one orbit are equal
      have key : ∀ w w' (s : ℝ), s ≤ 0 → Θ s (S w) = S w' → w = w' := by
        intro w w' s hs hsw
        have hle : Real.exp s * ‖ρ • (w : ℂ)‖ ≤ 2 * ρ :=
          (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.2 hs)).trans
            (by rw [hn]; linarith)
        rw [show S w = Φ.symm (saddlePoint k 0 (ρ • (w : ℂ))) from rfl,
          hΦ.flow_symm_saddlePoint h hbox h02 (by rw [hn]; linarith) (by simpa using hρ.le) hle,
          mul_zero] at hsw
        have h1 := congrArg (fun y => planeProjection k (Φ y)) hsw
        simp only [S, hY] at h1
        rw [Φ.right_inv (hbox _ _ h02 (by rwa [norm_smul, Real.norm_eq_abs, Real.abs_exp])),
          Φ.right_inv (hbox _ _ h02 (by rw [hn]; linarith)), planeProjection_saddlePoint,
          planeProjection_saddlePoint] at h1
        have h2 := congrArg norm h1
        rw [norm_smul, hn, hn, Real.norm_eq_abs, Real.abs_exp] at h2
        rw [(mul_eq_right₀ hρ.ne').1 h2, one_smul] at h1
        exact Subtype.ext (smul_right_injective ℂ hρ.ne' h1)
      set s := -levelTime g Θ 0 (S z') + levelTime g Θ 0 (S z)
      have h1 : Θ s (S z) = S z' := by
        rw [h.map_add]; exact (congrArg _ he).trans (h.flow_neg_flow _ _)
      rw [Prod.mk.injEq]
      refine ⟨?_, rfl⟩
      rcases le_total s 0 with hs | hs
      · exact key z z' s hs h1
      · exact (key z' z (-s) (neg_nonpos.2 hs) (by rw [← h1, h.flow_neg_flow])).symm
    · rintro ⟨z, a⟩ ⟨-, ha : a = 0⟩
      subst ha
      exact (hloc z).1.continuousAt
    · rintro ⟨z, a⟩ ⟨-, ha : a = 0⟩
      subst ha
      obtain ⟨R, -, hR⟩ := (hloc z).2
      refine ⟨_, hR, fun q hq q' hq' he => ?_⟩
      have h1 := hq.symm.trans ((congrArg R he).trans hq')
      exact Prod.ext (Subtype.ext (Prod.ext_iff.1 h1).1) (Prod.ext_iff.1 h1).2
  obtain ⟨η, ⟨hηρ, hηband, hηcap⟩, hη⟩ :
      ∃ η : ℝ, (η ≤ ρ ∧ (∀ z, ∀ σ ∈ Icc (-η) η, (z, σ) ∈ V ∧ ∃ t, g (Θ t (Y (z, σ))) = 0) ∧
        ∀ σ (u : ℂ), |σ| = ρ → ‖u‖ ≤ η → g (Φ.symm (saddlePoint k σ u)) < g p) ∧ 0 < η := by
    have h1 : ∀ᶠ σ in 𝓝 (0 : ℝ), ∀ z, (z, σ) ∈ V ∧ ∃ t, g (Θ t (Y (z, σ))) = 0 := by
      have h2 : ∀ z ∈ (univ : Set Circle), ∀ᶠ x : ℝ × Circle in 𝓝 ((0 : ℝ), z),
          (x.2, x.1) ∈ V ∧ ∃ t, g (Θ t (Y (x.2, x.1))) = 0 := fun z _ => by
        have hsw : Tendsto (fun x : ℝ × Circle => (x.2, x.1)) (𝓝 ((0 : ℝ), z)) (𝓝 (z, 0)) :=
          continuous_swap.tendsto _
        have hVz : ∀ᶠ q in 𝓝 (z, (0 : ℝ)), q ∈ V :=
          mem_nhdsSet_iff_forall.1 hV (z, 0) ⟨mem_univ _, rfl⟩
        exact hsw.eventually (hVz.and
          (((hYc (z, 0) h02).eventually
            (h.eventually_levelTime_mem (hYv (z, 0) h02) (hAall z) one_pos)).mono
              fun q hq => hq.1))
      exact (isCompact_univ.eventually_forall_of_forall_eventually h2).mono
        fun σ hσ z => hσ z (mem_univ z)
    have h3 : ∀ σ₀ : ℝ, |σ₀| = ρ →
        ∀ᶠ u in 𝓝 (0 : ℂ), g (Φ.symm (saddlePoint k σ₀ u)) < g p := by
      intro σ₀ hσ₀
      have hb : saddlePoint k σ₀ 0 ∈ Φ.target :=
        hbox _ _ (by linarith) (by simpa using hρ.le)
      have hlt : g (Φ.symm (saddlePoint k σ₀ 0)) < g p := by
        have hne := hΦ.field_saddlePoint_ne_zero hb
          (Or.inl (show σ₀ ≠ 0 by intro h0; rw [h0, abs_zero] at hσ₀; exact hρ.ne hσ₀))
        have h1 : g (Θ 0 (Φ.symm (saddlePoint k σ₀ 0))) < g (Θ 1 (Φ.symm (saddlePoint k σ₀ 0))) :=
          h.strictMono_height hne one_pos
        rw [h.map_zero] at h1
        exact h1.trans_le ((hΦ.tendsto_atTop_axis h hbox (σ := σ₀) (by linarith)).2 1)
      exact ((hgc.continuousAt.comp ((Φ.continuousAt_symm hb).comp (f := saddlePoint k σ₀)
        (continuous_const.add (planeInclusion k).continuous).continuousAt)).eventually
          (eventually_lt_nhds hlt))
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1
      ((h3 ρ (abs_of_pos hρ)).and (h3 (-ρ) (by rw [abs_neg, abs_of_pos hρ])))
    obtain ⟨e, he, he'⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min ρ (min (e / 2) (r / 2)), ⟨min_le_left _ _, fun z σ hσ => he' ?_ z,
      fun σ u hσ hu => ?_⟩, lt_min hρ (lt_min (half_pos he) (half_pos hr))⟩
    · rw [Real.dist_0_eq_abs, abs_lt]
      constructor <;>
        linarith [hσ.1, hσ.2, (min_le_right ρ _).trans (min_le_left (e / 2) (r / 2))]
    · have h4 := hr' (show dist u 0 < r by
        rw [dist_zero_right]
        linarith [(min_le_right ρ _).trans (min_le_right (e / 2) (r / 2))])
      rcases (abs_eq hρ.le).1 hσ with rfl | rfl
      exacts [h4.1, h4.2]
  refine ⟨ρ, η, ⟨hη, hηρ, hbox, fun σ u h1 h2 => (hall σ u h1 h2).2.2,
    fun σ u h1 h2 => by rw [hΦ.symm_zero]; exact hηcap σ u h1 h2,
    fun z σ hσ => (hηband z σ (abs_le.1 hσ)).2, hVinj.mono fun q hq => (hηband q.1 q.2 hq.2).1⟩,
    fun σ u h1 h2 => (hall σ u h1 h2).2.1⟩

variable (H : IsSaddleBand Φ g Θ k ρ η)
include H

omit [CompactSpace M] in
/-- The core of the band is the set of the points that come from the saddle. -/
theorem range_bandHit_core :
    range (fun z : Circle => bandHit Φ g Θ k ρ (z, 0)) =
      {q | q ∈ (𝓡∂ 3).interior M ∧ g q = 0 ∧ Tendsto (fun t => Θ t q) atBot (𝓝 p)} := by
  have hρ := H.radius_pos
  have h02 : |(0 : ℝ)| ≤ 2 * ρ := by simpa using hρ.le
  have hn : ∀ z : Circle, ‖ρ • (z : ℂ)‖ ≤ 2 * ρ := fun z => by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hρ]; linarith
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    refine ⟨h.levelPoint_mem_interior (hΦ.subset_interior
      (Φ.map_target (H.mem_target _ _ h02 (hn z)))),
      IsHeightFlow.height_levelPoint (H.exists_time z 0 (by simpa using H.pos.le)), ?_⟩
    simpa [bandHit, levelPoint, comp_def, h.map_add] using
      (hΦ.tendsto_atBot_plane h H.mem_target (hn z)).comp
        (tendsto_atBot_add_const_right atBot _ tendsto_id)
  · rintro q ⟨-, hq0, hlim⟩
    obtain ⟨z, t, ht⟩ := hΦ.exists_flow_eq_circle h hρ H.mem_target
      (hΦ.height_neg_of_band H) hq0 hlim
    refine ⟨z, ?_⟩
    have hv : v q ≠ 0 := fun h0 => by
      have h1 : q = p :=
        tendsto_nhds_unique (by simp [h.flow_of_eq_zero h0]) hlim
      exact (hΦ.height_neg_of_band H).ne (h1 ▸ hq0)
    show levelPoint g Θ 0 _ = q
    rw [← ht, h.levelPoint_flow hv ⟨0, by rw [h.map_zero, hq0]⟩, h.levelPoint_self hv hq0]

omit [CompactSpace M] in
/-- A point of the box off the axis crosses the level in the band. -/
theorem levelPoint_saddlePoint (z : Circle) {r : ℝ} (hr : 0 < r) (hrρ : r ≤ ρ)
    (hσ : |σ| ≤ ρ) (hη : |σ * r / ρ| ≤ η) :
    (∃ t, g (Θ t (Φ.symm (saddlePoint k σ (r • (z : ℂ))))) = 0) ∧
      levelPoint g Θ 0 (Φ.symm (saddlePoint k σ (r • (z : ℂ)))) =
        bandHit Φ g Θ k ρ (z, σ * r / ρ) := by
  have hρ := H.radius_pos
  have hn : ‖r • (z : ℂ)‖ = r := by
    rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_eq_abs, abs_of_pos hr]
  have he : Real.exp (Real.log (ρ / r)) = ρ / r := Real.exp_log (div_pos hρ hr)
  set q := Φ.symm (saddlePoint k σ (r • (z : ℂ))) with hq
  have hflow : Θ (Real.log (ρ / r)) q = Φ.symm (saddlePoint k (σ * r / ρ) (ρ • (z : ℂ))) := by
    rw [hq, hΦ.flow_symm_saddlePoint h H.mem_target (by linarith) (by rw [hn]; linarith)
      ?_ (by rw [hn, he, div_mul_cancel₀ _ hr.ne']; linarith)]
    · rw [Real.exp_neg, he, smul_smul, div_mul_cancel₀ _ hr.ne', inv_div]
      congr 2
      ring
    · rw [Real.exp_neg, he, inv_div]
      exact (mul_le_of_le_one_left (abs_nonneg σ) ((div_le_one hρ).2 hrρ)).trans (by linarith)
  have hm := H.mem_target σ (r • (z : ℂ)) (by linarith) (by rw [hn]; linarith)
  have hv : v q ≠ 0 := hΦ.field_saddlePoint_ne_zero hm
    (Or.inr (smul_ne_zero hr.ne' (Circle.coe_ne_zero z)))
  obtain ⟨t, ht⟩ := H.exists_time z _ hη
  have hex : ∃ t, g (Θ t q) = 0 :=
    ⟨t + Real.log (ρ / r), by rw [h.map_add, hflow]; exact ht⟩
  refine ⟨hex, ?_⟩
  rw [← h.levelPoint_flow hv hex (Real.log (ρ / r)), hflow]
  rfl

omit [CompactSpace M] in
/-- The orbits that pass close by the saddle run into it or cross the level in a thin band. -/
theorem eventually_hit {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 p, Tendsto (fun t => Θ t y) atTop (𝓝 p) ∨ (∃ t, g (Θ t y) = 0) ∧
      ∃ q : Circle × ℝ, |q.2| ≤ ε ∧ levelPoint g Θ 0 y = bandHit Φ g Θ k ρ q := by
  have hρ := H.radius_pos
  have hc : ContinuousAt (fun y => (Φ y k, planeProjection k (Φ y))) p :=
    ((EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).continuous.prodMk
      (planeProjection k).continuous).continuousAt.comp (Φ.continuousAt hΦ.mem)
  have h0 : (Φ p k, planeProjection k (Φ p)) = ((0 : ℝ), (0 : ℂ)) := by
    simp [hΦ.apply_eq_zero]
  set a := min (min ρ η) ε
  have ha : 0 < a := lt_min (lt_min hρ H.pos) hε
  have hball : closedBall ((0 : ℝ), (0 : ℂ)) a ∈ 𝓝 (Φ p k, planeProjection k (Φ p)) := by
    rw [h0]; exact closedBall_mem_nhds _ ha
  filter_upwards [Φ.open_source.mem_nhds hΦ.mem, hc.preimage_mem_nhds hball] with y hys hy
  rw [mem_preimage, ← Prod.zero_eq_mk, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff,
    Real.norm_eq_abs] at hy
  set σ := Φ y k
  set w := planeProjection k (Φ y)
  have hy' : y = Φ.symm (saddlePoint k σ w) := by rw [saddlePoint_eq, Φ.left_inv hys]
  have haρ : a ≤ ρ := (min_le_left _ _).trans (min_le_left _ _)
  refine or_iff_not_imp_left.2 fun hnot => ?_
  have hw0 : w ≠ 0 := fun h1 => hnot <| by
    rw [hy', h1]
    exact (hΦ.tendsto_atTop_axis h H.mem_target (σ := σ) (by linarith [hy.1])).1
  have hwp : 0 < ‖w‖ := norm_pos_iff.2 hw0
  have hs : |σ * ‖w‖ / ρ| ≤ a := by
    rw [abs_div, abs_mul, abs_norm, abs_of_pos hρ, div_le_iff₀ hρ]
    exact mul_le_mul hy.1 (hy.2.trans haρ) (norm_nonneg _) ha.le
  set z : Circle := ⟨‖w‖⁻¹ • w, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm hw0)⟩
  have hwz : ‖w‖ • (z : ℂ) = w := by
    show ‖w‖ • (‖w‖⁻¹ • w) = w
    rw [smul_smul, mul_inv_cancel₀ hwp.ne', one_smul]
  have key := hΦ.levelPoint_saddlePoint h H z hwp (hy.2.trans haρ) (hy.1.trans haρ)
    (hs.trans ((min_le_left _ _).trans (min_le_right _ _)))
  rw [hwz, ← hy'] at key
  exact ⟨key.1, (z, σ * ‖w‖ / ρ), hs.trans (min_le_right _ _), key.2⟩

end IsSaddleChart

end Sutured

end
