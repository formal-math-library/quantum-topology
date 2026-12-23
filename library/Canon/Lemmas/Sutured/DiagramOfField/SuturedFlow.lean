/-
The height flow of a gradient-like field of a sutured manifold.
-/
import Canon.Lemmas.Sutured.DiagramOfField.HeightFlow
import Canon.Sutured.Diagram
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.IntegralCurve.ExistUnique

/-!
# The height flow of a gradient-like field

A gradient-like field of a sutured manifold without tori, slowed down near the extreme levels, is
tangent to the boundary and has a global flow along which the height increases.  Trajectories of
the field between two levels kept away from the extremes are orbits of that flow.

## Main results

* `Sutured.IsGradientLike.exists_heightFlow`.
* `Sutured.IsGradientLike.mfderiv_nonneg_of_curve`.
* `Sutured.IsGradientLike.exists_abs_lt_mem_component`.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

noncomputable section

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The velocity of a curve in the boundary is tangent to the boundary. -/
theorem velocity_apply_zero_of_mem_boundary {c : ℝ → M} {t : ℝ}
    (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t) (hb : ∀ s, c s ∈ (𝓡∂ 3).boundary M) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ)) 0 = 0 := by
  have h1 := hc.hasMFDerivAt.2
  simp only [writtenInExtChartAt, mfld_simps] at h1
  rw [chartAt_self_eq] at h1
  replace h1 := hasFDerivWithinAt_univ.1 h1
  have hsrc : ∀ᶠ s in 𝓝 t, c s ∈ (chartAt (EuclideanHalfSpace 3) (c t)).source :=
    hc.continuousAt.preimage_mem_nhds
      ((chartAt _ (c t)).open_source.mem_nhds (mem_chart_source _ _))
  have h2 := ((EuclideanSpace.proj (0 : Fin 3) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt.comp t h1)
  have h3 : HasFDerivAt (fun _ : ℝ => (0 : ℝ)) (0 : ℝ →L[ℝ] ℝ) t := hasFDerivAt_const (0 : ℝ) t
  refine DFunLike.congr_fun (h2.unique (h3.congr_of_eventuallyEq ?_)) (1 : ℝ)
  filter_upwards [hsrc] with s hs
  have h4 := (Brouwer.isBoundaryPoint_iff_of_mem_source (𝓡∂ 3) _ hs).1 (hb s)
  rw [frontier_range_modelWithCornersEuclideanHalfSpace] at h4
  exact h4.symm

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M} {γ : SuturedManifold o}
  {d : ℕ} {w : ∀ q : M, TangentSpace (𝓡∂ 3) q} {f : M → ℝ} {a b : Fin d → M}

/-- The edges of the annuli are at the extreme levels. -/
theorem IsGradientLike.abs_eq_one_of_edge (hgl : IsGradientLike γ w f a b) {q : M}
    (hq : q ∈ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)}) : |f q| = 1 := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hm, hp, -⟩, -, -⟩ := hgl
  obtain ⟨i, z, rfl | rfl⟩ := hq
  · rw [hm _ ((γ.mem_rMinus_iff i (z, -1)).2 le_rfl)]; norm_num
  · rw [hp _ ((γ.mem_rPlus_iff i (z, 1)).2 le_rfl)]; norm_num

/-- The height increases along the field at the points that are not zeros and not extreme. -/
theorem IsGradientLike.mfderiv_pos (hgl : IsGradientLike γ w f a b) {q : M} (hw : w q ≠ 0)
    (hq : |f q| ≠ 1) : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (w q)) :=
  hgl.2.2.2.2.2.2.2.1 q (fun he => hq (hgl.abs_eq_one_of_edge he)) hw

/-- The height does not fall along a trajectory at an interior time. -/
theorem IsGradientLike.mfderiv_nonneg_of_curve (hgl : IsGradientLike γ w f a b) {c : ℝ → M}
    {t : ℝ} (hc : IsMIntegralCurveAt c w t) :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))) := by
  have hd : HasDerivAt (fun s => f (c s))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (w (c t))) t :=
    Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hgl.2.1 (c t)).mdifferentiableAt (by simp))
      hc.hasMFDerivAt
  by_cases hw : w (c t) = 0
  · rw [hw]
    exact le_of_eq (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t)).map_zero.symm
  by_cases hq : |f (c t)| = 1
  · have hb := hgl.2.2.2.2.2.2.1.1
    refine le_of_eq (Eq.symm ?_)
    rcases (abs_eq one_pos.le).1 hq with h | h
    · exact (show IsLocalMax (fun s => f (c s)) t from Eventually.of_forall fun s =>
        (hb (c s)).2.trans h.ge).hasDerivAt_eq_zero hd
    · exact (show IsLocalMin (fun s => f (c s)) t from Eventually.of_forall fun s =>
        h.le.trans (hb (c s)).1).hasDerivAt_eq_zero hd
  · exact (hgl.mfderiv_pos hw hq).le

/-- The negated height does not fall along a trajectory of the opposite field. -/
theorem IsGradientLike.mfderiv_nonneg_of_curve_neg (hgl : IsGradientLike γ w f a b) {c : ℝ → M}
    {t : ℝ} (hc : IsMIntegralCurveAt c (fun q => -w q) t) :
    0 ≤ (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => -f q) (c t) (-w (c t))) := by
  have h1 : IsMIntegralCurveAt (c ∘ fun u => u * (-1)) w (-t) := by
    have h2 := hc.comp_mul_ne_zero (a := -1) (by norm_num)
    rw [show t / -1 = -t by ring] at h2
    simpa [Pi.smul_def, Pi.neg_def] using h2
  have h2 := hgl.mfderiv_nonneg_of_curve h1
  simp only [comp_apply] at h2
  rw [show (-t) * -1 = t by ring] at h2
  refine le_of_le_of_eq h2 ?_
  rw [show mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) (fun q => -f q) (c t) =
    -mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) from mfderiv_neg]
  show _ = -(mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t) (-w (c t)))
  rw [(mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c t)).map_neg]
  exact (neg_neg _).symm

/-- An interior point is not at an extreme level, if no zero is. -/
theorem IsGradientLike.abs_lt_one_of_interior (hgl : IsGradientLike γ w f a b)
    (hz : ∀ q, w q = 0 → |f q| < 1) {q : M} (hq : q ∈ (𝓡∂ 3).interior M) : |f q| < 1 := by
  have hb := hgl.2.2.2.2.2.2.1.1
  refine lt_of_le_of_ne (abs_le.2 (hb q)) fun h => ?_
  have hw : w q ≠ 0 := fun h0 => (hz q h0).ne h
  have hedge : q ∉ {q | ∃ i z, q = γ.collar i (z, -1) ∨ q = γ.collar i (z, 1)} := by
    rintro ⟨i, z, he⟩
    have hqb : q ∈ (𝓡∂ 3).boundary M := by
      rcases he with rfl | rfl <;> exact γ.collar_subset i ⟨_, rfl⟩
    rw [← ModelWithCorners.compl_boundary] at hq
    exact hq hqb
  have : IsManifold (𝓡∂ 3) 1 M := IsManifold.of_le (n := ∞) (by simp)
  obtain ⟨c, hc0, hc⟩ := exists_isMIntegralCurveAt_of_contMDiffAt (0 : ℝ)
    ((hgl.1.of_le (m := 1) (by simp)).contMDiffAt (x := q)) hq
  have hd : HasDerivAt (fun s => f (c s))
      (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c 0) (w (c 0))) 0 :=
    Manifold.hasDerivAt_comp_of_hasMFDerivAt ((hgl.2.1 (c 0)).mdifferentiableAt (by simp))
      hc.hasMFDerivAt
  have hpos : 0 < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f (c 0) (w (c 0))) := by
    rw [hc0]; exact hgl.2.2.2.2.2.2.2.1 q hedge hw
  refine hpos.ne' ?_
  rcases (abs_eq one_pos.le).1 h with h1 | h1
  · exact (show IsLocalMax (fun s => f (c s)) 0 from Eventually.of_forall fun s =>
      by show f (c s) ≤ f (c 0); rw [hc0, h1]; exact (hb (c s)).2).hasDerivAt_eq_zero hd
  · exact (show IsLocalMin (fun s => f (c s)) 0 from Eventually.of_forall fun s =>
      by show f (c 0) ≤ f (c s); rw [hc0, h1]; exact (hb (c s)).1).hasDerivAt_eq_zero hd

/-- A boundary point that is not at an extreme level is in an open annulus. -/
theorem IsGradientLike.mem_annulus_of_boundary (hgl : IsGradientLike γ w f a b)
    (hT : γ.tori = ∅) {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) (hf : |f q| ≠ 1) :
    ∃ i z t, t ∈ Ioo (-1 : ℝ) 1 ∧ γ.collar i (z, t) = q := by
  obtain ⟨-, -, -, -, -, -, ⟨-, hm, hp, -⟩, -, -⟩ := hgl
  rw [γ.boundary_eq, hT, union_empty] at hq
  rcases hq with (h | h) | h
  · rw [hp q h] at hf; norm_num at hf
  · rw [hm q h] at hf; norm_num at hf
  · obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ := mem_iUnion.1 h
    exact ⟨i, z, t, ht, rfl⟩

/-- Every boundary component has a point that is not at an extreme level, if each meets an
annulus. -/
theorem IsGradientLike.exists_abs_lt_mem_component (hgl : IsGradientLike γ w f a b)
    (hγ : ∀ x ∈ (𝓡∂ 3).boundary M,
      (connectedComponentIn ((𝓡∂ 3).boundary M) x ∩ γ.annuli).Nonempty)
    {x : M} (hx : x ∈ (𝓡∂ 3).boundary M) :
    ∃ y ∈ connectedComponentIn ((𝓡∂ 3).boundary M) x, |f y| < 1 := by
  obtain ⟨q, hqx, hqA⟩ := hγ x hx
  obtain ⟨i, ⟨z, t⟩, -, rfl⟩ := mem_iUnion.1 hqA
  have hline : IsPreconnected (range fun s : ℝ => γ.collar i (z, s)) :=
    isPreconnected_range ((γ.collar i).contMDiff.continuous.comp
      (continuous_const.prodMk continuous_id))
  have hsub : range (fun s : ℝ => γ.collar i (z, s)) ⊆ (𝓡∂ 3).boundary M := by
    rintro _ ⟨s, rfl⟩; exact γ.collar_subset i ⟨_, rfl⟩
  refine ⟨γ.suture i z, ?_, by rw [hgl.2.2.2.2.2.2.1.2.2.2 i z]; norm_num⟩
  rw [connectedComponentIn_eq hqx]
  exact hline.subset_connectedComponentIn ⟨t, rfl⟩ hsub ⟨0, rfl⟩

/-- **The height flow**: the field slowed down outside `|f| ≤ s` has a flow along which the
height increases. -/
theorem IsGradientLike.exists_heightFlow (hgl : IsGradientLike γ w f a b) (hT : γ.tori = ∅)
    {s : ℝ} (hs : 0 ≤ s) (hs1 : s < 1) (hz : ∀ q, w q = 0 → |f q| < 1) :
    ∃ (v : ∀ q : M, TangentSpace (𝓡∂ 3) q) (Θ : ℝ → M → M), IsHeightFlow v f Θ ∧
      (∀ q, |f q| ≤ s → v q = w q) ∧ ∀ q, v q = 0 ↔ 1 ≤ |f q| ∨ w q = 0 := by
  obtain ⟨hw, hf, -, -, -, -, ⟨hb, -, -, -⟩, -, hbd⟩ := id hgl
  have hs2 : 0 < 1 - s ^ 2 := by nlinarith
  set ρ : ℝ → ℝ := fun x => Real.smoothTransition ((1 - x ^ 2) / (1 - s ^ 2))
  have hρc : ContDiff ℝ ∞ ρ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.sub (contDiff_id.pow 2)).div_const _)
  have hρ0 : ∀ x, 1 ≤ |x| → ρ x = 0 := fun x hx => Real.smoothTransition.zero_of_nonpos
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_abs x]) hs2.le)
  have hρp : ∀ x, |x| < 1 → 0 < ρ x := fun x hx => Real.smoothTransition.pos_of_pos
    (div_pos (by nlinarith [sq_abs x, abs_nonneg x]) hs2)
  have hρ1 : ∀ x, |x| ≤ s → ρ x = 1 := fun x hx => Real.smoothTransition.one_of_one_le
    ((one_le_div hs2).2 (by nlinarith [sq_abs x, abs_nonneg x]))
  set v : ∀ q : M, TangentSpace (𝓡∂ 3) q := fun q => ρ (f q) • w q
  have hv : ContMDiff (𝓡∂ 3) (𝓡∂ 3).tangent ∞ fun q => (⟨q, v q⟩ : TangentBundle (𝓡∂ 3) M) :=
    (hρc.contMDiff.comp hf).smul_section hw
  have hv0 : ∀ q, v q = 0 ↔ 1 ≤ |f q| ∨ w q = 0 := by
    intro q
    rcases le_or_gt 1 |f q| with h | h
    · simp [v, hρ0 _ h, h]
    · simp [v, (hρp _ h).ne', not_le.2 h]
  -- the slowed field is tangent to the boundary
  have htan : ∀ x, (𝓡∂ 3).IsBoundaryPoint x →
      @id (EuclideanSpace ℝ (Fin 3)) (v x) 0 = 0 := by
    intro x hx
    by_cases h : |f x| = 1
    · show (ρ (f x) • (show EuclideanSpace ℝ (Fin 3) from w x)) 0 = 0
      rw [hρ0 _ h.ge, zero_smul]
      rfl
    · obtain ⟨i, z, t, ht, rfl⟩ := hgl.mem_annulus_of_boundary hT hx h
      obtain ⟨c, -, hcv⟩ := (hbd _).2.2 i z t (Ioo_subset_Icc_self ht) rfl
      have h0 := velocity_apply_zero_of_mem_boundary (c := fun r : ℝ => γ.collar i (z, r)) (t := t)
        (((γ.collar i).contMDiff.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiableAt
          (by simp)) fun r => γ.collar_subset i ⟨_, rfl⟩
      show (ρ (f (γ.collar i (z, t))) •
        (show EuclideanSpace ℝ (Fin 3) from w (γ.collar i (z, t)))) 0 = 0
      change (w (γ.collar i (z, t)) : EuclideanSpace ℝ (Fin 3)) = _ at hcv
      rw [hcv, PiLp.smul_apply, PiLp.smul_apply, h0, smul_zero, smul_zero]
  obtain ⟨Θ, hΘc, hΘ0, hΘi, hΘa⟩ :=
    Manifold.exists_continuous_flow_of_tangent (hv.of_le (by simp)) htan
  refine ⟨v, Θ, ⟨hv, hf, hΘc, hΘ0, hΘa, hΘi, fun q hq => (hv0 q).2 (Or.inl hq), ?_,
    fun q hq => hgl.abs_lt_one_of_interior hz hq⟩, fun q hq => by simp [v, hρ1 _ hq], hv0⟩
  intro q hq
  have hq' := (not_congr (hv0 q)).1 hq
  rw [not_or, not_le] at hq'
  show (0 : ℝ) < (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) f q (ρ (f q) • w q))
  rw [map_smul]
  exact mul_pos (hρp _ hq'.1) (hgl.mfderiv_pos hq'.2 hq'.1.ne)

end Sutured
