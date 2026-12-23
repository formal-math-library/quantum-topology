import Canon.Other.Proofs.Lemmas.Analysis.RisingFunction
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.IntegralCurve.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Functions rising along tangent vectors

On a manifold without boundary a function rises along a tangent vector when it does so in the
chart at its point. This does not depend on the chart, is open in point and vector, is closed
under positive combinations of the vectors, and makes the function increase along the integral
curves of a field of such vectors.
-/

open Set Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {g : M → ℝ}

/-- Rising along a vector carries over to its positive multiples. -/
theorem RisesWithinAt.smul_pos {f : E → ℝ} {v p : E} {s : Set E} (h : RisesWithinAt f v s p)
    {c : ℝ} (hc : 0 < c) : RisesWithinAt f (c • v) s p := by
  obtain ⟨ε, hε, κ, hκ, h⟩ := h
  refine ⟨min ε (ε * c), by positivity, κ * c, by positivity,
    fun a y u ha hy hy' hd hd' hu => ?_⟩
  have hu' : dist (c⁻¹ • u) v ≤ ε := by
    have : c⁻¹ • u - v = c⁻¹ • (u - c • v) := by
      rw [smul_sub, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    rw [dist_eq_norm, this, norm_smul, norm_inv, Real.norm_of_nonneg hc.le, inv_mul_le_iff₀ hc,
      ← dist_eq_norm, mul_comm]
    exact hu.trans (min_le_right _ _)
  have hau : (a * c) • (c⁻¹ • u) = a • u := by
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hc.ne', mul_one]
  have := h (a * c) y (c⁻¹ • u) (by positivity) hy (hau ▸ hy') (hd.trans_le (min_le_left _ _))
    (hau ▸ hd'.trans_le (min_le_left _ _)) hu'
  rw [hau] at this
  linarith

/-- The function rises at `x` along the tangent vector `v`, read in the chart at `x`. -/
def RisesAlong (g : M → ℝ) (x : M) (v : E) : Prop :=
  RisesWithinAt (g ∘ (extChartAt 𝓘(ℝ, E) x).symm) v univ (extChartAt 𝓘(ℝ, E) x x)

/-- The vectors along which a function rises at a point form a convex set. -/
theorem convex_setOf_risesAlong (g : M → ℝ) (x : M) : Convex ℝ {v : E | RisesAlong g x v} :=
  convex_setOf_risesWithinAt _ _

/-- A positive combination of vectors along which a function rises is such a vector. -/
theorem RisesAlong.finsetSum {ι : Type*} {x : M} {s : Finset ι} {c : ι → ℝ} {v : ι → E}
    (hc : ∀ i ∈ s, 0 ≤ c i) (hpos : 0 < ∑ i ∈ s, c i)
    (h : ∀ i ∈ s, c i ≠ 0 → RisesAlong g x (v i)) :
    RisesAlong g x (∑ i ∈ s, c i • v i) := by
  classical
  set σ := ∑ i ∈ s, c i
  set t := s.filter fun i => c i ≠ 0
  have hsum : ∑ i ∈ t, c i = σ := Finset.sum_filter_ne_zero s
  have hvec : ∑ i ∈ t, c i • v i = ∑ i ∈ s, c i • v i :=
    Finset.sum_filter_of_ne fun i _ hi hci => hi (by rw [hci, zero_smul])
  have hmem := (convex_setOf_risesAlong g x).sum_mem (t := t) (w := fun i => c i / σ) (z := v)
    (fun i hi => div_nonneg (hc i (Finset.mem_filter.1 hi).1) hpos.le)
    (by rw [← Finset.sum_div, hsum, div_self hpos.ne'])
    (fun i hi => h i (Finset.mem_filter.1 hi).1 (Finset.mem_filter.1 hi).2)
  have hdiv : ∑ i ∈ s, c i • v i = σ • ∑ i ∈ t, (c i / σ) • v i := by
    rw [← hvec, Finset.smul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_smul, mul_div_cancel₀ _ hpos.ne']
  rw [hdiv]
  exact RisesWithinAt.smul_pos hmem hpos

variable [IsManifold 𝓘(ℝ, E) ∞ M]

/-- A change of chart is strictly differentiable, with the change of tangent coordinates as
derivative. -/
theorem hasStrictFDerivAt_chart_change {x y z : M}
    (hx : z ∈ (extChartAt 𝓘(ℝ, E) x).source) (hy : z ∈ (extChartAt 𝓘(ℝ, E) y).source) :
    HasStrictFDerivAt ((extChartAt 𝓘(ℝ, E) y) ∘ (extChartAt 𝓘(ℝ, E) x).symm)
      (tangentCoordChange 𝓘(ℝ, E) x y z) (extChartAt 𝓘(ℝ, E) x z) := by
  set φ := extChartAt 𝓘(ℝ, E) x
  set ψ := extChartAt 𝓘(ℝ, E) y
  have hd : HasFDerivAt (ψ ∘ φ.symm) (tangentCoordChange 𝓘(ℝ, E) x y z) (φ z) := by
    have := hasFDerivWithinAt_tangentCoordChange (I := 𝓘(ℝ, E)) ⟨hx, hy⟩
    rwa [ModelWithCorners.range_eq_univ, hasFDerivWithinAt_univ] at this
  have hs : ContMDiffAt 𝓘(ℝ, E) 𝓘(ℝ, E) ∞ (ψ ∘ φ.symm) (φ z) := by
    refine ContMDiffAt.comp (φ z) (g := ψ) (f := φ.symm) ?_
      ((contMDiffOn_extChartAt_symm x).contMDiffAt
        ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hx)))
    rw [φ.left_inv hx]
    exact contMDiffAt_extChartAt' (by rwa [← extChartAt_source 𝓘(ℝ, E)])
  exact hs.contDiffAt.hasStrictFDerivAt' hd (by simp)

/-- Rising may be read in any chart around the point. -/
theorem risesAlong_iff {x₀ y : M} (hy : y ∈ (extChartAt 𝓘(ℝ, E) x₀).source) {v : E} :
    RisesAlong g y v ↔ RisesWithinAt (g ∘ (extChartAt 𝓘(ℝ, E) x₀).symm)
      (tangentCoordChange 𝓘(ℝ, E) y x₀ y v) univ (extChartAt 𝓘(ℝ, E) x₀ y) := by
  set φ := extChartAt 𝓘(ℝ, E) x₀
  set ψ := extChartAt 𝓘(ℝ, E) y
  have hyy : y ∈ ψ.source := mem_extChartAt_source y
  have key : ∀ {a b : M}, y ∈ (extChartAt 𝓘(ℝ, E) a).source →
      y ∈ (extChartAt 𝓘(ℝ, E) b).source → ∀ {u : E},
      RisesWithinAt (g ∘ (extChartAt 𝓘(ℝ, E) b).symm) (tangentCoordChange 𝓘(ℝ, E) a b y u) univ
        (extChartAt 𝓘(ℝ, E) b y) →
      RisesWithinAt (g ∘ (extChartAt 𝓘(ℝ, E) a).symm) u univ (extChartAt 𝓘(ℝ, E) a y) := by
    intro a b ha hb u h
    have h' := RisesWithinAt.comp_hasStrictFDerivAt (z := extChartAt 𝓘(ℝ, E) a y) (w := u)
      (φ := extChartAt 𝓘(ℝ, E) b ∘ (extChartAt 𝓘(ℝ, E) a).symm)
      (by rwa [Function.comp_apply, (extChartAt 𝓘(ℝ, E) a).left_inv ha])
      (hasStrictFDerivAt_chart_change ha hb)
    rw [preimage_univ] at h'
    refine h'.congr ?_
    rw [nhdsWithin_univ]
    have hnear : ∀ᶠ p in 𝓝 (extChartAt 𝓘(ℝ, E) a y),
        (extChartAt 𝓘(ℝ, E) a).symm p ∈ (extChartAt 𝓘(ℝ, E) b).source :=
      (continuousAt_extChartAt_symm'' ((extChartAt 𝓘(ℝ, E) a).map_source ha)).preimage_mem_nhds
        ((isOpen_extChartAt_source b).mem_nhds
          (by rwa [(extChartAt 𝓘(ℝ, E) a).left_inv ha]))
    filter_upwards [hnear] with p hp
    simp only [Function.comp_apply, (extChartAt 𝓘(ℝ, E) b).left_inv hp]
  refine ⟨fun h => key hy hyy ?_, fun h => key hyy hy h⟩
  rwa [tangentCoordChange_comp ⟨⟨hyy, hy⟩, hyy⟩, tangentCoordChange_self hyy]

/-- A function rising along the value of a continuous field at a point rises along its values
at all nearby points. -/
theorem RisesAlong.eventually {x : M} {X : M → E} (h : RisesAlong g x (X x))
    (hX : ContinuousAt (fun y => tangentCoordChange 𝓘(ℝ, E) y x y (X y)) x) :
    ∀ᶠ y in 𝓝 x, RisesAlong g y (X y) := by
  set φ := extChartAt 𝓘(ℝ, E) x
  have hxx : x ∈ φ.source := mem_extChartAt_source x
  have h0 : RisesWithinAt (g ∘ φ.symm) (tangentCoordChange 𝓘(ℝ, E) x x x (X x)) univ (φ x) :=
    (risesAlong_iff hxx).1 h
  have ht : Tendsto (fun y => (φ y, tangentCoordChange 𝓘(ℝ, E) y x y (X y))) (𝓝 x)
      (𝓝 (φ x, tangentCoordChange 𝓘(ℝ, E) x x x (X x))) :=
    (continuousAt_extChartAt x).prodMk_nhds hX
  filter_upwards [ht.eventually h0.eventually,
    (isOpen_extChartAt_source (I := 𝓘(ℝ, E)) x).mem_nhds hxx] with y hy hys
  exact (risesAlong_iff hys).2 hy

/-- Along an integral curve of a smooth field a function rises in time where it rises along the
field. -/
theorem RisesAlong.comp_isMIntegralCurve {X : (x : M) → TangentSpace 𝓘(ℝ, E) x}
    (hX : CMDiff ∞ (fun x ↦ (⟨x, X x⟩ : TangentBundle 𝓘(ℝ, E) M)))
    {γ : ℝ → M} (hγ : IsMIntegralCurve γ X) {t : ℝ} (h : RisesAlong (E := E) g (γ t) (X (γ t))) :
    RisesWithinAt (g ∘ γ) 1 univ t := by
  set φ := extChartAt 𝓘(ℝ, E) (γ t)
  have hsrc : φ.source ∈ 𝓝 (γ t) := extChartAt_source_mem_nhds _
  have hev := (hγ.isMIntegralCurveAt t).eventually_hasDerivAt
  have hc : ContinuousAt γ t := (hγ t).continuousAt
  have hcd : ContinuousAt
      (fun s => tangentCoordChange 𝓘(ℝ, E) (γ s) (γ t) (γ s) (X (γ s))) t := by
    have h1 := (Bundle.Trivialization.contMDiffOn_section_baseSet_iff
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t))).1 (hX.contMDiffOn)
    have hb : (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)).baseSet ∈ 𝓝 (γ t) :=
      (trivializationAt E (TangentSpace 𝓘(ℝ, E)) (γ t)).open_baseSet.mem_nhds
        (FiberBundle.mem_baseSet_trivializationAt' (γ t))
    exact ContinuousAt.comp (x := t)
      (g := fun y => tangentCoordChange 𝓘(ℝ, E) y (γ t) y (X y))
      (h1.continuousOn.continuousAt hb) hc
  set w : E := tangentCoordChange 𝓘(ℝ, E) (γ t) (γ t) (γ t) (X (γ t))
  have hstrict : HasStrictDerivAt (φ ∘ γ) w t :=
    hasStrictDerivAt_of_hasDerivAt_of_continuousAt hev hcd
  have h' : RisesWithinAt (g ∘ φ.symm) w univ (φ (γ t)) :=
    (risesAlong_iff (mem_of_mem_nhds hsrc)).1 h
  have key := RisesWithinAt.comp_hasStrictFDerivAt (g := g ∘ φ.symm) (φ := φ ∘ γ) (z := t)
    (w := (1 : ℝ)) (L := ContinuousLinearMap.toSpanSingleton ℝ w)
    (by rwa [ContinuousLinearMap.toSpanSingleton_apply, one_smul]) hstrict.hasStrictFDerivAt
  rw [preimage_univ] at key
  refine key.congr ?_
  rw [nhdsWithin_univ]
  filter_upwards [hc.preimage_mem_nhds hsrc] with s hs
  simp only [Function.comp_apply, φ.left_inv hs]

end Canon
