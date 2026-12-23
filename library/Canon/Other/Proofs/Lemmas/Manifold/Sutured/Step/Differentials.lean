import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CompactSide
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Differentials along fields and curves

The differential of a smooth map along a smooth field is continuous, and that of a pair is the pair
of the differentials. A vector is the velocity of a curve in a chart. If two functions have the same
zero on a level of a third and the second is not negative where the first is positive, then along a
field that keeps the level and raises the first the second does not fall at the zero.

## Main results

* `Canon.Sutured.continuousOn_mfderiv_apply`, `Canon.Sutured.surjective_mfderiv_pair`
* `Canon.Sutured.exists_curve_hasDerivAt`
* `Canon.Sutured.mfderiv_nonneg_of_signs`
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N]

/-- The differential of a smooth map to a vector space along a smooth field is continuous. -/
theorem continuousOn_mfderiv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : N → V} {U : Set N} (hU : IsOpen U) (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, V) ∞ f U)
    {Y : (y : N) → TangentSpace (𝓡 3) y}
    (hY : ContMDiffOn (𝓡 3) (𝓡 3).tangent ∞ (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U) :
    ContinuousOn (fun y => (show V from mfderiv (𝓡 3) 𝓘(ℝ, V) f y (Y y))) U := by
  have h₀ := (hf.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).continuousOn_tangentMapWithin le_rfl
    hU.uniqueMDiffOn
  have hm : MapsTo (fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) U
      (Bundle.TotalSpace.proj ⁻¹' U) := fun y hy => hy
  have h₁ := h₀.comp hY.continuousOn hm
  refine (((continuous_snd.comp
    (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, V)).continuous).comp_continuousOn h₁)).congr
      fun y hy => ?_
  have he := tangentMapWithin_eq_tangentMap (I' := 𝓘(ℝ, V)) (f := f)
    (p := (⟨y, Y y⟩ : TangentBundle (𝓡 3) N)) (hU.uniqueMDiffOn y hy)
    (((hf y hy).contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp))
  simp only [Function.comp_apply, he]
  rfl

omit [IsManifold (𝓡 3) ∞ N] in
/-- The components of the differential of a pair of maps to vector spaces. -/
theorem mfderiv_pair_apply {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {f : N → V} {g : N → W} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, W) g x)
    (v : TangentSpace (𝓡 3) x) :
    (show V × W from mfderiv (𝓡 3) 𝓘(ℝ, V × W) (fun y => (f y, g y)) x v) =
      ((show V from mfderiv (𝓡 3) 𝓘(ℝ, V) f x v), (show W from mfderiv (𝓡 3) 𝓘(ℝ, W) g x v)) := by
  have h := (hf.prodMk_space hg).hasMFDerivAt
  exact Prod.ext
    (DFunLike.congr_fun ((ContinuousLinearMap.fst ℝ V W).hasMFDerivAt.comp x h).mfderiv v).symm
    (DFunLike.congr_fun ((ContinuousLinearMap.snd ℝ V W).hasMFDerivAt.comp x h).mfderiv v).symm

omit [IsManifold (𝓡 3) ∞ N] in
/-- A pair of functions is submersive where the first is regular and the second moves along a
vector keeping the first. -/
theorem surjective_mfderiv_pair {f g : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (hne : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x ≠ 0) {v : TangentSpace (𝓡 3) x}
    (hv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v = (0 : ℝ))
    (hgv : mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x v ≠ (0 : ℝ)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x) := by
  set A : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x with hA
  set B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x with hB
  obtain ⟨u, hu⟩ : ∃ u : EuclideanSpace ℝ (Fin 3), A u ≠ 0 := by
    by_contra! h
    exact hne (ContinuousLinearMap.ext h)
  set v' : EuclideanSpace ℝ (Fin 3) := v with hv'
  intro z
  obtain ⟨a, b⟩ := (z : ℝ × ℝ)
  refine ⟨(a / A u) • u + ((b - a / A u * B u) / B v') • v',
    (mfderiv_pair_apply hf hg _).trans ?_⟩
  show (A _, B _) = (a, b)
  simp only [map_add, map_smul, smul_eq_mul]
  rw [show A v' = 0 from hv, div_mul_cancel₀ a hu, div_mul_cancel₀ _ (show B v' ≠ 0 from hgv)]
  simp

omit [IsManifold (𝓡 3) ∞ N] in
/-- The second of two functions with submersive pair is regular. -/
theorem mfderiv_ne_zero_of_surjective_pair {f g : N → ℝ} {x : N}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x) (hg : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) g x)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, g y)) x)) :
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ) g x ≠ 0 := fun h0 => by
  obtain ⟨v, hv⟩ := h ((0 : ℝ), (1 : ℝ))
  have h1 := congrArg Prod.snd ((mfderiv_pair_apply hf hg v).symm.trans hv)
  rw [h0] at h1
  exact zero_ne_one (show (0 : ℝ) = 1 from h1)

/-- Through every point runs a curve with given velocity, seen by all differentiable functions. -/
theorem exists_curve_hasDerivAt (x : N) (v : TangentSpace (𝓡 3) x) :
    ∃ c : ℝ → N, c 0 = x ∧ ContinuousAt c 0 ∧ ∀ f : N → ℝ,
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) f x →
        HasDerivAt (f ∘ c) (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f x v) 0 := by
  set e := chartAt (EuclideanSpace ℝ (Fin 3)) x
  set u : EuclideanSpace ℝ (Fin 3) := v
  have hxe : x ∈ e.source := mem_chart_source _ x
  have hline : HasDerivAt (fun t : ℝ => e x + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add (e x)
  refine ⟨fun t => e.symm (e x + t • u), by simp [e.left_inv hxe],
    (e.continuousAt_symm (e.map_source hxe)).comp_of_eq hline.continuousAt (by simp),
    fun f hf => ?_⟩
  have hd : DifferentiableAt ℝ (f ∘ e.symm) (e x) := by
    refine mdifferentiableAt_iff_differentiableAt.1 (MDifferentiableAt.comp (e x) ?_
      ((mdifferentiable_chart x).symm.mdifferentiableAt (e.map_source hxe)))
    rwa [e.left_inv hxe]
  refine (hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hline (by simp)).congr_deriv ?_
  exact (Chartwise.mfderiv_eq_fderiv_chartAt hf u).symm

/-- Along a field keeping the level of `f` and raising `a`, the function `b` does not fall at a
common zero if on the level it is not negative where `a` is positive. -/
theorem mfderiv_nonneg_of_signs [T2Space N] {f a b : N → ℝ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f) (ha : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ a)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ b) {Y : (y : N) → TangentSpace (𝓡 3) y} {K V : Set N}
    (hY : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y ↦ (⟨y, Y y⟩ : TangentBundle (𝓡 3) N))
    (hK : IsCompact K) (hYK : ∀ y ∉ K, Y y = 0) (hV : IsOpen V) {x : N} (hx : x ∈ V)
    (hYV : ∀ y ∈ V,
      mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun z => (f z, a z)) y (Y y) = ((0 : ℝ), (1 : ℝ)))
    (hsign : ∀ y, f y = f x → 0 < a y → 0 ≤ b y) (hax : a x = 0) (hbx : b x = 0) :
    0 ≤ (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x (Y x)) := by
  obtain ⟨Φ, hΦ0, -, hint, -⟩ := exists_flow_of_eq_zero hY hK hYK
  have hc : Continuous fun t => Φ t x := continuous_iff_continuousAt.2 fun t =>
    (hint x t).continuousAt
  obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1
    (hc.continuousAt.preimage_mem_nhds (hV.mem_nhds (show Φ 0 x ∈ V by rwa [hΦ0])))
  have hd : ∀ t ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun s => (f (Φ s x), a (Φ s x)) - ((0 : ℝ), s)) 0 t := fun t ht => by
    have h1 := (((hf.prodMk_space ha).mdifferentiableAt (by simp)).hasMFDerivAt.comp t
      (hint x t)).hasFDerivAt
    let L : ℝ →L[ℝ] ℝ × ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, a y)) (Φ t x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (Φ t x)))
    have h3 : L 1 = ((0 : ℝ), (1 : ℝ)) :=
      (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (f y, a y)) (Φ t x))
        (one_smul ℝ (Y (Φ t x)))).trans (hYV _ (hrV ht))
    have h4 : HasFDerivAt (fun s => (f (Φ s x), a (Φ s x))) L t := h1
    have h5 : HasDerivAt (fun s => (f (Φ s x), a (Φ s x))) ((0 : ℝ), (1 : ℝ)) t := by
      simpa [h3] using h4.hasDerivAt
    simpa using h5.fun_sub ((hasDerivAt_const t (0 : ℝ)).prodMk (hasDerivAt_id' t))
  have hlev : ∀ t ∈ Metric.ball (0 : ℝ) r, f (Φ t x) = f x ∧ a (Φ t x) = t := fun t ht => by
    have h := (convex_ball (0 : ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0)
      (fun y hy => (hd y hy).hasDerivWithinAt) (fun _ _ => by simp)
      (Metric.mem_ball_self hr) ht
    simp only [zero_mul, norm_le_zero_iff, sub_eq_zero, Prod.ext_iff, Prod.fst_sub,
      Prod.snd_sub, sub_zero, hΦ0, hax] at h
    exact ⟨h.1, by linarith [h.2]⟩
  have hder : HasDerivAt (fun t => b (Φ t x))
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x (Y x)) 0 := by
    have h1 := ((hb.mdifferentiableAt (by simp)).hasMFDerivAt.comp (0 : ℝ) (hint x 0)).hasFDerivAt
    let L : ℝ →L[ℝ] ℝ := (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b (Φ 0 x)).comp
      ((1 : ℝ →L[ℝ] ℝ).smulRight (Y (Φ 0 x)))
    have h3 : L 1 = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b x (Y x)) :=
      (congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b (Φ 0 x)) (one_smul ℝ (Y (Φ 0 x)))).trans
        (congrArg (fun y => (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) b y (Y y))) (hΦ0 x))
    have h4 : HasFDerivAt (fun t => b (Φ t x)) L 0 := h1
    exact h4.hasDerivAt.congr_deriv h3
  refine ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.1 hder).mono_left
    (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun t (ht : 0 < t) => ht.ne'))) ?_
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Metric.ball_mem_nhds 0 hr)]
    with t (ht : 0 < t) htr
  obtain ⟨h1, h2⟩ := hlev t htr
  rw [slope_def_field, sub_zero, hΦ0, hbx, sub_zero]
  exact div_nonneg (hsign _ h1 (h2.symm ▸ ht)) ht.le

end Canon.Sutured

end
