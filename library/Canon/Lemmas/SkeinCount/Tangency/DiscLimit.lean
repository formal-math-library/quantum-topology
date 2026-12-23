/-
Limits of derivatives along half-disc coordinates.
-/
import Canon.Lemmas.Manifold.C1Limit
import Canon.Lemmas.SkeinCount.Tangency.HalfDisc

/-!
# Limits of derivatives along half-disc coordinates

Half-disc coordinates of a surface carry `i` to a vector field on a compact half-disc.  The
derivative of a function along this field is its vertical derivative in the coordinates, and it
converges uniformly when the functions converge with their tangent maps.

## Main results

* `Manifold.TendstoC1At.comp`: compositions of maps which converge with their tangent maps.
* `SkeinsOnBranes.NodalMap.IsHalfDiscParam.hasDerivAt_vertical`: the vertical derivative.
* `SkeinsOnBranes.NodalMap.IsHalfDiscParam.tendstoUniformlyOn`: the uniform limit.
* `SkeinsOnBranes.NodalMap.exists_isHalfDiscParam_pos`: coordinates in which two functions have
  signs.
-/

open Set Filter Topology Manifold Bundle
open scoped Manifold

noncomputable section

namespace Manifold

variable {EA : Type*} [NormedAddCommGroup EA] [NormedSpace ℝ EA] {HA : Type*} [TopologicalSpace HA]
  {IA : ModelWithCorners ℝ EA HA} {A : Type*} [TopologicalSpace A] [ChartedSpace HA A]
  [IsManifold IA 1 A]
  {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN] {HN : Type*} [TopologicalSpace HN]
  {IN : ModelWithCorners ℝ EN HN} {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
  [IsManifold IN 1 N]
  {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP] {HP : Type*} [TopologicalSpace HP]
  {IP : ModelWithCorners ℝ EP HP} {P : Type*} [TopologicalSpace P] [ChartedSpace HP P]
  [IsManifold IP 1 P]
  {Λ : Type*} {l : Filter Λ}

/-- Compositions of converging maps converge with their tangent maps. -/
theorem TendstoC1At.comp {k : Λ → N → P} {k₀ : N → P} {h : Λ → A → N} {u : A → N} {q₀ : A}
    (hk : TendstoC1At IN IP l k k₀ (u q₀)) (hh : TendstoC1At IA IN l h u q₀)
    (hk₀ : MDifferentiableAt IN IP k₀ (u q₀)) (hu : MDifferentiableAt IA IN u q₀) :
    TendstoC1At IA IP l (fun a => k a ∘ h a) (k₀ ∘ u) q₀ := by
  obtain ⟨S, hS, hkS⟩ := hk.1
  obtain ⟨R, hR, hhR⟩ := hh.1
  obtain ⟨pa, hpa, pq, hpq, hp⟩ := eventually_prod_iff.1 <|
    (hh.tendsto.eventually hS).and ((hkS.and hhR).prod_mk hR)
  have hd : ∀ {a q}, pa a → pq q → MDifferentiableAt IN IP (k a) (h a q) ∧
      MDifferentiableAt IA IN (h a) q := fun ha hq =>
    have H := hp ha hq
    ⟨H.2.1.1 _ H.1, H.2.1.2 _ H.2.2⟩
  refine ⟨⟨{q | pq q}, hpq, hpa.mono fun a ha q hq => (hd ha hq).1.comp q (hd ha hq).2⟩,
    fun v hv => ?_⟩
  subst hv
  rw [tangentMap_comp_at v hk₀ hu]
  refine ((hk.2 (tangentMap IA IN u v) rfl).comp (tendsto_fst.prodMk (hh.2 v rfl))).congr' ?_
  filter_upwards [hpa.prod_mk (((FiberBundle.continuous_proj EA (TangentSpace IA)).tendsto
    v).eventually hpq)] with p hp'
  exact (tangentMap_comp_at p.2 (hd hp'.1 hp'.2).1 (hd hp'.1 hp'.2).2).symm

/-- The tangent map of a map of class `C¹` is continuous. -/
theorem continuousAt_tangentMap {k : A → N} {v : TangentBundle IA A}
    (hk : ContMDiffAt IA IN 1 k v.proj) : ContinuousAt (tangentMap IA IN k) v := by
  obtain ⟨U, hU, hkU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by simp)).1 hk
  obtain ⟨V, hVU, hV, hv⟩ := mem_nhds_iff.1 hU
  have hπ : (TotalSpace.proj ⁻¹' V : Set (TangentBundle IA A)) ∈ 𝓝 v :=
    (hV.preimage (FiberBundle.continuous_proj EA (TangentSpace IA))).mem_nhds hv
  refine (((hkU.mono hVU).continuousOn_tangentMapWithin le_rfl hV.uniqueMDiffOn).continuousAt
    hπ).congr ?_
  filter_upwards [hπ] with w hw
  rw [tangentMapWithin, mfderivWithin_of_isOpen hV hw]
  rfl

end Manifold

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] {u : NodalMap E X} {p : u.carrier} {R : ℝ}
  {χ : ℂ → u.carrier} {τ : ℂ → EuclideanSpace ℝ (Fin 2)}
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {Λ : Type*} {l : Filter Λ}

/-- The closed half-disc is compact. -/
theorem isCompact_halfDisc (R : ℝ) : IsCompact (halfDisc R) := by
  have h : halfDisc R = Metric.closedBall 0 R ∩ {z | 0 ≤ z.im} := by
    ext z
    simp [halfDisc]
  rw [h]
  exact (isCompact_closedBall 0 R).inter_right (isClosed_le continuous_const Complex.continuous_im)

/-- The vector of a tangent vector of a vector space. -/
private theorem continuous_tangentVector :
    Continuous fun v : TangentBundle 𝓘(ℝ, G) G => (v.2 : G) :=
  continuous_snd.comp (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, G)).continuous

omit [NormedSpace ℝ G] in
/-- Functions that converge at each point of a compact set, jointly in the point, converge
uniformly. -/
private theorem tendstoUniformlyOn_of_tendsto_prod {F : Λ → ℂ → G} {f : ℂ → G} {s : Set ℂ}
    (hs : IsCompact s) (hf : ContinuousOn f s)
    (h : ∀ z ∈ s, Tendsto (fun q : Λ × ℂ => F q.1 q.2) (l ×ˢ 𝓝[s] z) (𝓝 (f z))) :
    TendstoUniformlyOn F f l s := by
  refine (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hs).1 <|
    tendstoLocallyUniformlyOn_iff_forall_tendsto.2 fun z hz => ?_
  exact (((hf z hz).tendsto.comp tendsto_snd).prodMk_nhds (h z hz)).mono_right
    (nhds_le_uniformity _)

namespace NodalMap.IsHalfDiscParam

variable (hχ : u.IsHalfDiscParam p R χ τ)
include hχ

/-- The derivative in the direction of `I` is continuous. -/
theorem continuousOn_mfderiv {k : u.carrier → G}
    (hk : ∀ z ∈ halfDisc R, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, G) 1 k (χ z)) :
    ContinuousOn (fun z => (mfderiv (𝓡∂ 2) 𝓘(ℝ, G) k (χ z) (τ z) : G)) (halfDisc R) := fun z hz =>
  continuous_tangentVector.continuousAt.comp_continuousWithinAt <|
    ContinuousAt.comp_continuousWithinAt
      (f := fun z => (⟨χ z, τ z⟩ : TangentBundle (𝓡∂ 2) u.carrier))
      (continuousAt_tangentMap (hk z hz)) (hχ.continuousOn_deriv z hz)

/-- It is the vertical derivative. -/
theorem hasDerivAt_vertical {k : u.carrier → G} {z : ℂ} (hz : ‖z‖ < R) (hz' : 0 < z.im)
    (hk : MDifferentiableAt (𝓡∂ 2) 𝓘(ℝ, G) k (χ z)) :
    HasDerivAt (fun y : ℝ => k (χ ⟨z.re, y⟩)) (mfderiv (𝓡∂ 2) 𝓘(ℝ, G) k (χ z) (τ z) : G) z.im := by
  have h1 : HasFDerivAt (k ∘ χ) ((mfderiv (𝓡∂ 2) 𝓘(ℝ, G) k (χ z)).comp
      (mfderiv 𝓘(ℝ, ℂ) (𝓡∂ 2) χ z) : ℂ →L[ℝ] G) z :=
    hasMFDerivAt_iff_hasFDerivAt.1 <| hk.hasMFDerivAt.comp z
      ((hχ.contMDiffAt z hz hz').mdifferentiableAt (by simp)).hasMFDerivAt
  have h2 : HasDerivAt (fun y : ℝ => (⟨z.re, y⟩ : ℂ)) Complex.I z.im := by
    have h := ((Complex.ofRealCLM.hasDerivAt (x := z.im)).mul_const Complex.I).const_add (z.re : ℂ)
    simpa [Complex.mk_eq_add_mul_I] using h
  rw [← hχ.mfderiv_I z hz hz']
  exact h1.comp_hasDerivAt z.im h2

/-- A function that vanishes on the boundary and increases in the direction of `I` is positive
above the diameter. -/
theorem pos_of_mfderiv_pos {g : u.carrier → ℝ}
    (hg : ∀ z ∈ halfDisc R, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 g (χ z))
    (hg₀ : ∀ x : ℝ, |x| ≤ R → g (χ x) = 0)
    (hg' : ∀ z ∈ halfDisc R, 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (χ z) (τ z)))
    {z : ℂ} (hz : ‖z‖ < R) (hz' : 0 < z.im) : 0 < g (χ z) := by
  have hs : ∀ y ∈ Icc 0 z.im, ‖(⟨z.re, y⟩ : ℂ)‖ < R := fun y hy => by
    refine lt_of_le_of_lt ?_ hz
    rw [Complex.norm_def, Complex.norm_def, Complex.normSq_mk, Complex.normSq_apply]
    gcongr
    exacts [hy.1, hy.2, hy.2]
  have hd : ∀ y ∈ Icc 0 z.im, (⟨z.re, y⟩ : ℂ) ∈ halfDisc R := fun y hy => ⟨(hs y hy).le, hy.1⟩
  have hm : StrictMonoOn (fun y : ℝ => g (χ ⟨z.re, y⟩)) (Icc 0 z.im) := by
    have hc : Continuous fun y : ℝ => (⟨z.re, y⟩ : ℂ) := by
      simp only [Complex.mk_eq_add_mul_I]
      fun_prop
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun y hy => ?_) fun y hy => ?_
    · exact ContinuousAt.comp_continuousWithinAt (f := fun y : ℝ => χ ⟨z.re, y⟩)
        (hg _ (hd y hy)).continuousAt ((hχ.continuousOn.comp hc.continuousOn hd) y hy)
    · rw [interior_Icc] at hy
      have hy' := Ioo_subset_Icc_self hy
      rw [(hχ.hasDerivAt_vertical (z := ⟨z.re, y⟩) (hs y hy') hy.1
        ((hg _ (hd y hy')).mdifferentiableAt (by simp))).deriv]
      exact hg' _ (hd y hy')
  exact (hg₀ z.re ((Complex.abs_re_le_norm z).trans hz.le)).symm.trans_lt
    (hm (left_mem_Icc.2 hz'.le) (right_mem_Icc.2 hz'.le) hz')

/-- Maps which converge with their tangent maps converge uniformly with these derivatives. -/
theorem tendstoUniformlyOn {k : Λ → u.carrier → G} {k₀ : u.carrier → G}
    (hk : ∀ z ∈ halfDisc R, TendstoC1At (𝓡∂ 2) 𝓘(ℝ, G) l k k₀ (χ z))
    (hk₀ : ∀ z ∈ halfDisc R, ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, G) 1 k₀ (χ z)) :
    TendstoUniformlyOn (fun a z => k a (χ z)) (fun z => k₀ (χ z)) l (halfDisc R) ∧
      TendstoUniformlyOn (fun a z => (mfderiv (𝓡∂ 2) 𝓘(ℝ, G) (k a) (χ z) (τ z) : G))
        (fun z => (mfderiv (𝓡∂ 2) 𝓘(ℝ, G) k₀ (χ z) (τ z) : G)) l (halfDisc R) := by
  refine ⟨tendstoUniformlyOn_of_tendsto_prod (isCompact_halfDisc R)
      (fun z hz => (hk₀ z hz).continuousAt.comp_continuousWithinAt (hχ.continuousOn z hz))
      fun z hz => (hk z hz).tendsto.comp (tendsto_id.prodMap (hχ.continuousOn z hz)),
    tendstoUniformlyOn_of_tendsto_prod (isCompact_halfDisc R) (hχ.continuousOn_mfderiv hk₀)
      fun z hz => ?_⟩
  exact (continuous_tangentVector.tendsto _).comp <| ((hk z hz).2 ⟨χ z, τ z⟩ rfl).comp
    (tendsto_id.prodMap (hχ.continuousOn_deriv z hz))

end NodalMap.IsHalfDiscParam

/-- Half-disc coordinates are such in every smaller half-disc. -/
theorem NodalMap.IsHalfDiscParam.mono {u : NodalMap E X} {p : u.carrier} {R R' : ℝ}
    {χ : ℂ → u.carrier} {τ : ℂ → EuclideanSpace ℝ (Fin 2)} (hχ : u.IsHalfDiscParam p R χ τ)
    (h₀ : 0 < R') (h : R' ≤ R) : u.IsHalfDiscParam p R' χ τ :=
  have hs : halfDisc R' ⊆ halfDisc R := fun _ hz => ⟨hz.1.trans h, hz.2⟩
  { pos := h₀
    map_zero := hχ.map_zero
    injOn := hχ.injOn.mono hs
    continuousOn := hχ.continuousOn.mono hs
    isOpen_image := fun r hr => hχ.isOpen_image r (hr.trans h)
    mem_interior_iff := fun z hz => hχ.mem_interior_iff z (hs hz)
    continuousOn_deriv := hχ.continuousOn_deriv.mono hs
    contMDiffAt := fun z hz => hχ.contMDiffAt z (hz.trans_le h)
    mfderiv_I := fun z hz => hχ.mfderiv_I z (hz.trans_le h)
    det_pos := fun z hz => hχ.det_pos z (hz.trans_le h)
    inward := fun x hx => hχ.inward x (hx.trans h)
    hasMFDerivAt_real := hχ.hasMFDerivAt_real }

/-- **Half-disc coordinates with signs.**  Let `f` vanish at the boundary point and increase along
the boundary, and let `g` increase along the vectors that point inward.  In small half-disc
coordinates `f` has the sign of the point of the diameter and `g` increases in the direction of
`I`. -/
theorem NodalMap.exists_isHalfDiscParam_pos (u : NodalMap E X) {p : u.carrier}
    (hp : p ∈ (𝓡∂ 2).boundary u.carrier) {N : Set u.carrier} (hN : N ∈ 𝓝 p) {f g : u.carrier → ℝ}
    (hf : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 f p) (hf₀ : f p = 0)
    (hf' : 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f p
      (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))))
    (hg : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, ℝ) 1 g p)
    (hg' : ∀ w : EuclideanSpace ℝ (Fin 2), 0 < w 0 →
      0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g p w)) :
    ∃ R χ τ, u.IsHalfDiscParam p R χ τ ∧ MapsTo χ (halfDisc R) N ∧
      (∀ z ∈ halfDisc R, 0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (χ z) (τ z))) ∧
      ∀ x : ℝ, x ≠ 0 → |x| ≤ R → 0 < x * f (χ x) := by
  obtain ⟨R, χ, τ, hχ, hR⟩ := u.exists_isHalfDiscParam hp
    (inter_mem hN ((contMDiffAt_iff_contMDiffAt_nhds (by simp)).1 hg))
  obtain rfl := hχ.map_zero
  have h0 : (0 : ℂ) ∈ halfDisc R := by simp [halfDisc, hχ.pos.le]
  have h1 : ∀ᶠ z in 𝓝[halfDisc R] (0 : ℂ),
      0 < (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) g (χ z) (τ z)) :=
    (hχ.continuousOn_mfderiv (k := g) (fun z hz => (hR hz).2) 0 h0).eventually_const_lt <|
      hg' _ (by simpa using hχ.inward 0 (by simpa using hχ.pos.le))
  have h2 : ∀ᶠ x : ℝ in 𝓝 0, x ≠ 0 → 0 < x * f (χ x) := by
    have hd : HasDerivAt (fun x : ℝ => f (χ x)) (show ℝ from mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (χ 0)
        (EuclideanSpace.single 1 1 : EuclideanSpace ℝ (Fin 2))) 0 := by
      let K : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ) f (χ 0)
      have h : HasFDerivAt (fun x : ℝ => f (χ x))
          (K.comp (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single 1 1))) 0 :=
        hasMFDerivAt_iff_hasFDerivAt.1 <| HasMFDerivAt.comp (0 : ℝ)
          (hf.mdifferentiableAt (by simp)).hasMFDerivAt hχ.hasMFDerivAt_real
      exact h.hasDerivAt.congr_deriv (congrArg K (one_smul ℝ _))
    refine eventually_nhdsWithin_iff.1 ?_
    filter_upwards [(hasDerivAt_iff_tendsto_slope.1 hd).eventually_const_lt hf',
      self_mem_nhdsWithin] with x hx hx0
    rw [slope_def_field, Complex.ofReal_zero, hf₀, sub_zero, sub_zero] at hx
    rw [← div_mul_cancel₀ (f (χ x)) hx0, mul_left_comm]
    exact mul_pos hx (mul_self_pos.2 hx0)
  obtain ⟨ε, hε, h1⟩ := Metric.mem_nhdsWithin_iff.1 h1
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff_ball.1 h2
  have hpos : 0 < min R (min ε δ / 2) := lt_min hχ.pos (half_pos (lt_min hε hδ))
  have hlt {r : ℝ} (hr : r ≤ min R (min ε δ / 2)) : r ≤ R ∧ r < ε ∧ r < δ := by
    have h := (hr.trans (min_le_right _ _)).trans_lt (half_lt_self (lt_min hε hδ))
    exact ⟨hr.trans (min_le_left _ _), lt_min_iff.1 h⟩
  refine ⟨_, χ, τ, hχ.mono hpos (min_le_left _ _), fun z hz => (hR ⟨(hlt hz.1).1, hz.2⟩).1,
    fun z hz => h1 ⟨by simpa using (hlt hz.1).2.1, (hlt hz.1).1, hz.2⟩, fun x hx0 hx => ?_⟩
  exact h2 x (by simpa using (hlt hx).2.2) hx0

end SkeinsOnBranes
