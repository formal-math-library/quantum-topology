/-
The solid tori on the two sides of a band, seen by a level cut in spanning arcs.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.ArcFamily
import Canon.Lemmas.Manifold3.SeifertIsotopy.LevelFaces.Side
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.BandMap
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.Atlas

/-!
# The sides of a band

A band whose edges wrap a knot cuts the manifold into two open solid tori, and each is glued to
it along the boundary of a closed one, which the band covers once off its edges. Near a point
inside the band there are only the band and the two sides, so a level that is regular on the band
has points of both sides near each of its points there, and near an arc of the level on the band
the level meets the band in the arcs alone. Thus the solid torus is a side of the graph of arcs.

## Main definitions

* `Manifold3.SeifertIsotopy.IsStripSide`: one side, glued from a solid torus.
* `Manifold3.SeifertIsotopy.IsBandGraph`: a level cut by its spanning arcs on the band.

## Main results

* `Manifold3.SeifertIsotopy.exists_band_halves`: coordinates at a point inside the band.
* `Manifold3.SeifertIsotopy.mem_closure_level`: the level reaches both sides there.
* `Manifold3.SeifertIsotopy.IsBandGraph.eventually_mem_graph`: near an arc the band meets the
  level in the arcs.
* `Manifold3.SeifertIsotopy.IsStripSide.isGraphSide`
-/

open Set Function Topology Filter Port
open scoped Manifold ContDiff unitInterval

noncomputable section

namespace Manifold3.SeifertIsotopy

open Thin Surface

/-- The closed strip. -/
def strip : Set (ℝ × ℝ) :=
  {z | |z.1| ≤ 1}

/-- A side `U` of the band `a`, glued from the solid torus by `Φ`: the boundary of the solid torus
lies on the band by `ψ`, which runs `q` times round in a period and joins the right edge to the
left one moved by `δ` with a turn `t`. -/
structure IsStripSide {M : Type*} [TopologicalSpace M] (a : ℝ × ℝ → M) (U : Set M)
    (Φ : C(SolidTorus, M)) (ψ : C(ℝ × ℝ, Cover)) (δ : ℝ) (q t : ℤ) : Prop where
  isOpenEmbedding : IsOpenEmbedding fun x : openSolidTorus => Φ x
  image_eq : Φ '' openSolidTorus = U
  boundary_notMem : ∀ x ∉ openSolidTorus, Φ x ∉ U
  boundary : ∀ z ∈ strip, coverMap (ψ z) ∉ openSolidTorus
  lift : ∀ z ∈ strip, Φ (coverMap (ψ z)) = a z
  surj : ∀ x ∉ openSolidTorus, ∃ z ∈ strip, coverMap (ψ z) = x
  period : ∀ z, ψ (z + (0, 1)) = shift q (ψ z)
  seam : ∀ θ : ℝ, ψ (1, θ) = shift t (ψ (-1, θ + δ))
  injective : ∀ θ θ' : ℝ, coverMap (ψ (-1, θ)) = coverMap (ψ (-1, θ')) → ∃ k : ℤ, θ' = θ + k

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M} {U U' : Set M}

omit [IsManifold (𝓡 3) ∞ M] in
/-- Each edge point of a band is on the knot. -/
theorem edge_mem_range (B : IsBandMap γ α a) {z : ℝ × ℝ} (hz : |z.1| = 1) : a z ∈ range γ := by
  obtain ⟨x, θ⟩ := z
  rcases (abs_eq zero_le_one).1 hz with rfl | rfl
  · obtain ⟨c, hc⟩ := B.right_edge
    exact ⟨_, (hc θ).symm⟩
  · exact ⟨_, (B.left_edge θ).symm⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- The band repeats itself along the strip. -/
theorem band_add_int (B : IsBandMap γ α a) (z : ℝ × ℝ) (k : ℤ) : a (z + (0, (k : ℝ))) = a z := by
  have h := B.period.zsmul k z
  simpa using h

omit [IsManifold (𝓡 3) ∞ M] in
/-- A point of the band is the image of a point of the strip in a given period. -/
theorem exists_rep (B : IsBandMap γ α a) {p : M} (hp : p ∈ a '' strip) (r : ℝ) :
    ∃ z ∈ strip, z.2 ∈ Icc r (r + 1) ∧ a z = p := by
  obtain ⟨⟨x, θ⟩, hz, rfl⟩ := hp
  refine ⟨(x, θ) + (0, ((-⌊θ - r⌋ : ℤ) : ℝ)), by simpa [strip] using hz, ?_, band_add_int B _ _⟩
  have h1 := Int.floor_le (θ - r)
  have h2 := Int.lt_floor_add_one (θ - r)
  simp only [Prod.mk_add_mk, Int.cast_neg, mem_Icc]
  constructor <;> linarith

omit [IsManifold (𝓡 3) ∞ M] in
/-- An interior point of the band is met by one point of the strip in each period. -/
theorem eq_add_int_of_eq (B : IsBandMap γ α a) {z z' : ℝ × ℝ} (hz : |z.1| < 1) (hz' : z' ∈ strip)
    (h : a z' = a z) : ∃ k : ℤ, z' = z + (0, (k : ℝ)) := by
  have h1 : |z'.1| < 1 := lt_of_le_of_ne hz' fun h1 =>
    B.interior_off z hz (h ▸ edge_mem_range B h1)
  exact B.interior_injective z z' hz h1 h.symm

variable [T2Space M]

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Coordinates at a point inside a band**, in which the band is the plane `r = 0`. -/
theorem exists_band_halves (B : IsBandMap γ α a) {z₀ : ℝ × ℝ} (hz₀ : |z₀.1| < 1) :
    ∃ e : OpenPartialHomeomorph ((ℝ × ℝ) × ℝ) M, (z₀, (0 : ℝ)) ∈ e.source ∧
      e (z₀, 0) = a z₀ ∧ (∀ p ∈ e.source, p.2 = 0 → e p = a p.1) ∧
      (∀ p ∈ e.source, |p.1.1| < 1) ∧ ∀ p ∈ e.source, e p ∈ a '' strip → p.2 = 0 := by
  classical
  set x₀ := a z₀
  set φ := extChartAt (𝓡 3) x₀
  set A : ℝ × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) a z₀
  have hA : Injective A := B.immersed z₀ hz₀.le
  obtain ⟨v, hv⟩ : ∃ v, v ∉ LinearMap.range A.toLinearMap := by
    by_contra! hall
    have h2 := LinearMap.finrank_range_of_inj (f := A.toLinearMap) hA
    rw [show LinearMap.range A.toLinearMap = ⊤ from Submodule.eq_top_iff'.2 hall, finrank_top] at h2
    simp at h2
  set D : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    A.coprod (ContinuousLinearMap.toSpanSingleton ℝ v)
  have hD : Injective D := (injective_iff_map_eq_zero _).2 fun u hu => by
    have hu' : A u.1 + u.2 • v = 0 := hu
    have h2 : u.2 = 0 := by_contra fun hne => hv ⟨-(u.2⁻¹) • u.1, by
      show A (-(u.2⁻¹) • u.1) = v
      rw [map_smul, eq_neg_of_add_eq_zero_left hu', smul_neg, neg_smul, neg_neg, inv_smul_smul₀ hne]⟩
    rw [h2, zero_smul, add_zero] at hu'
    exact Prod.ext (hA (hu'.trans (map_zero A).symm)) h2
  let L : ((ℝ × ℝ) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    (LinearEquiv.ofBijective D.toLinearMap ⟨hD,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hD⟩)
      |>.toContinuousLinearEquiv
  -- the band in the chart
  have hnear : ∀ᶠ z in 𝓝 z₀, a z ∈ φ.source :=
    B.smooth.continuous.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds x₀)
  have hg : HasStrictFDerivAt (fun z => φ (a z)) A z₀ := by
    have hsm : ContDiffAt ℝ ∞ (fun z => φ (a z)) z₀ := contMDiffAt_iff_contDiffAt.1
      (contMDiffAt_extChartAt.comp z₀ (B.smooth z₀))
    have h2 := hsm.hasStrictFDerivAt (by simp)
    have h4 := ((B.smooth.mdifferentiable (by simp)) z₀).hasMFDerivAt.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
      PartialEquiv.refl_coe, ModelWithCorners.range_eq_univ, id_eq, comp_id] at h4
    have h5 : HasFDerivWithinAt (fun z => φ (a z)) A univ z₀ := h4
    rwa [(hasFDerivWithinAt_univ.1 h5).fderiv] at h2
  set f : (ℝ × ℝ) × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => φ (a p.1) + p.2 • v
  have hf : HasStrictFDerivAt f (L : (ℝ × ℝ) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (z₀, 0) := by
    have h1 := hg.comp ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ) (hasStrictFDerivAt_fst (𝕜 := ℝ)
      (p := ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ)))
    have h2 := (hasStrictFDerivAt_snd (p := ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ)) (𝕜 := ℝ)).smul_const v
    refine (h1.add h2).congr_fderiv (ContinuousLinearMap.ext fun u => ?_)
    rfl
  -- the other points of the band
  let C : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin 3)) :=
    { toPartialEquiv := φ
      open_source := isOpen_extChartAt_source _
      open_target := isOpen_extChartAt_target _
      continuousOn_toFun := continuousOn_extChartAt _
      continuousOn_invFun := continuousOn_extChartAt_symm _ }
  set e₀ := (hf.toOpenPartialHomeomorph f).trans C.symm
  have hmem0 : (z₀, (0 : ℝ)) ∈ e₀.source := by
    refine ⟨hf.mem_toOpenPartialHomeomorph_source, ?_⟩
    show f (z₀, 0) ∈ φ.target
    simp only [f, zero_smul, add_zero]
    exact φ.map_source (mem_extChartAt_source x₀)
  have he0 : ∀ p ∈ e₀.source, a p.1 ∈ φ.source → p.2 = 0 → e₀ p = a p.1 := fun p _ hs hp0 => by
    show φ.symm (f p) = a p.1
    simp only [f, hp0, zero_smul, add_zero]
    exact φ.left_inv hs
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem (e₀.open_source.mem_nhds hmem0)
    ((continuous_fst.continuousAt (x := ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ))).preimage_mem_nhds
      (inter_mem hnear ((continuous_fst.abs.isOpen_preimage _ isOpen_Iio).mem_nhds hz₀))))
  -- points of the strip away from the centre do not come near it
  set K : Set (ℝ × ℝ) := (Icc (-1 : ℝ) 1 ×ˢ Icc (z₀.2 - 1 / 2) (z₀.2 - 1 / 2 + 1)) \
    Metric.ball z₀ (η / 2)
  have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).diff Metric.isOpen_ball
  have hKx : x₀ ∉ a '' K := by
    rintro ⟨z, ⟨⟨hz1, hz2⟩, hzN⟩, hz⟩
    obtain ⟨k, rfl⟩ := eq_add_int_of_eq B hz₀ (abs_le.2 hz1) hz
    simp only [Prod.snd_add, mem_Icc] at hz2
    have hk : k = 0 := by
      have h1 : (k : ℝ) < 1 := by linarith [hz2.2]
      have h2 : (-1 : ℝ) < k := by linarith [hz2.1]
      have h1' : k < 1 := by exact_mod_cast h1
      have h2' : -1 < k := by exact_mod_cast h2
      omega
    subst hk
    exact hzN (by simpa using half_pos hη)
  have hopen : IsOpen (e₀.source ∩ e₀ ⁻¹' (a '' K)ᶜ ∩ Metric.ball (z₀, (0 : ℝ)) η) :=
    (e₀.continuousOn.isOpen_inter_preimage e₀.open_source
      (hK.image B.smooth.continuous).isClosed.isOpen_compl).inter Metric.isOpen_ball
  refine ⟨e₀.restrOpen _ hopen, ⟨hmem0, ⟨hmem0, ?_⟩, Metric.mem_ball_self hη⟩, ?_, ?_, ?_, ?_⟩
  · show e₀ (z₀, 0) ∉ a '' K
    rw [he0 _ hmem0 (mem_extChartAt_source x₀) rfl]
    exact hKx
  · exact he0 _ hmem0 (mem_extChartAt_source x₀) rfl
  · rintro p ⟨hp, -, hpη⟩ hp0
    exact he0 p hp (hball hpη).2.1 hp0
  · rintro p ⟨-, -, hpη⟩
    exact (hball hpη).2.2
  · rintro p ⟨hp, ⟨-, hpK⟩, hpη⟩ hband
    obtain ⟨z, hz, hzI, hze⟩ := exists_rep B hband (z₀.2 - 1 / 2)
    have hzball : z ∈ Metric.ball z₀ (η / 2) :=
      by_contra fun hne => hpK ⟨z, ⟨⟨abs_le.1 hz, hzI⟩, hne⟩, hze⟩
    have hzη : ((z, (0 : ℝ)) : (ℝ × ℝ) × ℝ) ∈ Metric.ball (z₀, (0 : ℝ)) η := by
      rw [Metric.mem_ball, Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
      linarith [Metric.mem_ball.1 hzball]
    obtain ⟨hzs, hzφ, -⟩ := hball hzη
    exact congrArg Prod.snd (e₀.injOn hp hzs ((hze.symm).trans (he0 _ hzs hzφ rfl).symm))

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A level regular on the band reaches a side at each point inside the band where the side
does.** -/
theorem mem_closure_level {h : M → ℝ} {t : ℝ} (hh : Continuous h) (B : IsBandMap γ α a)
    (hreg : IsRegularLevel (h ∘ a) t) (hU : IsOpen U) (hU' : IsOpen U') (hUU : Disjoint U U')
    (hcompl : U ∪ U' = (a '' strip)ᶜ) {z₀ : ℝ × ℝ} (hz₀ : |z₀.1| < 1)
    (hcl : a z₀ ∈ closure U) {x : {y : M // h y = t}} (hx : (x : M) = a z₀) :
    x ∈ closure (Subtype.val ⁻¹' U) := by
  obtain ⟨e, hes, hex, hezero, hein, heband⟩ := exists_band_halves B hz₀
  have hgt : (h ∘ a) z₀ = t := by
    show h (a z₀) = t
    rw [← hx]
    exact x.2
  -- a direction along the band across the level
  set g := h ∘ a
  obtain ⟨d, hd⟩ : ∃ d, fderiv ℝ g z₀ d ≠ 0 := by
    by_contra! hne
    exact hreg.regular z₀ hz₀.le hgt (ContinuousLinearMap.ext hne)
  obtain ⟨η, hη, hball⟩ := Metric.isOpen_iff.1 e.open_source _ hes
  set Bη : Set ((ℝ × ℝ) × ℝ) := Metric.ball (z₀, (0 : ℝ)) η
  -- one half of a ball is in the side
  have hhalf : ∀ C : Set ((ℝ × ℝ) × ℝ), IsPreconnected C → C ⊆ Bη → (∀ p ∈ C, p.2 ≠ 0) →
      ∀ p ∈ C, e p ∈ U → e '' C ⊆ U := fun C hC hsub hne p hp hpU => by
    refine (hC.image e (e.continuousOn.mono (hsub.trans hball))).subset_left_of_subset_union hU hU'
      hUU ?_ ⟨_, mem_image_of_mem e hp, hpU⟩
    rw [hcompl]
    rintro _ ⟨q, hq, rfl⟩ hband
    exact hne q hq (heband q (hball (hsub hq)) hband)
  obtain ⟨sg, hsg, hsgU⟩ : ∃ sg : ℝ, sg ≠ 0 ∧ ∀ p ∈ Bη, 0 < sg * p.2 → e p ∈ U := by
    obtain ⟨_, ⟨p, hp, rfl⟩, hpU⟩ := mem_closure_iff_nhds.1 hcl (e '' Bη) (by
      rw [← hex]
      exact (e.isOpen_image_of_subset_source Metric.isOpen_ball hball).mem_nhds
        (mem_image_of_mem e (Metric.mem_ball_self hη)))
    have hp0 : p.2 ≠ 0 := fun h0 => by
      have h1 : e p ∈ a '' strip := by
        rw [hezero p (hball hp) h0]
        exact mem_image_of_mem a (hein p (hball hp)).le
      exact hcompl.subset (Or.inl hpU) h1
    refine ⟨p.2, hp0, fun q hq hpos => ?_⟩
    have hconv : Convex ℝ (Bη ∩ {q | 0 < p.2 * q.2}) := (convex_ball _ _).inter
      (convex_halfSpace_gt (f := fun q : (ℝ × ℝ) × ℝ => p.2 * q.2)
        ⟨fun u v => by simp [mul_add], fun c u => by simp [mul_left_comm]⟩ 0)
    exact hhalf _ hconv.isPreconnected inter_subset_left
      (fun q hq h0 => by simpa [h0] using hq.2) p ⟨hp, mul_self_pos.2 hp0⟩ hpU
      (mem_image_of_mem e ⟨hq, hpos⟩)
  rw [mem_closure_iff_nhds]
  intro N hN
  rw [nhds_subtype_eq_comap, mem_comap] at hN
  obtain ⟨N', hN', hNN⟩ := hN
  obtain ⟨ρ, hρ, hρsub⟩ := Metric.mem_nhds_iff.1
    (inter_mem (Metric.ball_mem_nhds ((z₀, (0 : ℝ)) : (ℝ × ℝ) × ℝ) hη)
      ((e.continuousAt hes).preimage_mem_nhds (show N' ∈ 𝓝 (e (z₀, 0)) by rwa [hex, ← hx])))
  -- on the band the height changes sign along the direction
  have hder : HasDerivAt (fun s : ℝ => g (z₀ + s • d) - t) (fderiv ℝ g z₀ d) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => z₀ + s • d) d 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const d).const_add z₀
    exact ((hreg.smooth.differentiable (by simp) z₀).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) h1
      (by simp)).sub_const t
  have hsign : ∀ᶠ s in 𝓝[≠] (0 : ℝ), 0 < (g (z₀ + s • d) - t) / s * fderiv ℝ g z₀ d := by
    have h1 := ((hasDerivAt_iff_tendsto_slope.1 hder).mul_const (fderiv ℝ g z₀ d)).eventually
      (lt_mem_nhds (mul_self_pos.2 hd))
    filter_upwards [h1] with s hs
    simpa [slope_def_field, hgt] using hs
  obtain ⟨s, hs, hsρ⟩ : ∃ s > 0, ((0 < (g (z₀ + s • d) - t) / s * fderiv ℝ g z₀ d) ∧
      0 < (g (z₀ + (-s) • d) - t) / -s * fderiv ℝ g z₀ d) ∧
      s * ‖d‖ < ρ / 2 := by
    have hneg : Tendsto (fun s : ℝ => -s) (𝓝[>] 0) (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨(continuous_neg.tendsto' 0 0 neg_zero).mono_left
        nhdsWithin_le_nhds, eventually_nhdsWithin_of_forall fun s hs => neg_ne_zero.2 hs.ne'⟩
    have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, s * ‖d‖ < ρ / 2 :=
      ((continuous_mul_const ‖d‖).tendsto' 0 0 (zero_mul _)).mono_left nhdsWithin_le_nhds
        |>.eventually (gt_mem_nhds (half_pos hρ))
    obtain ⟨s, hs⟩ := (((hsign.filter_mono (nhdsWithin_mono 0
      fun s (hs : s ∈ Ioi (0 : ℝ)) => ne_of_gt hs)).and
      (hneg.eventually hsign)).and h3 |>.and self_mem_nhdsWithin).exists
    exact ⟨s, hs.2, hs.1⟩
  -- nearby in the half
  have hin : ∀ u : ℝ, |u| ≤ s → ∀ r : ℝ, |r| < ρ →
      ((z₀ + u • d, r) : (ℝ × ℝ) × ℝ) ∈ Metric.ball (z₀, (0 : ℝ)) ρ := fun u hu r hr => by
    rw [Metric.mem_ball, Prod.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_eq_abs, Real.dist_eq, sub_zero]
    refine max_lt ?_ hr
    nlinarith [mul_le_mul_of_nonneg_right hu (norm_nonneg d)]
  have hcts : ∀ u : ℝ, |u| ≤ s →
      ContinuousAt (fun r : ℝ => h (e (z₀ + u • d, r))) 0 := fun u hu =>
    hh.continuousAt.comp ((e.continuousAt (hball (hρsub (hin u hu 0 (by simpa using hρ))).1)).comp
      (by fun_prop : ContinuousAt (fun r : ℝ => ((z₀ + u • d, r) : (ℝ × ℝ) × ℝ)) 0))
  have hval : ∀ u : ℝ, |u| ≤ s → h (e (z₀ + u • d, 0)) = g (z₀ + u • d) := fun u hu => by
    rw [hezero _ (hball (hρsub (hin u hu 0 (by simpa using hρ))).1) rfl]
    rfl
  obtain ⟨r, hrsg, hrρ, hr1, hr2⟩ : ∃ r : ℝ, 0 < sg * r ∧ |r| < ρ ∧
      0 < (h (e (z₀ + s • d, r)) - t) * fderiv ℝ g z₀ d ∧
      (h (e (z₀ + (-s) • d, r)) - t) * fderiv ℝ g z₀ d < 0 := by
    have hp : 0 < (g (z₀ + s • d) - t) * fderiv ℝ g z₀ d := by
      have := mul_pos hsρ.1.1 hs
      rwa [mul_comm ((g (z₀ + s • d) - t) / s), mul_assoc, div_mul_cancel₀ _ hs.ne', mul_comm] at this
    have hn : (g (z₀ + (-s) • d) - t) * fderiv ℝ g z₀ d < 0 := by
      have := mul_neg_of_pos_of_neg hsρ.1.2 (neg_neg_of_pos hs)
      rwa [mul_comm ((g (z₀ + (-s) • d) - t) / -s), mul_assoc,
        div_mul_cancel₀ _ (neg_ne_zero.2 hs.ne'), mul_comm] at this
    have e1 : ∀ᶠ r in 𝓝 (0 : ℝ), 0 < (h (e (z₀ + s • d, r)) - t) * fderiv ℝ g z₀ d :=
      (((hcts s (abs_of_pos hs).le).sub continuousAt_const).mul continuousAt_const).eventually
        (lt_mem_nhds (by
          show 0 < (h (e (z₀ + s • d, 0)) - t) * _
          rwa [hval s (abs_of_pos hs).le]))
    have e2 : ∀ᶠ r in 𝓝 (0 : ℝ), (h (e (z₀ + (-s) • d, r)) - t) * fderiv ℝ g z₀ d < 0 :=
      (((hcts (-s) (by simp [abs_of_pos hs])).sub continuousAt_const).mul
        continuousAt_const).eventually
        (gt_mem_nhds (by
          show (h (e (z₀ + (-s) • d, 0)) - t) * _ < 0
          rwa [hval (-s) (by simp [abs_of_pos hs])]))
    obtain ⟨ζ, hζ, hζball⟩ := Metric.eventually_nhds_iff.1
      ((e1.and e2).and (Metric.ball_mem_nhds (0 : ℝ) hρ))
    have hr : |sg / |sg| * (ζ / 2)| < ζ := by
      rw [abs_mul, abs_div, abs_abs, div_self (abs_ne_zero.2 hsg), one_mul, abs_of_pos (half_pos hζ)]
      linarith
    obtain ⟨⟨g1, g2⟩, g3⟩ := hζball (show dist (sg / |sg| * (ζ / 2)) 0 < ζ by
      rwa [dist_zero_right, Real.norm_eq_abs])
    refine ⟨sg / |sg| * (ζ / 2), ?_, by
      simpa only [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using g3, g1, g2⟩
    rw [← mul_assoc]
    refine mul_pos ?_ (half_pos hζ)
    rw [← mul_div_assoc]
    exact div_pos (mul_self_pos.2 hsg) (abs_pos.2 hsg)
  have hcont : ContinuousOn (fun u : ℝ => (h (e (z₀ + u • d, r)) - t) * fderiv ℝ g z₀ d)
      (Icc (-s) s) :=
    ((hh.comp_continuousOn (e.continuousOn.comp (by fun_prop) fun u hu =>
      hball (hρsub (hin u (abs_le.2 hu) r hrρ)).1)).sub continuousOn_const).mul continuousOn_const
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc (by linarith : -s ≤ s) hcont
    (show (0 : ℝ) ∈ Icc _ _ from ⟨hr2.le, hr1.le⟩)
  obtain ⟨hpη, hpN⟩ := hρsub (hin u (abs_le.2 hu) r hrρ)
  refine ⟨⟨e (z₀ + u • d, r), sub_eq_zero.1 ((mul_eq_zero.1 hu0).resolve_right hd)⟩, hNN hpN, ?_⟩
  exact hsgU _ hpη hrsg

/-- The closed solid torus is the closure of the open one. -/
theorem dense_openSolidTorus : Dense openSolidTorus := fun x => by
  let f : ℝ → ℂ := fun r => r • (x.2 : ℂ)
  have hx : ‖(x.2 : ℂ)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2.2
  refine mem_closure_iff_nhds.2 fun N hN => ?_
  have hc : ∀ r : I, f r ∈ Metric.closedBall (0 : ℂ) 1 := fun r => by
    simp only [f, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_nonneg r.2.1]
    exact mul_le_one₀ r.2.2 (norm_nonneg _) hx
  let p : I → SolidTorus := fun r => (x.1, ⟨f r, hc r⟩)
  have hp : Continuous p := continuous_const.prodMk
    ((continuous_subtype_val.smul continuous_const).subtype_mk _)
  have h1 : p 1 = x := Prod.ext rfl (Subtype.ext (by simp [p, f]))
  obtain ⟨η, hη, hηN⟩ := Metric.mem_nhds_iff.1 (hp.continuousAt.preimage_mem_nhds (h1.symm ▸ hN))
  have hr : 1 - min (η / 2) 1 ∈ Icc (0 : ℝ) 1 :=
    ⟨by linarith [min_le_right (η / 2) 1], by linarith [lt_min (half_pos hη) one_pos]⟩
  refine ⟨p ⟨_, hr⟩, hηN ?_, ?_⟩
  · rw [Metric.mem_ball, Subtype.dist_eq, Icc.coe_one, Real.dist_eq, abs_lt]
    constructor <;> linarith [min_le_left (η / 2) 1, lt_min (half_pos hη) one_pos]
  · show ‖f _‖ < 1
    simp only [f, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr.1]
    exact (mul_le_of_le_one_right hr.1 hx).trans_lt (by linarith [lt_min (half_pos hη) one_pos])

namespace IsStripSide

variable {Φ : C(SolidTorus, M)} {ψ : C(ℝ × ℝ, Cover)} {δ : ℝ} {q t₀ : ℤ}
  (hS : IsStripSide a U Φ ψ δ q t₀)
include hS

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem isOpen : IsOpen U :=
  hS.image_eq ▸ (image_eq_range Φ openSolidTorus).symm ▸ hS.isOpenEmbedding.isOpen_range

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The band is in the closure of each of its sides. -/
theorem band_subset_closure : a '' strip ⊆ closure U := by
  rintro _ ⟨z, hz, rfl⟩
  rw [← hS.lift z hz, ← hS.image_eq]
  exact image_closure_subset_closure_image Φ.continuous
    (mem_image_of_mem Φ (dense_openSolidTorus _))

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Translations of the strip by periods keep the point of the solid torus. -/
theorem coverMap_add_int (z : ℝ × ℝ) (k : ℤ) :
    coverMap (ψ (z + (0, (k : ℝ)))) = coverMap (ψ z) := by
  have h : Periodic (fun z => coverMap (ψ z)) ((0, 1) : ℝ × ℝ) := fun z => by
    show coverMap (ψ (z + (0, 1))) = coverMap (ψ z)
    rw [hS.period, coverMap_shift]
  simpa using h.zsmul k z

end IsStripSide

/-- The level `h = t` with its spanning arcs `c` on the band and their ends `P` on the knot. -/
structure IsBandGraph {n : ℕ} (γ : ℝ → M) (a : ℝ × ℝ → M) (h : M → ℝ) (t : ℝ) (τ : ℤ)
    (θ θ' : ℤ → ℝ) (w : ℤ → ℝ → ℝ × ℝ) (P : Finset {y : M // h y = t})
    (c : ZMod n → C(I, {y : M // h y = t})) : Prop where
  family : IsSpanningFamily (h ∘ a) t n τ θ θ' w
  regular : IsRegularLevel (h ∘ a) t
  left_zero : ∀ s, h (a (-1, s)) = t → ∃ i, θ i = s
  right_zero : ∀ s, h (a (1, s)) = t → ∃ i, θ' i = s
  vertices : ∀ v : {y : M // h y = t}, v ∈ P ↔ (v : M) ∈ range γ
  arcs : ∀ (l : ℤ) (s : I), (c l s : M) = a (w l (2 * (s : ℝ) - 1))

/-- The parameter of an arc on `[-1, 1]` at a time of the unit interval. -/
theorem time_mem (s : I) : 2 * (s : ℝ) - 1 ∈ Icc (-1 : ℝ) 1 :=
  ⟨by linarith [s.2.1], by linarith [s.2.2]⟩

/-- A whole number of periods along the arcs of a family. -/
theorem IsSpanningFamily.period_mul {g : ℝ × ℝ → ℝ} {t : ℝ} {n : ℕ} {τ : ℤ} {θ θ' : ℤ → ℝ}
    {w : ℤ → ℝ → ℝ × ℝ} (F : IsSpanningFamily g t n τ θ θ' w) (l k : ℤ) (y : ℝ) :
    w (l + k * n) y = w l y + (0, (k : ℝ)) := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, F.period, ih, add_assoc]
    push_cast
    simp
  | pred k ih =>
    have h := F.period (l + (-(k : ℤ) - 1) * n) y
    rw [show l + (-(k : ℤ) - 1) * n + n = l + -(k : ℤ) * n by ring, ih] at h
    refine add_right_cancel (b := ((0 : ℝ), (1 : ℝ))) (h.symm.trans ?_)
    push_cast
    rw [add_assoc]
    simp

namespace IsBandGraph

variable {n : ℕ} {h : M → ℝ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = t}} {c : ZMod n → C(I, {y : M // h y = t})}
  (G : IsBandGraph γ a h t τ θ θ' w P c)
include G

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [T2Space M] in
theorem mem_strip (l : ℤ) (s : I) : w l (2 * (s : ℝ) - 1) ∈ strip :=
  abs_fst_le (G.family.arc l) (time_mem s)

variable (B : IsBandMap γ α a)
include B

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- An arc is on the knot at its ends only. -/
theorem mem_range_iff {l : ℤ} {y : ℝ} (hy : y ∈ Icc (-1 : ℝ) 1) :
    a (w l y) ∈ range γ ↔ y = -1 ∨ y = 1 := by
  constructor
  · intro hr
    by_contra hne
    push Not at hne
    exact B.interior_off _ ((G.family.arc l).inside y
      ⟨lt_of_le_of_ne hy.1 (Ne.symm hne.1), lt_of_le_of_ne hy.2 hne.2⟩) hr
  · rintro (rfl | rfl)
    · exact edge_mem_range B (G.family.arc l).start
    · exact edge_mem_range B (G.family.arc l).finish

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Each vertex is the beginning of an arc. -/
theorem exists_start {v : {y : M // h y = t}} (hv : v ∈ P) : ∃ l : ℤ, c l 0 = v := by
  obtain ⟨s, hs⟩ := (G.vertices v).1 hv
  have he : a (-1, s / α) = v := by
    rw [B.left_edge, mul_div_cancel₀ _ (by exact_mod_cast (by have := B.two_le; omega : α ≠ 0)), hs]
  obtain ⟨l, hl⟩ := G.left_zero (s / α) (by rw [he]; exact v.2)
  refine ⟨l, Subtype.ext ?_⟩
  rw [G.arcs, Icc.coe_zero, mul_zero, zero_sub, G.family.left, hl, he]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- Each vertex is the end of an arc. -/
theorem exists_finish {v : {y : M // h y = t}} (hv : v ∈ P) : ∃ l : ℤ, c l 1 = v := by
  obtain ⟨s, hs⟩ := (G.vertices v).1 hv
  obtain ⟨k, hk⟩ := B.right_edge
  have he : a (1, (s - k) / α) = v := by
    rw [hk, mul_div_cancel₀ _ (by exact_mod_cast (by have := B.two_le; omega : α ≠ 0)),
      sub_add_cancel, hs]
  obtain ⟨i, hi⟩ := G.right_zero ((s - k) / α) (by rw [he]; exact v.2)
  refine ⟨(i - τ : ℤ), Subtype.ext ?_⟩
  rw [G.arcs, Icc.coe_one, mul_one, show (2 : ℝ) - 1 = 1 by norm_num, G.family.right,
    sub_add_cancel, hi, he]

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The ends of the arcs are vertices, their other points are not. -/
theorem mem_vertices_iff (l : ℤ) (s : I) : c l s ∈ P ↔ s = 0 ∨ s = 1 := by
  rw [G.vertices, G.arcs, G.mem_range_iff B (time_mem s)]
  constructor
  · rintro (h1 | h1)
    · exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith))
    · exact Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith))
  · rintro (rfl | rfl) <;> norm_num

omit [IsManifold (𝓡 3) ∞ M] [T2Space M] in
/-- The arcs are disjoint off their ends. -/
theorem interior_injective (l l' : ZMod n) {s s' : I} (h0 : 0 < s) (h1 : s < 1)
    (he : c l s = c l' s') : l = l' ∧ s = s' := by
  obtain ⟨i, rfl⟩ : ∃ i : ℤ, (i : ZMod n) = l := ⟨l.cast, ZMod.intCast_zmod_cast _⟩
  obtain ⟨i', rfl⟩ : ∃ i : ℤ, (i : ZMod n) = l' := ⟨l'.cast, ZMod.intCast_zmod_cast _⟩
  have hlt : |(w i (2 * (s : ℝ) - 1)).1| < 1 := (G.family.arc i).inside _
    ⟨by linarith [(show (0 : ℝ) < s from h0)], by linarith [(show (s : ℝ) < 1 from h1)]⟩
  have hae := congrArg Subtype.val he
  rw [G.arcs, G.arcs] at hae
  obtain ⟨k, hk⟩ := eq_add_int_of_eq B hlt (G.mem_strip i' s') hae.symm
  rw [← G.family.period_mul] at hk
  obtain ⟨hl, hs⟩ := G.family.eq_of_meet _ _ _ (time_mem s') _ (time_mem s) hk
  refine ⟨?_, (Subtype.ext (show (s' : ℝ) = s by linarith)).symm⟩
  rw [hl]
  simp

omit [IsManifold (𝓡 3) ∞ M] in
/-- **Near a point of the graph the band meets the level in the graph alone.** -/
theorem eventually_mem_graph {y : {y : M // h y = t}} (hy : y ∈ graph P c) :
    ∀ᶠ z : {y : M // h y = t} in 𝓝 y, (z : M) ∈ a '' strip → z ∈ graph P c := by
  set A : Set (ℝ × ℝ) := {z | ∃ (l : ℤ), ∃ r ∈ Icc (-1 : ℝ) 1, w l r = z}
  set Z : Set (ℝ × ℝ) := (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ∩ {z | h (a z) = t}
  have hg : Continuous fun z => h (a z) := G.regular.smooth.continuous
  have hZ : IsCompact Z := (isCompact_Icc.prod isCompact_Icc).inter_right
    (isClosed_eq hg continuous_const)
  have hB : IsCompact (Z \ A) := by
    refine hZ.of_isClosed_subset (isClosed_of_closure_subset fun z hz => ?_) sdiff_subset
    have hzZ : z ∈ Z := hZ.isClosed.closure_subset (closure_mono sdiff_subset hz)
    refine ⟨hzZ, ?_⟩
    rintro ⟨l, r, hr, rfl⟩
    obtain ⟨u, hu, huZ, huA⟩ := mem_closure_iff_nhds.1 hz _
      (eventually_mem_image G.regular (G.family.arc l) hr)
    obtain ⟨r', hr', he⟩ := hu (abs_le.2 huZ.1.1) huZ.2
    exact huA ⟨l, r', hr', he⟩
  -- the point is not a bad one
  have hyB : (y : M) ∉ a '' (Z \ A) := by
    rintro ⟨z, ⟨⟨hzR, hzt⟩, hzA⟩, hzy⟩
    by_cases hedge : |z.1| = 1
    · obtain ⟨x, θ₀⟩ := z
      rcases (abs_eq zero_le_one).1 hedge with h1 | h1 <;> simp only at h1 <;> subst h1
      · obtain ⟨i, rfl⟩ := G.right_zero θ₀ hzt
        exact hzA ⟨i - τ, 1, by simp, by rw [G.family.right, sub_add_cancel]⟩
      · obtain ⟨i, rfl⟩ := G.left_zero θ₀ hzt
        exact hzA ⟨i, -1, by simp, G.family.left i⟩
    · have hlt : |z.1| < 1 := lt_of_le_of_ne (abs_le.2 hzR.1) hedge
      obtain ⟨l, r, hr, hlr⟩ : ∃ (l : ℤ), ∃ r ∈ Icc (-1 : ℝ) 1, a (w l r) = y := by
        rcases hy with hyP | hyA
        · obtain ⟨l, hl⟩ := G.exists_start B hyP
          exact ⟨l, _, time_mem 0, (G.arcs l 0).symm.trans (congrArg Subtype.val hl)⟩
        · obtain ⟨l, s, hs⟩ := mem_iUnion.1 hyA
          rw [← ZMod.intCast_zmod_cast l] at hs
          exact ⟨l.cast, _, time_mem s, (G.arcs _ s).symm.trans (congrArg Subtype.val hs)⟩
      obtain ⟨k, hk⟩ := eq_add_int_of_eq B hlt (abs_fst_le (G.family.arc l) hr) (hlr.trans hzy.symm)
      refine hzA ⟨l + -k * n, r, hr, ?_⟩
      rw [G.family.period_mul, hk, add_assoc]
      simp
  filter_upwards [continuous_subtype_val.continuousAt.preimage_mem_nhds
    ((hB.image B.smooth.continuous).isClosed.isOpen_compl.mem_nhds hyB)] with z hz hband
  obtain ⟨u, hu, huI, hue⟩ := exists_rep B hband 0
  rw [zero_add] at huI
  obtain ⟨l, r, hr, rfl⟩ : u ∈ A := by_contra fun hA =>
    hz ⟨u, ⟨⟨⟨abs_le.1 hu, huI⟩, (congrArg h hue).trans z.2⟩, hA⟩, hue⟩
  refine Or.inr (mem_iUnion.2 ⟨(l : ZMod n), ⟨(r + 1) / 2, by
    constructor <;> linarith [hr.1, hr.2]⟩, Subtype.ext ?_⟩)
  rw [G.arcs, ← hue]
  congr 2
  ring

end IsBandGraph

namespace IsStripSide

variable {n : ℕ} {h : M → ℝ} {t : ℝ} {τ : ℤ} {θ θ' : ℤ → ℝ} {w : ℤ → ℝ → ℝ × ℝ}
  {P : Finset {y : M // h y = t}} {c : ZMod n → C(I, {y : M // h y = t})}
  {Φ Φ' : C(SolidTorus, M)} {ψ ψ' : C(ℝ × ℝ, Cover)} {δ δ' : ℝ} {q q' t₀ t₀' : ℤ}

/-- The lifts of the arcs of a family to the cover. -/
def liftArc (ψ : C(ℝ × ℝ, Cover)) {g : ℝ × ℝ → ℝ} (hw : ∀ l, IsBandArc g t (w l)) (l : ℤ) :
    C(I, Cover) :=
  ⟨fun s => ψ (w l (2 * (s : ℝ) - 1)),
    ψ.continuous.comp ((hw l).smooth.continuous.comp (by fun_prop))⟩

omit [IsManifold (𝓡 3) ∞ M] in
/-- **A band side is a side of the graph of arcs**, the right edge joining the left one `d` arcs
further on. -/
theorem isGraphSide (hS : IsStripSide a U Φ ψ δ q t₀) (hS' : IsStripSide a U' Φ' ψ' δ' q' t₀')
    (G : IsBandGraph γ a h t τ θ θ' w P c) (B : IsBandMap γ α a) (hh : Continuous h)
    (hUU : Disjoint U U') (hcompl : U ∪ U' = (a '' strip)ᶜ) {d : ℤ}
    (hd : ∀ i, θ' i + δ = θ (i + d)) :
    IsGraphSide ⟨Subtype.val, continuous_subtype_val⟩ P c U Φ (liftArc ψ G.family.arc) (τ + d) q t₀
    where
  isOpenEmbedding := hS.isOpenEmbedding
  image_eq := hS.image_eq
  boundary_notMem := hS.boundary_notMem
  boundary l s := hS.boundary _ (G.mem_strip l s)
  lift l s := (hS.lift _ (G.mem_strip l s)).trans (G.arcs l s).symm
  glue l := by
    show ψ (w l (2 * ((1 : I) : ℝ) - 1)) = shift t₀ (ψ (w _ (2 * ((0 : I) : ℝ) - 1)))
    rw [Icc.coe_one, Icc.coe_zero, mul_zero, zero_sub, mul_one, show (2 : ℝ) - 1 = 1 by norm_num,
      G.family.left, G.family.right, hS.seam, hd, show l + τ + d = l + (τ + d) by ring]
  period l s := by
    show ψ (w _ _) = shift q (ψ (w _ _))
    rw [G.family.period, hS.period]
  fibre_arc l s h0 h1 x hx := by
    have hx' : Φ x = a (w l (2 * (s : ℝ) - 1)) := hx.trans (G.arcs l s)
    have hxo : x ∉ openSolidTorus := fun ho =>
      hcompl.subset (Or.inl (hx' ▸ hS.image_eq ▸ mem_image_of_mem Φ ho))
        (mem_image_of_mem a (G.mem_strip l s))
    obtain ⟨z, hz, rfl⟩ := hS.surj x hxo
    obtain ⟨k, rfl⟩ := eq_add_int_of_eq B ((G.family.arc l).inside _
      ⟨by linarith [(show (0 : ℝ) < s from h0)], by linarith [(show (s : ℝ) < 1 from h1)]⟩) hz
      ((hS.lift z hz).symm.trans hx')
    exact hS.coverMap_add_int _ k
  fibre_vertex v hv x hx := by
    have hx' : Φ x = (v : M) := hx
    obtain ⟨s₀, hs₀⟩ := (G.vertices v).1 hv
    have hxo : x ∉ openSolidTorus := fun ho => by
      obtain ⟨l, hl⟩ := G.exists_start B hv
      exact hcompl.subset (Or.inl (hx' ▸ hS.image_eq ▸ mem_image_of_mem Φ ho))
        (hl ▸ G.arcs l 0 ▸ mem_image_of_mem a (G.mem_strip l 0))
    obtain ⟨⟨z₁, z₂⟩, hz, rfl⟩ := hS.surj x hxo
    have hzv : a (z₁, z₂) = v := (hS.lift _ hz).symm.trans hx'
    have hedge : |z₁| = 1 := le_antisymm hz (not_lt.1 fun hlt =>
      B.interior_off _ hlt ⟨s₀, hs₀.trans hzv.symm⟩)
    rcases (abs_eq zero_le_one).1 hedge with rfl | rfl
    · obtain ⟨i, rfl⟩ := G.right_zero z₂ (hzv ▸ v.2)
      refine ⟨i + d, ?_⟩
      show _ = coverMap (ψ (w _ (2 * ((0 : I) : ℝ) - 1)))
      rw [hS.seam, coverMap_shift, Icc.coe_zero, mul_zero, zero_sub, G.family.left, hd]
    · obtain ⟨i, rfl⟩ := G.left_zero z₂ (hzv ▸ v.2)
      refine ⟨i, ?_⟩
      show _ = coverMap (ψ (w _ (2 * ((0 : I) : ℝ) - 1)))
      rw [Icc.coe_zero, mul_zero, zero_sub, G.family.left]
  ends_injective l l' he := by
    replace he : coverMap (ψ (w l (2 * ((0 : I) : ℝ) - 1))) =
      coverMap (ψ (w l' (2 * ((0 : I) : ℝ) - 1))) := he
    rw [Icc.coe_zero, mul_zero, zero_sub, G.family.left, G.family.left] at he
    obtain ⟨k, hk⟩ := hS.injective _ _ he
    have h1 : w l' (-1) = w (l + k * n) (-1) := by
      rw [G.family.period_mul, G.family.left, G.family.left, hk]
      simp
    rw [(G.family.eq_of_meet _ _ _ (by simp) _ (by simp) h1).1]
    simp
  side l s h0 h1 := by
    have hlt := (G.family.arc l).inside _ (⟨by linarith [(show (0 : ℝ) < s from h0)],
      by linarith [(show (s : ℝ) < 1 from h1)]⟩ : 2 * (s : ℝ) - 1 ∈ Ioo (-1 : ℝ) 1)
    refine ⟨mem_closure_level hh B G.regular hS.isOpen hS'.isOpen hUU hcompl hlt
      (hS.band_subset_closure (mem_image_of_mem a hlt.le)) (G.arcs l s), ?_⟩
    refine closure_mono ?_ (mem_closure_level hh B G.regular hS'.isOpen hS.isOpen hUU.symm
      ((union_comm _ _).trans hcompl) hlt
      (hS'.band_subset_closure (mem_image_of_mem a hlt.le)) (G.arcs l s))
    rintro y hy (hyU | hyG)
    · exact disjoint_left.1 hUU hyU hy
    · have hband : (y : M) ∈ a '' strip := by
        rcases hyG with hyP | hyA
        · obtain ⟨l, rfl⟩ := G.exists_start B hyP
          exact G.arcs l 0 ▸ mem_image_of_mem a (G.mem_strip l 0)
        · obtain ⟨l, s, rfl⟩ := mem_iUnion.1 hyA
          rw [← ZMod.intCast_zmod_cast l, G.arcs]
          exact mem_image_of_mem a (G.mem_strip _ s)
      exact hcompl.subset (Or.inr hy) hband
  near y hy := by
    filter_upwards [G.eventually_mem_graph B hy] with z hz hfr
    refine hz (by_contra fun hband => ?_)
    rcases hcompl.superset hband with hzU | hzU
    · exact hfr.2 (hS.isOpen.interior_eq.symm ▸ hzU)
    · exact disjoint_left.1 (hUU.closure_left hS'.isOpen) hfr.1 hzU

end IsStripSide

end Manifold3.SeifertIsotopy

end
