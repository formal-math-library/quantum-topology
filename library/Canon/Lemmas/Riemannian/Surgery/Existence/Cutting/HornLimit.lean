/-
Limits of blow-ups at points of horns.
-/
import Canon.Lemmas.Riemannian.Surgery.Compactness.PointedCurvature
import Canon.Lemmas.Riemannian.Surgery.Existence.BoundedDistance.NeckMetric
import Canon.Lemmas.Riemannian.Surgery.Existence.Cutting.NoCap
import Canon.Lemmas.Riemannian.Surgery.OpenPositive.Cap

/-!
# Limits at points of horns

Let points `x i` lie between connected sets leading to curvature at most `a i` and at least `b i`,
with `a i ≪ Q i ≪ b i`, and let the manifolds rescaled by `Q i` converge to `(H, h, p)` with
positive scalar curvature.  Then `H` has no compact region whose images are eventually bounded by
middle spheres of necks.  So the compact sets of `H` do not all lie in open cells: the middle
sphere of a neck at `x i` would bound a ball in `H`, in a cell that does not depend on `i`.

* `Riemannian.Surgery.IsBetween`: the position of the points.
* `Riemannian.Surgery.exists_false_of_limit_region`: no regions in the limit.
* `Riemannian.Surgery.exists_eventually_neck_at`: necks at the points.
* `Riemannian.Surgery.exists_false_of_limit_cells`: the limit is not exhausted by cells.
* `Riemannian.Surgery.exists_noncompactSpace_of_limit`: the limit is not compact.
-/

open Bundle Set Filter Metric
open Topology (IsOpenEmbedding)
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Riemannian.Surgery

open Coord (Space)
open Global (scal)

universe u v w

/-- The point `x` is in the closures of two disjoint connected sets, one in `{R < c}`, containing
each connected subset of `{R < c}` that it meets and reaching `R ≤ a`, the other reaching
`b ≤ R`. -/
def IsBetween {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    (g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x))
    (a b c : ℝ) (x : M) : Prop :=
  ∃ (z : M) (A B : Set M), IsPreconnected A ∧ A ⊆ {y | scal g y < c} ∧
    (∀ T : Set M, IsPreconnected T → T ⊆ {y | scal g y < c} → (T ∩ A).Nonempty → T ⊆ A) ∧
    x ∈ closure A ∧ z ∈ A ∧ scal g z ≤ a ∧
    IsPreconnected B ∧ Disjoint A B ∧ x ∈ closure B ∧ ∃ w ∈ B, b ≤ scal g w

/-- The position in which `exists_cutting` asks for necks. -/
theorem isBetween_of_mem_closure {M : Type*} [TopologicalSpace M] [ChartedSpace (Space 3) M]
    [IsManifold (𝓡 3) ∞ M]
    {g : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : M => TangentSpace (𝓡 3) x)}
    {a b c : ℝ} (hac : a < c) {x z : M} {B : Set M} (hz : scal g z ≤ a)
    (hx : x ∈ closure (connectedComponentIn {y | scal g y < c} z)) (hB : IsPreconnected B)
    (hdis : Disjoint (connectedComponentIn {y | scal g y < c} z) B) (hxB : x ∈ closure B)
    (hBb : ∃ w ∈ B, b ≤ scal g w) : IsBetween g a b c x := by
  refine ⟨z, _, B, isPreconnected_connectedComponentIn, connectedComponentIn_subset _ _,
    fun T hT hTc => fun ⟨w, hwT, hwA⟩ => ?_, hx,
    mem_connectedComponentIn (show scal g z < c from hz.trans_lt hac), hz, hB, hdis, hxB, hBb⟩
  rw [connectedComponentIn_eq hwA]
  exact hT.subset_connectedComponentIn hwT hTc

/-- Over a compact set of a limit of positive scalar curvature the scalar curvature of the manifolds
is eventually comparable to the scale `Q` of the rescaling. -/
theorem eventually_scal_bounds {ι : Type*} {l : Filter ι} {M : ι → Type*}
    [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
    [∀ i, IsManifold (𝓡 3) ∞ (M i)]
    {H : Type*} [TopologicalSpace H] [T2Space H] [ChartedSpace (Space 3) H]
    [IsManifold (𝓡 3) ∞ H]
    {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
      (fun x : M i => TangentSpace (𝓡 3) x)}
    {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
    {Q : ι → ℝ} (hQ : ∀ i, 0 < Q i) {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i}
    (hF : IsPointedLimit l (fun i => scaleMetric (g i) (Q i)) x h p F)
    (hpos : ∀ y, 0 < scal h y) {U : Set H} (hU : IsCompact U) :
    ∃ m > 0, ∃ m' > 0, ∀ᶠ i in l, ∀ y ∈ U,
      m * Q i ≤ scal (g i) (F i y) ∧ scal (g i) (F i y) ≤ m' * Q i := by
  rcases U.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, one_pos, 1, one_pos, Eventually.of_forall fun i y hy => hy.elim⟩
  obtain ⟨y₀, -, hy₀⟩ := hU.exists_isMinOn hne (Global.contMDiff_scal h).continuous.continuousOn
  obtain ⟨y₁, -, hy₁⟩ := hU.exists_isMaxOn hne (Global.contMDiff_scal h).continuous.continuousOn
  refine ⟨scal h y₀ / 2, half_pos (hpos y₀), scal h y₁ + scal h y₀,
    add_pos (hpos y₁) (hpos y₀), ?_⟩
  filter_upwards [hF.eventually_abs_scal_sub_lt hU (half_pos (hpos y₀))] with i hi y hy
  have h1 := abs_lt.1 (hi y hy)
  rw [Global.scal_scaleMetric (hQ i), inv_mul_eq_div] at h1
  have h2 : scal h y₀ ≤ scal h y := hy₀ hy
  have h3 : scal h y ≤ scal h y₁ := hy₁ hy
  rw [← le_div_iff₀ (hQ i), ← div_le_iff₀ (hQ i)]
  constructor <;> linarith [hpos y₀]

/-- Small multiples of `a` are below `Q` and large ones of `Q` below `b` when `a ≪ Q ≪ b`. -/
theorem eventually_mul_lt_of_ratio {ι : Type*} {l : Filter ι} {Q a b : ι → ℝ} (hQ : ∀ i, 0 < Q i)
    (ha : Tendsto (fun i => a i / Q i) l (𝓝 0)) (hb : Tendsto (fun i => b i / Q i) l atTop)
    {m : ℝ} (hm : 0 < m) (k : ℝ) (hk : 0 < k) :
    ∀ᶠ i in l, k * a i < m * Q i ∧ k * Q i < b i := by
  filter_upwards [ha.eventually (gt_mem_nhds (div_pos hm hk)), hb.eventually_gt_atTop k]
    with i h1 h2
  rw [div_lt_div_iff₀ (hQ i) hk] at h1
  rw [lt_div_iff₀ (hQ i)] at h2
  exact ⟨by linarith, h2⟩

/-- **No regions in a limit at horns.** For small `ε`: no compact connected set `W` of the limit
has, eventually, a compact connected subset with interior whose image has its frontier in the
middle sphere of an `ε`-neck. -/
theorem exists_false_of_limit_region :
    ∃ ε₀ > 0, ∀ {ι : Type w} {l : Filter ι} [l.NeBot] {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {H : Type v} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
      [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)}
      {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {Q a b : ι → ℝ} {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i} {ε C : ℝ},
      ε ≤ ε₀ → 1 ≤ C → (∀ i, 0 < Q i) →
      IsPointedLimit l (fun i => scaleMetric (g i) (Q i)) x h p F →
      (∀ᶠ i in l, 0 < a i ∧ (∀ y, a i < scal (g i) y → IsNeckCentre (g i) ε y ∨
        IsCapPoint (g i) ε C y ∨ IsPositiveComponentPoint (g i) C y) ∧
        IsBetween (g i) (a i) (b i) (Q i) (x i)) →
      Tendsto (fun i => a i / Q i) l (𝓝 0) → Tendsto (fun i => b i / Q i) l atTop →
      (∀ y, 0 < scal h y) →
      ∀ {W : Set H}, IsCompact W → IsPreconnected W →
      (∀ᶠ i in l, ∃ D ⊆ W, IsCompact D ∧ IsPreconnected D ∧ (interior D).Nonempty ∧
        ∃ Q' φ, IsNeck (g i) ε Q' φ ∧ F i '' frontier D ⊆ φ '' sphere 0 1) → False := by
  obtain ⟨ε₀, hε₀, hno⟩ := exists_false_of_region_between.{u}
  refine ⟨ε₀, hε₀, ?_⟩
  intro ι l _ M _ _ _ _ H _ _ _ _ _ g h Q a b x p F ε C hε hC hQ hF hdata ha hb hpos W hW hWc hD
  -- a compact connected set with the base point and the regions
  obtain ⟨U, hUk, hUc, hpU, hWU⟩ : ∃ U : Set H, IsCompact U ∧ IsPreconnected U ∧ p ∈ U ∧ W ⊆ U := by
    rcases W.eq_empty_or_nonempty with rfl | ⟨d, hd⟩
    · exact ⟨{p}, isCompact_singleton, isPreconnected_singleton, rfl, empty_subset _⟩
    have : LocallyPathConnectedSpace H := ChartedSpace.locallyPathConnectedSpace (Space 3) H
    have : PathConnectedSpace H := pathConnectedSpace_iff_connectedSpace.2 ‹_›
    let γ := PathConnectedSpace.somePath p d
    exact ⟨range γ ∪ W, (isCompact_range γ.continuous).union hW,
      (isPreconnected_range γ.continuous).union d ⟨1, γ.target⟩ hd hWc,
      Or.inl ⟨0, γ.source⟩, subset_union_right⟩
  obtain ⟨O, hO, hUO, -, hΦ⟩ := hF.eventually_exists_openPartialHomeomorph hUk
  obtain ⟨m, hm, m', hm', hbd⟩ := eventually_scal_bounds hQ hF hpos hUk
  have hC2 : 0 < C ^ 2 := by positivity
  have key := (((hdata.and (hD.and (hΦ.and (hbd.and hF.base)))).and
    ((eventually_mul_lt_of_ratio hQ ha hb one_pos (16 * C ^ 2) (by positivity)).and
      (eventually_mul_lt_of_ratio hQ ha hb hm (4 * C ^ 2 * (1 + m')) (by positivity)))))
  obtain ⟨i, ⟨⟨ha0, hcover, z, A, B, hA, hAc, hmax, hxA, hz, hza, hB, hAB, hxB, hBb⟩,
    ⟨D, hDW, hDk, hDc, ⟨y₀, hy₀⟩, Q', φ, hφ, hfr⟩, ⟨Φ, hΦs, hΦe, -⟩, hbdi, hbase⟩,
    ⟨h16, -⟩, h4a, h4b⟩ := key.exists
  have hQi := hQ i
  have hDO : D ⊆ Φ.source := hΦs ▸ (hDW.trans hWU).trans hUO
  have hcont : ContinuousOn (F i) U := hΦe ▸ Φ.continuousOn.mono (hΦs ▸ hUO)
  have hDk' : IsCompact (F i '' D) := hDk.image_of_continuousOn (hcont.mono (hDW.trans hWU))
  have hopen : IsOpen (F i '' interior D) := by
    rw [← hΦe]
    exact Φ.isOpen_image_of_subset_source isOpen_interior (interior_subset.trans hDO)
  have hinD : F i '' interior D ⊆ interior (F i '' D) :=
    hopen.subset_interior_iff.2 (image_mono interior_subset)
  have hfr' : frontier (F i '' D) ⊆ φ '' sphere 0 1 := by
    intro w hw
    obtain ⟨y, hy, rfl⟩ := hDk'.isClosed.frontier_subset hw
    refine hfr (mem_image_of_mem _ ⟨subset_closure hy, fun hyi => ?_⟩)
    exact hw.2 (hinD (mem_image_of_mem _ hyi))
  have hUb : ∀ y ∈ F i '' U, m * Q i ≤ scal (g i) y ∧ scal (g i) y ≤ m' * Q i :=
    forall_mem_image.2 hbdi
  have hC4 : 1 ≤ 4 * C ^ 2 := by nlinarith
  refine hno hε hC ha0 (c := Q i) (l := m * Q i) (m := m' * Q i) (by linarith) ?_ ?_ ?_ hcover hA
    hAc hmax hxA hz hza hB hAB hxB hBb (hUc.image _ hcont) ⟨p, hpU, hbase⟩ hUb hφ hDk'
    (hDc.image _ (hcont.mono (hDW.trans hWU))) ?_ ?_ hfr'
  · nlinarith [mul_pos (mul_pos (show (0 : ℝ) < 4 * C ^ 2 by positivity) hm') hQi]
  · nlinarith [mul_pos (mul_pos (show (0 : ℝ) < 4 * C ^ 2 by positivity) hm') ha0]
  · nlinarith [mul_pos (show (0 : ℝ) < 4 * C ^ 2 by positivity) hQi]
  · exact ⟨F i y₀, mem_image_of_mem _ (hWU (hDW (interior_subset hy₀))),
      hinD (mem_image_of_mem _ hy₀)⟩
  · rintro _ ⟨y, hy, rfl⟩
    obtain ⟨h1, h2⟩ := hbdi y (hWU (hDW hy))
    have hk : 1 ≤ 4 * C ^ 2 * (1 + m') := by nlinarith
    have hk' : m' ≤ 4 * C ^ 2 * (1 + m') := by nlinarith
    exact ⟨((le_mul_of_one_le_left ha0.le hk).trans_lt h4a).trans_le h1,
      (h2.trans (mul_le_mul_of_nonneg_right hk' hQi.le)).trans_lt h4b⟩

/-- **Necks at the points.** For small `ε` the points are eventually the centres of `ε`-necks, of
scales comparable to `Q` from below. -/
theorem exists_eventually_neck_at :
    ∃ ε₀ > 0, ∀ {ι : Type w} {l : Filter ι} [l.NeBot] {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {H : Type v} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
      [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)}
      {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {Q a b : ι → ℝ} {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i} {ε C : ℝ},
      ε ≤ ε₀ → 1 ≤ C → (∀ i, 0 < Q i) →
      IsPointedLimit l (fun i => scaleMetric (g i) (Q i)) x h p F →
      (∀ᶠ i in l, 0 < a i ∧ (∀ y, a i < scal (g i) y → IsNeckCentre (g i) ε y ∨
        IsCapPoint (g i) ε C y ∨ IsPositiveComponentPoint (g i) C y) ∧
        IsBetween (g i) (a i) (b i) (Q i) (x i)) →
      Tendsto (fun i => a i / Q i) l (𝓝 0) → Tendsto (fun i => b i / Q i) l atTop →
      (∀ y, 0 < scal h y) →
      ∃ m > 0, ∀ᶠ i in l, ∃ (Q' : ℝ) (φ : Space 3 → M i) (y : Space 3),
        IsNeck (g i) ε Q' φ ∧ ‖y‖ = 1 ∧ φ y = x i ∧ m * Q i < Q' := by
  obtain ⟨ε₂, hε₂, hneck⟩ := exists_isNeckCentre_of_between.{u}
  obtain ⟨ε₃, hε₃, hsc⟩ := exists_scal_near_neck.{u} (show (0 : ℝ) < 1 / 2 by norm_num)
  refine ⟨min (1 / 2) (min ε₂ ε₃), by positivity, ?_⟩
  intro ι l _ M _ _ _ _ H _ _ _ _ _ g h Q a b x p F ε C hε hC hQ hF hdata ha hb hpos
  simp only [le_min_iff] at hε
  obtain ⟨hεh, hεε₂, hεε₃⟩ := hε
  obtain ⟨m, hm, m', hm', hbd⟩ := eventually_scal_bounds hQ hF hpos (isCompact_singleton (x := p))
  refine ⟨m / 2, half_pos hm, ?_⟩
  filter_upwards [hdata, hbd, hF.base,
    eventually_mul_lt_of_ratio hQ ha hb one_pos (16 * C ^ 2) (by positivity),
    eventually_mul_lt_of_ratio hQ ha hb hm (4 * C ^ 2 * (1 + m')) (by positivity)]
    with i ⟨ha0, hcover, z, A, B, hA, hAc, hmax, hxA, hz, hza, hB, hAB, hxB, hBb⟩
      hbdi hbase ⟨h16, _⟩ ⟨h4a, h4b⟩
  have hQi := hQ i
  obtain ⟨hx1, hx2⟩ := hbdi p rfl
  rw [hbase] at hx1 hx2
  -- the neck at the point
  obtain ⟨Q', φ, hφ, y, hy, hyx⟩ : IsNeckCentre (g i) ε (x i) := by
    refine hneck hεε₂ hC ha0 (c := Q i) (l := m * Q i) (m := m' * Q i) (by linarith) ?_ ?_ ?_
      hcover hA hAc hmax hxA hz hza hB hAB hxB hBb isPreconnected_singleton (mem_singleton _)
      (by rintro _ rfl; exact ⟨hx1, hx2⟩) _ (mem_singleton _)
    · nlinarith [mul_pos (mul_pos (show (0 : ℝ) < 4 * C ^ 2 by positivity) hm') hQi]
    · nlinarith [mul_pos (mul_pos (show (0 : ℝ) < 4 * C ^ 2 by positivity) hm') ha0]
    · nlinarith [mul_pos (show (0 : ℝ) < 4 * C ^ 2 by positivity) hQi]
  have hε0 := hφ.quality_pos
  have hεinv : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ two_pos hε0]
    linarith
  have hQ' : m / 2 * Q i < Q' := by
    have h1 := abs_le.1 (hsc (g i) hφ hεε₃ y (mem_shell_of_norm_eq_one (by linarith) hy))
    rw [hyx] at h1
    have hQ'0 : (0 : ℝ) < Q' := hφ.scale_pos
    linarith [h1.2, mul_pos hm hQi]
  exact ⟨Q', φ, y, hφ, hy, hyx, hQ'⟩

/-- **A limit at horns is not exhausted by cells.** For small `ε`, the compact sets of the limit do
not all lie in open cells. -/
theorem exists_false_of_limit_cells :
    ∃ ε₀ > 0, ∀ {ι : Type w} {l : Filter ι} [l.NeBot] {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {H : Type v} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
      [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)}
      {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {Q a b : ι → ℝ} {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i} {ε C : ℝ},
      ε ≤ ε₀ → 1 ≤ C → (∀ i, 0 < Q i) →
      IsPointedLimit l (fun i => scaleMetric (g i) (Q i)) x h p F →
      (∀ᶠ i in l, 0 < a i ∧ (∀ y, a i < scal (g i) y → IsNeckCentre (g i) ε y ∨
        IsCapPoint (g i) ε C y ∨ IsPositiveComponentPoint (g i) C y) ∧
        IsBetween (g i) (a i) (b i) (Q i) (x i)) →
      Tendsto (fun i => a i / Q i) l (𝓝 0) → Tendsto (fun i => b i / Q i) l atTop →
      (∀ y, 0 < scal h y) →
      (∀ K : Set H, IsCompact K → ∃ ψ : Space 3 → H, IsOpenEmbedding ψ ∧ K ⊆ range ψ) →
      False := by
  obtain ⟨ε₁, hε₁, hreg⟩ := exists_false_of_limit_region.{u, v, w}
  obtain ⟨ε₂, hε₂, hat⟩ := exists_eventually_neck_at.{u, v, w}
  refine ⟨min (1 / 2) (min ε₁ ε₂), by positivity, ?_⟩
  intro ι l _ M _ _ _ _ H _ _ _ _ _ g h Q a b x p F ε C hε hC hQ hF hdata ha hb hpos hcell
  simp only [le_min_iff] at hε
  obtain ⟨hεh, hεε₁, hεε₂⟩ := hε
  obtain ⟨m, hm, hneck⟩ := hat hεε₂ hC hQ hF hdata ha hb hpos
  -- a compact set that holds the middle spheres, and a bounded cell around it
  set R₀ := 9 / √m
  obtain ⟨K₀, hK₀, hexh⟩ := hF.exhausts R₀
  obtain ⟨ψ₀, hψ₀, hK₀ψ⟩ := hcell K₀ hK₀
  obtain ⟨r, hr, hsub⟩ : ∃ r : ℝ, 0 < r ∧ ψ₀ ⁻¹' K₀ ⊆ closedBall (0 : Space 3) r := by
    have : IsCompact (ψ₀ ⁻¹' K₀) := hψ₀.isEmbedding.isCompact_iff.2
      (by rwa [image_preimage_eq_of_subset hK₀ψ])
    obtain ⟨r, hr, h⟩ := this.isBounded.subset_closedBall_lt 0 0
    exact ⟨r, hr, h⟩
  set e := OpenPartialHomeomorph.univBall (0 : Space 3) (r + 1)
  have he : IsOpenEmbedding e := e.isOpenEmbedding (OpenPartialHomeomorph.univBall_source _ _)
  have her : range e = Metric.ball (0 : Space 3) (r + 1) := by
    rw [← image_univ, ← OpenPartialHomeomorph.univBall_source (0 : Space 3) (r + 1),
      e.image_source_eq_target, OpenPartialHomeomorph.univBall_target _ (by linarith)]
  set ψ := ψ₀ ∘ e
  set W := ψ₀ '' closedBall (0 : Space 3) (r + 1)
  have hW : IsCompact W := (isCompact_closedBall _ _).image hψ₀.continuous
  have hWc : IsPreconnected W := (convex_closedBall _ _).isPreconnected.image _
    hψ₀.continuous.continuousOn
  have hψW : range ψ ⊆ W := by
    rw [range_comp, her]
    exact image_mono ball_subset_closedBall
  obtain ⟨O, -, hWO, -, hΦ⟩ := hF.eventually_exists_openPartialHomeomorph (hW.union hK₀)
  refine hreg hεε₁ hC hQ hF hdata ha hb hpos hW hWc ?_
  filter_upwards [hΦ, hneck, hexh]
    with i ⟨Φ, hΦs, hΦe, _⟩ ⟨Q', φ, y, hφ, hy, hyx, hQ'⟩ hball
  have hQi := hQ i
  have hε0 := hφ.quality_pos
  have hεinv : 2 ≤ ε⁻¹ := by
    rw [le_inv_comm₀ two_pos hε0]
    linarith
  -- its middle sphere is in the image of the compact set
  have hsphere : φ '' sphere 0 1 ⊆ F i '' K₀ := by
    rintro _ ⟨v, hv, rfl⟩
    refine hball ?_
    have hv1 : ‖v‖ = 1 := mem_sphere_zero_iff_norm.1 hv
    have hd := hφ.riemannianEDist_le_of_norm_eq (by linarith) (a := y) (b := v)
      (norm_pos_iff.1 (by rw [hy]; exact one_pos)) (hv1.trans hy.symm)
      (by rw [hy, Real.log_one, abs_zero]; linarith)
    rw [hyx] at hd
    rw [show R₀ = √(Q i) * (9 / √(m * Q i)) by
      simp only [R₀]; rw [Real.sqrt_mul hm.le]; field_simp, ball_scaleMetric hQi]
    refine hd.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_)
    have hs : 0 < √(m * Q i) := Real.sqrt_pos.2 (by positivity)
    calc 8 / √Q' ≤ 8 / √(m * Q i) := by gcongr
      _ < 9 / √(m * Q i) := by gcongr; norm_num
  -- pulled back, it bounds a ball in the cell
  have hKΦ : ∀ k ∈ K₀, k ∈ Φ.source := fun k hk => hΦs ▸ hWO (Or.inr hk)
  have hφt : φ '' sphere 0 1 ⊆ Φ.target := by
    refine hsphere.trans ?_
    rintro _ ⟨k, hk, rfl⟩
    exact hΦe ▸ Φ.map_source (hKΦ k hk)
  have hc := hφ.isOpenEmbedding_neckChart (by linarith) 0
  have hc0 : ∀ v : sphere (0 : Space 3) 1, neckChart ε 0 φ (v, 0) = φ v := neckChart_zero φ
  obtain ⟨c', hc', hc't, hc'0⟩ := NecksCaps.exists_thin_collar hc Φ.open_target
    fun v => hc0 v ▸ hφt (mem_image_of_mem _ v.2)
  have hd : IsOpenEmbedding (Φ.symm ∘ c') := by
    refine .of_continuous_injective_isOpenMap
      (Φ.symm.continuousOn.comp_continuous hc'.continuous fun q => hc't (mem_range_self q))
      (fun q q' hqq => hc'.injective
        (Φ.symm.injOn (hc't (mem_range_self q)) (hc't (mem_range_self q')) hqq)) fun V hV => ?_
    rw [image_comp]
    exact Φ.symm.isOpen_image_of_subset_source (hc'.isOpenMap V hV)
      ((image_subset_range _ _).trans hc't)
  have hmid : ∀ v : sphere (0 : Space 3) 1, ∃ k ∈ K₀, F i k = φ v ∧ Φ.symm (c' (v, 0)) = k :=
    fun v => by
    obtain ⟨k, hk, hkv⟩ := hsphere (mem_image_of_mem _ v.2)
    refine ⟨k, hk, hkv, ?_⟩
    rw [hc'0, hc0, ← hkv, ← hΦe]
    exact Φ.left_inv (hKΦ k hk)
  obtain ⟨K, hK, hKψ, hKball, -⟩ := NecksCaps.exists_isBallWith_of_bicollar
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) hd
    (hψ₀.comp he) fun v => by
      obtain ⟨k, hk, -, hkv⟩ := hmid v
      obtain ⟨w, rfl⟩ := hK₀ψ hk
      obtain ⟨t, rfl⟩ : w ∈ range e := her ▸ closedBall_subset_ball (by linarith) (hsub hk)
      exact ⟨t, hkv.symm⟩
  obtain ⟨-, hKc, hKo, hKne⟩ := hKball.topology
  have hin : K \ (range fun v => (Φ.symm ∘ c') (v, 0)) ⊆ interior K :=
    interior_maximal sdiff_subset hKo
  refine ⟨K, hKψ.trans hψW, hK, hKc, hKne.mono hin, Q', φ, hφ, ?_⟩
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨v, rfl⟩ : k ∈ range fun v => (Φ.symm ∘ c') (v, 0) := by
    by_contra hkr
    exact hk.2 (hin ⟨hK.isClosed.frontier_subset hk, hkr⟩)
  obtain ⟨k, -, hkv, hkc⟩ := hmid v
  exact ⟨v, v.2, by simp only [Function.comp_apply, hkc, hkv]⟩

/-- **A limit at horns is not compact.** -/
theorem exists_noncompactSpace_of_limit :
    ∃ ε₀ > 0, ∀ {ι : Type w} {l : Filter ι} [l.NeBot] {M : ι → Type u}
      [∀ i, TopologicalSpace (M i)] [∀ i, T2Space (M i)] [∀ i, ChartedSpace (Space 3) (M i)]
      [∀ i, IsManifold (𝓡 3) ∞ (M i)]
      {H : Type v} [TopologicalSpace H] [T2Space H] [ConnectedSpace H]
      [ChartedSpace (Space 3) H] [IsManifold (𝓡 3) ∞ H]
      {g : ∀ i, ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3)
        (fun x : M i => TangentSpace (𝓡 3) x)}
      {h : ContMDiffRiemannianMetric (𝓡 3) ∞ (Space 3) (fun x : H => TangentSpace (𝓡 3) x)}
      {Q a b : ι → ℝ} {x : ∀ i, M i} {p : H} {F : ∀ i, H → M i} {ε C : ℝ},
      ε ≤ ε₀ → 1 ≤ C → (∀ i, 0 < Q i) →
      IsPointedLimit l (fun i => scaleMetric (g i) (Q i)) x h p F →
      (∀ᶠ i in l, 0 < a i ∧ (∀ y, a i < scal (g i) y → IsNeckCentre (g i) ε y ∨
        IsCapPoint (g i) ε C y ∨ IsPositiveComponentPoint (g i) C y) ∧
        IsBetween (g i) (a i) (b i) (Q i) (x i)) →
      Tendsto (fun i => a i / Q i) l (𝓝 0) → Tendsto (fun i => b i / Q i) l atTop →
      (∀ y, 0 < scal h y) → NoncompactSpace H := by
  obtain ⟨ε₁, hε₁, hreg⟩ := exists_false_of_limit_region.{u, v, w}
  obtain ⟨ε₂, hε₂, hat⟩ := exists_eventually_neck_at.{u, v, w}
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, ?_⟩
  intro ι l _ M _ _ _ _ H _ _ _ _ _ g h Q a b x p F ε C hε hC hQ hF hdata ha hb hpos
  simp only [le_min_iff] at hε
  obtain ⟨hεε₁, hεε₂⟩ := hε
  obtain ⟨_, _, hneck⟩ := hat hεε₂ hC hQ hF hdata ha hb hpos
  refine not_compactSpace_iff.1 fun hc => ?_
  refine hreg hεε₁ hC hQ hF hdata ha hb hpos isCompact_univ isPreconnected_univ ?_
  filter_upwards [hneck] with i ⟨Q', φ, _, hφ, _⟩
  refine ⟨univ, subset_rfl, isCompact_univ, isPreconnected_univ, ?_, Q', φ, hφ, ?_⟩
  · rw [interior_univ]
    exact univ_nonempty
  · simp

end Riemannian.Surgery

end
