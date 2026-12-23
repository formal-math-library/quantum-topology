/-
A flow of a surface with end charts along its boundary.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Brouwer.InvarianceOfDimension
import Canon.Lemmas.Skein.RelFibred.CollarShadow
import Canon.Lemmas.Skein.RelFibred.ThinClean
import Canon.Lemmas.Skein.Wall.HalfPlaneSqueeze
import Canon.Lemmas.MixedLemmas.Skein.EndChartsExist
import Canon.Skein.Stated
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# A flow in end charts

A surface with end charts has a flow which moves the marked points forward along the boundary and
which near them, up to a given time, is a translation of the half-plane with speed one.  It is the
flow of a vector field with compact support in the half-plane, carried to the surface by the
charts.

## Main definitions

* `MixedLemmas.Skein.chartGlue κ g d`: the map given by `g` in the charts and by `d` elsewhere.

## Main results

* `MixedLemmas.Skein.IsEndCharts.contMDiff_chartGlue`: families of such maps are smooth.
* `MixedLemmas.Skein.exists_halfPlaneFlow`: a flow of the half-plane along its boundary.
* `MixedLemmas.Skein.IsEndCharts.exists_flow`: the flow of the surface.
-/

open scoped Manifold ContDiff Topology
open Function Metric Set Skein Skein.RelFibred Skein.HalfPlaneBoundary

noncomputable section

namespace MixedLemmas.Skein

/-- **A flow of the half-plane along its boundary**: it has compact support, and up to the time `R`
it moves the points near the origin with speed one. -/
theorem exists_halfPlaneFlow {R : ℝ} (hR : 0 < R) :
    ∃ (T : ℝ → EuclideanHalfSpace 2 → EuclideanHalfSpace 2) (K : Set (EuclideanHalfSpace 2)),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × EuclideanHalfSpace 2 => T p.1 p.2) ∧
      IsCompact K ∧ (∀ z, T 0 z = z) ∧ (∀ s t z, T (s + t) z = T s (T t z)) ∧
      (∀ t, ∀ z ∉ K, T t z = z) ∧
      (∀ t > 0, (T t (halfPoint 0 0)).1 0 = 0 ∧ 0 < (T t (halfPoint 0 0)).1 1) ∧
      ∀ t x y, t ∈ Icc 0 R → x ∈ Icc (0 : ℝ) 2 → |y| ≤ 2 →
        T t (halfPoint x y) = halfPoint x (y + t) := by
  let χ : ContDiffBump (0 : ℝ × ℝ) := ⟨R + 2, R + 3, by positivity, by linarith⟩
  obtain ⟨Φ, hΦ, h0, hd, hadd, hz⟩ := SmoothFlow.exists_contDiff_flow
    (v := fun p : ℝ × ℝ => ((0 : ℝ), χ p)) (contDiff_const.prodMk χ.contDiff)
    (χ.hasCompactSupport.comp_left (g := fun y : ℝ => ((0 : ℝ), y)) rfl)
  have hd1 : ∀ p t, HasDerivAt (fun s => (Φ s p).1) 0 t := fun p t => (hd t p).fst
  have hd2 : ∀ p t, HasDerivAt (fun s => (Φ s p).2) (χ (Φ t p)) t := fun p t => (hd t p).snd
  have hd3 : ∀ p t, HasDerivAt (fun s => (Φ s p).2 - s) (χ (Φ t p) - 1) t := fun p t =>
    (hd2 p t).sub (hasDerivAt_id t)
  -- the flow keeps the first coordinate, and increases the second one with speed at most one
  have h1 : ∀ t p, (Φ t p).1 = p.1 := fun t p => by
    have h := is_const_of_deriv_eq_zero (fun s => (hd1 p s).differentiableAt)
      (fun s => (hd1 p s).deriv) t 0
    rwa [h0] at h
  have hmono : ∀ p, Monotone fun t => (Φ t p).2 := fun p =>
    monotone_of_hasDerivAt_nonneg (hd2 p) fun t => χ.nonneg
  have hanti : ∀ p, Antitone fun t => (Φ t p).2 - t := fun p =>
    antitone_of_hasDerivAt_nonpos (hd3 p) fun t => sub_nonpos.2 χ.le_one
  have hbox : ∀ t x y, t ∈ Icc 0 R → x ∈ Icc (0 : ℝ) 2 → |y| ≤ 2 → (Φ t (x, y)).2 = y + t := by
    intro t x y ht hx hy
    have h := constant_of_has_deriv_right_zero
      (fun s _ => (hd3 (x, y) s).continuousAt.continuousWithinAt) (fun s hs => by
        have h2 := hmono (x, y) hs.1
        have h3 := hanti (x, y) hs.1
        simp only [h0, sub_zero] at h2 h3
        have h4 := (hd3 (x, y) s).hasDerivWithinAt (s := Ici s)
        rwa [χ.one_of_mem_closedBall, sub_self] at h4
        rw [mem_closedBall_zero_iff]
        refine max_le ?_ (abs_le.2 ?_)
        · rw [h1, Real.norm_eq_abs, abs_of_nonneg hx.1]
          exact hx.2.trans (by linarith)
        · constructor <;> linarith [(abs_le.1 hy).1, (abs_le.1 hy).2, hs.2]) t ht
    simp only [h0, sub_zero] at h
    linarith
  have hmax : ∀ z : EuclideanHalfSpace 2, max (z.1 0) 0 = z.1 0 := fun z => max_eq_left z.2
  have hc : ∀ i : Fin 2, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) 𝓘(ℝ, ℝ) ∞
      fun p : ℝ × EuclideanHalfSpace 2 => p.2.1 i := fun i =>
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.contMDiff.comp ((𝓡∂ 2).contMDiff.comp contMDiff_snd)
  refine ⟨fun t z => halfPoint (z.1 0) (Φ t (z.1 0, z.1 1)).2,
    (fun q : ℝ × ℝ => halfPoint q.1 q.2) '' tsupport χ,
    contMDiffOn_halfPoint.comp_contMDiff ((hc 0).prodMk_space ((contDiff_snd.comp hΦ).contMDiff.comp
      (contMDiff_fst.prodMk_space ((hc 0).prodMk_space (hc 1))))) fun p => p.2.2,
    χ.hasCompactSupport.isCompact.image continuous_halfPoint, fun z => ?_, fun s t z => ?_,
    fun t z hzK => ?_, fun t ht => ?_, fun t x y ht hx hy => ?_⟩ <;> beta_reduce
  · rw [h0, halfPoint_eta]
  · rw [hadd, halfPoint_val_zero, halfPoint_val_one, hmax]
    congr 3
    exact Prod.ext (h1 t _) rfl
  · rw [hz t, halfPoint_eta]
    by_contra h
    exact hzK ⟨_, subset_tsupport _ fun h' => h (Prod.ext rfl h'), halfPoint_eta z⟩
  · refine ⟨by simp only [halfPoint_val_zero, max_self], ?_⟩
    rw [halfPoint_val_one, halfPoint_val_zero, halfPoint_val_one, max_self]
    have h2 := hbox (min t R) 0 0 ⟨(lt_min ht hR).le, min_le_right t R⟩ ⟨le_rfl, two_pos.le⟩
      (by rw [abs_zero]; exact two_pos.le)
    calc 0 < min t R := lt_min ht hR
      _ = (Φ (min t R) (0, 0)).2 := by rw [h2, zero_add]
      _ ≤ (Φ t (0, 0)).2 := hmono _ (min_le_left t R)
  · rw [halfPoint_val_zero, halfPoint_val_one, max_eq_left hx.1, hbox t x y ht hx hy]

/-- The reflection of the half-plane changes the sign of the second coordinate. -/
theorem flipChart_halfPoint (x y : ℝ) :
    SurfaceDiagram.flipChart (halfPoint x y) = halfPoint x (-y) :=
  SurfaceDiagram.flipChart_pt (max x 0) y (le_max_right x 0)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {r : ℕ} {N : Type*} {κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

open Classical in
/-- The map of the surface which is `g i` read in the chart `κ i`, and `d` off the charts. -/
def chartGlue (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2))
    (g : Fin r → EuclideanHalfSpace 2 → N) (d : F → N) (q : F) : N :=
  if h : ∃ i, q ∈ (κ i).source then g h.choose (κ h.choose q) else d q

variable [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F} {B : Set F}

/-- The inverse of an end chart is smooth. -/
theorem IsEndCharts.contMDiff_symm (hκ : IsEndCharts o B κ) (i : Fin r) :
    ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ (κ i).symm := by
  have h := (hκ.isSmoothChart i).2
  rwa [hκ.target_eq i, contMDiffOn_univ] at h

/-- In a chart, a glued map is the given one. -/
theorem IsEndCharts.chartGlue_symm (hκ : IsEndCharts o B κ) (g : Fin r → EuclideanHalfSpace 2 → N)
    (d : F → N) (i : Fin r) (z : EuclideanHalfSpace 2) :
    chartGlue κ g d ((κ i).symm z) = g i z := by
  have h : ∃ j, (κ i).symm z ∈ (κ j).source := ⟨i, hκ.symm_mem i z⟩
  rw [chartGlue, dif_pos h, hκ.eq_of_mem h.choose_spec (hκ.symm_mem i z), hκ.apply_symm]

/-- Maps which are smooth in end charts, and agree with a smooth map off a compact part of the
charts, are smooth. -/
theorem IsEndCharts.contMDiff_chartGlue [T2Space F] (hκ : IsEndCharts o B κ) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
    {J : ModelWithCorners ℝ E' H'} [TopologicalSpace N] [ChartedSpace H' N]
    {g : ℝ → Fin r → EuclideanHalfSpace 2 → N} {d : F → N}
    (hg : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) J ∞ fun p : ℝ × EuclideanHalfSpace 2 => g p.1 i p.2)
    (hd : ContMDiff (𝓡∂ 2) J ∞ d) {K : Set (EuclideanHalfSpace 2)} (hK : IsCompact K)
    (h : ∀ u i, ∀ z ∉ K, g u i z = d ((κ i).symm z)) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) J ∞ fun p : ℝ × F => chartGlue κ (g p.1) d p.2 := by
  rintro ⟨u, q⟩
  by_cases hq : ∃ i, q ∈ (κ i).source
  · obtain ⟨i, hi⟩ := hq
    have hc : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (κ i) q :=
      (hκ.isSmoothChart i).1.contMDiffAt ((κ i).open_source.mem_nhds hi)
    refine ((hg i).contMDiffAt.comp (u, q) (contMDiffAt_fst.prodMk
      (hc.comp (u, q) contMDiffAt_snd))).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (u, q)).eventually ((κ i).open_source.mem_nhds hi)]
      with p hp
    have h := hκ.chartGlue_symm (g p.1) d i (κ i p.2)
    rwa [(κ i).left_inv hp] at h
  · have hC : IsClosed (⋃ i, (κ i).symm '' K) := isClosed_iUnion_of_finite fun i =>
      (hK.image (hκ.contMDiff_symm i).continuous).isClosed
    have hqC : q ∉ ⋃ i, (κ i).symm '' K := fun hm => by
      obtain ⟨i, z, -, rfl⟩ := mem_iUnion.1 hm
      exact hq ⟨i, hκ.symm_mem i z⟩
    refine (hd.contMDiffAt.comp (u, q) contMDiffAt_snd).congr_of_eventuallyEq ?_
    filter_upwards [(continuous_snd.tendsto (u, q)).eventually (hC.isOpen_compl.mem_nhds hqC)]
      with p hp
    by_cases hp' : ∃ i, p.2 ∈ (κ i).source
    · obtain ⟨i, hi⟩ := hp'
      rw [← (κ i).left_inv hi, hκ.chartGlue_symm, h p.1 i _ fun hz => hp (mem_iUnion.2 ⟨i, _, hz,
        (κ i).left_inv hi⟩), comp_apply, (κ i).left_inv hi]
    · exact dif_neg hp'

/-- The inverse of an end chart, after the reflection of the half-plane, is an oriented half
disc. -/
theorem IsEndCharts.isOrientedHalfDisc (hκ : IsEndCharts o B κ) (i : Fin r) :
    IsOrientedHalfDisc o fun z => (κ i).symm (SurfaceDiagram.flipChart z) := by
  have hsm := (hκ.contMDiff_symm i).comp
    (contMDiffOn_univ.1 SurfaceDiagram.isSmoothChart_flipChart.1)
  refine ⟨hsm, fun z => ?_, fun z _ w _ h => ?_, fun z => ?_⟩
  · refine Manifold.Orientation.PreservesAt.of_comp_left
      (hκ.preservesAt i _ (hκ.symm_mem i _)) ?_
      (((hκ.isSmoothChart i).1.contMDiffAt ((κ i).open_source.mem_nhds
        (hκ.symm_mem i _))).mdifferentiableAt (by simp)) (hsm.mdifferentiable (by simp) z)
    have h : κ i ∘ (fun z => (κ i).symm (SurfaceDiagram.flipChart z)) = SurfaceDiagram.flipChart :=
      funext fun z => hκ.apply_symm i _
    rw [h]
    exact preservesAt_neg_flipChart z
  · have h' := congrArg (κ i) h
    simp only [hκ.apply_symm] at h'
    exact SurfaceDiagram.flipChart.injOn (SurfaceDiagram.mem_flipChart_source z)
      (SurfaceDiagram.mem_flipChart_source w) h'
  · refine (Brouwer.isBoundaryPoint_halfSpace_iff (κ i) (hκ.symm_mem i _)).trans ?_
    conv_lhs => rw [hκ.apply_symm, ← halfPoint_eta z, flipChart_halfPoint,
      halfPoint_val_zero, max_eq_left z.2]

/-- The half-disc about the `i`-th marked point which an end chart gives, enlarged by `c`. -/
def largeDisc (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (c : ℝ) (i : Fin r)
    (z : EuclideanHalfSpace 2) : F :=
  (κ i).symm (SurfaceDiagram.flipChart (halfPlaneSqueeze c (stretch c 0 z)))

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The points of the enlarged half-disc in coordinates. -/
theorem largeDisc_apply (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) (c : ℝ)
    (i : Fin r) (z : EuclideanHalfSpace 2) :
    largeDisc κ c i z = (κ i).symm (halfPoint (c ^ 2 * z.1 0) (-(c * z.1 1))) := by
  rw [← stretch_val_zero c 0 z, ← add_zero (c * z.1 1), ← stretch_val_one c 0 z,
    ← halfPlaneSqueeze_val_zero, ← halfPlaneSqueeze_val_one c, ← flipChart_halfPoint,
    halfPoint_eta]
  rfl

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The points near the origin of the chart lie in the enlarged half-disc. -/
theorem exists_largeDisc_eq (κ : Fin r → OpenPartialHomeomorph F (EuclideanHalfSpace 2)) {c : ℝ}
    (hc : 1 ≤ c) (i : Fin r) {x y : ℝ} (hx : |x| ≤ c) (hy : |y| ≤ c) (hx0 : 0 ≤ x) :
    ∃ z ∈ standardHalfDisc, largeDisc κ c i z = (κ i).symm (halfPoint x y) ∧
      z.1 0 = x / c ^ 2 ∧ z.1 1 = -(y / c) := by
  have hc0 : 0 < c := one_pos.trans_le hc
  have h1 : max (x / c ^ 2) 0 = x / c ^ 2 := max_eq_left (by positivity)
  refine ⟨halfPoint (x / c ^ 2) (-(y / c)), fun k => ?_, ?_, ?_, halfPoint_val_one _ _⟩
  · fin_cases k
    · change |(halfPoint _ _).1 0| ≤ 3
      rw [halfPoint_val_zero, h1, abs_div, abs_of_pos (pow_pos hc0 2), div_le_iff₀ (pow_pos hc0 2)]
      nlinarith
    · change |(halfPoint _ _).1 1| ≤ 3
      rw [halfPoint_val_one, abs_neg, abs_div, abs_of_pos hc0, div_le_iff₀ hc0]
      linarith
  · rw [largeDisc_apply, halfPoint_val_zero, halfPoint_val_one, h1]
    congr 2 <;> field_simp
  · rw [halfPoint_val_zero, h1]

/-- The enlarged half-disc is an oriented half-disc. -/
theorem isOrientedHalfDisc_largeDisc (hκ : IsEndCharts o B κ) {c : ℝ} (hc : 0 < c) (i : Fin r) :
    IsOrientedHalfDisc o (largeDisc κ c i) := by
  obtain ⟨h1, h2, -, h4⟩ := hκ.isOrientedHalfDisc i
  obtain ⟨k1, k2, k3, -⟩ := isOrientedHalfDisc_stretch hc 0
  obtain ⟨l1, l2⟩ := contMDiff_preserves_halfPlaneSqueeze hc.ne'
  refine ⟨h1.comp (l1.comp k1), fun x => (h2 _).comp ((l2 _).comp (k2 x)
    (l1.mdifferentiableAt (by simp)) (k1.mdifferentiableAt (by simp)))
    (h1.mdifferentiableAt (by simp)) ((l1.comp k1).mdifferentiableAt (by simp)),
    fun x hx y hy hxy => k3 hx hy (injective_halfPlaneSqueeze hc.ne' ?_), fun x => ?_⟩
  · exact SurfaceDiagram.flipChart.injOn (SurfaceDiagram.mem_flipChart_source _)
      (SurfaceDiagram.mem_flipChart_source _) (hκ.symm_eq_symm_iff.1 hxy).2
  · exact (h4 _).trans ((halfPlaneSqueeze_val_zero_eq_zero_iff hc.ne' _).trans
      (by rw [stretch_val_zero]))

/-- **The flow of a surface along its boundary.**  There is a flow of the surface which stands still
outside disjoint half-discs around the marked points and moves each marked point in its half-disc
forward along the boundary; near the marked points and up to the time `R` it has speed one in the
end charts. -/
theorem IsEndCharts.exists_flow [T2Space F] (hκ : IsEndCharts o B κ) {R : ℝ} (hR : 0 < R) :
    ∃ (φ : ℝ → F → F) (ψ : B → EuclideanHalfSpace 2 → F),
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓡∂ 2)) (𝓡∂ 2) ∞ (fun p : ℝ × F => φ p.1 p.2) ∧
      (∀ x, φ 0 x = x) ∧ (∀ s t x, φ (s + t) x = φ s (φ t x)) ∧
      (∀ b, IsOrientedHalfDisc o (ψ b) ∧ ψ b 0 = b) ∧
      (Pairwise fun b c => Disjoint (ψ b '' standardHalfDisc) (ψ c '' standardHalfDisc)) ∧
      (∀ t x, (∀ b, x ∉ ψ b '' standardHalfDisc) → φ t x = x) ∧
      (∀ b : B, ∀ t > 0, ∃ y ∈ standardHalfDisc, y.1 0 = 0 ∧ y.1 1 < 0 ∧ φ t b = ψ b y) ∧
      ∀ i t x y, t ∈ Icc 0 R → x ∈ Icc (0 : ℝ) 2 → |y| ≤ 2 →
        φ t ((κ i).symm (halfPoint x y)) = (κ i).symm (halfPoint x (y + t)) := by
  obtain ⟨T, K, hT, hK, h0, hadd, hTK, hpos, htr⟩ := exists_halfPlaneFlow hR
  let φ : ℝ → F → F := fun t => chartGlue κ (fun i z => (κ i).symm (T t z)) id
  have hφ : ∀ t i z, φ t ((κ i).symm z) = (κ i).symm (T t z) := fun t i z =>
    hκ.chartGlue_symm _ _ i z
  have hcases : ∀ q : F, (∃ i z, q = (κ i).symm z) ∨ ∀ t, φ t q = q := fun q => by
    by_cases hq : ∃ i, q ∈ (κ i).source
    · obtain ⟨i, hi⟩ := hq
      exact Or.inl ⟨i, κ i q, ((κ i).left_inv hi).symm⟩
    · exact Or.inr fun t => dif_neg hq
  -- half-discs which contain everything that moves
  obtain ⟨c, hc1, hc⟩ : ∃ c : ℝ, 1 ≤ c ∧ ∀ z ∈ K, ∀ k, |z.1 k| ≤ c := by
    obtain ⟨C, hC⟩ := (hK.image continuous_subtype_val).isBounded.exists_norm_le
    exact ⟨max 1 C, le_max_left _ _, fun z hz k => ((PiLp.norm_apply_le z.1 k).trans
      (hC _ (mem_image_of_mem _ hz))).trans (le_max_right _ _)⟩
  have hc0 : 0 < c := one_pos.trans_le hc1
  have hi : ∀ b : B, ∃ i, (κ i).symm (halfPoint 0 0) = b := fun b => hκ.range_eq.symm.subset b.2
  choose i hi using hi
  -- the marked points stay in the compact set
  have hmov : ∀ t > 0, T t (halfPoint 0 0) ∈ K := fun t ht => by
    by_contra hn
    have h1 := hadd (-t) t (halfPoint 0 0)
    rw [neg_add_cancel, h0, hTK (-t) _ hn] at h1
    have h2 := (hpos t ht).2
    rw [← h1, halfPoint_val_one] at h2
    exact h2.false
  refine ⟨φ, fun b => largeDisc κ c (i b), hκ.contMDiff_chartGlue
    (g := fun t i z => (κ i).symm (T t z)) (fun i => (hκ.contMDiff_symm i).comp hT) contMDiff_id hK
    fun t i z hz => by rw [hTK t z hz, id], fun q => ?_, fun s t q => ?_,
    fun b => ⟨isOrientedHalfDisc_largeDisc hκ hc0 _, ?_⟩, fun b b' hne => ?_, fun t q hq => ?_,
    fun b t ht => ?_, fun i t x y ht hx hy => by rw [hφ, htr t x y ht hx hy]⟩
  · obtain ⟨i, z, rfl⟩ | hq := hcases q
    · rw [hφ, h0]
    · exact hq 0
  · obtain ⟨i, z, rfl⟩ | hq := hcases q
    · rw [hφ, hφ, hφ, hadd]
    · rw [hq, hq, hq]
  · beta_reduce
    rw [largeDisc_apply, ← hi b]
    change (κ (i b)).symm (halfPoint (c ^ 2 * 0) (-(c * 0))) = _
    rw [mul_zero, mul_zero, neg_zero]
  · have hij : i b ≠ i b' := fun h => hne (Subtype.ext (by rw [← hi b, ← hi b', h]))
    refine (hκ.disjoint hij).mono ?_ ?_ <;>
      exact image_subset_iff.2 fun z _ => hκ.symm_mem _ _
  · obtain ⟨j, z, rfl⟩ | hq' := hcases q
    · rw [hφ, hTK]
      intro hz
      obtain ⟨w, hw, hwz, -⟩ := exists_largeDisc_eq κ hc1 j (hc z hz 0) (hc z hz 1) z.2
      have hb : (κ j).symm (halfPoint 0 0) ∈ B := hκ.range_eq.subset ⟨j, rfl⟩
      refine hq ⟨_, hb⟩ ⟨w, hw, ?_⟩
      beta_reduce
      rw [(hκ.symm_eq_symm_iff.1 (hi ⟨_, hb⟩)).1, hwz, halfPoint_eta]
    · exact hq' t
  · obtain ⟨h1, h2⟩ := hpos t ht
    obtain ⟨w, hw, hwz, hw0, hw1⟩ := exists_largeDisc_eq κ hc1 (i b) (x := 0)
      (by simpa using hc0.le) (hc _ (hmov t ht) 1) le_rfl
    refine ⟨w, hw, by rw [hw0, zero_div], by rw [hw1]; exact neg_neg_of_pos (div_pos h2 hc0), ?_⟩
    refine (?_ : φ t b = _).trans hwz.symm
    rw [← hi b, hφ]
    exact congrArg (κ (i b)).symm ((halfPoint_eta _).symm.trans (by rw [h1]))

end MixedLemmas.Skein
