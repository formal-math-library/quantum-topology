/-
A chart of the torus brane.
-/
import Canon.Lemmas.Manifold.Orientation.CollarTwist
import Canon.Lemmas.SkeinCount.Axial.Torus
import Canon.Lemmas.SkeinCount.Axial.Unfold
import Canon.Lemmas.SkeinCount.FlatChart

/-!
# A chart of the torus brane

About the point `(-i, i, 0)` the torus brane has a chart in which the closed unit disc of the first
coordinate, without the point `i`, is the closed upper half-plane, and that of the second
coordinate, without the point `-i`, the closed lower half-plane.

## Main definitions and results

* `SkeinsOnBranes.Torus.chart`: the chart.
* `SkeinsOnBranes.Torus.isAdaptedChart`: it identifies its domain with the model.
-/

noncomputable section

open Set Filter Topology Module
open scoped Manifold ContDiff

namespace SkeinsOnBranes.Torus

/-- The domain of the chart. -/
def region : Set (Fin 3 → ℂ) :=
  {z | (z 0).im < 1 ∧ -1 < (z 1).im}

theorem isOpen_region : IsOpen region :=
  (isOpen_lt (Complex.continuous_im.comp (continuous_apply 0)) continuous_const).inter
    (isOpen_lt continuous_const (Complex.continuous_im.comp (continuous_apply 1)))

theorem convex_region : Convex ℝ region :=
  (convex_halfSpace_lt (f := fun z : Fin 3 → ℂ => (z 0).im)
    ⟨fun _ _ => rfl, fun _ _ => by simp⟩ 1).inter
      (convex_halfSpace_gt (f := fun z : Fin 3 → ℂ => (z 1).im)
        ⟨fun _ _ => rfl, fun _ _ => by simp⟩ (-1))

theorem im_neg_lt {z : Fin 3 → ℂ} (hz : z ∈ region) : (-z 1).im < 1 :=
  neg_lt.1 hz.2

/-- The chart. -/
def chart (z : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![unfold (z 0), -unfold (-z 1), z 2]

theorem contDiffAt_chart {z : Fin 3 → ℂ} (hz : z ∈ region) : ContDiffAt ℝ ∞ chart z := by
  have h0 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => unfold (z 0)) z :=
    (contDiffAt_unfold hz.1).comp z (contDiff_apply ℝ ℂ (0 : Fin 3)).contDiffAt
  have h1 : ContDiffAt ℝ ∞ (fun z : Fin 3 → ℂ => -unfold (-z 1)) z :=
    (ContDiffAt.comp z (contDiffAt_unfold (im_neg_lt hz))
      (contDiff_apply ℝ ℂ (1 : Fin 3)).contDiffAt.neg).neg
  refine contDiffAt_pi.2 fun k => ?_
  fin_cases k
  exacts [h0, h1, (contDiff_apply ℝ ℂ (2 : Fin 3)).contDiffAt]

theorem fderiv_chart {z : Fin 3 → ℂ} (hz : z ∈ region) (v : Fin 3 → ℂ) :
    fderiv ℝ chart z v = ![fderiv ℝ unfold (z 0) (v 0), fderiv ℝ unfold (-z 1) (v 1), v 2] := by
  have hd := (contDiffAt_chart hz).differentiableAt (by simp)
  have h0 := ((contDiffAt_unfold hz.1).differentiableAt (by simp)).hasFDerivAt.comp z
    (hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 3) z)
  have h1 := (((contDiffAt_unfold (im_neg_lt hz)).differentiableAt
    (by simp)).hasFDerivAt.comp z (hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 3) z).neg).neg
  funext k
  refine (DFunLike.congr_fun (fderiv_apply hd k).symm v).trans ?_
  fin_cases k
  · exact DFunLike.congr_fun h0.fderiv v
  · exact (DFunLike.congr_fun h1.fderiv v).trans (by simp)
  · exact DFunLike.congr_fun (hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 3) z).fderiv v

theorem injective_fderiv_chart {z : Fin 3 → ℂ} (hz : z ∈ region) :
    Function.Injective (fderiv ℝ chart z) := by
  intro v w h
  rw [fderiv_chart hz, fderiv_chart hz] at h
  funext k
  fin_cases k
  · exact injective_fderiv_unfold hz.1 (congrFun h 0)
  · exact injective_fderiv_unfold (im_neg_lt hz) (congrFun h 1)
  · exact congrFun h 2

/-- The point about which the chart is taken. -/
def origin : Fin 3 → ℂ :=
  ![-Complex.I, Complex.I, 0]

theorem mem_region {z : Fin 3 → ℂ} (h0 : z 0 = -Complex.I) (h1 : z 1 = Complex.I) : z ∈ region := by
  constructor
  · rw [h0]
    simp
  · rw [h1]
    simp

theorem origin_mem : origin ∈ region ∧ origin ∈ chain :=
  ⟨mem_region rfl rfl, by simp [origin], Complex.norm_I⟩

/-- On the line through the origin along the third axis the chart is the identity to first order. -/
theorem fderiv_chart_eq_self {z : Fin 3 → ℂ} (h0 : z 0 = -Complex.I) (h1 : z 1 = Complex.I)
    (v : Fin 3 → ℂ) : fderiv ℝ chart z v = v := by
  rw [fderiv_chart (mem_region h0 h1), h0, h1]
  funext k
  fin_cases k
  exacts [fderiv_unfold_base _, fderiv_unfold_base _, rfl]

theorem bijOn_chart : BijOn chart region univ := by
  refine ⟨fun _ _ => mem_univ _, fun z hz w hw h => ?_, fun y _ => ?_⟩
  · funext k
    fin_cases k
    · exact injOn_unfold hz.1 hw.1 (congrFun h 0)
    · exact neg_injective
        (injOn_unfold (im_neg_lt hz) (im_neg_lt hw) (neg_injective (congrFun h 1)))
    · exact congrFun h 2
  · obtain ⟨p, hp, hp'⟩ := exists_unfold_eq (y 0)
    obtain ⟨q, hq, hq'⟩ := exists_unfold_eq (-y 1)
    refine ⟨![p, -q, y 2], ⟨hp, show -1 < (-q).im by simpa using hq⟩, funext fun k => ?_⟩
    fin_cases k
    · exact hp'
    · show -unfold (- -q) = y 1
      rw [neg_neg, hq', neg_neg]
    · rfl

/-- In the chart the four-chain is where the first two coordinates are real. -/
theorem mem_chain_iff {z : Fin 3 → ℂ} (hz : z ∈ region) :
    z ∈ chain ↔ (chart z 0).im = 0 ∧ (chart z 1).im = 0 := by
  have h1 : (chart z 1).im = 0 ↔ (unfold (-z 1)).im = 0 := neg_eq_zero
  rw [h1, im_unfold_eq_zero_iff (im_neg_lt hz), norm_neg]
  exact and_congr_left' (im_unfold_eq_zero_iff hz.1).symm

/-- The chart preserves the orientation of `ℂ³`. -/
theorem preservesAt_chart {z : Fin 3 → ℂ} (hz : z ∈ region) :
    Flat.ambient.PreservesAt Flat.ambient chart z := by
  refine Manifold.Orientation.PreservesAt.of_isPreconnected convex_region.isPreconnected
    (fun y hy => ((contDiffAt_chart hy).of_le (by simp)).contMDiffAt) (fun y hy => ?_) origin_mem.1
    ⟨LinearEquiv.refl ℝ (Fin 3 → ℂ), fun v => ?_,
      Manifold.Orientation.reindex_finCongr_map_refl (E := Fin 3 → ℂ) _ _⟩ hz
  · rw [mfderiv_eq_fderiv]
    exact ⟨injective_fderiv_chart hy,
      (LinearMap.injective_iff_surjective (f := (fderiv ℝ chart y).toLinearMap)).1
        (injective_fderiv_chart hy)⟩
  · rw [mfderiv_eq_fderiv]
    exact (fderiv_chart_eq_self rfl rfl v).symm

/-! ### The chart on the brane -/

theorem norm_cayInv (a : ℝ) : ‖cayInv a‖ = 1 := by
  have h : ‖(a : ℂ) - 2 * Complex.I‖ = ‖(a : ℂ) + 2 * Complex.I‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), Complex.sq_norm, Complex.sq_norm]
    simp [Complex.normSq_apply]
  have h0 : (a : ℂ) + 2 * Complex.I ≠ 0 := fun h => by simpa using congrArg Complex.im h
  rw [cayInv, norm_div, norm_mul, Complex.norm_I, one_mul, h, div_self (norm_ne_zero_iff.2 h0)]

/-- The point of the torus with the given real coordinates in the chart. -/
def realPoint (y : Fin 3 → ℝ) : Fin 3 → ℂ :=
  ![cayInv (y 0), -cayInv ((-y 1 : ℝ) : ℂ), (y 2 : ℂ)]

theorem realPoint_mem (y : Fin 3 → ℝ) : realPoint y ∈ region ∧ realPoint y ∈ chain := by
  have h (a : ℝ) : (cayInv a).im < 1 := im_cayInv_lt (by simp)
  refine ⟨⟨h _, ?_⟩, norm_cayInv _, (norm_neg _).trans (norm_cayInv _)⟩
  show -1 < (-cayInv ((-y 1 : ℝ) : ℂ)).im
  rw [Complex.neg_im]
  exact neg_lt_neg (h _)

theorem continuous_realPoint : Continuous realPoint := by
  have h : Continuous fun a : ℝ => cayInv a := by
    refine Continuous.div (by fun_prop) (by fun_prop) fun a h => ?_
    simpa using congrArg Complex.im h
  refine continuous_pi fun k => ?_
  fin_cases k
  · exact h.comp (continuous_apply 0)
  · exact (h.comp (continuous_apply 1).neg).neg
  · exact Complex.continuous_ofReal.comp (continuous_apply 2)

theorem eq_realPoint {z : Fin 3 → ℂ} (hz : z ∈ region) (hz' : z ∈ chain) (h2 : (z 2).im = 0) :
    z = realPoint fun k => (chart z k).re := by
  have h (c : ℂ) (hc : c.im < 1) (hc' : ‖c‖ = 1) : cayInv ((unfold c).re : ℂ) = c := by
    have h1 : ((unfold c).re : ℂ) = cay c := by
      rw [← unfold_of_norm_le hc'.le]
      exact Complex.ext rfl ((im_unfold_eq_zero_iff hc).2 hc').symm
    rw [h1, cayInv_cay (ne_I_of_im_lt hc)]
  funext k
  fin_cases k
  · exact (h _ hz.1 hz'.1).symm
  · show z 1 = -cayInv ((-(-unfold (-z 1)).re : ℝ) : ℂ)
    rw [Complex.neg_re, neg_neg, h _ (im_neg_lt hz) ((norm_neg _).trans hz'.2), neg_neg]
  · exact Complex.ext rfl h2

/-- At the origin of the chart the real vectors are the tangent vectors of the torus. -/
theorem fderiv_invFun_origin (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ invFun origin (Flat.real v) = v := by
  have hl : HasDerivAt (fun t : ℝ => origin + t • Flat.real v) (Flat.real v) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Flat.real v)).const_add origin
  have hk (k : Fin 3) : HasDerivAt (fun t : ℝ => (origin + t • Flat.real v) k) (v k : ℂ) 0 :=
    hasDerivAt_pi.1 hl k
  have hre {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' 0) : HasDerivAt (fun t => (c t).re) c'.re 0 :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have him {c : ℝ → ℂ} {c' : ℂ} (hc : HasDerivAt c c' 0) : HasDerivAt (fun t => (c t).im) c'.im 0 :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
  have h2 : HasDerivAt (fun t : ℝ => secondInv (origin + t • Flat.real v)) ⟨v 1, v 2⟩ 0 := by
    refine ((hre (hk 2)).exp.smul (hk 1)).congr_deriv ?_
    apply Complex.ext <;> simp [origin]
  have h1 : HasDerivAt (fun t : ℝ => firstInv (origin + t • Flat.real v)) ⟨v 0, v 1⟩ 0 := by
    refine ((hre h2).neg.exp.smul (hk 0)).congr_deriv ?_
    apply Complex.ext <;> simp [origin, secondInv]
  have h3 := ((contDiff_invFun.differentiable (by simp)) origin).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) hl (by simp)
  have h4 (k : Fin 3) := (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3
  ext k
  fin_cases k
  · exact (h4 0).unique (hre h1)
  · exact (h4 1).unique (him h1)
  · exact (h4 2).unique (him h2)

/-- The real coordinates of the points of the torus. -/
def coordinates (x : EuclideanSpace ℝ (Fin 3)) : Fin 3 → ℝ :=
  fun k => (chart (toFun x) k).re

theorem contDiffAt_chart_toFun {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space)
    (hx' : toFun x ∈ region) : ContDiffAt ℝ ∞ (fun y => chart (toFun y)) x :=
  (contDiffAt_chart hx').comp x (contDiffAt_toFun hx)

theorem fderiv_chart_toFun {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) (hx' : toFun x ∈ region)
    (v : EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fun y => chart (toFun y)) x v = fderiv ℝ chart (toFun x) (fderiv ℝ toFun x v) :=
  DFunLike.congr_fun ((((contDiffAt_chart hx').differentiableAt (by simp)).hasFDerivAt.comp x
    ((contDiffAt_toFun hx).differentiableAt (by simp)).hasFDerivAt).fderiv) v

/-- On the torus the chart is real. -/
theorem fderiv_coordinates {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) (hx' : toFun x ∈ region)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (fun k => ((fderiv ℝ coordinates x v k : ℝ) : ℂ)) =
    fderiv ℝ (fun y => chart (toFun y)) x v := by
  have h0 := contDiffAt_chart_toFun hx hx'
  have hd := (h0.differentiableAt (by simp)).hasFDerivAt
  have hc : DifferentiableAt ℝ coordinates x := differentiableAt_pi.2 fun k =>
    (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_pi'.1 hd k)).differentiableAt
  funext k
  refine Complex.ext ?_ ?_
  · exact DFunLike.congr_fun ((hasFDerivAt_pi'.1 hc.hasFDerivAt k).unique
      (Complex.reCLM.hasFDerivAt.comp x (hasFDerivAt_pi'.1 hd k))) v
  · have h1 := Complex.imCLM.hasFDerivAt.comp x (hasFDerivAt_pi'.1 hd k)
    have h2 : (fun y => (chart (toFun y) k).im) =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [space.2.mem_nhds hx, (contDiffAt_toFun hx).continuousAt.preimage_mem_nhds
        (isOpen_region.mem_nhds hx')] with y hy hy'
      obtain ⟨h3, h4⟩ := (mem_chain_iff hy').1 (toFun_mem hy)
      fin_cases k
      exacts [h3, h4, Complex.ofReal_im _]
    exact (DFunLike.congr_fun ((h2.hasFDerivAt_iff.1 h1).unique (hasFDerivAt_const _ _)) v).symm

/-- The chart preserves the orientation of the torus. -/
theorem preservesAt_coordinates {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space)
    (hx' : toFun x ∈ region) : (Manifold.Orientation.euclidean 3).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, Fin 3 → ℝ) (realFrame 3).orientation) coordinates x := by
  have hS : {x | x ∈ space ∧ toFun x ∈ region} = range fun y => invFun (realPoint y) := by
    ext x
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨_, (congrArg invFun (eq_realPoint h2 (toFun_mem h1) (Complex.ofReal_im _)).symm).trans
        (invFun_toFun h1)⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨h1, h2⟩ := realPoint_mem y
      refine ⟨invFun_mem h2, ?_⟩
      rwa [toFun_invFun h2 (Complex.ofReal_im _)]
  have hc {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) (hx' : toFun x ∈ region) :
      ContDiffAt ℝ ∞ coordinates x := contDiffAt_pi.2 fun k =>
    Complex.reCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.1 (contDiffAt_chart_toFun hx hx') k)
  have hinj {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ space) (hx' : toFun x ∈ region) :
      Function.Injective (fderiv ℝ coordinates x) := fun v w hvw => by
    have h1 := fderiv_coordinates hx hx' v
    rw [hvw, fderiv_coordinates hx hx' w, fderiv_chart_toFun hx hx',
      fderiv_chart_toFun hx hx'] at h1
    exact (isAxial.fderiv_injective hx (injective_fderiv_chart hx' h1)).symm
  have h0 : toFun (invFun origin) = origin := toFun_invFun origin_mem.2 rfl
  refine Manifold.Orientation.PreservesAt.of_isPreconnected
    (U := {x | x ∈ space ∧ toFun x ∈ region}) ?_
    (fun y hy => ((hc hy.1 hy.2).of_le (by simp)).contMDiffAt) (fun y hy => ?_)
    (x₀ := invFun origin) ⟨invFun_mem origin_mem.2, h0.symm ▸ origin_mem.1⟩ ?_ ⟨hx, hx'⟩
  · rw [hS]
    exact isPreconnected_range (contDiff_invFun.continuous.comp continuous_realPoint)
  · rw [mfderiv_eq_fderiv]
    exact ⟨hinj hy.1 hy.2, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)
      (f := (fderiv ℝ coordinates y).toLinearMap)).1 (hinj hy.1 hy.2)⟩
  · obtain ⟨A, hA, hA'⟩ := Flat.preservesAt_coordinates (invFun origin)
    refine ⟨A, fun v => (hA v).trans ?_, hA'⟩
    have key (v : EuclideanSpace ℝ (Fin 3)) : fderiv ℝ coordinates (invFun origin) v = v.ofLp := by
      have hx₀ := invFun_mem origin_mem.2
      have h1 := fderiv_coordinates hx₀ (h0.symm ▸ origin_mem.1) v
      rw [fderiv_chart_toFun hx₀ (h0.symm ▸ origin_mem.1), h0, fderiv_chart_eq_self rfl rfl] at h1
      have h2 := isAxial.fderiv_inverse hx₀ v
      rw [h0, ← h1] at h2
      exact congrArg WithLp.ofLp ((fderiv_invFun_origin
        (WithLp.toLp 2 (fderiv ℝ coordinates (invFun origin) v))).symm.trans h2)
    refine (DFunLike.congr_fun ((PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 => ℝ :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] Fin 3 → ℝ).hasFDerivAt.hasMFDerivAt.mfderiv) v).trans ?_
    exact ((DFunLike.congr_fun (mfderiv_eq_fderiv (f := coordinates)) v).trans (key v)).symm

/-- **The chart identifies its domain with the model.** -/
theorem isAdaptedChart (s : ℝ) : brane.IsAdaptedChart s region chart := by
  refine BraneFamily.IsPointChart.isAdaptedChart ⟨isOpen_region, bijOn_chart,
    fun z hz => (contDiffAt_chart hz).contMDiffAt.contMDiffWithinAt,
    fun z hz => preservesAt_chart hz, fun z hz => ?_, fun m hm => ⟨1, one_ne_zero, ?_⟩,
    fun w hw => ?_, fun z hz hz' h0 h1 => ?_⟩ fun m hm => ?_
  · refine (Set.ext_iff.1 isAxial.range_eq z).trans ((and_congr_left' (mem_chain_iff hz)).trans ?_)
    exact ⟨fun ⟨⟨h0, h1⟩, h2⟩ k => by fin_cases k; exacts [h0, h1, h2], fun h => ⟨⟨h 0, h 1⟩, h 2⟩⟩
  · have h1 := (((contDiffAt_chart_toFun m.2 hm).differentiableAt
      (by simp)).hasFDerivAt.hasMFDerivAt).comp
      m ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := space)).mdifferentiable (by simp)
        m).hasMFDerivAt
    have h2 := DFunLike.congr_fun h1.mfderiv (Axial.field toFun invFun m)
    rw [Manifold.mfderiv_opens_subtype_val] at h2
    refine h2.trans ((fderiv_chart_toFun m.2 hm _).trans ?_)
    rw [isAxial.fderiv_field m.2, fderiv_chart (show toFun m ∈ region from hm)]
    funext k
    fin_cases k <;> simp
  · obtain ⟨h0, h1⟩ := (mem_chain_iff hw).1 (isAxial.chainMap_mem w)
    exact ⟨h0, h1, rfl, isAxial.injective_mfderiv_chainMap w⟩
  · refine isAxial.existsUnique_chainMap ((mem_chain_iff hz).2 ⟨h0, h1⟩) fun h2 => hz' ?_
    exact isAxial.range_eq.ge ⟨(mem_chain_iff hz).2 ⟨h0, h1⟩, h2⟩
  · exact (preservesAt_coordinates m.2 hm).comp
      (Manifold.Orientation.restrictOpens_preserves (Manifold.Orientation.euclidean 3) space m)
      (DifferentiableAt.mdifferentiableAt (differentiableAt_pi.2 fun k =>
        (Complex.reCLM.differentiableAt.comp m.1 (differentiableAt_pi.1
          ((contDiffAt_chart_toFun m.2 hm).differentiableAt (by simp)) k))))
      ((contMDiff_subtype_val (I := 𝓡 3) (n := ∞) (U := space)).mdifferentiable (by simp) m)

end SkeinsOnBranes.Torus
