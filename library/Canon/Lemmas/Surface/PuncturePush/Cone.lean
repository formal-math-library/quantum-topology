/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Manifold.ChartMix
import Canon.Lemmas.Manifold.GluedManifold
import Canon.Lemmas.Surface.PuncturePush.Implant

/-!
# A box at a puncture

Let the surface `S₀` be the compact surface `K` minus a finite set `P` of points, and let `p` be
one of these points.  In the chart of `K` at `p`, with `p` at the point `x`, the cone of the
points `x + a (s, s u)`, `0 < s < 3`, `|u| < 1`, lies in the interior of the half-plane and, for
a small `a`, in the chart and off the other points of `P`.  It is a box of `S₀`
(`Surface.PuncturePush.IsBox`) which runs into the puncture `p`: the part `s ≤ 2`,
`|u| ≤ 1 / 2` of the cone is closed in `S₀`, since together with `p` it is compact in `K`.

## Main definitions

* `Surface.PuncturePush.cone x a`, `Surface.PuncturePush.coneCoord x a`: the parametrisation
  and the coordinates of a cone of the plane with apex `x`.

## Main statements

* `Surface.PuncturePush.exists_isBox_of_puncture`: a surface with a puncture has a box of
  interior points whose point `c (1 / 4, 0)` lies in the component of the puncture.
-/

open Set Function Filter
open scoped ContDiff Manifold Topology

noncomputable section

namespace Surface.PuncturePush

/-- The parametrisation of a cone of the plane with apex `x`: the point `(s, u)` of the plane
goes to `x + a (s, s u)`. -/
def cone (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (y : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  x + (a * y.1) • EuclideanSpace.single 0 (1 : ℝ) +
    (a * y.1 * y.2) • EuclideanSpace.single 1 (1 : ℝ)

/-- The coordinates of a cone of the plane with apex `x`, inverse to its parametrisation where
the first coordinate of a point is not that of the apex. -/
def coneCoord (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (w : EuclideanSpace ℝ (Fin 2)) : ℝ × ℝ :=
  ((w 0 - x 0) / a, (w 1 - x 1) / (w 0 - x 0))

variable {x : EuclideanSpace ℝ (Fin 2)} {a : ℝ}

/-- The first coordinate of a point of the cone. -/
theorem cone_apply_zero (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (y : ℝ × ℝ) :
    cone x a y 0 = x 0 + a * y.1 := by
  simp [cone]

/-- The second coordinate of a point of the cone. -/
theorem cone_apply_one (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (y : ℝ × ℝ) :
    cone x a y 1 = x 1 + a * y.1 * y.2 := by
  simp [cone]

/-- The parametrisation of a cone is smooth. -/
theorem contDiff_cone (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) : ContDiff ℝ ∞ (cone x a) := by
  unfold cone
  fun_prop

/-- The distance of a point of the cone to the apex. -/
theorem dist_cone_le (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ) (y : ℝ × ℝ) :
    dist (cone x a y) x ≤ |a * y.1| + |a * y.1 * y.2| := by
  rw [dist_eq_norm]
  have h : cone x a y - x = (a * y.1) • EuclideanSpace.single 0 (1 : ℝ) +
      (a * y.1 * y.2) • EuclideanSpace.single 1 (1 : ℝ) := by
    unfold cone
    abel
  rw [h]
  refine (norm_add_le _ _).trans ?_
  simp [norm_smul]

/-- The coordinates of a point of the cone off the apex are its parameters. -/
theorem coneCoord_cone (ha : a ≠ 0) {y : ℝ × ℝ} (hy : y.1 ≠ 0) :
    coneCoord x a (cone x a y) = y := by
  unfold coneCoord
  rw [cone_apply_zero, cone_apply_one]
  refine Prod.ext ?_ ?_
  · simp only [add_sub_cancel_left]
    field_simp
  · simp only [add_sub_cancel_left]
    field_simp

/-- The point of the cone with the coordinates of a point `w` is `w`, when the first coordinate
of `w` is not that of the apex. -/
theorem cone_coneCoord (ha : a ≠ 0) {w : EuclideanSpace ℝ (Fin 2)} (hw : w 0 - x 0 ≠ 0) :
    cone x a (coneCoord x a w) = w := by
  ext i
  fin_cases i
  · show cone x a (coneCoord x a w) 0 = w 0
    rw [cone_apply_zero]
    simp only [coneCoord]
    field_simp
    ring
  · show cone x a (coneCoord x a w) 1 = w 1
    rw [cone_apply_one]
    simp only [coneCoord]
    field_simp
    ring

/-- The coordinates of a cone are smooth where the first coordinate is not that of the apex. -/
theorem contDiffAt_coneCoord (x : EuclideanSpace ℝ (Fin 2)) (a : ℝ)
    {w : EuclideanSpace ℝ (Fin 2)} (hw : w 0 - x 0 ≠ 0) : ContDiffAt ℝ ∞ (coneCoord x a) w := by
  have h0 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => w 0 - x 0) w := by fun_prop
  have h1 : ContDiffAt ℝ ∞ (fun w : EuclideanSpace ℝ (Fin 2) => w 1 - x 1) w := by fun_prop
  exact (h0.div_const a).prodMk (h1.div h0 hw)

variable {K : Type*} [TopologicalSpace K] [ChartedSpace (EuclideanHalfSpace 2) K]
  [IsManifold (𝓡∂ 2) ∞ K] [T2Space K]
  {S₀ : Type*} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]

/-- **A box at a puncture.**  Let `S₀` be the surface `K` minus the finite set `P`, through the
diffeomorphism `e`, and let `p` be a point of `P`.  Then `S₀` has a box of interior points,
running into the puncture `p`: its point `c (1 / 4, 0)` is an interior point of `K` in the
connected component of `p`. -/
theorem exists_isBox_of_puncture {P : Set K} (hP : P.Finite) {U : TopologicalSpace.Opens K}
    (hU : (U : Set K) = Pᶜ) (e : S₀ ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ U) {p : K} (hp : p ∈ P) :
    ∃ (W : Set S₀) (c : ℝ × ℝ → S₀) (g : S₀ → ℝ × ℝ), IsBox (𝓡∂ 2) W c g ∧
      (∀ z ∈ W, z ∉ (𝓡∂ 2).boundary S₀) ∧ (e (c (1 / 4, 0)) : K) ∉ (𝓡∂ 2).boundary K ∧
      (e (c (1 / 4, 0)) : K) ∈ connectedComponent p := by
  classical
  set φ := extChartAt (𝓡∂ 2) p with hφ
  set xp := φ p with hxp
  -- the embedding of `S₀` into `K`
  let jK : S₀ → K := fun z => (e z : K)
  have hjK : ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ jK := contMDiff_subtype_val.comp e.contMDiff
  have hjinj : Injective jK := Subtype.val_injective.comp e.injective
  have hjU : ∀ z, jK z ∉ P := fun z hz => by
    have h1 : jK z ∈ (U : Set K) := (e z).2
    rw [hU] at h1
    exact h1 hz
  have hbd : ∀ z, z ∈ (𝓡∂ 2).boundary S₀ → jK z ∈ (𝓡∂ 2).boundary K := fun z hz => by
    rw [← e.preimage_boundary (by simp)] at hz
    have h1 : e z ∈ (𝓡∂ 2).boundary U := hz
    rw [← (Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡∂ 2) (n := ∞) U).preimage_boundary
      (by simp)] at h1
    exact h1
  -- a radius
  have hA : φ.source ∩ (P \ {p})ᶜ ∈ 𝓝 p :=
    inter_mem (extChartAt_source_mem_nhds p)
      ((hP.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp))
  obtain ⟨r₁, hr₁, hball₁⟩ :=
    Metric.mem_nhds_iff.1 (extChartAt_preimage_mem_nhds (I := 𝓡∂ 2) hA)
  obtain ⟨r₂, hr₂, hball₂⟩ :=
    Metric.mem_nhdsWithin_iff.1 (extChartAt_target_mem_nhdsWithin (I := 𝓡∂ 2) p)
  set a := min r₁ r₂ / 7 with ha
  have ha0 : 0 < a := by positivity
  have hxp0 : 0 ≤ xp 0 := by
    have h1 : xp ∈ range (𝓡∂ 2) :=
      extChartAt_target_subset_range p (φ.map_source (mem_extChartAt_source p))
    rwa [range_modelWithCornersEuclideanHalfSpace] at h1
  -- the points of the closed rectangle
  have hcl : ∀ y ∈ Icc (0 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1, cone xp a y ∈ φ.target ∧
      φ.symm (cone xp a y) ∈ φ.source ∧ φ.symm (cone xp a y) ∉ P \ {p} := by
    rintro y ⟨⟨h1, h2⟩, h3, h4⟩
    have hd : dist (cone xp a y) xp < min r₁ r₂ := by
      refine (dist_cone_le xp a y).trans_lt ?_
      have e1 : |a * y.1| ≤ a * 3 := by
        rw [abs_of_nonneg (by positivity)]
        nlinarith
      have e2 : |a * y.1 * y.2| ≤ a * 3 := by
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ a * y.1)]
        have : |y.2| ≤ 1 := abs_le.2 ⟨h3, h4⟩
        nlinarith [mul_nonneg ha0.le h1, abs_nonneg y.2]
      have : a * 7 = min r₁ r₂ := by
        rw [ha]
        ring
      linarith
    have hrange : cone xp a y ∈ range (𝓡∂ 2) := by
      rw [range_modelWithCornersEuclideanHalfSpace]
      show 0 ≤ cone xp a y 0
      rw [cone_apply_zero]
      nlinarith
    have ht : cone xp a y ∈ φ.target := hball₂ ⟨lt_of_lt_of_le hd (min_le_right _ _), hrange⟩
    have hs := hball₁ (lt_of_lt_of_le hd (min_le_left _ _))
    exact ⟨ht, hs.1, hs.2⟩
  have hrectcl : rect ⊆ Icc (0 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := fun y hy =>
    ⟨⟨hy.1.1.le, hy.1.2.le⟩, hy.2.1.le, hy.2.2.le⟩
  have hmemU : ∀ y ∈ rect, φ.symm (cone xp a y) ∈ U := by
    intro y hy
    obtain ⟨ht, hs, hnP⟩ := hcl y (hrectcl hy)
    show φ.symm (cone xp a y) ∈ (U : Set K)
    rw [hU]
    intro hP'
    refine hnP ⟨hP', fun hpp => ?_⟩
    have h1 : cone xp a y = xp := by
      rw [← φ.right_inv ht, mem_singleton_iff.1 hpp]
    have h2 := congrFun (congrArg (fun w : EuclideanSpace ℝ (Fin 2) => w.ofLp) h1) 0
    have h3 : cone xp a y 0 = xp 0 := h2
    rw [cone_apply_zero] at h3
    have := mul_pos ha0 hy.1.1
    linarith
  -- the parametrisation and the coordinates
  have h10 : ((1 : ℝ), (0 : ℝ)) ∈ rect := ⟨⟨by norm_num, by norm_num⟩, by norm_num, by norm_num⟩
  let u₀ : U := ⟨φ.symm (cone xp a (1, 0)), hmemU _ h10⟩
  let incl : ℝ × ℝ → U := fun y =>
    if h : φ.symm (cone xp a y) ∈ U then ⟨φ.symm (cone xp a y), h⟩ else u₀
  have hincl : ∀ y ∈ rect, (incl y : K) = φ.symm (cone xp a y) := fun y hy => by
    simp [incl, hmemU y hy]
  let c : ℝ × ℝ → S₀ := fun y => e.symm (incl y)
  have hjc : ∀ y ∈ rect, jK (c y) = φ.symm (cone xp a y) := fun y hy => by
    simp [jK, c, hincl y hy]
  let g : S₀ → ℝ × ℝ := fun z => coneCoord xp a (φ (jK z))
  let W : Set S₀ := {z | jK z ∈ φ.source ∧ g z ∈ rect}
  have hgc : ∀ y ∈ rect, g (c y) = y := fun y hy => by
    show coneCoord xp a (φ (jK (c y))) = y
    rw [hjc y hy, φ.right_inv (hcl y (hrectcl hy)).1]
    exact coneCoord_cone ha0.ne' hy.1.1.ne'
  have hpos : ∀ w : EuclideanSpace ℝ (Fin 2), coneCoord xp a w ∈ rect → 0 < w 0 - xp 0 := by
    intro w hw
    have h1 : 0 < (w 0 - xp 0) / a := hw.1.1
    by_contra hcon
    exact absurd h1 (not_lt.2 (div_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) ha0.le))
  have hcg : ∀ z ∈ W, c (g z) = z := fun z hz => by
    apply hjinj
    rw [hjc _ hz.2]
    show φ.symm (cone xp a (coneCoord xp a (φ (jK z)))) = jK z
    rw [cone_coneCoord ha0.ne' (hpos _ hz.2).ne', φ.left_inv hz.1]
  have hmaps : MapsTo c rect W := fun y hy =>
    ⟨by rw [hjc y hy]; exact φ.map_target (hcl y (hrectcl hy)).1, by rw [hgc y hy]; exact hy⟩
  -- the box is open
  have hΩ : IsOpen {w : EuclideanSpace ℝ (Fin 2) | coneCoord xp a w ∈ rect} := by
    have hs : IsOpen {w : EuclideanSpace ℝ (Fin 2) | w 0 - xp 0 ≠ 0} :=
      isOpen_ne_fun (by fun_prop) continuous_const
    have hc : ContinuousOn (coneCoord xp a) {w | w 0 - xp 0 ≠ 0} := fun w hw =>
      (contDiffAt_coneCoord xp a hw).continuousAt.continuousWithinAt
    have h1 := hc.isOpen_inter_preimage hs isOpen_rect
    have h2 : {w : EuclideanSpace ℝ (Fin 2) | coneCoord xp a w ∈ rect} =
        {w | w 0 - xp 0 ≠ 0} ∩ coneCoord xp a ⁻¹' rect :=
      Set.ext fun w => ⟨fun hw => ⟨(hpos w hw).ne', hw⟩, fun hw => hw.2⟩
    rw [h2]
    exact h1
  have hWopen : IsOpen W :=
    ((continuousOn_extChartAt p).isOpen_inter_preimage (isOpen_extChartAt_source p)
      hΩ).preimage hjK.continuous
  -- smoothness
  have hcsm : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ c rect := by
    intro y hy
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) ∞ incl y := by
      rw [← ContMDiffAt.subtypeVal_comp_iff U incl y]
      have hev : (Subtype.val ∘ incl) =ᶠ[𝓝 y] φ.symm ∘ cone xp a :=
        Filter.eventually_of_mem (isOpen_rect.mem_nhds hy) hincl
      refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
      obtain ⟨ht, -, -⟩ := hcl y (hrectcl hy)
      have hint : cone xp a y ∈ interior (range (𝓡∂ 2)) := by
        rw [interior_range_modelWithCornersEuclideanHalfSpace]
        show 0 < cone xp a y 0
        rw [cone_apply_zero]
        have := mul_pos ha0 hy.1.1
        linarith
      have htn : φ.target ∈ 𝓝 (cone xp a y) :=
        nhds_of_nhdsWithin_of_nhds (mem_interior_iff_mem_nhds.1 hint)
          (extChartAt_target_mem_nhdsWithin_of_mem ht)
      have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡∂ 2) ∞ φ.symm (cone xp a y) :=
        (contMDiffOn_extChartAt_symm p).contMDiffAt htn
      exact ContMDiffAt.comp y h2 (contDiff_cone xp a).contMDiff.contMDiffAt
    exact ContMDiffAt.comp y e.symm.contMDiff.contMDiffAt h1
  have hgsm : ContMDiffOn (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) ∞ g W := by
    intro z hz
    refine ContMDiffAt.contMDiffWithinAt ?_
    have h1 : ContMDiffAt (𝓡∂ 2) 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) ∞ φ (jK z) :=
      contMDiffAt_extChartAt' (by rw [← extChartAt_source (𝓡∂ 2)]; exact hz.1)
    have h2 : ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) 𝓘(ℝ, ℝ × ℝ) ∞ (coneCoord xp a)
        (φ (jK z)) :=
      (contDiffAt_coneCoord xp a (hpos _ hz.2).ne').contMDiffAt
    exact ContMDiffAt.comp z h2 (ContMDiffAt.comp z h1 hjK.contMDiffAt)
  -- the closed part
  have hclosed : IsClosed (c '' core) := by
    have hQ : IsCompact (φ.symm '' (cone xp a '' (Icc (0 : ℝ) 2 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))) := by
      refine ((isCompact_Icc.prod isCompact_Icc).image
        (contDiff_cone xp a).continuous).image_of_continuousOn
        ((continuousOn_extChartAt_symm p).mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      exact (hcl y ⟨⟨hy.1.1, by linarith [hy.1.2]⟩, by linarith [hy.2.1],
        by linarith [hy.2.2]⟩).1
    have heq : c '' core =
        jK ⁻¹' (φ.symm '' (cone xp a '' (Icc (0 : ℝ) 2 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2)))) := by
      ext z
      constructor
      · rintro ⟨y, hy, rfl⟩
        exact ⟨cone xp a y, ⟨y, ⟨⟨hy.1.1.le, hy.1.2⟩, hy.2⟩, rfl⟩,
          (hjc y (core_subset_rect hy)).symm⟩
      · rintro ⟨_, ⟨y, hy, rfl⟩, hyz⟩
        have hy0 : 0 < y.1 := by
          rcases hy.1.1.eq_or_lt with h0 | h0
          · exfalso
            have h1 : cone xp a y = xp := by
              unfold cone
              rw [← h0]
              simp
            rw [h1] at hyz
            have h2 : φ.symm xp = p := extChartAt_to_inv p
            exact hjU z (by rw [← hyz, h2]; exact hp)
          · exact h0
        have hyc : y ∈ core := ⟨⟨hy0, hy.1.2⟩, hy.2⟩
        exact ⟨y, hyc, hjinj ((hjc y (core_subset_rect hyc)).trans hyz)⟩
    rw [heq]
    exact hQ.isClosed.preimage hjK.continuous
  -- the points of the box are interior points
  have hint : ∀ z ∈ W, jK z ∉ (𝓡∂ 2).boundary K := by
    intro z hz hb
    have h1 : (𝓡∂ 2).IsInteriorPoint (jK z) := by
      rw [Manifold.isInteriorPoint_iff_extChartAt hz.1,
        interior_range_modelWithCornersEuclideanHalfSpace]
      show 0 < φ (jK z) 0
      have := hpos _ hz.2
      linarith
    exact Set.disjoint_left.1 (𝓡∂ 2).disjoint_interior_boundary h1 hb
  -- the new puncture lies in the component of the old one
  have hconn : jK (c (1 / 4, 0)) ∈ connectedComponent p := by
    have hseg : IsPreconnected (φ.symm '' (cone xp a '' (Icc (0 : ℝ) (1 / 4) ×ˢ {(0 : ℝ)}))) := by
      refine (((convex_Icc _ _).prod (convex_singleton _)).isPreconnected.image _
        (contDiff_cone xp a).continuous.continuousOn).image _
        ((continuousOn_extChartAt_symm p).mono ?_)
      rintro _ ⟨y, hy, rfl⟩
      have hy2 : y.2 = 0 := hy.2
      exact (hcl y ⟨⟨hy.1.1, by linarith [hy.1.2]⟩, by rw [hy2]; norm_num,
        by rw [hy2]; norm_num⟩).1
    have hp' : p ∈ φ.symm '' (cone xp a '' (Icc (0 : ℝ) (1 / 4) ×ˢ {(0 : ℝ)})) :=
      ⟨xp, ⟨(0, 0), ⟨⟨le_rfl, by norm_num⟩, rfl⟩, by simp [cone]⟩, extChartAt_to_inv p⟩
    exact hseg.subset_connectedComponent hp' ⟨cone xp a (1 / 4, 0),
      ⟨(1 / 4, 0), ⟨⟨by norm_num, le_rfl⟩, rfl⟩, rfl⟩, (hjc _ quarter_mem_rect).symm⟩
  exact ⟨W, c, g, ⟨hWopen, hcsm, hgsm, hmaps, fun z hz => hz.2, hgc, hcg, hclosed⟩,
    fun z hz hb => hint z hz (hbd z hb), hint _ (hmaps quarter_mem_rect), hconn⟩

end Surface.PuncturePush
