/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.Wall.WallChartChange
import Canon.Lemmas.Skein.Wall.WallSard
import Canon.Lemmas.Skein.FiniteGeneration.Transverse

/-!
# The slide across a wall

In a wall chart `ψ` of a thickened surface `S × ℝ` (`Skein.KRel.IsWallChart`) the wall is the
plane `x = 0`.  The *slide across the wall* with parameter `w` moves the point with chart
coordinates `q = (x, y, z)` to `q + w f (x, y) μ (z) e₀`, where `f` is a damping function of the
shadow and `μ` a damping function of the height; it is the slide of
`Skein.Fibred.slideMap` by the vector `(w, 0)`.  For small `w` the slides are diffeomorphisms of
`S × ℝ` joined to the identity.  They fix the points whose shadow lies outside the set where
`f` does not vanish, and when `f ≥ 0` they do not change the velocities of the shadows of the
cores of a germ of a tangle at such points.  In the chart the shadow `(x, y)` of a point of a
core at a height where `μ = 1` is moved to `(x + w f (x, y), y)`, and for almost every `w` the
slid cores cross the wall transversally at their wall points which come from points over the
set where `f` does not vanish: this is Sard's lemma in dimension one
(`Skein.KRel.ae_forall_deriv_add_mul_ne_zero`), for the function `-x / f` of the parameter of
the core.

These are the ingredients of the box step which makes the cores of finitely many germs of
tangles transverse to the wall over one more wall chart.

## Main definitions

* `Skein.KRel.wallSlide ψ f μ w`: the slide across the wall.

## Main results

* `Skein.KRel.IsWallChart.exists_damping`, `Skein.KRel.exists_heightBump`: the damping functions.
* `Skein.KRel.IsWallChart.exists_pos_forall_diffeomorph_wallSlide`: the slides with small
  parameter form smooth families of diffeomorphisms starting at the identity.
* `Skein.KRel.IsWallChart.exists_pos_forall_image_wallSlide_subset`: small slides keep a compact
  set inside a given open neighbourhood.
* `Skein.KRel.IsWallChart.chart_fst_wallSlide`: the slide in the chart of the surface.
* `Skein.KRel.IsWallChart.deriv_chart_wallSlide_core_of_notMem`: where the damping function
  vanishes the slide does not change the velocity of the shadow of a core, in any wall chart.
* `Skein.KRel.IsWallChart.ae_forall_deriv_chart_wallSlide_core_ne_zero`: for almost every
  parameter the slid cores are transverse to the wall where the damping function does not
  vanish.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter MeasureTheory

noncomputable section

namespace Skein.KRel

open Reidemeister Reidemeister.Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [FiniteDimensional ℝ E] [IsManifold I ∞ S]

/-- The **slide across the wall** with parameter `w`, in the chart `ψ` of the thickened surface:
the point with chart coordinates `q` is moved to `q + w f (q₀, q₁) μ (q₂) e₀`, where `f` damps
the slide as a function of the shadow and `μ` as a function of the height; the points outside
the image of the chart are not moved. -/
def wallSlide (ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ : ℝ → ℝ) (w : ℝ) : S × ℝ → S × ℝ :=
  Fibred.slideMap ψ f μ (EuclideanSpace.single (0 : Fin 2) w)

/-- The vector `(w, 0)` of the plane is `w` times the first basis vector. -/
theorem single_zero_eq_smul (w : ℝ) :
    EuclideanSpace.single (0 : Fin 2) w = w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
  ext i
  fin_cases i <;> simp

variable {o : Manifold.Orientation I S} {W X : Set S}
  {e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → S × ℝ}
  {f : EuclideanSpace ℝ (Fin 2) → ℝ} {μ : ℝ → ℝ}

namespace IsWallChart

/-- The shadow of a point, read in the chart of the surface, lies where a function `f` of the
plane does not vanish exactly when the point lies over the image of that set. -/
theorem fst_mem_symm_image_iff (hψ : IsWallChart o W e ψ) (q : EuclideanSpace ℝ (Fin 3)) :
    (ψ q).1 ∈ e.symm '' {y | f y ≠ 0} ↔ f (shadowL q) ≠ 0 := by
  have hF := hψ.isFibreChart
  rw [hF.mem_symm_image_iff, Set.mem_ofPred_eq, hF.chart_proj q]
  exact ⟨fun h => h.2, fun h => ⟨hF.proj_mem_source q, h⟩⟩

/-! ### The slide in the chart -/

/-- The slide across the wall in the coordinates of the wall chart. -/
theorem wallSlide_apply (hψ : IsWallChart o W e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ) (μ : ℝ → ℝ)
    (w : ℝ) (q : EuclideanSpace ℝ (Fin 3)) :
    wallSlide ψ f μ w (ψ q) =
      ψ (q + (f (shadowL q) * μ (q 2)) • horizLift (EuclideanSpace.single (0 : Fin 2) w)) :=
  hψ.isFibreChart.slideMap_apply f μ _ q

/-- The slide with parameter `0` is the identity. -/
theorem wallSlide_zero (hψ : IsWallChart o W e ψ) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (μ : ℝ → ℝ) (x : S × ℝ) : wallSlide ψ f μ 0 x = x := by
  have h0 : EuclideanSpace.single (0 : Fin 2) (0 : ℝ) = 0 := by
    ext i
    simp
  rw [wallSlide, h0]
  exact hψ.isFibreChart.slideMap_zero f μ x

/-- The slide fixes the points which are not images of points of the cylinder over the closed
support of `f` with heights in the closed support of `μ`. -/
theorem wallSlide_of_notMem_image (hψ : IsWallChart o W e ψ) (w : ℝ) {x : S × ℝ}
    (hx : x ∉ ψ '' Fibred.slideCyl f μ) : wallSlide ψ f μ w x = x :=
  hψ.isFibreChart.slideMap_of_notMem_image _ hx

/-- The image of the cylinder in the thickened surface is compact. -/
theorem isCompact_image_slideCyl (hψ : IsWallChart o W e ψ) (hfc : HasCompactSupport f)
    (hμc : HasCompactSupport μ) : IsCompact (ψ '' Fibred.slideCyl f μ) :=
  (Fibred.isCompact_slideCyl hfc hμc).image hψ.isFibreChart.contMDiff.continuous

/-- The image of the cylinder lies over the closed unit disc of the chart of the surface, if the
closed support of `f` lies in the closed unit disc. -/
theorem fst_mem_of_mem_image_slideCyl (hψ : IsWallChart o W e ψ)
    (hf1 : tsupport f ⊆ Metric.closedBall 0 1) {x : S × ℝ} (hx : x ∈ ψ '' Fibred.slideCyl f μ) :
    x.1 ∈ e.symm '' Metric.closedBall 0 1 := by
  obtain ⟨q, hq, rfl⟩ := hx
  refine ⟨shadowL q, hf1 hq.1, ?_⟩
  rw [← hψ.isFibreChart.chart_proj q, e.left_inv (hψ.isFibreChart.proj_mem_source q)]

/-- The slide fixes the points whose shadow does not lie over the set where `f` does not
vanish. -/
theorem wallSlide_of_fst_notMem (hψ : IsWallChart o W e ψ) (w : ℝ) {x : S × ℝ}
    (hx : x.1 ∉ e.symm '' {y | f y ≠ 0}) : wallSlide ψ f μ w x = x := by
  by_cases hr : x ∈ range ψ
  · obtain ⟨q, rfl⟩ := hr
    have h0 : f (shadowL q) = 0 := by
      by_contra hne
      exact hx ((hψ.fst_mem_symm_image_iff q).2 hne)
    rw [hψ.wallSlide_apply, h0, zero_mul, zero_smul, add_zero]
  · exact hψ.wallSlide_of_notMem_image w fun hx' => hr (image_subset_range ψ _ hx')

/-- A point lies over the domain of the chart of the surface exactly when its slide does. -/
theorem fst_wallSlide_mem_source_iff (hψ : IsWallChart o W e ψ) (w : ℝ) {x : S × ℝ} :
    (wallSlide ψ f μ w x).1 ∈ e.source ↔ x.1 ∈ e.source := by
  by_cases hr : x ∈ range ψ
  · have h1 := hψ.mem_range_iff.1 hr
    obtain ⟨q, rfl⟩ := hr
    rw [hψ.wallSlide_apply]
    exact iff_of_true (hψ.isFibreChart.proj_mem_source _) h1
  · rw [hψ.wallSlide_of_notMem_image w fun hx' => hr (image_subset_range ψ _ hx')]

/-- **The slide in the chart of the surface.**  The shadow of the slide of a point over the
domain of the chart is the shadow of the point moved by `w f μ` in the direction across the
wall. -/
theorem chart_fst_wallSlide (hψ : IsWallChart o W e ψ) (w : ℝ) {x : S × ℝ}
    (hx : x.1 ∈ e.source) :
    e (wallSlide ψ f μ w x).1 =
      e x.1 + (f (e x.1) * μ x.2) • EuclideanSpace.single (0 : Fin 2) w := by
  obtain ⟨q, rfl⟩ := hψ.mem_range_iff.2 hx
  have hF := hψ.isFibreChart
  rw [hψ.wallSlide_apply, hF.chart_proj, hF.chart_proj, hψ.height, map_add, map_smul,
    shadowL_horizLift]

/-- The slides depend smoothly on the parameter and the point. -/
theorem contMDiff_wallSlide [T2Space S] (hψ : IsWallChart o W e ψ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun z : ℝ × S × ℝ => wallSlide ψ f μ z.1 z.2 := by
  have h0 : ContDiff ℝ ∞ fun w : ℝ => w • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) :=
    contDiff_id.smul contDiff_const
  have h1 : ContDiff ℝ ∞ fun w : ℝ => EuclideanSpace.single (0 : Fin 2) w := by
    rw [funext single_zero_eq_smul]
    exact h0
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ)))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin 2)).prod (I.prod 𝓘(ℝ, ℝ))) ∞
      fun z : ℝ × S × ℝ => (EuclideanSpace.single (0 : Fin 2) z.1, z.2) :=
    (h1.contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  have h3 : ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
      ((fun z : EuclideanSpace ℝ (Fin 2) × S × ℝ => Fibred.slideMap ψ f μ z.1 z.2) ∘
        fun z : ℝ × S × ℝ => (EuclideanSpace.single (0 : Fin 2) z.1, z.2)) := by
    apply ContMDiff.comp (hψ.isFibreChart.contMDiff_slideMap hf hfc hμ hμc) h2
  exact h3

/-! ### The damping functions -/

/-- **The damping function of the shadow.**  For a closed set `Q` of the surface there is a
smooth nonnegative function `f` of the plane of the chart, with closed support in the closed
unit disc, such that the set where `f` does not vanish corresponds to the open unit disc of the
chart minus `Q`. -/
theorem exists_damping (hψ : IsWallChart o W e ψ) {Q : Set S} (hQ : IsClosed Q) :
    ∃ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContDiff ℝ ∞ f ∧ (∀ x, 0 ≤ f x) ∧ HasCompactSupport f ∧
      tsupport f ⊆ Metric.closedBall 0 1 ∧
      e.symm '' {x | f x ≠ 0} = e.symm '' Metric.ball 0 1 \ Q := by
  have hsymm : Continuous e.symm := hψ.isFibreChart.continuous_symm
  set O' : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1 ∩ e.symm ⁻¹' Qᶜ with hO'
  have hO'open : IsOpen O' := Metric.isOpen_ball.inter (hQ.isOpen_compl.preimage hsymm)
  obtain ⟨f, hfsupp, hf, hfr⟩ := hO'open.exists_contDiff_support_eq (n := ⊤)
  have hfsupp' : {x | f x ≠ 0} = O' := hfsupp
  have hts : tsupport f ⊆ Metric.closedBall 0 1 := by
    refine closure_minimal ?_ Metric.isClosed_closedBall
    rw [hfsupp]
    exact fun x hx => Metric.ball_subset_closedBall hx.1
  refine ⟨f, hf, fun x => (hfr (mem_range_self x)).1,
    (isCompact_closedBall 0 1).of_isClosed_subset (isClosed_tsupport f) hts, hts, ?_⟩
  rw [hfsupp']
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨⟨x, hx1, rfl⟩, hx2⟩
  · rintro ⟨⟨x, hx1, rfl⟩, hx2⟩
    exact ⟨x, ⟨hx1, hx2⟩, rfl⟩

end IsWallChart

omit [FiniteDimensional ℝ E] [IsManifold I ∞ S] in
/-- **The damping function of the height.**  There is a smooth function of the height with
compact support which is `1` at the heights of all the points of the cores of finitely many
germs of tangles. -/
theorem exists_heightBump {ι : Type*} [Finite ι] {n m : ι → ℕ}
    {c : ∀ j, Fin (n j) → ℝ × ℝ → S × ℝ} {a : ∀ j, Fin (m j) → ℝ × ℝ → S × ℝ}
    (hg : ∀ j, IsTangleGerm I X (c j) (a j)) :
    ∃ μ : ℝ → ℝ, ContDiff ℝ ∞ μ ∧ HasCompactSupport μ ∧
      ∀ j k, ∀ s ∈ coreDom (n := n j) (m := m j) k, μ (core (c j) (a j) k s).2 = 1 := by
  -- a bound for the heights on each core
  have hbound : ∀ j (k : Fin (n j) ⊕ Fin (m j)), ∃ Z : ℝ,
      ∀ s ∈ coreDom (n := n j) (m := m j) k, |(core (c j) (a j) k s).2| ≤ Z := by
    intro j k
    have hcont : ContinuousOn (fun s : ℝ => (core (c j) (a j) k s).2) (Icc 0 1) :=
      continuous_snd.comp_continuousOn
        (((hg j).continuousOn_core k).mono (Icc_subset_coreDom k))
    obtain ⟨Z, hZ⟩ := isCompact_Icc.exists_bound_of_continuousOn hcont
    refine ⟨Z, fun s hs => ?_⟩
    rcases k with i | i
    · have hper : Function.Periodic (fun s : ℝ => c j i (s, 0)) 1 := fun s =>
        (hg j).closed.2.1 i s 0
      have hfr : c j i (Int.fract s, 0) = c j i (s, 0) := by
        have h2 := hper.int_mul ⌊s⌋ (Int.fract s)
        simp only [mul_one, Int.fract_add_floor] at h2
        exact h2.symm
      have h3 := hZ (Int.fract s) ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
      simp only [core_inl, hfr, Real.norm_eq_abs] at h3
      exact h3
    · exact hZ s hs
  choose Z hZ using hbound
  have hZ1 : ∀ j, ∃ Zj : ℝ, ∀ k, Z j k ≤ Zj := fun j =>
    ⟨_, fun k => le_ciSup (Set.finite_range (Z j)).bddAbove k⟩
  choose Z' hZ' using hZ1
  obtain ⟨Z₀, hZ₀⟩ : ∃ Z₀ : ℝ, ∀ j, Z' j ≤ Z₀ :=
    ⟨_, fun j => le_ciSup (Set.finite_range Z').bddAbove j⟩
  set r : ℝ := |Z₀| + 1 with hr
  have hrpos : 0 < r := by positivity
  let β : ContDiffBump (0 : ℝ) := ⟨r, r + 1, hrpos, by linarith⟩
  refine ⟨β, β.contDiff, β.hasCompactSupport, fun j k s hs => ?_⟩
  have h1 := (hZ j k s hs).trans ((hZ' j k).trans (hZ₀ j))
  refine β.one_of_mem_closedBall ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  have := le_abs_self Z₀
  linarith

namespace IsWallChart

/-! ### Small slides -/

/-- **The slides with small parameter are diffeomorphisms joined to the identity.**  For every
small `w` there is a smooth family of diffeomorphisms `φ v` of the thickened surface which is
the slide with parameter `ρ v * w` for the smooth step `ρ = Real.smoothTransition`: it starts at
the identity and ends at the slide with parameter `w`. -/
theorem exists_pos_forall_diffeomorph_wallSlide [T2Space S] (hψ : IsWallChart o W e ψ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) :
    ∃ ε > 0, ∀ w : ℝ, |w| < ε →
      ∃ φ : ℝ → (S × ℝ) ≃ₘ⟮I.prod 𝓘(ℝ, ℝ), I.prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ContMDiff (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) (I.prod 𝓘(ℝ, ℝ)) ∞
          (fun q : ℝ × S × ℝ => φ q.1 q.2) ∧
        ∀ v x, φ v x = wallSlide ψ f μ (Real.smoothTransition v * w) x := by
  have hF := hψ.isFibreChart
  obtain ⟨ε, hε, hall⟩ := hF.exists_pos_forall_diffeomorph_family
    (Fibred.contDiff_slideDisp hf hμ) (Fibred.isCompact_slideCyl hfc hμc)
    (fun a q hq => Fibred.slideDisp_of_notMem a hq) (Fibred.slideDisp_zero f μ)
  refine ⟨ε, hε, fun w hw => ?_⟩
  have hn : ‖EuclideanSpace.single (0 : Fin 2) w‖ = |w| :=
    PiLp.norm_single 2 (fun _ : Fin 2 => ℝ) 0 w
  obtain ⟨φ, h1, h2, h3⟩ := hall (EuclideanSpace.single (0 : Fin 2) w) (by rwa [hn])
  refine ⟨φ, h1, fun v x => ?_⟩
  have hsm : Real.smoothTransition v • EuclideanSpace.single (0 : Fin 2) w =
      EuclideanSpace.single (0 : Fin 2) (Real.smoothTransition v * w) := by
    rw [single_zero_eq_smul w, single_zero_eq_smul (Real.smoothTransition v * w), mul_smul]
  by_cases hx : x ∈ ψ '' Fibred.slideCyl f μ
  · obtain ⟨q, -, rfl⟩ := hx
    rw [h2, wallSlide, hF.slideMap_apply, hsm]
  · rw [h3 v x hx, hψ.wallSlide_of_notMem_image _ hx]

/-- **Small slides keep a compact set inside a neighbourhood.**  The slides with small parameter
map a compact set into a given open set which contains it. -/
theorem exists_pos_forall_image_wallSlide_subset [T2Space S] (hψ : IsWallChart o W e ψ)
    (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) {K U : Set (S × ℝ)} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ ε > 0, ∀ w : ℝ, |w| < ε → wallSlide ψ f μ w '' K ⊆ U := by
  have hcont : Continuous fun z : ℝ × S × ℝ => wallSlide ψ f μ z.1 z.2 :=
    (hψ.contMDiff_wallSlide hf hfc hμ hμc).continuous
  have hsub : ({0} : Set ℝ) ×ˢ K ⊆ (fun z : ℝ × S × ℝ => wallSlide ψ f μ z.1 z.2) ⁻¹' U := by
    rintro ⟨w, x⟩ ⟨hw, hx⟩
    obtain rfl : w = 0 := hw
    show wallSlide ψ f μ 0 x ∈ U
    rw [hψ.wallSlide_zero]
    exact hKU hx
  obtain ⟨V, V', hV, -, h0V, hKV, hVV⟩ :=
    generalized_tube_lemma isCompact_singleton hK (hU.preimage hcont) hsub
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.mp hV 0 (h0V rfl)
  refine ⟨ε, hε, fun w hw => ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  have hmem : ((w, x) : ℝ × S × ℝ) ∈ V ×ˢ V' :=
    ⟨hεV (by simpa [Real.dist_eq] using hw), hKV hx⟩
  have h1 := hVV hmem
  rw [mem_preimage] at h1
  exact h1

/-! ### The slid germs -/

/-- The slid closed components of a germ of a tangle depend smoothly on the parameter of the
slide and the variables of the strip. -/
theorem contMDiff_wallSlide_closed [T2Space S] (hψ : IsWallChart o W e ψ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      fun q : ℝ × ℝ × ℝ => wallSlide ψ f μ q.1 (c i q.2) := by
  have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
      fun q : ℝ × ℝ × ℝ => (q.1, c i q.2) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiff_fst.prodMk ((hg.closed.1 i).comp contMDiff_snd)
  have h2 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      ((fun z : ℝ × S × ℝ => wallSlide ψ f μ z.1 z.2) ∘ fun q : ℝ × ℝ × ℝ => (q.1, c i q.2)) := by
    apply ContMDiff.comp (hψ.contMDiff_wallSlide hf hfc hμ hμc) h1
  exact h2

/-- The slid arcs of a germ of a tangle depend smoothly on the parameter of the slide and the
variables of the strip over `[0, 1]`. -/
theorem contMDiffOn_wallSlide_arc [T2Space S] (hψ : IsWallChart o W e ψ) (hf : ContDiff ℝ ∞ f)
    (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ) (hμc : HasCompactSupport μ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    (j : Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ × ℝ => wallSlide ψ f μ q.1 (a j q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
  have h1 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓘(ℝ, ℝ).prod (I.prod 𝓘(ℝ, ℝ))) ∞
      (fun q : ℝ × ℝ × ℝ => (q.1, a j q.2)) (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
    exact contMDiffOn_fst.prodMk ((hg.contMDiffOn j).comp contMDiffOn_snd fun q hq => hq.2)
  have h2 : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      ((fun z : ℝ × S × ℝ => wallSlide ψ f μ z.1 z.2) ∘ fun q : ℝ × ℝ × ℝ => (q.1, a j q.2))
      (univ ×ˢ (Icc (0 : ℝ) 1 ×ˢ univ)) := by
    apply ContMDiff.comp_contMDiffOn (hψ.contMDiff_wallSlide hf hfc hμ hμc) h1
  exact h2

/-! ### The slide where the damping function vanishes -/

/-- **The slide does not change the velocity of a core where the damping function vanishes.**
If the damping function `f ≥ 0` vanishes at the shadow of a point of a core of a germ of a
tangle, then the shadow of the slid core has at this parameter the same velocity as the shadow
of the core, read in any wall chart: the point is fixed, and the differential of the slide at
the point is the identity, because `f` has a minimum there. -/
theorem deriv_chart_wallSlide_core_of_notMem [T2Space S] (hψ : IsWallChart o W e ψ)
    (hf : ContDiff ℝ ∞ f) (hf0 : ∀ x, 0 ≤ f x) (hfc : HasCompactSupport f) (hμ : ContDiff ℝ ∞ μ)
    (hμc : HasCompactSupport μ) {e' : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))}
    {ψ' : EuclideanSpace ℝ (Fin 3) → S × ℝ} (hψ' : IsWallChart o W e' ψ') {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a) (w : ℝ)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc' : (core c a k s).1 ∈ e'.source)
    (hnot : (core c a k s).1 ∉ e.symm '' {y | f y ≠ 0}) :
    deriv (fun t => e' (wallSlide ψ f μ w (core c a k t)).1 0) s =
      deriv (fun t => e' (core c a k t).1 0) s := by
  have hF := hψ.isFibreChart
  have hcont : ContinuousAt (core c a k) s := hψ'.continuousAt_core hg hs hsrc'
  by_cases hB : core c a k s ∈ ψ '' Fibred.slideCyl f μ
  · -- the point lies in the image of the chart: the core and the slide in the chart
    obtain ⟨q₀, -, hq₀⟩ := hB
    have hr : core c a k s ∈ range ψ := ⟨q₀, hq₀⟩
    obtain ⟨hΓ, -⟩ := hF.deriv_chart_shadow (hψ'.contMDiffAt_core hg hs hsrc') hr
    set Γ : ℝ → EuclideanSpace ℝ (Fin 3) := fun t => Fibred.fibreInv ψ (core c a k t) with hΓdef
    have hΓs : Γ s = q₀ := by
      rw [hΓdef]
      simp only
      rw [← hq₀, hF.fibreInv_apply]
    have hΓd : HasDerivAt Γ (deriv Γ s) s := (hΓ.differentiableAt (by simp)).hasDerivAt
    have hev : ∀ᶠ t in 𝓝 s, core c a k t ∈ range ψ :=
      hcont.preimage_mem_nhds (hF.isOpen_range.mem_nhds hr)
    -- the first coordinate of the shadow in the second chart, as a function on the first chart
    have hG : HasFDerivAt (fun q => e' (ψ q).1 0) (fderiv ℝ (fun q => e' (ψ q).1 0) q₀) q₀ := by
      have h1 : ContDiffAt ℝ ∞ (fun q => e' (ψ q).1) q₀ :=
        hψ'.isFibreChart.contDiffAt_chart_comp (S := ψ) hF.contMDiff (hF.isInteriorPoint q₀)
          (by rw [hq₀]; exact hsrc')
      exact ((EuclideanSpace.proj (0 : Fin 2) :
        EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp q₀
          (h1.differentiableAt (by simp))).hasFDerivAt
    -- the slide in the chart has the identity as differential at the point
    have hfq : f (shadowL q₀) = 0 := by
      by_contra hne
      exact hnot (hq₀ ▸ (hψ.fst_mem_symm_image_iff q₀).2 hne)
    set T : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun q =>
      q + (f (shadowL q) * μ (q 2)) • horizLift (EuclideanSpace.single (0 : Fin 2) w) with hT
    have hTq : T q₀ = q₀ := by simp [hT, hfq]
    have hTd : HasFDerivAt T (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) q₀ := by
      have hd1 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => f (shadowL q))
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ := by
        have hd : DifferentiableAt ℝ (fun q : EuclideanSpace ℝ (Fin 3) => f (shadowL q)) q₀ :=
          ((hf.comp shadowL.contDiff).differentiable (by simp)).differentiableAt
        have hmin : IsLocalMin (fun q : EuclideanSpace ℝ (Fin 3) => f (shadowL q)) q₀ :=
          Eventually.of_forall fun q => by
            simp only [hfq]
            exact hf0 _
        have h := hd.hasFDerivAt
        rwa [hmin.fderiv_eq_zero] at h
      have hd2 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => μ (q 2))
          (fderiv ℝ (fun q : EuclideanSpace ℝ (Fin 3) => μ (q 2)) q₀) q₀ :=
        ((hμ.comp (contDiff_piLp_apply (p := 2) (i := (2 : Fin 3)))).differentiable
          (by simp)).differentiableAt.hasFDerivAt
      have hd3 : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) => f (shadowL q) * μ (q 2))
          (0 : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) q₀ :=
        (hd1.mul hd2).congr_fderiv (by rw [hfq, zero_smul, smul_zero, add_zero])
      have hd4 := (hasFDerivAt_id q₀).add
        (hd3.smul_const (horizLift (EuclideanSpace.single (0 : Fin 2) w)))
      rw [ContinuousLinearMap.zero_smulRight, add_zero] at hd4
      exact hd4
    -- the chain rule
    have hL : (fun t => e' (wallSlide ψ f μ w (core c a k t)).1 0) =ᶠ[𝓝 s]
        fun t => e' (ψ (T (Γ t))).1 0 := by
      filter_upwards [hev] with t ht
      have h1 : core c a k t = ψ (Γ t) := (hF.apply_fibreInv ht).symm
      rw [h1, hψ.wallSlide_apply]
    have hR : (fun t => e' (core c a k t).1 0) =ᶠ[𝓝 s] fun t => e' (ψ (Γ t)).1 0 := by
      filter_upwards [hev] with t ht
      rw [hF.apply_fibreInv ht]
    have hG1 : HasFDerivAt (fun q => e' (ψ q).1 0) (fderiv ℝ (fun q => e' (ψ q).1 0) q₀)
        (T (Γ s)) := by
      rw [hΓs, hTq]
      exact hG
    have hT1 : HasFDerivAt T (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) (Γ s) := by
      rw [hΓs]
      exact hTd
    have hG2 : HasFDerivAt (fun q => e' (ψ q).1 0) (fderiv ℝ (fun q => e' (ψ q).1 0) q₀)
        (Γ s) := by
      rw [hΓs]
      exact hG
    have e1 : deriv (fun t => e' (ψ (T (Γ t))).1 0) s =
        fderiv ℝ (fun q => e' (ψ q).1 0) q₀ (deriv Γ s) :=
      (HasFDerivAt.comp_hasDerivAt (l := fun q => e' (ψ q).1 0) s hG1
        (hT1.comp_hasDerivAt s hΓd)).deriv
    have e2 : deriv (fun t => e' (ψ (Γ t)).1 0) s =
        fderiv ℝ (fun q => e' (ψ q).1 0) q₀ (deriv Γ s) :=
      (HasFDerivAt.comp_hasDerivAt (l := fun q => e' (ψ q).1 0) s hG2 hΓd).deriv
    rw [hL.deriv_eq, hR.deriv_eq, e1, e2]
  · -- the point is not in the image of the cylinder: the slide is the identity near it
    have hcl : IsClosed (ψ '' Fibred.slideCyl f μ) :=
      (hψ.isCompact_image_slideCyl hfc hμc).isClosed
    have hev : ∀ᶠ t in 𝓝 s, core c a k t ∉ ψ '' Fibred.slideCyl f μ :=
      hcont.preimage_mem_nhds (hcl.isOpen_compl.mem_nhds hB)
    refine EventuallyEq.deriv_eq ?_
    filter_upwards [hev] with t ht
    rw [hψ.wallSlide_of_notMem_image w ht]

/-! ### Transversality of the slid cores for almost every parameter -/

/-- The shadow of a core of a germ of a tangle, read in the base chart of a wall chart, is
differentiable at the parameters whose point lies over the domain of the chart. -/
theorem differentiableAt_chart_core (hψ : IsWallChart o W e ψ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core c a k s).1 ∈ e.source) :
    DifferentiableAt ℝ (fun t => e (core c a k t).1) s := by
  have hγ := hψ.contMDiffAt_core hg hs hsrc
  have hr : core c a k s ∈ range ψ := hψ.mem_range_iff.2 hsrc
  obtain ⟨h2, -⟩ := hψ.isFibreChart.deriv_chart_shadow hγ hr
  have h3 : (fun t => e (core c a k t).1) =ᶠ[𝓝 s]
      fun t => shadowL (Fibred.fibreInv ψ (core c a k t)) := by
    filter_upwards [hγ.continuousAt.preimage_mem_nhds
      (hψ.isFibreChart.isOpen_range.mem_nhds hr)] with t ht
    exact hψ.isFibreChart.chart_proj_fibreInv ht
  exact (shadowL.differentiableAt.comp s (h2.differentiableAt (by simp))).congr_of_eventuallyEq h3

/-- Near a parameter of a core whose point lies over the domain of a wall chart, the parameters
are parameters of the core and their points lie over the domain of the chart. -/
theorem eventually_mem_coreDom_and_mem_source (hψ : IsWallChart o W e ψ) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ} (hg : IsTangleGerm I X c a)
    {k : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) k)
    (hsrc : (core c a k s).1 ∈ e.source) :
    ∀ᶠ t in 𝓝 s, t ∈ coreDom (n := n) (m := m) k ∧ (core c a k t).1 ∈ e.source := by
  have hcont : ContinuousAt (fun t => (core c a k t).1) s :=
    continuous_fst.continuousAt.comp (hψ.continuousAt_core hg hs hsrc)
  have h1 : ∀ᶠ t in 𝓝 s, (core c a k t).1 ∈ e.source :=
    hcont.preimage_mem_nhds (e.open_source.mem_nhds hsrc)
  have h2 : ∀ᶠ t in 𝓝 s, t ∈ coreDom (n := n) (m := m) k := by
    rcases k with i | j
    · exact Eventually.of_forall fun t => mem_univ t
    · have h := hψ.mem_Ioo_of_arc_mem_source hg hs hsrc
      exact Icc_mem_nhds h.1 h.2
  exact h2.and h1

/-- **Parametric Sard for the slide across the wall.**  Let the damping function `μ` of the
height be `1` at the heights of the cores of a germ of a tangle.  For almost every parameter `w`
the cores of the slid germ cross the wall transversally, read in the chart of the slide, at
their wall points which come from points over the set where the damping function `f` does not
vanish: there the first coordinate of the slid core is `x + w f`, for the first coordinate `x`
of the core. -/
theorem ae_forall_deriv_chart_wallSlide_core_ne_zero (hψ : IsWallChart o W e ψ)
    (hf : ContDiff ℝ ∞ f) {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hg : IsTangleGerm I X c a)
    (hμ1 : ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k, μ (core c a k s).2 = 1) :
    ∀ᵐ w ∂(volume : Measure ℝ), ∀ k, ∀ s ∈ coreDom (n := n) (m := m) k,
      (core c a k s).1 ∈ e.symm '' {y | f y ≠ 0} →
      e (wallSlide ψ f μ w (core c a k s)).1 0 = 0 →
      deriv (fun t => e (wallSlide ψ f μ w (core c a k t)).1 0) s ≠ 0 := by
  refine ae_all_iff.2 fun k => ?_
  have hmem : ∀ s, (core c a k s).1 ∈ e.symm '' {y | f y ≠ 0} →
      (core c a k s).1 ∈ e.source ∧ f (e (core c a k s).1) ≠ 0 := fun s h =>
    hψ.isFibreChart.mem_symm_image_iff.1 h
  -- the slid core in the chart
  have hslid : ∀ w : ℝ, ∀ s ∈ coreDom (n := n) (m := m) k, (core c a k s).1 ∈ e.source →
      (fun t => e (wallSlide ψ f μ w (core c a k t)).1 0) =ᶠ[𝓝 s]
        fun t => e (core c a k t).1 0 + w * f (e (core c a k t).1) := by
    intro w s hs hsrc
    filter_upwards [hψ.eventually_mem_coreDom_and_mem_source hg hs hsrc] with t ht
    rw [hψ.chart_fst_wallSlide w ht.2, hμ1 k t ht.1]
    simp [mul_comm]
  have hsard := ae_forall_deriv_add_mul_ne_zero (x := fun t => e (core c a k t).1 0)
    (f := fun t => f (e (core c a k t).1))
    (O := {s | s ∈ coreDom (n := n) (m := m) k ∧ (core c a k s).1 ∈ e.symm '' {y | f y ≠ 0}})
    (fun s hs => (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).differentiableAt.comp s
        (hψ.differentiableAt_chart_core hg hs.1 (hmem s hs.2).1))
    (fun s hs => (hf.differentiable (by simp)).differentiableAt.comp s
      (hψ.differentiableAt_chart_core hg hs.1 (hmem s hs.2).1))
    (fun s hs => (hmem s hs.2).2)
  filter_upwards [hsard] with w hw s hs hO h0
  have hev := hslid w s hs (hmem s hO).1
  rw [hev.deriv_eq]
  refine hw s ⟨hs, hO⟩ ?_
  have h := hev.self_of_nhds
  beta_reduce at h
  rw [← h]
  exact h0

end IsWallChart

end Skein.KRel
