/-
Near the boundary the level surface of a balanced diagram is connected.
-/
import Canon.Lemmas.Manifold.BoundaryTangentFlow
import Canon.Sutured.Diagram

/-!
# The surface of a balanced diagram near the boundary

The height of a balanced diagram vanishes on the boundary only inside the annuli, and there it
increases along the field, which is tangent to the boundary.  So in a chart at such a point the
height increases along parallel lines that stay on one side of the boundary plane, and every
such line meets the zero level once: near the point the surface is the image of a convex set.

## Main results

* `Sutured.exists_slit_level`: the zero level of a function that increases along a boundary
  direction is connected near the point, inside the interior, also without a slit.
* `Sutured.BalancedDiagram.exists_annulus_direction`, `exists_boundary_direction`: the height
  increases along a boundary direction in the open annuli, so at every boundary point of level
  zero.
* `Sutured.BalancedDiagram.exists_slit_surface`, `exists_nhds_isPreconnected_surface`: the
  surface is connected near every boundary point of level zero, also without a slit.
-/

open scoped Manifold ContDiff Topology
open Set Filter Function

namespace Sutured

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

/-- Let `g` be continuously differentiable on a set `T` that near `z₀` is the closed half-space
`0 ≤ z 0`, vanish at `z₀`, which lies on the boundary plane, and increase there along a vector `u`
of that plane.  Then a neighbourhood of `z₀` meets the zero set of `g` in the open half-space in a
preconnected set, which is not disconnected by a slit: the part of it in a compact set, preconnected,
with a point of the boundary plane in its closure and an end `y` in the closure of its
complement. -/
theorem exists_slit_zero_halfSpace {T : Set (EuclideanSpace ℝ (Fin 3))}
    {g : EuclideanSpace ℝ (Fin 3) → ℝ} {z₀ u : EuclideanSpace ℝ (Fin 3)}
    (hT : T ∈ 𝓝[{z | 0 ≤ z 0}] z₀) (hmem : z₀ ∈ T) (hTu : UniqueDiffOn ℝ T)
    (hg : ContDiffOn ℝ 1 g T) (hz₀ : z₀ 0 = 0) (hu : u 0 = 0)
    (hd : 0 < fderivWithin ℝ g T z₀ u) (hg₀ : g z₀ = 0) {O : Set (EuclideanSpace ℝ (Fin 3))}
    (hO : O ∈ 𝓝 z₀) :
    ∃ W, IsOpen W ∧ z₀ ∈ W ∧ W ∩ {z | 0 < z 0} ⊆ T ∩ O ∧ IsPreconnected (W ∩ {z | 0 < z 0 ∧ g z = 0}) ∧
      ∃ K, IsCompact K ∧ K ⊆ T ∩ O ∧ K ∩ {z | 0 < z 0 ∧ g z = 0} ⊆ W ∧
        IsPreconnected (K ∩ {z | 0 < z 0 ∧ g z = 0}) ∧
        (∃ z ∈ closure (K ∩ {z | 0 < z 0 ∧ g z = 0}), z 0 = 0) ∧
        IsPreconnected ((W ∩ {z | 0 < z 0 ∧ g z = 0}) \ K) ∧
        ∃ y ∈ K ∩ {z | 0 < z 0 ∧ g z = 0},
          y ∈ closure ((W ∩ {z | 0 < z 0 ∧ g z = 0}) \ K) := by
  obtain ⟨ε₀, hε₀, hεT⟩ := Metric.mem_nhdsWithin_iff.1 hT
  have hcont : ContinuousWithinAt (fun z => fderivWithin ℝ g T z u) T z₀ :=
    ((hg.continuousOn_fderivWithin hTu le_rfl).clm_apply continuousOn_const) z₀ hmem
  obtain ⟨ε₁, hε₁, hε₁d⟩ := Metric.mem_nhdsWithin_iff.1 (hcont (Ioi_mem_nhds hd))
  obtain ⟨ε₂, hε₂, hεO⟩ := Metric.mem_nhds_iff.1 hO
  set ε := min (min ε₀ ε₂) ε₁
  have hε : 0 < ε := lt_min (lt_min hε₀ hε₂) hε₁
  have hball : ∀ z ∈ Metric.ball z₀ ε, 0 ≤ z 0 → z ∈ T := fun z hz hz0 =>
    hεT ⟨Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hz, hz0⟩
  have hpos : ∀ z ∈ Metric.ball z₀ ε, 0 < z 0 →
      HasFDerivAt g (fderivWithin ℝ g T z) z ∧ 0 < fderivWithin ℝ g T z u := by
    intro z hz hz0
    have hzT := hball z hz hz0.le
    have hn : T ∈ 𝓝 z := by
      refine Filter.mem_of_superset (Filter.inter_mem (Metric.isOpen_ball.mem_nhds hz)
        ((isOpen_lt continuous_const (by fun_prop :
          Continuous fun y : EuclideanSpace ℝ (Fin 3) => y 0)).mem_nhds hz0)) ?_
      exact fun y hy => hball y hy.1 (le_of_lt hy.2)
    exact ⟨(((hg.differentiableOn one_ne_zero) z hzT).hasFDerivWithinAt).hasFDerivAt hn,
      hε₁d ⟨Metric.ball_subset_ball (min_le_right _ _) hz, hzT⟩⟩
  have hu0 : u ≠ 0 := fun h => by simp [h] at hd
  -- the sign of the function on the two sides of `z₀` along the line
  have hline : ∀ s : ℝ, (z₀ + s • u) 0 = 0 := fun s => by simp [hz₀, hu]
  have hnear : ∀ᶠ s : ℝ in 𝓝 0, z₀ + s • u ∈ Metric.ball z₀ (ε / 2) :=
    (by fun_prop : Continuous fun s : ℝ => z₀ + s • u).continuousAt.preimage_mem_nhds
      (by simpa using Metric.ball_mem_nhds z₀ (half_pos hε))
  have hderiv : HasDerivAt (fun s : ℝ => g (z₀ + s • u)) (fderivWithin ℝ g T z₀ u) 0 := by
    have h1 : HasDerivWithinAt (fun s : ℝ => z₀ + s • u) u {s | z₀ + s • u ∈ T} 0 := by
      simpa using (((hasDerivAt_id (0 : ℝ)).smul_const u).const_add z₀).hasDerivWithinAt
    have h2 : HasFDerivWithinAt g (fderivWithin ℝ g T z₀) T (z₀ + (0 : ℝ) • u) := by
      simpa using ((hg.differentiableOn one_ne_zero) z₀ hmem).hasFDerivWithinAt
    refine (h2.comp_hasDerivWithinAt 0 h1 fun s hs => hs).hasDerivAt ?_
    filter_upwards [hnear] with s hs
    exact hball _ (Metric.ball_subset_ball (half_le_self hε.le) hs) (hline s).ge
  obtain ⟨δ, hδ, hδb, hδp, hδn⟩ : ∃ δ : ℝ, 0 < δ ∧
      (∀ s ∈ Icc (-δ) δ, z₀ + s • u ∈ Metric.ball z₀ (ε / 2)) ∧
      0 < g (z₀ + δ • u) ∧ g (z₀ + (-δ) • u) < 0 := by
    have hs := (hasDerivAt_iff_tendsto_slope.1 hderiv).eventually (lt_mem_nhds hd)
    rw [eventually_nhdsWithin_iff] at hs
    obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.1 (hs.and hnear)
    have key : ∀ s : ℝ, |s| < r → s ≠ 0 → 0 < s * g (z₀ + s • u) := fun s hs hs0 => by
      have := (hr' (y := s) (by simpa [Real.dist_eq] using hs)).1 hs0
      rw [slope_def_field] at this
      simp only [zero_smul, add_zero, hg₀, sub_zero] at this
      rcases lt_or_gt_of_ne hs0 with h | h
      · rcases div_pos_iff.1 this with ⟨-, h'⟩ | ⟨h1, -⟩
        · linarith
        · exact mul_pos_of_neg_of_neg h h1
      · rcases div_pos_iff.1 this with ⟨h1, -⟩ | ⟨-, h'⟩
        · exact mul_pos h h1
        · linarith
    refine ⟨r / 2, half_pos hr, fun s hs => (hr' ?_).2, ?_, ?_⟩
    · rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.2 ⟨hs.1, hs.2⟩) (half_lt_self hr)
    · exact pos_of_mul_pos_right
        (key (r / 2) (by rw [abs_of_pos (half_pos hr)]; linarith) (by linarith)) (by linarith)
    · have := key (-(r / 2)) (by rw [abs_neg, abs_of_pos (half_pos hr)]; linarith) (by linarith)
      nlinarith
  -- a radius on which the signs persist
  have hcg : ∀ s ∈ Icc (-δ) δ,
      Tendsto (fun y => g (y + s • u)) (𝓝[{z | 0 ≤ z 0}] z₀) (𝓝 (g (z₀ + s • u))) := by
    intro s hs
    refine (hg.continuousOn _ (hball _ (Metric.ball_subset_ball (half_le_self hε.le) (hδb s hs))
      (hline s).ge)).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
    · exact ((by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y + s • u).tendsto
        z₀).mono_left nhdsWithin_le_nhds
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds z₀ (half_pos hε)),
        self_mem_nhdsWithin] with y hy (hy0 : 0 ≤ y 0)
      refine hball _ ?_ (by simpa [hu] using hy0)
      have h1 : ‖y - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hy
      have h2 : ‖(z₀ + s • u) - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hδb s hs
      rw [Metric.mem_ball, dist_eq_norm, show y + s • u - z₀ = (y - z₀) + (z₀ + s • u - z₀) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
  obtain ⟨η₀, hη₀, hηs⟩ := Metric.mem_nhdsWithin_iff.1
    (((hcg δ (right_mem_Icc.2 (by linarith))).eventually (eventually_gt_nhds hδp)).and
      ((hcg (-δ) (left_mem_Icc.2 (by linarith))).eventually (eventually_lt_nhds hδn)))
  set η := min η₀ (ε / 2)
  have hη : 0 < η := lt_min hη₀ (half_pos hε)
  set Y := Metric.ball z₀ η ∩ {z | 0 < z 0}
  have hYmem : ∀ y ∈ Y, ∀ s ∈ Icc (-δ) δ, y + s • u ∈ Metric.ball z₀ ε ∧ 0 < (y + s • u) 0 := by
    intro y hy s hs
    refine ⟨?_, by simpa [hu] using hy.2⟩
    have h1 : ‖y - z₀‖ < ε / 2 := by
      simpa [dist_eq_norm] using Metric.ball_subset_ball (min_le_right η₀ (ε / 2)) hy.1
    have h2 : ‖(z₀ + s • u) - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hδb s hs
    rw [Metric.mem_ball, dist_eq_norm, show y + s • u - z₀ = (y - z₀) + (z₀ + s • u - z₀) by abel]
    exact (norm_add_le _ _).trans_lt (by linarith)
  have hsign : ∀ y ∈ Y, 0 < g (y + δ • u) ∧ g (y + (-δ) • u) < 0 := fun y hy =>
    hηs ⟨Metric.ball_subset_ball (min_le_left _ _) hy.1, show (0 : ℝ) ≤ y 0 from le_of_lt hy.2⟩
  have hmono : ∀ y ∈ Y, StrictMonoOn (fun s : ℝ => g (y + s • u)) (Icc (-δ) δ) := by
    intro y hy
    have hd1 : ∀ s ∈ Icc (-δ) δ, HasDerivAt (fun s : ℝ => g (y + s • u))
        (fderivWithin ℝ g T (y + s • u) u) s := fun s hs => by
      refine (hpos _ (hYmem y hy s hs).1 (hYmem y hy s hs).2).1.comp_hasDerivAt s ?_
      simpa using ((hasDerivAt_id s).smul_const u).const_add y
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
      (fun s hs => (hd1 s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [(hd1 s (interior_subset hs)).deriv]
    exact (hpos _ (hYmem y hy s (interior_subset hs)).1 (hYmem y hy s (interior_subset hs)).2).2
  have hgc : ∀ s ∈ Icc (-δ) δ, ContinuousOn (fun y => g (y + s • u)) Y := fun s hs y hy =>
    (ContinuousAt.comp (g := g) (x := y) (f := fun y => y + s • u)
      (hpos _ (hYmem y hy s hs).1 (hYmem y hy s hs).2).1.continuousAt
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin 3) => y + s • u).continuousAt
      ).continuousWithinAt
  have hroot : ∀ y ∈ Y, ∃ s ∈ Ioo (-δ) δ, g (y + s • u) = 0 := fun y hy =>
    intermediate_value_Ioo (by linarith)
      (fun s hs => (ContinuousAt.comp (g := g) (x := s) (f := fun s : ℝ => y + s • u)
        (hpos _ (hYmem y hy s hs).1 (hYmem y hy s hs).2).1.continuousAt
        (by fun_prop : Continuous fun s : ℝ => y + s • u).continuousAt).continuousWithinAt)
      ⟨(hsign y hy).2, (hsign y hy).1⟩
  choose! σ hσ hσ0 using hroot
  have hσc : ContinuousOn σ Y := by
    intro y hy
    refine (tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩ : Tendsto σ (𝓝[Y] y) (𝓝 (σ y)))
    · set a' := max a (-δ)
      have ha' : a' ∈ Icc (-δ) δ :=
        ⟨le_max_right _ _, max_le (by linarith [(hσ y hy).2]) (by linarith)⟩
      have hlt : g (y + a' • u) < 0 := hσ0 y hy ▸
        hmono y hy ha' (Ioo_subset_Icc_self (hσ y hy)) (max_lt ha (hσ y hy).1)
      filter_upwards [hgc a' ha' y hy (Iio_mem_nhds hlt), self_mem_nhdsWithin] with y' hy' hyY
      refine lt_of_le_of_lt (le_max_left a (-δ)) ?_
      exact ((hmono y' hyY).lt_iff_lt ha' (Ioo_subset_Icc_self (hσ y' hyY))).1
        (by simpa [hσ0 y' hyY] using hy')
    · set b' := min b δ
      have hb' : b' ∈ Icc (-δ) δ :=
        ⟨le_min (by linarith [(hσ y hy).1]) (by linarith), min_le_right _ _⟩
      have hlt : 0 < g (y + b' • u) := hσ0 y hy ▸
        hmono y hy (Ioo_subset_Icc_self (hσ y hy)) hb' (lt_min hb (hσ y hy).2)
      filter_upwards [hgc b' hb' y hy (Ioi_mem_nhds hlt), self_mem_nhdsWithin] with y' hy' hyY
      refine lt_of_lt_of_le ?_ (min_le_left b δ)
      exact ((hmono y' hyY).lt_iff_lt (Ioo_subset_Icc_self (hσ y' hyY)) hb').1
        (by simpa [hσ0 y' hyY] using hy')
  -- coordinates on the plane across `u`
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra h
    push Not at h
    exact hu0 (PiLp.ext fun k => by simpa using h k)
  have hi0 : i ≠ 0 := fun h => hi (h ▸ hu)
  obtain ⟨j, hj0, hji, hall⟩ : ∃ j : Fin 3, j ≠ 0 ∧ j ≠ i ∧ ∀ k, k = 0 ∨ k = i ∨ k = j := by
    fin_cases i
    · exact absurd rfl hi0
    · exact ⟨2, by decide⟩
    · exact ⟨1, by decide⟩
  set ℓ := fun z : EuclideanSpace ℝ (Fin 3) => (z i - z₀ i) / u i with hℓ
  set π := fun z : EuclideanSpace ℝ (Fin 3) => z - ℓ z • u with hπ
  set h := fun y : EuclideanSpace ℝ (Fin 3) => y + σ y • u with hh
  set Y₀ := Y ∩ {y | y i = z₀ i}
  have hℓc : Continuous ℓ := by fun_prop
  have hπc : Continuous π := by fun_prop
  have hπadd : ∀ (y : EuclideanSpace ℝ (Fin 3)) (r : ℝ), y i = z₀ i →
      π (y + r • u) = y ∧ ℓ (y + r • u) = r := by
    intro y r hy
    have : ℓ (y + r • u) = r := by simp [hℓ, hy, hi]
    exact ⟨by rw [hπ]; simp [this], this⟩
  have hπmem : ∀ z, π z i = z₀ i ∧ π z 0 = z 0 := fun z => by
    simp [hπ, hℓ, hu, div_mul_cancel₀ _ hi]
  have hzero : ∀ {y s}, y ∈ Y → s ∈ Icc (-δ) δ → g (y + s • u) = 0 → σ y = s := fun hy hs hgs =>
    (hmono _ hy).injOn (Ioo_subset_Icc_self (hσ _ hy)) hs ((hσ0 _ hy).trans hgs.symm)
  set W := π ⁻¹' Metric.ball z₀ η ∩ ℓ ⁻¹' Ioo (-δ) δ
  set P := {z : EuclideanSpace ℝ (Fin 3) | 0 < z 0 ∧ g z = 0}
  have hWP : W ∩ P = h '' Y₀ := by
    ext z
    refine ⟨fun ⟨⟨hz, hzl⟩, hz0, hgz⟩ => ?_, ?_⟩
    · have hY : π z ∈ Y := ⟨hz, show 0 < π z 0 by rw [(hπmem z).2]; exact hz0⟩
      refine ⟨π z, ⟨hY, (hπmem z).1⟩, ?_⟩
      rw [hh]
      simp only
      rw [hzero hY (Ioo_subset_Icc_self hzl) (by simpa [hπ] using hgz)]
      simp [hπ]
    · rintro ⟨y, ⟨hy, hyi⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hπadd y (σ y) hyi
      exact ⟨⟨show π _ ∈ _ from h1.symm ▸ hy.1, show ℓ _ ∈ _ from h2.symm ▸ hσ y hy⟩,
        (hYmem y hy _ (Ioo_subset_Icc_self (hσ y hy))).2, hσ0 y hy⟩
  have hYc : Convex ℝ Y₀ := ((convex_ball _ _).inter
      (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 3)).toLinearMap.isLinear (0 : ℝ))).inter
    (convex_hyperplane (EuclideanSpace.proj i).toLinearMap.isLinear (z₀ i))
  have hcont : ContinuousOn h Y₀ :=
    (continuousOn_id.add (hσc.smul continuousOn_const)).mono inter_subset_left
  have hinj : InjOn h Y₀ := fun y hy y' hy' e => by
    rw [← (hπadd y (σ y) hy.2).1, ← (hπadd y' (σ y') hy'.2).1]
    exact congrArg π e
  -- the slit
  set e := EuclideanSpace.single (0 : Fin 3) (1 : ℝ)
  set f := EuclideanSpace.single j (1 : ℝ)
  have hY₀ : ∀ r t : ℝ, 0 < r → |r| + |t| < η → z₀ + r • e + t • f ∈ Y₀ := by
    intro r t hr hlt
    refine ⟨⟨?_, by simpa [e, f, hz₀, hj0.symm] using hr⟩, by simp [e, f, hi0, hji.symm]⟩
    rw [Metric.mem_ball, dist_eq_norm, show z₀ + r • e + t • f - z₀ = r • e + t • f by abel]
    exact (norm_add_le _ _).trans_lt (by simpa [norm_smul, e, f] using hlt)
  set r₀ := η / 2
  have hr₀ : 0 < r₀ := half_pos hη
  set K := (fun q : ℝ × ℝ => z₀ + q.1 • e + q.2 • u) '' (Icc 0 r₀ ×ˢ Icc (-δ) δ)
  set σs := (fun r : ℝ => z₀ + r • e) '' Ioc 0 r₀
  have hseg : σs ⊆ Y₀ := by
    rintro _ ⟨r, hr, rfl⟩
    simpa using hY₀ r 0 hr.1
      (by rw [abs_of_pos hr.1, abs_zero]; linarith [show r ≤ η / 2 from hr.2])
  have hKP : K ∩ P = h '' σs := by
    ext z
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩, hz0, hgz⟩
      have hr0 : 0 < r := by simpa [e, hu, hz₀] using hz0
      refine ⟨z₀ + r • e, ⟨r, ⟨hr0, hr.2⟩, rfl⟩, ?_⟩
      rw [hh]
      simp only
      rw [hzero (hseg ⟨r, ⟨hr0, hr.2⟩, rfl⟩).1 ht hgz]
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      have hy := (hseg ⟨r, hr, rfl⟩).1
      exact ⟨⟨(r, σ _), ⟨Ioc_subset_Icc_self hr, Ioo_subset_Icc_self (hσ _ hy)⟩, rfl⟩,
        (hYmem _ hy _ (Ioo_subset_Icc_self (hσ _ hy))).2, hσ0 _ hy⟩
  have hdiff : (W ∩ P) \ K = h '' (Y₀ \ σs) := by
    rw [hinj.image_sdiff, inter_eq_self_of_subset_right hseg, ← hWP, ← hKP]
    ext z
    simp only [Set.mem_sdiff, mem_inter_iff]
    tauto
  refine ⟨W, (Metric.isOpen_ball.preimage hπc).inter (isOpen_Ioo.preimage hℓc),
    ⟨by simpa [hπ, hℓ] using hη, by simp [hℓ, hδ]⟩, ?_, hWP ▸ hYc.isPreconnected.image h hcont,
    K, (isCompact_Icc.prod isCompact_Icc).image (by fun_prop), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro z ⟨⟨hz, hzl⟩, hz0⟩
    have hY : π z ∈ Y := ⟨hz, show 0 < π z 0 by rw [(hπmem z).2]; exact hz0⟩
    have hb := (hYmem _ hY _ (Ioo_subset_Icc_self hzl)).1
    simp only [hπ, sub_add_cancel] at hb
    exact ⟨hball z hb (le_of_lt hz0), hεO (Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_right _ _)) hb)⟩
  · rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
    have hb : z₀ + r • e + t • u ∈ Metric.ball z₀ ε := by
      have h2 : ‖z₀ + t • u - z₀‖ < ε / 2 := by simpa [dist_eq_norm] using hδb t ht
      have h1 : ‖r • e‖ < ε / 2 := by
        have h3 : η ≤ ε / 2 := min_le_right _ _
        have h4 : r ≤ η / 2 := hr.2
        simp [norm_smul, e, abs_of_nonneg hr.1]
        linarith
      rw [Metric.mem_ball, dist_eq_norm,
        show z₀ + r • e + t • u - z₀ = r • e + (z₀ + t • u - z₀) by abel]
      exact (norm_add_le _ _).trans_lt (by linarith)
    exact ⟨hball _ hb (by simpa [e, hu, hz₀] using hr.1), hεO (Metric.ball_subset_ball
      ((min_le_left _ _).trans (min_le_right _ _)) hb)⟩
  · exact fun z hz => ((hWP ▸ hKP ▸ image_mono hseg : K ∩ P ⊆ W ∩ P) hz).1
  · rw [hKP]
    exact (isPreconnected_Ioc.image _ (by fun_prop : Continuous fun r : ℝ =>
      z₀ + r • e).continuousOn).image h (hcont.mono hseg)
  · have hK : IsCompact K := (isCompact_Icc.prod isCompact_Icc).image (by fun_prop)
    have hcl : IsCompact (closure (K ∩ P)) :=
      hK.of_isClosed_subset isClosed_closure (closure_minimal inter_subset_left hK.isClosed)
    have h0 : (0 : ℝ) ∈ (fun z : EuclideanSpace ℝ (Fin 3) => z 0) '' closure (K ∩ P) := by
      refine closure_minimal (fun r hr => ?_) (hcl.image (by fun_prop)).isClosed
        (show (0 : ℝ) ∈ closure (Ioc 0 r₀) by
          rw [closure_Ioc hr₀.ne]; exact left_mem_Icc.2 hr₀.le)
      refine ⟨h (z₀ + r • e), subset_closure (hKP ▸ ⟨_, ⟨r, hr, rfl⟩, rfl⟩), ?_⟩
      simp [hh, e, hu, hz₀]
    exact h0
  · rw [hdiff]
    refine IsPreconnected.image ?_ h (hcont.mono sdiff_subset)
    have hA := (hYc.inter (convex_halfSpace_lt (EuclideanSpace.proj j).toLinearMap.isLinear
      (z₀ j))).isPreconnected
    have hB := (hYc.inter (convex_halfSpace_gt (EuclideanSpace.proj j).toLinearMap.isLinear
      (z₀ j))).isPreconnected
    have hC := (hYc.inter (convex_halfSpace_gt (EuclideanSpace.proj (0 : Fin 3)).toLinearMap.isLinear
      r₀)).isPreconnected
    have hq : ∀ t : ℝ, |t| < η / 4 → z₀ + (3 * η / 4) • e + t • f ∈ Y₀ := fun t ht =>
      hY₀ _ t (by linarith) (by rw [abs_of_pos (by linarith : 0 < 3 * η / 4)]; linarith)
    have hm : ∀ t : ℝ, |t| < η / 4 → r₀ < (z₀ + (3 * η / 4) • e + t • f) 0 := fun t _ => by
      simp [e, f, hj0.symm, hz₀]
      linarith [show r₀ = η / 2 from rfl]
    have hj : ∀ t : ℝ, (z₀ + (3 * η / 4) • e + t • f) j = z₀ j + t := fun t => by
      simp [e, f, hj0]
    have hη8 : |η / 8| < η / 4 ∧ |-(η / 8)| < η / 4 := by
      rw [abs_neg, abs_of_pos (by linarith : (0 : ℝ) < η / 8)]
      exact ⟨by linarith, by linarith⟩
    have hAC := IsPreconnected.union (z₀ + (3 * η / 4) • e + (-(η / 8)) • f)
      (s := Y₀ ∩ {w | (EuclideanSpace.proj j).toLinearMap w < z₀ j})
      (t := Y₀ ∩ {w | r₀ < (EuclideanSpace.proj (0 : Fin 3)).toLinearMap w})
      ⟨hq _ hη8.2, (hj _).trans_lt (by linarith)⟩ ⟨hq _ hη8.2, hm _ hη8.2⟩ hA hC
    have h₁ := IsPreconnected.union (z₀ + (3 * η / 4) • e + (η / 8) • f)
      (t := Y₀ ∩ {w | z₀ j < (EuclideanSpace.proj j).toLinearMap w})
      (Or.inr ⟨hq _ hη8.1, hm _ hη8.1⟩)
      ⟨hq _ hη8.1, (show z₀ j < _ by linarith).trans_eq (hj _).symm⟩ hAC hB
    convert h₁ using 1
    ext y
    refine ⟨fun ⟨hy, hys⟩ => ?_, ?_⟩
    · rcases lt_trichotomy (y j) (z₀ j) with hlt | heq | hgt
      · exact Or.inl (Or.inl ⟨hy, hlt⟩)
      · refine Or.inl (Or.inr ⟨hy, ?_⟩)
        refine not_le.1 fun hle => hys ⟨y 0, ⟨hy.1.2, hle⟩, PiLp.ext fun k => ?_⟩
        rcases hall k with rfl | rfl | rfl
        · simp [e, hz₀]
        · simp [e, hi0]
          exact hy.2.symm
        · simp [e, hj0, heq]
      · exact Or.inr ⟨hy, hgt⟩
    · rintro ((⟨hy, hlt⟩ | ⟨hy, hlt⟩) | ⟨hy, hlt⟩) <;>
        refine ⟨hy, ?_⟩ <;> rintro ⟨r, hr, rfl⟩ <;>
        simp [e, hj0, hz₀] at hlt
      exact absurd hlt (not_lt.2 hr.2)
  · refine ⟨h (z₀ + r₀ • e), hKP ▸ ⟨_, ⟨r₀, right_mem_Ioc.2 hr₀, rfl⟩, rfl⟩, ?_⟩
    rw [hdiff]
    refine ((hcont _ (hseg ⟨r₀, right_mem_Ioc.2 hr₀, rfl⟩)).mono sdiff_subset).mem_closure_image ?_
    have : Tendsto (fun r : ℝ => z₀ + r • e) (𝓝[>] r₀) (𝓝 (z₀ + r₀ • e)) :=
      ((by fun_prop : Continuous fun r : ℝ => z₀ + r • e).tendsto r₀).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto this ?_
    filter_upwards [Ioo_mem_nhdsGT (show r₀ < η from half_lt_self hη)] with r hr
    have hrY := hY₀ r 0 (hr₀.trans hr.1)
      (by rw [abs_of_pos (hr₀.trans hr.1), abs_zero, add_zero]; exact hr.2)
    simp only [zero_smul, add_zero] at hrY
    refine ⟨hrY, ?_⟩
    rintro ⟨r', hr', he⟩
    have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => z 0) he
    simp [e] at this
    linarith [hr'.2, hr.1]

/-- At a boundary point where a smooth function vanishes and increases along a curve of the
boundary, the points of the interior of level zero form a preconnected set near the point, in any
given neighbourhood, with a slit from the boundary that does not disconnect it. -/
theorem exists_slit_level {f : M → ℝ} (hf : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ f)
    {c : ℝ → M} {t : ℝ} (hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t)
    (hcb : ∀ s, c s ∈ (𝓡∂ 3).boundary M) (hc0 : f (c t) = 0) (hd : 0 < deriv (f ∘ c) t)
    {N : Set M} (hN : N ∈ 𝓝 (c t)) :
    ∃ U, IsOpen U ∧ c t ∈ U ∧ U ⊆ N ∧
      IsPreconnected (U ∩ {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0}) ∧
      ∃ K, IsCompact K ∧ K ∩ {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0} ⊆ U ∧
        IsPreconnected (K ∩ {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0}) ∧
        (closure (K ∩ {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0}) ∩ (𝓡∂ 3).boundary M).Nonempty ∧
        IsPreconnected ((U ∩ {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0}) \ K) ∧
        ∃ y ∈ K ∩ {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0},
          y ∈ closure ((U ∩ {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0}) \ K) := by
  set φ := extChartAt (𝓡∂ 3) (c t)
  set g := f ∘ φ.symm
  set z₀ := φ (c t)
  have hT : φ.target ∈ 𝓝[{z | 0 ≤ z 0}] z₀ := by
    rw [← range_modelWithCornersEuclideanHalfSpace]
    exact extChartAt_target_mem_nhdsWithin (c t)
  have hmem : z₀ ∈ φ.target := φ.map_source (mem_extChartAt_source (c t))
  have hTu : UniqueDiffOn ℝ φ.target := uniqueDiffOn_extChartAt_target (c t)
  have hg : ContDiffOn ℝ 1 g φ.target :=
    ((hf.comp_contMDiffOn (contMDiffOn_extChartAt_symm (c t))).contDiffOn).of_le (by simp)
  have hev : ∀ᶠ s in 𝓝 t, c s ∈ φ.source :=
    hc.continuousAt.preimage_mem_nhds (extChartAt_source_mem_nhds (c t))
  have hzero : ∀ᶠ s in 𝓝 t, φ (c s) 0 = 0 := by
    filter_upwards [hev] with s hs
    exact (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero hs).1 (hcb s)
  obtain ⟨u, hu⟩ : ∃ u, HasDerivAt (φ ∘ c) u t :=
    ⟨_, ((mdifferentiableAt_iff_differentiableAt.1
      ((mdifferentiableAt_extChartAt (mem_chart_source _ (c t))).comp t hc))).hasDerivAt⟩
  have hu0 : u 0 = 0 := by
    have h1 : HasDerivAt (fun s => φ (c s) 0) (u 0) t :=
      (EuclideanSpace.proj (0 : Fin 3) (𝕜 := ℝ)).hasFDerivAt.comp_hasDerivAt t hu
    exact h1.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hzero)
  have hd' : 0 < fderivWithin ℝ g φ.target z₀ u := by
    have h1 : HasDerivWithinAt (g ∘ (φ ∘ c)) (fderivWithin ℝ g φ.target z₀ u)
        {s | c s ∈ φ.source} t :=
      ((hg.differentiableOn one_ne_zero) z₀ hmem).hasFDerivWithinAt.comp_hasDerivWithinAt t
        hu.hasDerivWithinAt fun s hs => φ.map_source hs
    rw [← (h1.hasDerivAt hev).deriv]
    refine hd.trans_eq (Filter.EventuallyEq.deriv_eq ?_)
    filter_upwards [hev] with s hs
    simp [g, φ.left_inv hs]
  obtain ⟨W, hW, hzW, hWT, hWc, K, hK, hKT, hKW, hKc, ⟨z, hz, hz0⟩, hWKc, y, hy, hyc⟩ :=
    exists_slit_zero_halfSpace hT hmem hTu hg
      hzero.self_of_nhds hu0 hd' (by simp [g, z₀, φ.left_inv (mem_extChartAt_source (c t)), hc0])
      ((continuousAt_extChartAt_symm (c t)).preimage_mem_nhds (by
        rw [extChartAt_to_inv]; exact interior_mem_nhds.2 hN : interior N ∈ 𝓝 (φ.symm z₀)))
  set P := {z : EuclideanSpace ℝ (Fin 3) | 0 < z 0 ∧ g z = 0}
  set L := {p | p ∈ (𝓡∂ 3).interior M ∧ f p = 0}
  have hmemL : ∀ z ∈ φ.target, φ.symm z ∈ L ↔ z ∈ P := by
    intro z hz
    have hb := Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target hz)
    rw [φ.right_inv hz] at hb
    have h0 : 0 ≤ φ (φ.symm z) 0 := Manifold.zero_le_extChartAt_apply_zero (c t) (φ.symm z)
    rw [φ.right_inv hz] at h0
    show (φ.symm z ∈ (𝓡∂ 3).interior M ∧ g z = 0) ↔ _
    refine and_congr_left fun _ => ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint _).trans ?_
    exact (not_congr hb).trans ⟨fun h => lt_of_le_of_ne h0 (Ne.symm h), fun h => h.ne'⟩
  have hWt : W ∩ P ⊆ φ.target := fun z hz => (hWT ⟨hz.1, hz.2.1⟩).1
  have hcs : ContinuousOn φ.symm φ.target := continuousOn_extChartAt_symm (c t)
  have himg : (φ.source ∩ φ ⁻¹' W ∩ interior N) ∩ L = φ.symm '' (W ∩ P) := by
    ext p
    constructor
    · rintro ⟨⟨⟨hp, hpW⟩, -⟩, hpL⟩
      exact ⟨φ p, ⟨hpW, (hmemL _ (φ.map_source hp)).1 (by rwa [φ.left_inv hp])⟩, φ.left_inv hp⟩
    · rintro ⟨z, hz, rfl⟩
      obtain ⟨hzT, hzN⟩ := hWT ⟨hz.1, hz.2.1⟩
      exact ⟨⟨⟨φ.map_target hzT, by rw [mem_preimage, φ.right_inv hzT]; exact hz.1⟩, hzN⟩,
        (hmemL z hzT).2 hz.2⟩
  have himgK : φ.symm '' K ∩ L = φ.symm '' (K ∩ P) := by
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hL⟩
      exact ⟨z, ⟨hz, (hmemL z (hKT hz).1).1 hL⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz.1, rfl⟩, (hmemL z (hKT hz.1).1).2 hz.2⟩
  have hdiff : ((φ.source ∩ φ ⁻¹' W ∩ interior N) ∩ L) \ φ.symm '' K = φ.symm '' ((W ∩ P) \ K) := by
    rw [himg]
    ext p
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hn⟩
      exact ⟨z, ⟨hz, fun hK => hn ⟨z, hK, rfl⟩⟩, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      refine ⟨⟨z, hz.1, rfl⟩, fun ⟨w, hw, e⟩ => hz.2 ?_⟩
      rwa [φ.symm.injOn (hKT hw).1 (hWt hz.1) e] at hw
  refine ⟨φ.source ∩ φ ⁻¹' W ∩ interior N,
    (((continuousOn_extChartAt (c t)).isOpen_inter_preimage (isOpen_extChartAt_source (c t)) hW)).inter
      isOpen_interior, ⟨⟨mem_extChartAt_source (c t), hzW⟩, mem_interior_iff_mem_nhds.2 hN⟩,
    inter_subset_right.trans interior_subset, ?_,
    φ.symm '' K, hK.image_of_continuousOn (hcs.mono fun z hz => (hKT hz).1), ?_, ?_, ?_, ?_, ?_⟩
  · rw [himg]
    exact hWc.image _ (hcs.mono hWt)
  · rw [himgK]
    exact (image_mono fun z hz => ⟨hKW hz, hz.2⟩ : _ ⊆ φ.symm '' (W ∩ P)).trans
      (himg.symm.subset.trans inter_subset_left)
  · rw [himgK]
    exact hKc.image _ (hcs.mono fun z hz => (hKT hz.1).1)
  · have hzK : z ∈ K := closure_minimal inter_subset_left hK.isClosed hz
    refine ⟨φ.symm z, himgK ▸ ((hcs z (hKT hzK).1).mono fun z hz => (hKT hz.1).1).mem_closure_image
      hz, ?_⟩
    refine (Manifold.isBoundaryPoint_iff_extChartAt_apply_zero (φ.map_target (hKT hzK).1)).2 ?_
    rwa [φ.right_inv (hKT hzK).1]
  · rw [hdiff]
    exact hWKc.image _ (hcs.mono fun z hz => hWt hz.1)
  · refine ⟨φ.symm y, himgK.symm.subset ⟨y, hy, rfl⟩, hdiff ▸ ?_⟩
    exact ((hcs y (hKT hy.1).1).mono fun z hz => hWt hz.1).mem_closure_image hyc

namespace BalancedDiagram

variable [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o} (D : BalancedDiagram γ)

/-- The zeros of the field of a balanced diagram are in the interior. -/
theorem field_ne_zero_of_mem_boundary {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) : D.field q ≠ 0 := by
  intro h
  refine ((𝓡∂ 3).isInteriorPoint_iff_not_isBoundaryPoint q).1 ?_ hq
  rcases (D.isGradientLike.2.2.2.1 q).1 h with ⟨i, rfl⟩ | ⟨j, rfl⟩
  · exact (D.isGradientLike.2.2.2.2.1 i).1.1
  · exact (D.isGradientLike.2.2.2.2.2.1 j).1.1

/-- At a point of an open annulus the height increases along a smooth curve of the boundary, the
vertical line of the annulus. -/
theorem exists_annulus_direction {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (hR : q ∉ γ.rPlus ∪ γ.rMinus) :
    ∃ (c : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t ∧
      (∀ s, c s ∈ (𝓡∂ 3).boundary M) ∧ c t = q ∧ 0 < deriv (D.height ∘ c) t := by
  obtain ⟨-, hsm, -, -, -, -, -, hinc, hbd⟩ := D.isGradientLike
  have hq' := hq
  rw [γ.boundary_eq, D.tori_eq_empty, union_empty] at hq'
  obtain ⟨i, ⟨z, t⟩, ht, rfl⟩ : ∃ i, q ∈ γ.collar i '' {p | p.2 ∈ Ioo (-1 : ℝ) 1} := by
    exact mem_iUnion.1 (hq'.resolve_left hR)
  set c := fun s : ℝ => γ.collar i (z, s)
  have hc : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t :=
    (((γ.collar i).contMDiff.comp
      (contMDiff_const.prodMk contMDiff_id)) t).mdifferentiableAt (by simp)
  refine ⟨c, t, hc, fun s => γ.collar_subset i ⟨_, rfl⟩, rfl, ?_⟩
  have hedge : γ.collar i (z, t) ∉
      {p | ∃ j w, p = γ.collar j (w, -1) ∨ p = γ.collar j (w, 1)} := by
    rintro ⟨j, w, he⟩
    obtain rfl : i = j := by
      by_contra hij
      rcases he with he | he <;>
        exact disjoint_left.1 (γ.collar_disjoint hij) ⟨_, rfl⟩ ⟨_, he.symm⟩
    rcases he with he | he <;> have := congrArg Prod.snd ((γ.collar_isEmbedding i).injective he) <;>
      simp only at this <;> rw [this] at ht <;> exact absurd ht (by norm_num)
  have hpos := hinc _ hedge (D.field_ne_zero_of_mem_boundary hq)
  obtain ⟨a, ha, hav⟩ := (hbd _).2.2 i z t (Ioo_subset_Icc_self ht) rfl
  have hd : deriv (D.height ∘ c) t = (show ℝ from
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (c t) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ))) := by
    have h1 := congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp t ((hsm (c t)).mdifferentiableAt (by simp)) hc)
    rw [← fderiv_apply_one_eq_deriv]
    rw [mfderiv_eq_fderiv] at h1
    exact h1
  change (D.field (γ.collar i (z, t)) : EuclideanSpace ℝ (Fin 3)) =
    a • (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 3) c t (1 : ℝ) : EuclideanSpace ℝ (Fin 3)) at hav
  rw [hd]
  refine pos_of_mul_pos_right (a := a) (lt_of_lt_of_eq hpos ?_) ha.le
  rw [hav]
  exact (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (γ.collar i (z, t))).map_smul a _

/-- At a boundary point of level zero the height increases along a smooth curve of the boundary,
a vertical line of an annulus. -/
theorem exists_boundary_direction {q : M} (hq : q ∈ (𝓡∂ 3).boundary M) (h0 : D.height q = 0) :
    ∃ (c : ℝ → M) (t : ℝ), MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 3) c t ∧
      (∀ s, c s ∈ (𝓡∂ 3).boundary M) ∧ c t = q ∧ 0 < deriv (D.height ∘ c) t := by
  obtain ⟨-, hm, hp, -⟩ := D.isGradientLike.2.2.2.2.2.2.1
  exact D.exists_annulus_direction hq fun h =>
    h.elim (fun h => by simp [hp q h] at h0) fun h => by simp [hm q h] at h0

/-- Near a boundary point of level zero, in any given neighbourhood, the points of the surface
form a preconnected set, and a slit from the boundary does not disconnect it. -/
theorem exists_slit_surface {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (h0 : D.height q = 0) {N : Set M} (hN : N ∈ 𝓝 q) :
    ∃ U, IsOpen U ∧ q ∈ U ∧ U ⊆ N ∧ IsPreconnected (U ∩ range D.inclusion) ∧
      ∃ K, IsCompact K ∧ K ∩ range D.inclusion ⊆ U ∧ IsPreconnected (K ∩ range D.inclusion) ∧
        (closure (K ∩ range D.inclusion) ∩ (𝓡∂ 3).boundary M).Nonempty ∧
        IsPreconnected ((U ∩ range D.inclusion) \ K) ∧
        ∃ y ∈ K ∩ range D.inclusion, y ∈ closure ((U ∩ range D.inclusion) \ K) := by
  obtain ⟨c, t, hc, hcb, rfl, hd⟩ := D.exists_boundary_direction hq h0
  rw [D.range_inclusion]
  exact exists_slit_level D.isGradientLike.2.1 hc hcb h0 hd hN

/-- Near a boundary point of level zero, in any given neighbourhood, the points of the surface
form a preconnected set. -/
theorem exists_nhds_isPreconnected_surface {q : M} (hq : q ∈ (𝓡∂ 3).boundary M)
    (h0 : D.height q = 0) {N : Set M} (hN : N ∈ 𝓝 q) :
    ∃ U ∈ 𝓝 q, U ⊆ N ∧ IsPreconnected (U ∩ range D.inclusion) := by
  obtain ⟨U, hU, hqU, hUN, hUc, -⟩ := D.exists_slit_surface hq h0 hN
  exact ⟨U, hU.mem_nhds hqU, hUN, hUc⟩

end BalancedDiagram

end Sutured
