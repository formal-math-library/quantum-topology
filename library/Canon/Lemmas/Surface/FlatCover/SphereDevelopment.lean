/-
A pair of measured foliations on a sphere with one puncture at most has a singular point.
-/
import Canon.Lemmas.Covering.Continuation
import Canon.Surface.MeasuredFoliationPair
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Developing a pair without singular points

On a simply connected surface without singular points the natural coordinates continue to one
map into the plane, open and, up to a translation, of modulus `‖h‖ ^ (p / 2)` in a coordinate `h`
at a puncture.  On a closed surface or one with a single puncture its modulus would attain a
maximum, so such a surface has a singular point.

* `Surface.TransverseMeasuredFoliations.singular_nonempty`: the singular point.
-/

open Complex Filter Topology Set Metric

namespace Complex

/-- Distances from the points of an open set determine the point. -/
theorem eq_of_eventually_norm_sub_eq {a b z₀ : ℂ} (h : ∀ᶠ z in 𝓝 z₀, ‖z - a‖ = ‖z - b‖) :
    a = b := by
  have h' : ∀ᶠ t : ℝ in 𝓝 0, ‖z₀ + t * (a - b) - a‖ = ‖z₀ + t * (a - b) - b‖ :=
    (Continuous.tendsto' (by fun_prop) 0 z₀ (by simp)).eventually h
  obtain ⟨t, ⟨ht, h0⟩, ht0⟩ :=
    (((h'.filter_mono nhdsWithin_le_nhds).and
      ((h'.self_of_nhds : _) |> fun e => Eventually.of_forall fun _ => e)).and
      (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[≠] (0 : ℝ), t ∈ ({0}ᶜ : Set ℝ))).exists
  have e₁ := congrArg (· ^ 2) ht
  have e₂ := congrArg (· ^ 2) h0
  simp only [Complex.sq_norm, normSq_apply, add_re, add_im, sub_re, sub_im, mul_re, mul_im,
    ofReal_re, ofReal_im, zero_mul, sub_zero, add_zero] at e₁ e₂
  have hkey : t * ((a.re - b.re) * (a.re - b.re) + (a.im - b.im) * (a.im - b.im)) = 0 := by
    linear_combination (-1 / 2 : ℝ) * e₁ + (1 / 2 : ℝ) * e₂
  have hsum := (mul_eq_zero.1 hkey).resolve_left ht0
  exact Complex.ext (by nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)])
    (by nlinarith [sq_nonneg (a.re - b.re), sq_nonneg (a.im - b.im)])

/-- The punctured disc is preconnected. -/
theorem isPreconnected_ball_diff_center {r : ℝ} (hr : 0 < r) :
    IsPreconnected (ball (0 : ℂ) r \ {0}) := by
  have hexp : ball (0 : ℂ) r \ {0} = exp '' {w | w.re < Real.log r} := by
    ext u
    refine ⟨fun ⟨hu, hu0⟩ => ⟨log u, ?_, exp_log hu0⟩, ?_⟩
    · show (log u).re < _
      rw [log_re]
      exact Real.log_lt_log (norm_pos_iff.2 hu0) (mem_ball_zero_iff.1 hu)
    · rintro ⟨w, hw, rfl⟩
      refine ⟨mem_ball_zero_iff.2 ?_, exp_ne_zero _⟩
      rw [norm_exp, ← Real.exp_log hr]
      exact Real.exp_lt_exp.2 hw
  rw [hexp]
  exact (convex_halfSpace_re_lt _).isPreconnected.image _ continuous_exp.continuousOn

end Complex

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}

/-- The isometries of the plane, as a group of permutations. -/
def planeIsometries : Subgroup (Equiv.Perm ℂ) where
  carrier := {g | Isometry g}
  one_mem' := isometry_id
  mul_mem' hf hg := hf.comp hg
  inv_mem' {g} hg x y := by rw [← hg]; simp

/-- The image of a neighbourhood under a natural coordinate moved by an isometry. -/
theorem image_mem_nhds_of_eventually_eq_smul {dev : S → ℂ} {e : OpenPartialHomeomorph S ℂ}
    {g : planeIsometries} {x : S} (hx : x ∈ e.source) (hg : ∀ᶠ y in 𝓝 x, dev y = g • e y)
    {V : Set S} (hV : V ∈ 𝓝 x) : dev '' V ∈ 𝓝 (dev x) := by
  have h1 : map (fun y => g • e y) (𝓝 x) = 𝓝 (g • e x) := by
    rw [show (fun y => g • e y) = (fun z => g • z) ∘ e from rfl, ← Filter.map_map,
      e.map_nhds_eq hx]
    exact (IsometryEquiv.mk g.1 g.2).toHomeomorph.map_nhds_eq (e x)
  have h2 : map dev (𝓝 x) = 𝓝 (dev x) := by
    rw [map_congr hg, h1, hg.self_of_nhds]
  exact h2 ▸ image_mem_map hV

/-- An open map into the plane has no point at greatest distance from a given one. -/
theorem exists_norm_sub_lt {dev : S → ℂ} {x : S}
    (hopen : ∀ V ∈ 𝓝 x, dev '' V ∈ 𝓝 (dev x)) (A : ℂ) :
    ∃ y, ‖dev x - A‖ < ‖dev y - A‖ := by
  have hV := hopen univ univ_mem
  rw [image_univ] at hV
  rcases eq_or_ne (dev x) A with e | hne
  · obtain ⟨z, ⟨y, rfl⟩, hz⟩ := ((eventually_nhdsWithin_of_eventually_nhds hV).and
      (eventually_mem_nhdsWithin : ∀ᶠ z in 𝓝[≠] (dev x), z ∈ ({dev x}ᶜ : Set ℂ))).exists
    exact ⟨y, by rw [e, sub_self, norm_zero]; exact norm_pos_iff.2 (sub_ne_zero.2 (e ▸ hz))⟩
  · have ht : Tendsto (fun t : ℝ => dev x + t * (dev x - A)) (𝓝[>] 0) (𝓝 (dev x)) :=
      (Continuous.tendsto' (by fun_prop) 0 _ (by simp)).mono_left nhdsWithin_le_nhds
    obtain ⟨t, ⟨y, hy⟩, htpos⟩ :=
      ((ht.eventually hV).and (eventually_mem_nhdsWithin : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioi 0)).exists
    refine ⟨y, ?_⟩
    rw [hy, show dev x + t * (dev x - A) - A = ((1 + t : ℝ) : ℂ) * (dev x - A) by push_cast; ring,
      norm_mul, norm_real, Real.norm_of_nonneg (by linarith [mem_Ioi.1 htpos])]
    nlinarith [norm_pos_iff.2 (sub_ne_zero.2 hne), mem_Ioi.1 htpos]

/-- **A singular point.** A pair of measured foliations on a simply connected surface which fills
its compact completion up to one point at most has a singular point. -/
theorem TransverseMeasuredFoliations.singular_nonempty [SimplyConnectedSpace S]
    [LocallyPathConnectedSpace S] [CompactSpace Sbar] (F : TransverseMeasuredFoliations ι)
    (hsub : (range ι)ᶜ.Subsingleton) : F.singular.Nonempty := by
  classical
  rw [nonempty_iff_ne_empty]
  intro hsing
  have hι := F.isOpenEmbedding
  have := F.t2Space
  have hcov : ∀ x, ∃ e : F.charts, x ∈ e.1.source := fun x => by
    obtain ⟨e, he, hxe⟩ := F.exists_chart x (hsing ▸ notMem_empty x)
    exact ⟨⟨e, he⟩, hxe⟩
  have hrigid : ∀ e : F.charts, ∀ x ∈ e.1.source, ∀ g : planeIsometries,
      (∀ᶠ y in 𝓝 x, g • e.1 y = e.1 y) → g = 1 := fun e x hx g hg => by
    have hev : ∀ᶠ z in 𝓝 (e.1 x), g • z = z := by
      rw [← e.1.map_nhds_eq hx]
      exact hg
    refine Subtype.ext (Equiv.ext fun w => (Complex.eq_of_eventually_norm_sub_eq
      (hev.mono fun z hz => ?_) : g.1 w = w))
    calc ‖z - g.1 w‖ = dist (g.1 z) (g.1 w) := by rw [show g.1 z = z from hz, dist_eq_norm]
      _ = ‖z - w‖ := by rw [g.2.dist_eq, dist_eq_norm]
  have hcompat : ∀ e e' : F.charts, ∀ x ∈ e.1.source ∩ e'.1.source,
      ∃ g : planeIsometries, ∀ᶠ y in 𝓝 x, e'.1 y = g • e.1 y := fun e e' x hx => by
    obtain ⟨σ, c, h⟩ := F.compatible e e.2 e' e'.2 x hx
    have hσ : ((σ : ℤ) : ℂ) ≠ 0 := by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp
    exact ⟨⟨(Equiv.mulLeft₀ _ hσ).trans (Equiv.addRight c), Isometry.of_dist_eq fun z w => by
      rcases Int.units_eq_one_or σ with rfl | rfl <;>
        simp [dist_eq_norm, neg_add_eq_sub, norm_sub_rev]⟩, h⟩
  obtain ⟨dev, hdev⟩ := exists_forall_eventually_eq_smul
    (fun e : F.charts => e.1.open_source) hcov hcompat hrigid
  have hopen : ∀ x, ∀ V ∈ 𝓝 x, dev '' V ∈ 𝓝 (dev x) := fun x V hV => by
    obtain ⟨e, hx⟩ := hcov x
    obtain ⟨g, hg⟩ := hdev e x hx
    exact image_mem_nhds_of_eventually_eq_smul hx hg hV
  have hdevc : Continuous dev := continuous_iff_continuousAt.2 fun x => by
    obtain ⟨e, hx⟩ := hcov x
    obtain ⟨g, hg⟩ := hdev e x hx
    exact ((g.2.continuous.continuousAt).comp (e.1.continuousAt hx)).congr
      (hg.mono fun y hy => hy.symm)
  -- the modulus has no maximum on a compact set
  have hmax : ∀ A : ℂ, ∀ K : Set S, IsCompact K → K.Nonempty →
      (∀ y ∉ K, ∀ x ∈ K, (∀ z ∈ K, ‖dev z - A‖ ≤ ‖dev x - A‖) → ‖dev y - A‖ ≤ ‖dev x - A‖) →
        False := fun A K hK hne hout => by
    obtain ⟨x, hx, hmax⟩ := hK.exists_isMaxOn hne
      ((continuous_norm.comp (hdevc.sub continuous_const)).continuousOn (s := K))
    obtain ⟨y, hy⟩ := exists_norm_sub_lt (hopen x) A
    by_cases hyK : y ∈ K
    · exact (hmax hyK).not_gt hy
    · exact (hout y hyK x hx fun z hz => hmax hz).not_gt hy
  obtain ⟨x₀⟩ : Nonempty S := PathConnectedSpace.nonempty
  rcases (range ι)ᶜ.eq_empty_or_nonempty with hn | ⟨y, hy⟩
  · have hc : IsCompact (univ : Set S) := by
      rw [hι.isEmbedding.isCompact_iff, image_univ, compl_empty_iff.1 hn]
      exact isCompact_univ
    exact hmax 0 univ hc ⟨x₀, mem_univ _⟩ fun z hz => absurd (mem_univ z) hz
  -- near the puncture
  obtain ⟨p, h, hp, -, hys, hy0, hfun⟩ := F.prongs y (Or.inr hy)
  obtain ⟨r, hr, hrt⟩ := Metric.mem_nhds_iff.1
    (h.open_target.mem_nhds (hy0 ▸ h.map_source hys))
  have hW : ∀ ρ ∈ Ioc 0 r, h.symm '' (ball 0 ρ \ {0}) =
      ι '' {x | ι x ∈ h.source ∧ ‖h (ι x)‖ < ρ} := fun ρ hρ => by
    ext z
    constructor
    · rintro ⟨u, ⟨hu, hu0⟩, rfl⟩
      have hut := hrt (ball_subset_ball hρ.2 hu)
      obtain ⟨x, hx⟩ : h.symm u ∈ range ι := by
        by_contra hz
        exact hu0 (by rw [← h.right_inv hut, hsub hz hy, hy0]; rfl)
      exact ⟨x, ⟨hx ▸ h.map_target hut, by
        rw [hx, h.right_inv hut]; exact mem_ball_zero_iff.1 hu⟩, hx⟩
    · rintro ⟨x, ⟨hxs, hxρ⟩, rfl⟩
      refine ⟨h (ι x), ⟨mem_ball_zero_iff.2 hxρ, fun h0 => hy ⟨x, ?_⟩⟩, h.left_inv hxs⟩
      exact h.injOn hxs hys (by rw [hy0]; exact h0)
  set W := {x | ι x ∈ h.source ∧ ‖h (ι x)‖ < r} with hWdef
  have hWp : IsPreconnected W := by
    rw [← hι.isInducing.isPreconnected_image, ← hW r ⟨hr, le_rfl⟩]
    exact (isPreconnected_ball_diff_center hr).image _
      (h.symm.continuousOn.mono fun u hu => hrt hu.1)
  have hWo : IsOpen W := by
    have := (h.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := r))).preimage hι.continuous
    convert this using 1
    ext x
    simp [W]
  -- one centre for the whole punctured disc
  have hQ : ∀ x ∈ W, ∃ A, ∀ᶠ w in 𝓝 x, ‖dev w - A‖ ^ 2 = ‖h (ι w)‖ ^ p := fun x hx => by
    obtain ⟨e, hxe⟩ := hcov x
    obtain ⟨a, ha⟩ := hfun e.1 e.2 x hxe hx.1
    obtain ⟨g, hg⟩ := hdev e x hxe
    refine ⟨g • a, ?_⟩
    filter_upwards [ha, hg] with w hw hw'
    rw [hw', ← norm_pow (h (ι w)), ← hw, norm_pow]
    exact congrArg (· ^ 2) (by
      rw [← dist_eq_norm, ← dist_eq_norm]; exact g.2.dist_eq _ _)
  choose! A hA using hQ
  have hAuniq : ∀ x ∈ W, ∀ᶠ w in 𝓝 x, A w = A x := fun x hx => by
    filter_upwards [hWo.mem_nhds hx, eventually_eventually_nhds.2 (hA x hx)] with w hw h'
    refine Complex.eq_of_eventually_norm_sub_eq (z₀ := dev w) (mem_of_superset
      (hopen w _ ((hA w hw).and h')) ?_)
    rintro _ ⟨v, ⟨h1, h2⟩, rfl⟩
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 (h1.trans h2.symm)
  obtain ⟨x₁, hx₁⟩ : W.Nonempty := by
    have hmem : ((r / 2 : ℝ) : ℂ) ∈ ball (0 : ℂ) r \ {0} :=
      ⟨by simpa [abs_of_pos hr] using half_lt_self hr, by simp [hr.ne']⟩
    obtain ⟨x, hx, -⟩ := (hW r ⟨hr, le_rfl⟩).subset (mem_image_of_mem _ hmem)
    exact ⟨x, hx⟩
  have hconst : ∀ x ∈ W, A x = A x₁ := fun x hx => by
    have : PreconnectedSpace W := isPreconnected_iff_preconnectedSpace.1 hWp
    have hloc : IsLocallyConstant fun z : W => A z := (IsLocallyConstant.iff_eventually_eq _).2
      fun z => continuous_subtype_val.continuousAt.eventually (hAuniq z z.2)
    exact hloc.apply_eq_of_preconnectedSpace ⟨x, hx⟩ ⟨x₁, hx₁⟩
  -- a maximum away from the puncture
  obtain ⟨x₂, hx₂⟩ := exists_norm_sub_lt (hopen x₀) (A x₁)
  set M := ‖dev x₂ - A x₁‖
  have hM : 0 < M := (norm_nonneg _).trans_lt hx₂
  obtain ⟨ρ, hρ, hρr, hρM⟩ : ∃ ρ > 0, ρ ≤ r ∧ ρ ^ p ≤ M ^ 2 := by
    refine ⟨min (min 1 r) (M ^ 2), lt_min (lt_min one_pos hr) (by positivity),
      (min_le_left _ _).trans (min_le_right _ _), ?_⟩
    exact (pow_le_of_le_one (by positivity) ((min_le_left _ _).trans (min_le_left _ _))
      (by omega)).trans (min_le_right (min 1 r) (M ^ 2))
  set K := {x | ι x ∉ h.source ∨ ρ ≤ ‖h (ι x)‖} with hK
  have hKc : IsCompact K := by
    have ho := h.isOpen_inter_preimage (isOpen_ball (x := (0 : ℂ)) (ε := ρ))
    rw [hι.isEmbedding.isCompact_iff]
    refine ho.isClosed_compl.isCompact.of_isClosed_subset ?_ ?_
    · have : ι '' K = (h.source ∩ h ⁻¹' ball 0 ρ)ᶜ := by
        ext z
        constructor
        · rintro ⟨x, hx, rfl⟩ ⟨h1, h2⟩
          exact hx.elim (fun h => h h1) fun h => h.not_gt (mem_ball_zero_iff.1 h2)
        · intro hz
          obtain ⟨x, rfl⟩ : z ∈ range ι := by
            by_contra hz'
            exact hz ⟨hsub hz' hy ▸ hys, by simpa [hsub hz' hy, hy0] using hρ⟩
          exact ⟨x, by by_contra hx; simp only [K, mem_ofPred_eq, not_or, not_not, not_le] at hx
                       exact hz ⟨hx.1, mem_ball_zero_iff.2 hx.2⟩, rfl⟩
      exact this ▸ ho.isClosed_compl
    · rintro _ ⟨x, hx, rfl⟩ ⟨h1, h2⟩
      exact hx.elim (fun h => h h1) fun h => h.not_gt (mem_ball_zero_iff.1 h2)
  have hsmall : ∀ z ∉ K, ‖dev z - A x₁‖ < M := fun z hz => by
    simp only [hK, mem_ofPred_eq, not_or, not_not, not_le] at hz
    have hzW : z ∈ W := ⟨hz.1, hz.2.trans_le hρr⟩
    have h1 := (hA z hzW).self_of_nhds
    rw [hconst z hzW] at h1
    refine lt_of_pow_lt_pow_left₀ 2 hM.le (h1 ▸ ?_)
    exact (pow_lt_pow_left₀ hz.2 (norm_nonneg _) (by omega)).trans_le hρM
  have hx₂K : x₂ ∈ K := by_contra fun h => (hsmall x₂ h).false
  exact hmax (A x₁) K hKc ⟨x₂, hx₂K⟩ fun z hz x _ hx => (hsmall z hz).le.trans (hx x₂ hx₂K)

end Surface
