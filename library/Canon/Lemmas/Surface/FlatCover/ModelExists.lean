/-
The flat model of a transverse pair of measured foliations on a punctured surface.
-/
import Canon.Surface.Punctured
import Canon.Lemmas.Surface.FlatCover.Downstairs
import Canon.Lemmas.Surface.FlatCover.Model
import Canon.Lemmas.Surface.FlatCover.Natural
import Canon.Lemmas.Surface.TypeCompact

/-!
# The flat model of a pair of measured foliations

The coordinate of a special point with `p` prongs gives the star its polar coordinates: the point
at distance `s` and angle `θ` is the one with coordinate `s ^ (2 / p) exp (2 i θ / p)`.

* `Surface.FlatStars.toFlatModel`: the flat model given by stars.
* `Surface.exists_flatModel`: a pair on a punctured surface has a flat model with its charts,
  whose special points are its singular points and the punctures.
-/

open Complex Filter Topology Set Metric
open scoped Real

namespace Surface

variable {S Sbar : Type} [TopologicalSpace S] [TopologicalSpace Sbar] {ι : S → Sbar}
  {F : TransverseMeasuredFoliations ι}

/-- The star map on a positive real number, in polar form. -/
theorem starMap_ofReal (p : ℕ) (θ : ℝ) {s : ℝ} (hs : 0 < s) :
    flatStarMap p θ s = ((s ^ (2 / p : ℝ) : ℝ) : ℂ) * exp (((2 * θ / p : ℝ) : ℂ) * I) := by
  rw [flatStarMap, arg_ofReal_of_nonneg hs.le, zero_add, norm_real, Real.norm_of_nonneg hs.le]

namespace FlatStars

variable (M : FlatStars F)

/-- The point of a star at distance `s` and angle `θ`. -/
noncomputable def polar (q : flatSpecial F) (s θ : ℝ) : S := M.branch q θ (s : ℂ)

/-- A branch in polar coordinates. -/
theorem branch_eq_polar (hι : Function.Injective ι) (q : flatSpecial F) (θ : ℝ) {z : ℂ}
    (hz : z ≠ 0) (hzr : ‖z‖ < M.radius) : M.branch q θ z = M.polar q ‖z‖ (θ + arg z) := by
  apply hι
  rw [polar, M.ι_branch q θ z hz hzr, M.ι_branch _ _ _ (by simpa using hz) (by simpa using hzr),
    starMap_ofReal _ _ (norm_pos_iff.2 hz), flatStarMap, add_comm θ]

/-- A quarter in polar coordinates. -/
theorem quarter_eq_polar (hι : Function.Injective ι) (q : flatSpecial F) (k : ℤ) {z : ℂ}
    (hz : z ≠ 0) (hzr : ‖z‖ < M.radius) :
    M.quarter q k z = M.polar q ‖z‖ (k * (π / 2) + arg z) :=
  M.branch_eq_polar hι q _ hz hzr

/-- The point with given polar coordinates, in the closed surface. -/
theorem ι_polar {q : flatSpecial F} {s : ℝ} (hs : s ∈ Ioo 0 M.radius) (θ : ℝ) :
    ι (M.polar q s θ) = (M.star q).symm (flatStarMap (M.prong q) θ s) :=
  M.ι_branch _ _ _ (ofReal_ne_zero.2 hs.1.ne')
    (by rw [norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2)

/-- As the distance tends to zero the star shrinks to its special point. -/
theorem tendsto_ι_polar (q : flatSpecial F) :
    Tendsto (fun x : ℝ × ℝ => ι (M.polar q x.1 x.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 (q : Sbar)) := by
  have hsymm : (M.star q).symm 0 = (q : Sbar) := by
    rw [← M.apply_self q]; exact (M.star q).left_inv (M.mem_source q)
  have hev : ∀ᶠ x : ℝ × ℝ in 𝓝[>] 0 ×ˢ ⊤, x.1 ∈ Ioo 0 M.radius :=
    tendsto_fst.eventually (Ioo_mem_nhdsGT M.radius_pos)
  have h0 : Tendsto (fun x : ℝ × ℝ => flatStarMap (M.prong q) x.2 x.1) (𝓝[>] 0 ×ˢ ⊤) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun x => x.1 ^ (2 / M.prong q : ℝ))
      (hev.mono fun x hx => ?_) ?_
    · rw [norm_starMap, norm_real, Real.norm_of_nonneg hx.1.le]
    · have h : (0 : ℝ) < 2 / M.prong q := div_pos two_pos (Nat.cast_pos.2 (M.one_le_prong q))
      have := ((Real.continuous_rpow_const h.le).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Ioi 0))
      rw [Real.zero_rpow h.ne'] at this
      exact this.comp tendsto_fst
  have h1 := (M.star q).symm.continuousAt (x := 0)
    (M.apply_self q ▸ (M.star q).map_source (M.mem_source q))
  refine ((hsymm ▸ h1.tendsto).comp h0).congr' ?_
  filter_upwards [hev] with x hx
  exact (M.ι_polar hx x.2).symm

open Classical in
/-- The point of a special point which is no puncture. -/
noncomputable def specialPoint (q : flatSpecial F) : Option S :=
  if h : (q : Sbar) ∈ range ι then some h.choose else none

/-- A special point has no point of the surface exactly when it is a puncture. -/
theorem specialPoint_eq_none_iff {q : flatSpecial F} :
    specialPoint q = none ↔ (q : Sbar) ∉ range ι := by
  rw [specialPoint]
  split_ifs with h <;> simp [h]

/-- The point of a special point is its preimage. -/
theorem specialPoint_eq_some_iff (hι : Function.Injective ι) {q : flatSpecial F} {x : S} :
    specialPoint q = some x ↔ ι x = q := by
  rw [specialPoint]
  split_ifs with h
  · rw [Option.some_inj]
    exact ⟨fun e => e ▸ h.choose_spec, fun e => hι (h.choose_spec.trans e.symm)⟩
  · exact ⟨nofun, fun e => absurd ⟨x, e⟩ h⟩

/-- The flat model given by stars. -/
noncomputable def toFlatModel [CompactSpace Sbar] [T2Space Sbar] (hι : IsOpenEmbedding ι)
    (hfin : (range ι)ᶜ.Finite) : FlatModel S where
  charts := F.charts
  compatible := F.compatible
  Special := ↥(flatSpecial F)
  finite_special := ((F.finite_singular.image ι).union hfin).to_subtype
  point := specialPoint
  prongs := M.prong
  prongs_pos := M.one_le_prong
  three_le_prongs q x hx := M.three_le_prong q <| by
    have hx' := (specialPoint_eq_some_iff hι.injective).1 hx
    rcases q.2 with h | h
    · exact h
    · exact absurd ⟨x, hx'⟩ h
  radius := M.radius
  radius_pos := M.radius_pos
  star := M.polar
  continuousOn_star q := by
    rw [hι.isInducing.continuousOn_iff]
    have hc : ContinuousOn
        (fun x : ℝ × ℝ => ((x.1 ^ (2 / M.prong q : ℝ) : ℝ) : ℂ) *
          exp (((2 * x.2 / M.prong q : ℝ) : ℂ) * I)) (Ioo 0 M.radius ×ˢ univ) :=
      (continuous_ofReal.comp_continuousOn (continuousOn_fst.rpow_const fun x hx =>
        Or.inl hx.1.1.ne')).mul (Continuous.continuousOn (by fun_prop))
    refine ((M.star q).symm.continuousOn.comp hc fun x hx => ?_).congr fun x hx => ?_
    · rw [OpenPartialHomeomorph.symm_source, ← starMap_ofReal _ _ hx.1.1]
      exact M.starMap_mem_target _ (by rw [norm_real, Real.norm_of_nonneg hx.1.1.le]; exact hx.1.2)
    · simp [Function.uncurry, M.ι_polar hx.1, starMap_ofReal _ _ hx.1.1]
  star_eq_iff q q' s hs s' hs' θ θ' := by
    have hsr : ‖(s : ℂ)‖ < M.radius := by
      rw [norm_real, Real.norm_of_nonneg hs.1.le]; exact hs.2
    have hsr' : ‖(s' : ℂ)‖ < M.radius := by
      rw [norm_real, Real.norm_of_nonneg hs'.1.le]; exact hs'.2
    have h0 := ofReal_ne_zero.2 hs.1.ne'
    have h0' := ofReal_ne_zero.2 hs'.1.ne'
    refine ⟨fun e => ?_, ?_⟩
    · have e1 := congrArg ι e
      obtain rfl : q = q' := M.eq_of_mem_source (M.ι_branch_mem_source θ h0 hsr)
        (show ι (M.polar q s θ) ∈ _ by rw [e1]; exact M.ι_branch_mem_source θ' h0' hsr')
      have e2 := congrArg (M.star q) e1
      simp only [polar] at e2
      rw [M.star_ι_branch θ h0 hsr, M.star_ι_branch θ' h0' hsr'] at e2
      have hn : s = s' := Real.rpow_left_injOn
        (show (2 / M.prong q : ℝ) ≠ 0 by
          have := M.one_le_prong q
          positivity) hs.1.le hs'.1.le
        (by simpa [norm_starMap, abs_of_pos hs.1, abs_of_pos hs'.1] using
          congrArg (fun w => ‖w‖) e2)
      subst hn
      rw [starMap_ofReal _ _ hs.1, starMap_ofReal _ _ hs.1] at e2
      obtain ⟨n, hn⟩ := exp_eq_exp_iff_exists_int.1
        (mul_left_cancel₀ (ofReal_ne_zero.2 (Real.rpow_pos_of_pos hs.1 _).ne') e2)
      refine ⟨rfl, rfl, -n, ?_⟩
      have h := congrArg Complex.im hn
      simp only [mul_im, add_im, ofReal_re, ofReal_im, I_im, I_re, mul_one, mul_zero, add_zero,
        intCast_re, intCast_im, mul_re, re_ofNat, im_ofNat, zero_mul, sub_zero] at h
      have hp : (M.prong q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (M.prong_ne_zero q)
      field_simp at h
      push_cast
      linarith
    · rintro ⟨rfl, rfl, m, rfl⟩
      apply hι.injective
      rw [M.ι_polar hs, M.ι_polar hs, starMap_ofReal _ _ hs.1, starMap_ofReal _ _ hs.1]
      congr 2
      rw [exp_eq_exp_iff_exists_int]
      refine ⟨-m, ?_⟩
      have hp : (M.prong q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (M.prong_ne_zero q)
      push_cast
      field_simp
      ring
  star_natural q k := (M.quarter_natural hι.isEmbedding q k).congr <| by
    rintro _ ⟨z, hz, rfl⟩
    simp only [mul_div_cancel_left₀ _ (zpow_ne_zero k I_ne_zero)]
    exact M.quarter_eq_polar hι.injective q k hz.2.2.1 hz.2.2.2
  mem_nhds_point q x hx s hs := by
    refine mem_of_superset (M.mem_nhds_point hι ((specialPoint_eq_some_iff hι.injective).1 hx) hs)
      (insert_subset_insert (iUnion_subset fun k => ?_))
    rintro _ ⟨z, hz, rfl⟩
    exact ⟨(‖z‖, _), ⟨⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2⟩, mem_univ _⟩,
      (M.quarter_eq_polar hι.injective q k hz.2.2.1 (hz.2.2.2.trans hs.2)).symm⟩
  tendsto_point q x hx := by
    rw [hι.isEmbedding.tendsto_nhds_iff, (specialPoint_eq_some_iff hι.injective).1 hx]
    exact M.tendsto_ι_polar q
  eventually_notMem_compact q hq K hK := by
    have hC : (ι '' K)ᶜ ∈ 𝓝 (q : Sbar) :=
      (hK.image hι.continuous).isClosed.isOpen_compl.mem_nhds
        fun ⟨x, _, hx⟩ => specialPoint_eq_none_iff.1 hq ⟨x, hx⟩
    obtain ⟨u, hu, v, hv, huv⟩ := mem_prod_iff.1 ((M.tendsto_ι_polar q) hC)
    rw [Filter.mem_top] at hv
    obtain ⟨s, hs, hsu⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hu
    exact ⟨s, hs, fun t ht θ hK' =>
      huv (show (t, θ) ∈ u ×ˢ v from ⟨hsu ht, hv ▸ mem_univ θ⟩) ⟨_, hK', rfl⟩⟩
  exists_chart x hx := F.exists_chart x fun hs =>
    hx ⟨ι x, Or.inl ⟨x, hs, rfl⟩⟩ ((specialPoint_eq_some_iff hι.injective).2 rfl)
  notMem_source q x hx e he hxe := by
    rcases q.2 with ⟨y, hy, hyq⟩ | hq
    · obtain rfl : y = x := hι.injective
        (hyq.trans ((specialPoint_eq_some_iff hι.injective).1 hx).symm)
      exact disjoint_left.1 (F.disjoint_singular e he) hxe hy
    · exact hq ⟨x, (specialPoint_eq_some_iff hι.injective).1 hx⟩
  exists_square := by
    obtain ⟨ρ₀, hρ₀, h⟩ := M.exists_square hι
    refine ⟨min ρ₀ (M.radius / 2), lt_min hρ₀ (half_pos M.radius_pos),
      by linarith [min_le_right ρ₀ (M.radius / 2)], fun ρ hρ x hx hstar => ?_⟩
    refine h ρ ⟨hρ.1, hρ.2.trans (min_le_left _ _)⟩ x (fun hs =>
      hx ⟨ι x, Or.inl ⟨x, hs, rfl⟩⟩ ((specialPoint_eq_some_iff hι.injective).2 rfl))
      fun q k z hz => ?_
    rw [M.quarter_eq_polar hι.injective q k hz.2.2.1
      (hz.2.2.2.trans_le (by linarith [hρ.2, min_le_right ρ₀ (M.radius / 2)]))]
    exact hstar q _ ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2⟩ _
  exists_compact s hs := by
    obtain ⟨K, hK, h⟩ := M.exists_compact hι (lt_min hs M.radius_pos)
    refine ⟨K, hK, fun x => (h x).imp_right ?_⟩
    rintro ⟨q, k, z, hq, hz, rfl⟩
    exact ⟨q, specialPoint_eq_none_iff.2 hq, ‖z‖,
      ⟨norm_pos_iff.2 hz.2.2.1, hz.2.2.2.trans_le (min_le_left _ _)⟩, _,
      hz.2.2.2.trans_le (min_le_right _ _),
      (M.quarter_eq_polar hι.injective q k hz.2.2.1
        (hz.2.2.2.trans_le (min_le_right _ _))).symm⟩

end FlatStars

/-- A pair of measured foliations on a punctured surface has a flat model with the same charts,
whose singular points are those of the pair and whose stars without points shrink to the
punctures. -/
theorem exists_flatModel {g n : ℕ} (hS : IsPuncturedSurface ι g n)
    (F : TransverseMeasuredFoliations ι) :
    ∃ M : FlatModel S, M.charts = F.charts ∧
      (∀ x, (∃ q, M.point q = some x) ↔ x ∈ F.singular) ∧
      (∀ y, y ∉ range ι ↔ ∃ q, M.point q = none ∧
        Tendsto (fun z : ℝ × ℝ => ι (M.star q z.1 z.2)) (𝓝[>] 0 ×ˢ ⊤) (𝓝 y)) := by
  obtain ⟨hT, hι, hfin, -⟩ := hS
  have := hT.compactSpace
  have := hT.t2Space
  obtain ⟨M⟩ := FlatStars.exists_flatStars (F := F) hfin
  refine ⟨M.toFlatModel hι hfin, rfl, fun x => ⟨?_, fun hx => ?_⟩, fun y => ⟨fun hy => ?_, ?_⟩⟩
  · rintro ⟨q, hq⟩
    rcases q.2 with ⟨y, hy, hyq⟩ | h
    · rwa [← hι.injective (hyq.trans ((FlatStars.specialPoint_eq_some_iff hι.injective).1 hq).symm)]
    · exact absurd ⟨x, (FlatStars.specialPoint_eq_some_iff hι.injective).1 hq⟩ h
  · exact ⟨⟨ι x, Or.inl ⟨x, hx, rfl⟩⟩, (FlatStars.specialPoint_eq_some_iff hι.injective).2 rfl⟩
  · exact ⟨⟨y, Or.inr hy⟩, FlatStars.specialPoint_eq_none_iff.2 hy, M.tendsto_ι_polar ⟨y, Or.inr hy⟩⟩
  · rintro ⟨q, hq, hlim⟩
    obtain rfl := tendsto_nhds_unique hlim (M.tendsto_ι_polar q)
    exact FlatStars.specialPoint_eq_none_iff.1 hq

end Surface
