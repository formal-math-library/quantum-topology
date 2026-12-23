import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Manifold.Marked.PointDisc
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# A cover of a surface by discs in general position

Finitely many coordinate discs, half discs at the boundary, cover a surface so that two rims meet
in finitely many points and no rim lies in another closed disc.

## Main definitions

* `Canon.MarkedSurface.DiscCover`: such a cover.

## Main results

* `Canon.MarkedSurface.nonempty_discCover`
-/

noncomputable section

open Set Metric Filter Function Complex MeasureTheory
open scoped Manifold ContDiff Topology Real

namespace Canon

variable {S : MarkedSurface} {p : S.carrier}

namespace MarkedPointDisc

variable (D : MarkedPointDisc p) {r : ℝ}

/-- The length of the interval of angles of a rim. -/
def angleBound (_D : MarkedPointDisc p) : ℝ :=
  haveI := Classical.propDecidable (p ∈ S.boundary)
  if p ∈ S.boundary then π else 2 * π

lemma model_eq_of_mem_interior (h : p ∈ S.interior) : D.model = univ :=
  D.cases.elim (·.1) fun h' => absurd h'.2 ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1 h)

lemma model_eq_of_mem_boundary (h : p ∈ S.boundary) : D.model = {w | 0 ≤ w.im} :=
  D.cases.elim (fun h' => absurd h ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1 h'.2))
    (·.1)

/-- The rim of radius `r` by angle. -/
def arc (r : ℝ) (t : ℝ) : S.carrier := D.map ((r : ℂ) * exp (t * I))

lemma im_circle (r t : ℝ) : ((r : ℂ) * exp (t * I)).im = r * Real.sin t := by
  simp [exp_ofReal_mul_I_im]

lemma norm_circle (hr : 0 ≤ r) (t : ℝ) : ‖(r : ℂ) * exp (t * I)‖ = r := by
  simp [abs_of_nonneg hr, norm_exp_ofReal_mul_I]

lemma circle_mem (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 D.angleBound) :
    (r : ℂ) * exp (t * I) ∈ D.model ∩ sphere 0 r := by
  refine ⟨?_, mem_sphere_zero_iff_norm.2 (norm_circle hr t)⟩
  rcases D.cases with ⟨h, -⟩ | ⟨h, hb⟩ <;> rw [h]
  · trivial
  · rw [angleBound, if_pos hb] at ht
    show 0 ≤ ((r : ℂ) * exp (t * I)).im
    rw [im_circle]
    exact mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi ht.1 ht.2)

lemma exists_circle_eq {w : ℂ} (hw : w ∈ D.model ∩ sphere 0 r) :
    ∃ t ∈ Icc 0 D.angleBound, (r : ℂ) * exp (t * I) = w := by
  have hn : ‖w‖ = r := mem_sphere_zero_iff_norm.1 hw.2
  have he : (r : ℂ) * exp (arg w * I) = w := hn ▸ norm_mul_exp_arg_mul_I w
  rcases D.cases with ⟨h, hi⟩ | ⟨h, hb⟩
  · have hL : D.angleBound = 2 * π :=
      if_neg ((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint p |>.1 hi)
    rw [hL]
    rcases le_or_gt 0 (arg w) with h0 | h0
    · exact ⟨arg w, ⟨h0, by linarith [arg_le_pi w, Real.pi_pos]⟩, he⟩
    · refine ⟨arg w + 2 * π, ⟨by linarith [neg_pi_lt_arg w, Real.pi_pos], by linarith⟩, ?_⟩
      rw [show exp (((arg w + 2 * π : ℝ) : ℂ) * I) = exp (arg w * I) by
        push_cast; rw [add_mul, exp_add, exp_two_pi_mul_I, mul_one], he]
  · have hi : 0 ≤ w.im := by rw [h] at hw; exact hw.1
    exact ⟨arg w, ⟨arg_nonneg_iff.2 hi, by rw [angleBound, if_pos hb]; exact arg_le_pi w⟩, he⟩

lemma arc_mem_rim (hr : 0 ≤ r) {t : ℝ} (ht : t ∈ Icc 0 D.angleBound) :
    D.arc r t ∈ D.rim r :=
  mem_image_of_mem _ (D.circle_mem hr ht)

lemma image_arc (hr : 0 < r) :
    D.arc r '' Icc 0 D.angleBound = D.rim r := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨t, ht, rfl⟩
    exact D.arc_mem_rim hr.le ht
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨t, ht, e⟩ := D.exists_circle_eq hw
    exact ⟨t, ht, congrArg D.map e⟩

lemma continuousOn_arc (hr : r ∈ Icc 0 D.radius) :
    ContinuousOn (D.arc r) (Icc 0 D.angleBound) :=
  D.continuousOn_map.comp (by fun_prop) fun _ ht => sphere_subset hr.2 (D.circle_mem hr.1 ht)

lemma contDiff_circle (r : ℝ) : ContDiff ℝ ∞ fun t : ℝ => (r : ℂ) * exp (t * I) := by
  have h : ContDiff ℝ ∞ fun t : ℝ => (t : ℂ) * I :=
    Complex.ofRealCLM.contDiff.mul contDiff_const
  exact contDiff_const.mul (ContDiff.cexp h)

lemma contMDiffAt_arc (hr : r ∈ Icc 0 D.radius) {t : ℝ}
    (ht : t ∈ Ioo 0 D.angleBound) :
    ContMDiffAt 𝓘(ℝ) (𝓡∂ 2) ∞ (D.arc r) t :=
  ((D.contMDiffOn_map.comp (contDiff_circle r).contMDiff.contMDiffOn fun _ hs =>
    sphere_subset hr.2 (D.circle_mem hr.1 (Ioo_subset_Icc_self hs))) t ht).contMDiffAt
      (isOpen_Ioo.mem_nhds ht)

lemma isCompact_rim (hr : r ≤ D.radius) : IsCompact (D.rim r) :=
  ((isCompact_sphere _ _).inter_left D.isClosed_model).image_of_continuousOn
    (D.continuousOn_map.mono (sphere_subset hr))

/-- A radius between half and all of that of the disc whose rim finitely many smooth arcs meet in
finitely many parameters. -/
theorem exists_radius {ι : Type*} [Finite ι] (γ : ι → ℝ → S.carrier) (a b : ι → ℝ)
    (hc : ∀ i, ContinuousOn (γ i) (Icc (a i) (b i)))
    (hd : ∀ i, ∀ t ∈ Ioo (a i) (b i), MDifferentiableAt 𝓘(ℝ) (𝓡∂ 2) (γ i) t) :
    ∃ r ∈ Ioo (D.radius / 2) D.radius, ∀ i, (Icc (a i) (b i) ∩ γ i ⁻¹' D.rim r).Finite := by
  set f : ι → ℝ → ℝ := fun i t => ‖D.coord (γ i t)‖
  set s : ι → Set ℝ := fun i => {t | t ∈ Ioo (a i) (b i) ∧ γ i t ∈ D.openDisc D.radius ∧
    D.coord (γ i t) ≠ 0}
  have hdf : ∀ i, ∀ t ∈ s i, DifferentiableAt ℝ (f i) t := by
    rintro i t ⟨ht, ⟨w, hw, e⟩, h0⟩
    have h1 : MDifferentiableAt 𝓘(ℝ) 𝓘(ℝ, ℂ) (D.coord ∘ γ i) t :=
      (e ▸ D.mdifferentiableAt w (ball_subset le_rfl hw)).comp t (hd i t ht)
    exact (mdifferentiableAt_iff_differentiableAt.1 h1).norm ℝ h0
  obtain ⟨r, hr, hrN⟩ : ∃ r ∈ Ioo (D.radius / 2) D.radius,
      r ∉ (⋃ i, f i '' {a i, b i}) ∪ ⋃ i, f i '' {t ∈ s i | deriv (f i) t = 0} := by
    by_contra! h
    have h0 : volume ((⋃ i, f i '' {a i, b i}) ∪ ⋃ i, f i '' {t ∈ s i | deriv (f i) t = 0}) = 0 :=
      measure_union_null ((finite_iUnion fun i => (toFinite _).image _).measure_zero _)
        (volume_iUnion_critical_eq_zero hdf)
    have := measure_mono_null h h0
    simp only [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at this
    linarith [D.radius_pos]
  simp only [mem_union, mem_iUnion, not_or, not_exists] at hrN
  refine ⟨r, hr, fun i => ?_⟩
  have hcoord : ∀ {x}, x ∈ D.rim r → ‖D.coord x‖ = r := by
    rintro _ ⟨w, hw, rfl⟩
    rw [D.leftInvOn (sphere_subset hr.2.le hw)]
    exact mem_sphere_zero_iff_norm.1 hw.2
  have hZc : IsCompact (Icc (a i) (b i) ∩ γ i ⁻¹' D.rim r) :=
    isCompact_Icc.of_isClosed_subset ((hc i).preimage_isClosed_of_isClosed isClosed_Icc
      (D.isCompact_rim hr.2.le).isClosed) inter_subset_left
  refine hZc.finite (isDiscrete_iff_discreteTopology.2
    (discreteTopology_subtype_iff.2 fun t ⟨htI, ht⟩ => ?_))
  have hft : f i t = r := hcoord ht
  have hts : t ∈ s i := by
    refine ⟨⟨htI.1.lt_of_ne fun e => hrN.1 i ⟨t, .inl e.symm, hft⟩,
      htI.2.lt_of_ne fun e => hrN.1 i ⟨t, .inr e, hft⟩⟩,
      image_mono (inter_subset_inter_right _
        (sphere_subset_closedBall.trans (closedBall_subset_ball hr.2))) ht, fun h0 => ?_⟩
    have := hft
    simp only [f, h0, norm_zero] at this
    linarith [hr.1, D.radius_pos]
  have hne : deriv (f i) t ≠ 0 := fun h0 => hrN.2 i ⟨t, ⟨hts, h0⟩, hft⟩
  refine Filter.inf_principal_eq_bot.2 ?_
  filter_upwards [(hdf i t hts).hasDerivAt.eventually_ne hne (c := r)] with u hu huZ
  exact hu (hcoord huZ.2)

/-- The image of a relatively open part of the open disc is open. -/
lemma isOpen_image_inter {O : Set ℂ} (hO : IsOpen O) :
    IsOpen (D.map '' (D.model ∩ ball 0 D.radius ∩ O)) := by
  have hc : ContinuousOn D.coord (D.openDisc D.radius) := by
    rintro _ ⟨w, hw, rfl⟩
    exact (D.mdifferentiableAt w (ball_subset le_rfl hw)).continuousAt.continuousWithinAt
  rw [inter_comm (D.model ∩ ball 0 D.radius) O,
    (D.leftInvOn.mono (ball_subset le_rfl)).image_inter', inter_comm]
  exact hc.isOpen_inter_preimage (D.isOpen_image _ le_rfl) hO

/-- A point of a closed disc inside the big one has the open big disc as a neighbourhood. -/
lemma openDisc_mem_nhds (hr : r < D.radius) {x : S.carrier}
    (hx : x ∈ D.map '' (D.model ∩ closedBall 0 r)) : D.openDisc D.radius ∈ 𝓝 x :=
  (D.isOpen_image _ le_rfl).mem_nhds
    (image_mono (inter_subset_inter_right _ (closedBall_subset_ball hr)) hx)

/-- The open disc between two radii is connected. -/
lemma isPreconnected_annulus (hr : r ∈ Ico 0 D.radius) :
    IsPreconnected (D.openDisc D.radius \ D.map '' (D.model ∩ closedBall 0 r)) := by
  set L := D.angleBound
  have hmem : ∀ u ∈ Ioo r D.radius ×ˢ Icc 0 L,
      (u.1 : ℂ) * exp (u.2 * I) ∈ D.model ∩ closedBall 0 D.radius := fun u hu =>
    sphere_subset hu.1.2.le (D.circle_mem (hr.1.trans hu.1.1.le) hu.2)
  have e : D.openDisc D.radius \ D.map '' (D.model ∩ closedBall 0 r) =
      (fun u : ℝ × ℝ => D.map ((u.1 : ℂ) * exp (u.2 * I))) '' (Ioo r D.radius ×ˢ Icc 0 L) := by
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨w, hw, rfl⟩, hn⟩
      have hrw : r < ‖w‖ := by
        by_contra! h
        exact hn (mem_image_of_mem _ ⟨hw.1, mem_closedBall_zero_iff.2 h⟩)
      obtain ⟨t, ht, e⟩ := D.exists_circle_eq
        (⟨hw.1, mem_sphere_zero_iff_norm.2 rfl⟩ : w ∈ D.model ∩ sphere 0 ‖w‖)
      exact ⟨(‖w‖, t), ⟨⟨hrw, mem_ball_zero_iff.1 hw.2⟩, ht⟩, congrArg D.map e⟩
    · rintro _ ⟨⟨ρ, t⟩, ⟨hρ, ht⟩, rfl⟩
      have h := D.circle_mem (hr.1.trans hρ.1.le) ht
      refine ⟨mem_image_of_mem _ ⟨h.1, mem_ball_zero_iff.2 ?_⟩, ?_⟩
      · rw [norm_circle (hr.1.trans hρ.1.le)]; exact hρ.2
      · rintro ⟨v, hv, hve⟩
        rw [D.leftInvOn.injOn (closedBall_subset hr.2.le hv) (hmem (ρ, t) ⟨hρ, ht⟩) hve] at hv
        have := mem_closedBall_zero_iff.1 hv.2
        rw [norm_circle (hr.1.trans hρ.1.le)] at this
        linarith [hρ.1]
  rw [e]
  exact (isPreconnected_Ioo.prod isPreconnected_Icc).image _
    (D.continuousOn_map.comp (by fun_prop) hmem)

/-- Near a point of a rim there are points outside the closed disc. -/
lemma mem_openDisc_of_isOpen {O : Set S.carrier} (hO : IsOpen O) (hr : r ∈ Ioo 0 D.radius)
    (hsub : O ⊆ D.map '' (D.model ∩ closedBall 0 r)) : O ⊆ D.openDisc r := by
  intro x hx
  rw [image_closedBall_eq] at hsub
  refine (hsub hx).resolve_right ?_
  rintro ⟨w, hw, rfl⟩
  have hn : ‖w‖ = r := mem_sphere_zero_iff_norm.1 hw.2
  set J := Icc 1 (D.radius / r)
  have hJ : ∀ s ∈ J, (s : ℂ) * w ∈ D.model ∩ closedBall 0 D.radius := fun s hs => by
    refine ⟨?_, mem_closedBall_zero_iff.2 ?_⟩
    · rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] at hw ⊢
      · trivial
      · show 0 ≤ ((s : ℂ) * w).im
        rw [im_ofReal_mul]
        exact mul_nonneg (zero_le_one.trans hs.1) hw.1
    · rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans hs.1), hn]
      exact (le_div_iff₀ hr.1).1 hs.2
  have h1 : (1 : ℝ) < D.radius / r := (one_lt_div hr.1).2 hr.2
  have hc : ContinuousOn (fun s : ℝ => D.map (s * w)) J :=
    D.continuousOn_map.comp (by fun_prop) hJ
  have hev : ∀ᶠ s : ℝ in 𝓝[J] 1, D.map ((s : ℂ) * w) ∈ O :=
    (hc 1 (left_mem_Icc.2 h1.le)).eventually (hO.eventually_mem (by simpa using hx))
  rw [eventually_iff, mem_nhdsWithin_iff] at hev
  obtain ⟨ε, hε, hεsub⟩ := hev
  set s := min (1 + ε / 2) (D.radius / r)
  have hs : 1 < s := lt_min (by linarith) h1
  have hsJ : s ∈ J := ⟨hs.le, min_le_right _ _⟩
  have hsO : D.map ((s : ℂ) * w) ∈ O := hεsub ⟨by
    rw [mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
    linarith [min_le_left (1 + ε / 2) (D.radius / r)], hsJ⟩
  have hcl := hsub hsO
  rw [← image_closedBall_eq] at hcl
  obtain ⟨v, hv, hve⟩ := hcl
  rw [D.leftInvOn.injOn (closedBall_subset hr.2.le hv) (hJ s hsJ) hve] at hv
  have := mem_closedBall_zero_iff.1 hv.2
  rw [norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (by linarith), hn] at this
  nlinarith [hr.1]

lemma center_mem_openDisc (hr : 0 < r) : p ∈ D.openDisc r :=
  ⟨0, ⟨D.zero_mem_model, mem_ball_self hr⟩, D.map_zero⟩

lemma isPreconnected_openDisc (hr : r ≤ D.radius) : IsPreconnected (D.openDisc r) := by
  refine IsPreconnected.image (Convex.isPreconnected ?_) _
    (D.continuousOn_map.mono (ball_subset hr))
  refine Convex.inter ?_ (convex_ball _ _)
  rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [convex_univ, convex_halfSpace_ge imCLM.toLinearMap.isLinear 0]

/-- An open disc has infinitely many points. -/
lemma infinite_openDisc (hr : r ∈ Ioc 0 D.radius) : (D.openDisc r).Infinite := by
  have hsub : (fun s : ℝ => (s : ℂ)) '' Ioo 0 r ⊆ D.model ∩ ball 0 r := by
    rintro _ ⟨s, hs, rfl⟩
    refine ⟨?_, mem_ball_zero_iff.2 ?_⟩
    · rcases D.cases with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
      · trivial
      · simp
    · rw [norm_real, Real.norm_eq_abs, abs_of_pos hs.1]; exact hs.2
  exact (((Ioo_infinite hr.1).image ofReal_injective.injOn).mono hsub).image
    (D.leftInvOn.injOn.mono (ball_subset hr.2))

end MarkedPointDisc

namespace MarkedSurface

/-- Finitely many coordinate discs whose open parts cover the surface, with two rims meeting in
finitely many points and no rim inside another closed disc. -/
structure DiscCover (S : MarkedSurface) where
  /-- The number of discs. -/
  num : ℕ
  /-- The centres. -/
  center : Fin num → S.carrier
  /-- The discs. -/
  disc : ∀ i, MarkedPointDisc (center i)
  /-- The radii. -/
  r : Fin num → ℝ
  pos : ∀ i, 0 < r i
  lt_radius : ∀ i, r i < (disc i).radius
  cover : ∀ x, ∃ i, x ∈ (disc i).openDisc (r i)
  finite_rim_inter : Pairwise fun i j => ((disc i).rim (r i) ∩ (disc j).rim (r j)).Finite
  not_rim_subset : Pairwise fun i j =>
    ¬ (disc i).rim (r i) ⊆ (disc j).map '' ((disc j).model ∩ closedBall 0 (r j))

/-- Radii with finite mutual intersections of the rims. -/
lemma exists_radii {n : ℕ} (c : Fin n → S.carrier) (D : ∀ i, MarkedPointDisc (c i)) :
    ∃ r : Fin n → ℝ, (∀ i, r i ∈ Ioo ((D i).radius / 2) (D i).radius) ∧
      Pairwise fun i j => ((D i).rim (r i) ∩ (D j).rim (r j)).Finite := by
  induction n with
  | zero => exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨r, hr, hf⟩ := ih (fun i => c i.castSucc) fun i => D i.castSucc
    have hr' : ∀ i, 0 < r i ∧ r i ≤ (D i.castSucc).radius := fun i =>
      ⟨by linarith [(hr i).1, (D i.castSucc).radius_pos], (hr i).2.le⟩
    obtain ⟨s, hs, hfin⟩ := (D (Fin.last n)).exists_radius
      (fun i => (D i.castSucc).arc (r i)) (fun _ => 0)
      (fun i => (D i.castSucc).angleBound)
      (fun i => (D i.castSucc).continuousOn_arc ⟨(hr' i).1.le, (hr' i).2⟩)
      (fun i t ht => ((D i.castSucc).contMDiffAt_arc ⟨(hr' i).1.le, (hr' i).2⟩ ht).mdifferentiableAt
        (by simp))
    refine ⟨Fin.snoc r s, Fin.lastCases (by simpa using hs) (fun i => by simpa using hr i), ?_⟩
    have key : ∀ i : Fin n, ((D i.castSucc).rim (r i) ∩ (D (Fin.last n)).rim s).Finite :=
        fun i => by
      refine ((hfin i).image ((D i.castSucc).arc (r i))).subset ?_
      rw [← (D i.castSucc).image_arc (hr' i).1]
      rintro _ ⟨⟨t, ht, rfl⟩, hx⟩
      exact mem_image_of_mem _ ⟨ht, hx⟩
    refine Fin.lastCases (Fin.lastCases (fun h => absurd rfl h) fun j _ => ?_) fun i =>
      Fin.lastCases (fun _ => ?_) fun j h => ?_
    · simpa [inter_comm] using key j
    · simpa using key i
    · simpa using hf (fun e => h (congrArg Fin.castSucc e))

/-- If a rim lies in another closed disc, so does its open disc, provided the two closed discs
together contain no component. -/
lemma openDisc_subset_of_rim_subset {x y : S.carrier} (D : MarkedPointDisc x)
    (E : MarkedPointDisc y)
    {r s : ℝ} (hr : r ∈ Ioo 0 D.radius) (hs : s ∈ Ioo 0 E.radius)
    (hsub : D.rim r ⊆ E.map '' (E.model ∩ closedBall 0 s))
    (hbig : ∀ z, ¬ connectedComponent z ⊆
      D.map '' (D.model ∩ closedBall 0 r) ∪ E.map '' (E.model ∩ closedBall 0 s)) :
    D.openDisc r ⊆ E.openDisc s := by
  refine E.mem_openDisc_of_isOpen (D.isOpen_image _ hr.2.le) hs ?_
  set K := E.map '' (E.model ∩ closedBall 0 s)
  set U := D.openDisc r \ K
  have hK : IsClosed K := MarkedPointDisc.isClosed_closedDisc hs.2.le
  have hUo : IsOpen U := (D.isOpen_image _ hr.2.le).sdiff hK
  have hclU : closure U ⊆ U ∪ K := fun z hz => by
    by_cases hzK : z ∈ K
    · exact .inr hzK
    have h1 : z ∈ D.map '' (D.model ∩ closedBall 0 r) :=
      closure_minimal (sdiff_subset.trans (by
        rw [MarkedPointDisc.image_closedBall_eq]; exact subset_union_left))
        (MarkedPointDisc.isClosed_closedDisc hr.2.le) hz
    rw [MarkedPointDisc.image_closedBall_eq] at h1
    exact .inl ⟨h1.resolve_right fun h => hzK (hsub h), hzK⟩
  have hA := E.isPreconnected_annulus ⟨hs.1.le, hs.2⟩
  have hUA : ∀ z ∈ K, ∀ᶠ u in 𝓝 z, u ∈ K ∨ u ∈ E.openDisc E.radius \ K := fun z hz => by
    filter_upwards [E.openDisc_mem_nhds hs.2 hz] with u hu
    exact (em (u ∈ K)).imp_right fun h => ⟨hu, h⟩
  intro z hz
  by_contra hzK
  by_cases hmeet : ((E.openDisc E.radius \ K) ∩ U).Nonempty
  · have hAU : E.openDisc E.radius \ K ⊆ U := hA.subset_left_of_subset_union hUo
      isClosed_closure.isOpen_compl (disjoint_compl_right.mono_left subset_closure) (fun u hu => by
        by_contra hn
        simp only [mem_union, mem_compl_iff, not_or, not_not] at hn
        exact (hclU hn.2).elim hn.1 hu.2) hmeet
    have hcl : IsClopen (U ∪ K) := by
      refine ⟨?_, isOpen_iff_mem_nhds.2 fun u hu => ?_⟩
      · rw [← closure_subset_iff_isClosed, closure_union, hK.closure_eq]
        exact union_subset hclU subset_union_right
      · rcases hu with hu | hu
        · exact mem_of_superset (hUo.mem_nhds hu) subset_union_left
        · filter_upwards [hUA u hu] with v hv
          exact hv.elim .inr fun h => .inl (hAU h)
    refine hbig z ((hcl.connectedComponent_subset (.inl ⟨hz, hzK⟩)).trans ?_)
    refine union_subset_union ?_ subset_rfl
    rw [MarkedPointDisc.image_closedBall_eq]
    exact sdiff_subset.trans subset_union_left
  · have hcl : IsClopen U := by
      refine ⟨?_, hUo⟩
      rw [← closure_subset_iff_isClosed]
      intro u hu
      refine (hclU hu).resolve_right fun huK => ?_
      obtain ⟨v, hv, hvU⟩ := mem_closure_iff_nhds.1 hu _ (hUA u huK)
      exact (hv : v ∈ K ∨ v ∈ _).elim hvU.2 fun h => hmeet ⟨v, h, hvU⟩
    refine hbig z ((hcl.connectedComponent_subset ⟨hz, hzK⟩).trans ?_)
    refine subset_union_of_subset_left (sdiff_subset.trans ?_) _
    rw [MarkedPointDisc.image_closedBall_eq]
    exact subset_union_left

/-- Finitely many points, three in each component. -/
lemma exists_three_in_components (S : MarkedSurface) :
    ∃ P : Finset S.carrier, ∀ z, ∃ Q : Finset S.carrier,
      Q ⊆ P ∧ Q.card = 3 ∧ (Q : Set S.carrier) ⊆ connectedComponent z := by
  classical
  have hd : ∀ x : S.carrier, ∃ N ∈ 𝓝 x, ∀ y ∈ N, y ∈ S.marked → y = x := fun x =>
    ⟨((S.marked.erase x : Finset S.carrier) : Set S.carrier)ᶜ,
      (S.marked.erase x).finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp), fun y hy hm => by
        simpa [hm] using hy⟩
  choose N hN hNm using hd
  choose D hD using fun x => MarkedPointDisc.exists_subset x (hN x) (hNm x)
  have hQ : ∀ x, ∃ Q : Finset S.carrier, ↑Q ⊆ (D x).openDisc (D x).radius ∧ Q.card = 3 := fun x =>
    ((D x).infinite_openDisc ⟨(D x).radius_pos, le_rfl⟩).exists_subset_card_eq 3
  choose Q hQs hQc using hQ
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover (fun x => (D x).openDisc (D x).radius)
    (fun x => (D x).isOpen_image _ le_rfl)
    fun x _ => mem_iUnion.2 ⟨x, (D x).center_mem_openDisc (D x).radius_pos⟩
  refine ⟨T.biUnion Q, fun z => ?_⟩
  obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hT (mem_univ z))
  exact ⟨Q x, Finset.subset_biUnion_of_mem Q hx, hQc x, (hQs x).trans
    (((D x).isPreconnected_openDisc le_rfl).subset_connectedComponent hz)⟩

/-- Every surface has a cover by discs in general position. -/
theorem nonempty_discCover (S : MarkedSurface) : Nonempty S.DiscCover := by
  classical
  obtain ⟨P, hP⟩ := exists_three_in_components S
  have hd : ∀ x : S.carrier, ∃ D : MarkedPointDisc x,
      ∀ u ∈ D.map '' (D.model ∩ closedBall 0 D.radius), u ∈ P → u = x := fun x => by
    set F := (S.marked ∪ P).erase x
    obtain ⟨D, hD⟩ := MarkedPointDisc.exists_subset x (N := (F : Set S.carrier)ᶜ)
      (F.finite_toSet.isClosed.isOpen_compl.mem_nhds (by simp [F]))
      fun u hu hm => by simpa [F, hm] using hu
    exact ⟨D, fun u hu huP => by simpa [F, huP] using hD hu⟩
  choose D hD using hd
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (D x).openDisc ((D x).radius / 2))
    (fun x => (D x).isOpen_image _ (by linarith [(D x).radius_pos]))
    fun x _ => mem_iUnion.2 ⟨x, (D x).center_mem_openDisc (by linarith [(D x).radius_pos])⟩
  set c : Fin T.card → S.carrier := fun i => (T.equivFin.symm i : S.carrier)
  obtain ⟨r, hr, hfin⟩ := exists_radii c fun i => D (c i)
  have hr0 : ∀ i, r i ∈ Ioo 0 (D (c i)).radius := fun i =>
    ⟨by linarith [(hr i).1, (D (c i)).radius_pos], (hr i).2⟩
  set covers : Finset (Fin T.card) → Prop := fun I =>
    ∀ z, ∃ i ∈ I, z ∈ (D (c i)).openDisc (r i)
  have huniv : covers Finset.univ := fun z => by
    obtain ⟨x, hx, hz⟩ := mem_iUnion₂.1 (hT (mem_univ z))
    refine ⟨T.equivFin ⟨x, hx⟩, Finset.mem_univ _, ?_⟩
    have e : c (T.equivFin ⟨x, hx⟩) = x := by simp [c]
    have := (hr (T.equivFin ⟨x, hx⟩)).1
    revert this
    generalize r (T.equivFin ⟨x, hx⟩) = s
    rw [e]
    exact fun hs => image_mono (inter_subset_inter_right _ (ball_subset_ball hs.le)) hz
  obtain ⟨I, hI, hmin⟩ := (Finset.univ.powerset.filter covers).exists_min_image Finset.card
    ⟨Finset.univ, by simp [huniv]⟩
  replace hI : covers I := (Finset.mem_filter.1 hI).2
  set e := I.equivFin.symm
  have hec : ∀ i ∈ I, ∃ k, (e k : Fin T.card) = i := fun i hi => ⟨I.equivFin ⟨i, hi⟩, by simp [e]⟩
  refine ⟨{
    num := I.card
    center := fun k => c (e k)
    disc := fun k => D (c (e k))
    r := fun k => r (e k)
    pos := fun k => (hr0 _).1
    lt_radius := fun k => (hr0 _).2
    cover := fun z => ?_
    finite_rim_inter := fun k l hkl => hfin fun h => hkl (e.injective (Subtype.ext h))
    not_rim_subset := fun k l hkl hsub => ?_ }⟩
  · obtain ⟨i, hi, hz⟩ := hI z
    obtain ⟨k, rfl⟩ := hec i hi
    exact ⟨k, hz⟩
  · have hsubset : (D (c (e k))).openDisc (r (e k)) ⊆ (D (c (e l))).openDisc (r (e l)) := by
      refine openDisc_subset_of_rim_subset _ _ (hr0 _) (hr0 _) hsub fun z hz => ?_
      obtain ⟨Q, hQP, hQ, hQz⟩ := hP z
      have hQ2 : Q ⊆ {c (e k), c (e l)} := fun u hu => by
        rcases hz (hQz hu) with h | h
        · simp [hD _ u (image_mono (MarkedPointDisc.closedBall_subset (hr0 _).2.le) h) (hQP hu)]
        · simp [hD _ u (image_mono (MarkedPointDisc.closedBall_subset (hr0 _).2.le) h) (hQP hu)]
      have := (Finset.card_le_card hQ2).trans Finset.card_le_two
      omega
    have hne : (e k : Fin T.card) ≠ e l := fun h => hkl (e.injective (Subtype.ext h))
    have hcov : covers (I.erase (e k)) := fun z => by
      obtain ⟨i, hi, hz⟩ := hI z
      rcases eq_or_ne i (e k) with rfl | h
      · exact ⟨e l, Finset.mem_erase.2 ⟨hne.symm, (e l).2⟩, hsubset hz⟩
      · exact ⟨i, Finset.mem_erase.2 ⟨h, hi⟩, hz⟩
    have h1 := hmin _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.subset_univ _), hcov⟩)
    have h2 := Finset.card_erase_lt_of_mem (e k).2
    omega

end MarkedSurface

end Canon
