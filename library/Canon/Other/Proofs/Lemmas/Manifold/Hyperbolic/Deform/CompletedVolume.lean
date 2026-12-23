import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.CuspTruncation.Core
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoreCoverExists
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.CoverGeometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.EndVolume
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Deform.HolonomyGroup
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.FundamentalDomain

/-!
# The volume of completed structures near the complete one

Let a family deform a complete structure of finite volume. Near the complete structure the
developing maps are uniformly close to the identity on compact sets, so a compact set of
representatives of orbits of almost full volume is developed, without overlaps, by the completed
structure, and an open set of representatives of little more volume still meets all its orbits but
those deep in the cusps and those of the axes. The developed cusps have small volume and the axes
are null, so the covolume of the completed structure tends to that of the complete one.

## Main results

* `Canon.DeformedEnd.IsDeformationFamily.eventually_measure_near`
-/

noncomputable section

open MeasureTheory Set Topology Metric Filter
open scoped MatrixGroups ENNReal

namespace Canon

open UpperHalfSpace3

namespace UpperHalfSpace3

/-- A vertical line is null. -/
theorem hyperbolicMeasure_base_eq_zero : hyperbolicMeasure {p | p.base = 0} = 0 := by
  refine measure_mono_null (fun p hp => ?_) (measure_iUnion_null fun n : ℕ =>
    show hyperbolicMeasure (cuspBox 0 0 0 0 (1 / ((n : ℝ) + 1))) = 0 by
      rw [hyperbolicMeasure_cuspBox (by positivity)]
      simp)
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt p.height_pos
  have hp' : p.base = 0 := hp
  exact mem_iUnion.2 ⟨n, by simp [hp'], by simp [hp'], hn.le⟩

/-- A local homeomorphism that moves the points of a closed ball little reaches its centre from
the ball. -/
theorem mem_image_ball_of_dist_lt {f : UpperHalfSpace3 → UpperHalfSpace3}
    (hf : IsLocalHomeomorph f) {x : UpperHalfSpace3} {r : ℝ} (hr : 0 < r)
    (h : ∀ q ∈ closedBall x r, dist (f q) q < r / 4) : x ∈ f '' ball x r := by
  have hclosed : IsClosed (f '' closedBall x r) :=
    ((isCompact_closedBall x r).image hf.continuous).isClosed
  have hcover : ball x (r / 2) ⊆ f '' ball x r ∪ (f '' closedBall x r)ᶜ := by
    intro z hz
    by_cases hz' : z ∈ f '' closedBall x r
    · obtain ⟨q, hq, rfl⟩ := hz'
      have h1 := h q hq
      have h2 := dist_triangle q (f q) x
      rw [dist_comm q (f q)] at h2
      exact .inl ⟨q, mem_ball.2 (by linarith [mem_ball.1 hz]), rfl⟩
    · exact .inr hz'
  have hconn : IsPreconnected (ball x (r / 2)) := isInducing_toEuclidean.isPreconnected_image.1
    (convex_toEuclidean_image_ball x (r / 2)).isPreconnected
  exact hconn.subset_left_of_subset_union (hf.isOpenMap _ isOpen_ball) hclosed.isOpen_compl
    (disjoint_compl_right.mono_left (image_mono ball_subset_closedBall)) hcover
    ⟨f x, mem_ball.2 ((h x (mem_closedBall_self hr.le)).trans (by linarith)), x,
      mem_ball_self hr, rfl⟩ (mem_ball_self (half_pos hr))

end UpperHalfSpace3

namespace DeformedEnd

variable {ι : Type*} {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {g : ι → SL(2, ℂ)} {h H : ι → ℝ} {m l : ι → Γ} {τ : ι → ℂ} {U : Set (ι → ℂ)}
  {F : (ι → ℂ) → HyperbolicDevelopingPair Γ} {k : (ι → ℂ) → ι → SL(2, ℂ)}
  {T : (ι → ℂ) → ι → ℂ}

namespace IsDeformationFamily

/-- Near zero the developing maps move the points of a compact set little. -/
theorem eventually_dist_developingMap_lt (hF : IsDeformationFamily g τ H U F k T)
    {K : Set UpperHalfSpace3} (hK : IsCompact K) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ u in 𝓝 (0 : ι → ℂ), ∀ p ∈ K, dist ((F u).developingMap p) p < δ := by
  refine hK.eventually_forall_of_forall_eventually fun p _ => ?_
  have hc := hF.continuousOn.continuousAt
    (prod_mem_nhds (hF.isOpen.mem_nhds hF.zero_mem) (univ_mem (f := 𝓝 p)))
  have h2 : ContinuousAt (fun x : (ι → ℂ) × UpperHalfSpace3 =>
      dist ((F x.1).developingMap x.2) x.2) (0, p) :=
    hc.dist continuousAt_snd
  exact h2.tendsto.eventually_lt_const (by simpa [hF.developingMap_zero] using hδ)

variable [Finite ι] (hF : IsDeformationFamily g τ H U F k T) (hD : IsCuspData Γ g h m l τ)
  {s : Set UpperHalfSpace3} (hs : IsFundamentalDomain Γ s hyperbolicMeasure)
  (hsf : hyperbolicMeasure s ≠ ⊤) {c : ℝ≥0∞}

include hF hD hs hsf

/-- Completions near zero have covolume above any bound below that of the complete structure. -/
theorem eventually_lt_measure (hc : c < hyperbolicMeasure s) :
    ∀ᶠ u in 𝓝 (0 : ι → ℂ), IsDevelopedEnds g τ H (F u) (k u) (T u) u →
      ∀ s', IsFundamentalDomain (F u).holonomy.range s' hyperbolicMeasure →
        c < hyperbolicMeasure s' := by
  have hΓ := (F 0).isUniformizingGroup
  have := hΓ.countable
  have := hΓ.properlyDiscontinuous
  have : ContinuousConstSMul Γ UpperHalfSpace3 := ⟨fun γ => γ.1.continuous⟩
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  obtain ⟨s₀, hsm, hs₀⟩ := hΓ.exists_measurableSet_existsUnique
  rw [hΓ.measure_eq hs (.mk' hsm.nullMeasurableSet hs₀)] at hc hsf
  obtain ⟨C, hCs, hC, hcC⟩ := hsm.exists_lt_isCompact_of_ne_top hsf hc
  set π : UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 := Quotient.mk''
  have hπ : ∀ {p q}, π p = π q ↔ ∃ γ : Γ, γ • q = p := fun {p q} => Quotient.eq''
  have hinj : InjOn π C := fun p hp q hq e => by
    obtain ⟨γ, hγ⟩ := hπ.1 e
    have h1 : γ = 1 :=
      (hs₀ q).unique (show γ • q ∈ s₀ by rw [hγ]; exact hCs hp) (by rw [one_smul]; exact hCs hq)
    rw [← hγ, h1, one_smul]
  have : T2Space (MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
    t2Space_of_properlyDiscontinuousSMul_of_t2Space
  obtain ⟨O, hO, hOinj⟩ := hinj.exists_mem_nhdsSet hC
    (fun p _ => continuous_quotient_mk'.continuousAt) fun x _ => by
      obtain ⟨V, hV, hxV, hsep⟩ := hΓ.exists_nhds_disjoint_smul x
      refine ⟨V, hV.mem_nhds hxV, fun p hp q hq e => ?_⟩
      obtain ⟨γ, hγ⟩ := hπ.1 e
      rw [← hγ, hsep γ q hq (by rw [hγ]; exact hp), one_smul]
  obtain ⟨V, hVo, hCV, hVO⟩ := mem_nhdsSet_iff_exists.1 hO
  obtain ⟨r, hr, hrV⟩ := hC.exists_cthickening_subset_open hVo hCV
  filter_upwards [hF.eventually_dist_developingMap_lt (hC.cthickening (r := r))
    (by linarith : 0 < r / 4)] with u hu hE s' hs'
  have : Countable (F u).holonomy.range := (hE.isUniformizingGroup_range hD).countable
  have hreach : ∀ x ∈ C, ∃ p ∈ O, (F u).developingMap p = x := fun x hx => by
    obtain ⟨p, hp, hpx⟩ := mem_image_ball_of_dist_lt (F u).isLocalHomeomorph hr
      fun q hq => hu q (mem_cthickening_of_dist_le q x r C hx (mem_closedBall.1 hq))
    exact ⟨p, hVO (hrV (mem_cthickening_of_dist_le p x r C hx (mem_ball.1 hp).le)), hpx⟩
  have hfree : ∀ e : (F u).holonomy.range, ∀ x ∈ C, e • x ∈ C → e = 1 := by
    rintro ⟨_, δ, rfl⟩ x hx hex
    obtain ⟨p, hp, rfl⟩ := hreach x hx
    obtain ⟨q, hq, hqe⟩ := hreach _ hex
    obtain ⟨δ', hδ'⟩ := hE.exists_smul_eq_of_holonomy_developingMap hD
      (p := q) (q := p) (δ := δ) hqe.symm
    rw [hOinj hq hp (hπ.2 ⟨δ', hδ'⟩)] at hqe
    exact Subtype.ext (hE.holonomy_eq_one_of_apply_eq hD hqe.symm)
  refine hcC.trans_le (hs'.measure_le_of_pairwise_disjoint hC.measurableSet.nullMeasurableSet
    fun e e' hne => ?_)
  refine Disjoint.aedisjoint (disjoint_left.2 fun z hz hz' => hne ?_)
  obtain ⟨x, hx, rfl⟩ := hz.1
  obtain ⟨y, hy, hyx⟩ := hz'.1
  exact (inv_mul_eq_one.1 (hfree (e'⁻¹ * e) x hx (by
    rw [mul_smul, show e • x = e' • y from hyx.symm, inv_smul_smul]
    exact hy))).symm

omit hsf in
/-- Completions near zero have covolume below any bound above that of the complete structure. -/
theorem eventually_measure_lt (hc : hyperbolicMeasure s < c) :
    ∀ᶠ u in 𝓝 (0 : ι → ℂ), IsDevelopedEnds g τ H (F u) (k u) (T u) u →
      ∀ s', IsFundamentalDomain (F u).holonomy.range s' hyperbolicMeasure →
        hyperbolicMeasure s' < c := by
  have := Fintype.ofFinite ι
  have hΓ := (F 0).isUniformizingGroup
  have := hΓ.countable
  have : IsFiniteMeasureOnCompacts hyperbolicMeasure :=
    ⟨fun K hK => (hyperbolicMeasure_ne_top_of_isCompact hK).lt_top⟩
  obtain ⟨s₀, hsm, hs₀⟩ := hΓ.exists_measurableSet_existsUnique
  rw [hΓ.measure_eq hs (.mk' hsm.nullMeasurableSet hs₀)] at hc
  obtain ⟨O, hsO, hO, hOc⟩ := s₀.exists_isOpen_lt_of_lt c hc
  -- the height above which the developed cusps are small
  set R : ι → ℝ := fun i => 1 + ‖τ i‖
  set C : ℝ≥0∞ :=
    ∑ i, ENNReal.ofReal 2 * (ENNReal.ofReal (2 * R i) * ENNReal.ofReal (2 * R i))
  have hCt : C ≠ ⊤ := ENNReal.sum_ne_top.2 fun i _ => by finiteness
  have hlim : Tendsto (fun t : ℝ => ENNReal.ofReal (2 * t ^ 2)⁻¹ * C) atTop (𝓝 0) := by
    have h1 : Tendsto (fun t : ℝ => (2 * t ^ 2)⁻¹) atTop (𝓝 0) :=
      ((tendsto_pow_atTop two_ne_zero).const_mul_atTop two_pos).inv_tendsto_atTop
    simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal h1) (.inr hCt)
  obtain ⟨t, htC, ht0, htH⟩ := ((hlim.eventually_lt_const (tsub_pos_iff_lt.2 hOc)).and
    ((eventually_gt_atTop (0 : ℝ)).and
      (eventually_all.2 fun i => eventually_ge_atTop (H i)))).exists
  -- a compact set in `O` that meets the orbits not high in a cusp
  obtain ⟨K, hK, hKcov⟩ := IsDevelopedEnds.exists_isCompact_cover hD (H := fun _ => t)
  have hex : ∀ x : UpperHalfSpace3, ∃ γ : Γ, ∃ r > 0, closedBall (γ • x) r ⊆ O := fun x => by
    obtain ⟨γ, hγ, -⟩ := hs₀ x
    obtain ⟨r, hr, hsub⟩ := nhds_basis_closedBall.mem_iff.1 (hO.mem_nhds (hsO hγ))
    exact ⟨γ, r, hr, hsub⟩
  choose γ r hr hrO using hex
  obtain ⟨S, -, hKS⟩ := hK.elim_nhds_subcover (fun x => (γ x • ·) ⁻¹' ball (γ x • x) (r x))
    fun x _ => (γ x).1.continuous.continuousAt.preimage_mem_nhds (ball_mem_nhds _ (hr x))
  have hK₁ : IsCompact (⋃ x ∈ S, closedBall (γ x • x) (r x)) :=
    S.isCompact_biUnion fun x _ => isCompact_closedBall _ _
  obtain ⟨δ, hδ, hδO⟩ := hK₁.exists_cthickening_subset_open hO (iUnion₂_subset fun x _ => hrO x)
  have hmod : ∀ i, ∀ᶠ u in 𝓝 (0 : ι → ℂ), |(T u i).im / (τ i).im| < 2 := fun i => by
    have hT : ContinuousAt T 0 := hF.continuousOn_modulus.continuousAt
      (hF.isOpen.mem_nhds hF.zero_mem)
    refine ((((Complex.continuous_im.comp (continuous_apply i)).continuousAt.comp hT).div_const
      _).abs).tendsto.eventually_lt_const ?_
    simp [hF.modulus_zero, hD.tau_im_ne_zero i]
  filter_upwards [hF.eventually_dist_developingMap_lt hK₁ hδ, eventually_all.2 hmod]
    with u hu huT hE s' hs'
  set B : ι → Set UpperHalfSpace3 := fun i =>
    toIsometryEquiv (k u i) '' (endModel (τ i) (T u i) (u i) ''
      cuspBox (-R i) (R i) (-R i) (R i) t)
  set N : Set UpperHalfSpace3 := ⋃ (d : Γ) (i : ι),
    (F u).holonomy d '' (toIsometryEquiv (k u i * translationMatrix (-(u i)⁻¹)) ''
      {p | p.base = 0})
  have himage : ∀ (e : UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) (A : Set UpperHalfSpace3),
      hyperbolicMeasure (e '' A) = hyperbolicMeasure A := fun e A => by
    rw [← (measurePreserving_isometryEquiv e).measure_preimage_emb
      e.toHomeomorph.isClosedEmbedding.measurableEmbedding, e.injective.preimage_image]
  have hN : hyperbolicMeasure N = 0 := measure_iUnion_null fun d => measure_iUnion_null fun i => by
    rw [himage, himage, hyperbolicMeasure_base_eq_zero]
  refine lt_of_le_of_lt ((hE.isUniformizingGroup_range hD).measure_le hs'
    (A := (O ∪ ⋃ i, B i) ∪ N) fun z => ?_) ?_
  · by_cases hz : z ∈ range (F u).developingMap
    · obtain ⟨p, rfl⟩ := hz
      suffices ∃ d : Γ, (F u).developingMap (d • p) ∈ O ∪ ⋃ i, B i by
        obtain ⟨d, hd⟩ := this
        exact ⟨⟨_, d, rfl⟩, .inl (show (F u).holonomy d _ ∈ _ from (F u).map_smul d p ▸ hd)⟩
      obtain ⟨d, hd | ⟨i, hi⟩⟩ := hKcov p
      · obtain ⟨x, hxS, hx⟩ := mem_iUnion₂.1 (hKS hd)
        refine ⟨γ x * d, .inl ?_⟩
        have hmem : γ x • d • p ∈ ⋃ x ∈ S, closedBall (γ x • x) (r x) :=
          mem_iUnion₂.2 ⟨x, hxS, ball_subset_closedBall hx⟩
        rw [mul_smul]
        exact hδO (mem_cthickening_of_dist_le _ _ δ _ hmem (hu _ hmem).le)
      · set t' := ((g i)⁻¹ • d • p).height
        have htt' : t < t' := by
          have := le_max_right (h i) t
          change 2 * max (h i) t < t' at hi
          linarith
        obtain ⟨a, b, ⟨x, y⟩, ⟨hx, hy⟩, hxy⟩ :=
          hD.exists_lattice_smul_mem i (ht0.trans htt') (p := d • p) rfl
        refine ⟨m i ^ a * l i ^ b * d, .inr (mem_iUnion.2 ⟨i, ?_⟩)⟩
        simp only at hxy
        rw [mul_smul, ← hxy, hE.developingMap_eq i
          ⟨(x : ℂ) + y * τ i, t', ht0.trans htt'⟩ ((htH i).trans_lt htt')]
        refine ⟨_, ⟨_, ?_, rfl⟩, rfl⟩
        have hτ := abs_le.1 (Complex.abs_re_le_norm (τ i))
        have hτ' := abs_le.1 (Complex.abs_im_le_norm (τ i))
        simp [cuspBox, htt'.le, R]
        obtain ⟨hx0, hx1⟩ := hx
        obtain ⟨hy0, hy1⟩ := hy
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;>
          nlinarith [mul_le_mul_of_nonneg_left hτ.2 hy0, mul_le_mul_of_nonneg_left hτ.1 hy0,
            mul_le_mul_of_nonneg_left hτ'.2 hy0, mul_le_mul_of_nonneg_left hτ'.1 hy0,
            mul_le_mul_of_nonneg_right hy1 (norm_nonneg (τ i))]
    · obtain ⟨d, i, x, -, rfl⟩ := (hE.notMem_range_developingMap_iff hD).1 hz
      exact ⟨1, .inr (by
        rw [one_smul]
        exact mem_iUnion₂.2 ⟨d, i, _, ⟨_, rfl, rfl⟩, rfl⟩)⟩
  · have hB : hyperbolicMeasure (⋃ i, B i) ≤ ENNReal.ofReal (2 * t ^ 2)⁻¹ * C := by
      refine (measure_iUnion_le _).trans ?_
      rw [tsum_fintype, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [himage]
      refine (hyperbolicMeasure_image_endModel_cuspBox_le (hD.tau_im_ne_zero i)
        (hE.modulus_im_ne_zero i) (u i) _ _ _ _ ht0).trans ?_
      rw [sub_neg_eq_add, ← two_mul, mul_left_comm]
      gcongr
      exact (huT i).le
    calc hyperbolicMeasure ((O ∪ ⋃ i, B i) ∪ N)
        ≤ hyperbolicMeasure O + ENNReal.ofReal (2 * t ^ 2)⁻¹ * C := by
          refine (measure_union_le _ _).trans ?_
          rw [hN, add_zero]
          exact (measure_union_le _ _).trans (add_le_add_right hB _)
      _ < c := lt_tsub_iff_left.1 htC

/-- **The covolume of completed structures near the complete one is near its covolume.** -/
theorem eventually_measure_near {η : ℝ} (hη : 0 < η) :
    ∀ᶠ u in 𝓝 (0 : ι → ℂ), IsDevelopedEnds g τ H (F u) (k u) (T u) u →
      ∀ s', IsFundamentalDomain (F u).holonomy.range s' hyperbolicMeasure →
        hyperbolicMeasure s' ≠ ⊤ ∧
          |(hyperbolicMeasure s').toReal - (hyperbolicMeasure s).toReal| < η := by
  set v := hyperbolicMeasure s
  have hv : v = ENNReal.ofReal v.toReal := (ENNReal.ofReal_toReal hsf).symm
  have hv0 : 0 ≤ v.toReal := ENNReal.toReal_nonneg
  have h1 : v < ENNReal.ofReal (v.toReal + η) := by
    conv_lhs => rw [hv]
    exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
  have hlow : ∀ᶠ u in 𝓝 (0 : ι → ℂ), IsDevelopedEnds g τ H (F u) (k u) (T u) u →
      ∀ s', IsFundamentalDomain (F u).holonomy.range s' hyperbolicMeasure →
        hyperbolicMeasure s' ≠ ⊤ → v.toReal - η < (hyperbolicMeasure s').toReal := by
    by_cases hpos : v.toReal - η < 0
    · exact .of_forall fun u _ s' _ _ => hpos.trans_le ENNReal.toReal_nonneg
    · have h2 : ENNReal.ofReal (v.toReal - η) < v := by
        conv_rhs => rw [hv]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 (by linarith)
      filter_upwards [eventually_lt_measure hF hD hs hsf h2] with u hu hE s' hs' hfin
      exact (ENNReal.ofReal_lt_iff_lt_toReal (by linarith) hfin).1 (hu hE s' hs')
  filter_upwards [hlow, eventually_measure_lt hF hD hs h1] with u hu₁ hu₂ hE s' hs'
  have h3 := hu₂ hE s' hs'
  have h4 := ENNReal.toReal_lt_of_lt_ofReal h3
  exact ⟨h3.ne_top, abs_lt.2 ⟨by linarith [hu₁ hE s' hs' h3.ne_top], by linarith⟩⟩

end IsDeformationFamily

end DeformedEnd

end Canon

end
