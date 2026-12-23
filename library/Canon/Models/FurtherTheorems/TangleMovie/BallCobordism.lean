/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Models.FurtherTheorems.TangleMovie.BallCharts
import Canon.Models.FurtherTheorems.TangleMovie.BallOrientation

/-!
# Tangle cobordisms of a box as tangle cobordisms in the ball

A diffeomorphism of the box into the ball takes the surface of a tangle cobordism to the surface of
a tangle cobordism of class `C¹` in the ball, between the images of the tangles.

## Main definitions

* `FurtherTheorems.TangleMovieBall.ballCobordism`: the cobordism in the ball.
-/

open Set Filter Topology KhovanovRozansky KhovanovRozansky.IsotopyCalculus FurtherTheorems.TangleMovie
  Knot
open FurtherTheorems.TangleCobordism (EndsAgree)
open scoped ContDiff

namespace FurtherTheorems.TangleMovieBall

/-! ### Images of parametrized surfaces -/

section Image

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {Ψ : E ≃ₜ E'} {M C : Set E} {c : E → (E →L[ℝ] ℝ) × (E →L[ℝ] ℝ)}
  {V : Set (ℝ × ℝ)} {φ : ℝ × ℝ → E}

variable (Ψ c) in
/-- The image of a field of pairs of forms under a diffeomorphism. -/
noncomputable def pushCoframe (v : E') : (E' →L[ℝ] ℝ) × (E' →L[ℝ] ℝ) :=
  ((c (Ψ.symm v)).1.comp (fderiv ℝ Ψ.symm v), (c (Ψ.symm v)).2.comp (fderiv ℝ Ψ.symm v))

theorem wedge_pushCoframe (h : ContDiff ℝ ∞ Ψ) (h' : ContDiff ℝ ∞ Ψ.symm) (p u v : E) :
    wedge (pushCoframe Ψ c (Ψ p)) (fderiv ℝ Ψ p u) (fderiv ℝ Ψ p v) = wedge (c p) u v := by
  simp only [wedge, pushCoframe, ContinuousLinearMap.comp_apply, fderiv_symm_apply h h',
    Ψ.symm_apply_apply]

theorem isPositiveChart_image (h : ContDiff ℝ ∞ Ψ) (h' : ContDiff ℝ ∞ Ψ.symm)
    (hφ : IsPositiveChart M c V φ) :
    IsPositiveChart (Ψ '' M) (pushCoframe Ψ c) V (Ψ ∘ φ) :=
  hφ.comp_homeomorph Ψ h fun q hq => by
    rw [wedge_pushCoframe h h']
    exact hφ.wedge_pos hq

theorem exists_chart_image (h : ContDiff ℝ ∞ Ψ) (h' : ContDiff ℝ ∞ Ψ.symm)
    (hM : ∀ p ∈ M, ∃ V φ, IsPositiveChart M c V φ ∧ p ∈ φ '' V) :
    ∀ p ∈ Ψ '' M, ∃ V φ, IsPositiveChart (Ψ '' M) (pushCoframe Ψ c) V φ ∧ p ∈ φ '' V := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨V, φ, hφ, q, hq, rfl⟩ := hM p hp
  exact ⟨V, Ψ ∘ φ, isPositiveChart_image h h' hφ, q, hq, rfl⟩

theorem exists_tangents_image (h : ContDiff ℝ ∞ Ψ) (h' : ContDiff ℝ ∞ Ψ.symm)
    (hC : ∀ p ∈ C, ∃ u ∈ tangentConeAt ℝ C p, ∃ v ∈ tangentConeAt ℝ C p,
      LinearIndependent ℝ ![u, v]) :
    ∀ p ∈ Ψ '' C, ∃ u ∈ tangentConeAt ℝ (Ψ '' C) p, ∃ v ∈ tangentConeAt ℝ (Ψ '' C) p,
      LinearIndependent ℝ ![u, v] := by
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨u, hu, v, hv, huv⟩ := hC p hp
  have hd :=
    ((h.differentiable (by simp) p).hasFDerivAt.hasFDerivWithinAt (s := C)).mapsTo_tangent_cone
  refine ⟨_, hd hu, _, hd hv, ?_⟩
  rw [LinearIndependent.pair_iff] at huv ⊢
  intro x y hxy
  refine huv x y ?_
  have h1 := fderiv_symm_apply h h' p (x • u + y • v)
  rw [map_add, map_smul, map_smul, hxy, map_zero] at h1
  exact h1.symm

end Image

/-! ### The orientation at a level -/

/-- A tangent vector of the part of a curve in front of one of its points that is a multiple of the
velocity is a positive multiple. -/
theorem nonneg_of_mem_posTangentConeAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} {s b r : ℝ} (hγ : Continuous γ) (hd : deriv γ s ≠ 0)
    (hne : ∀ s' ∈ Ioc s b, γ s' ≠ γ s)
    (hw : r • deriv γ s ∈ posTangentConeAt (γ '' Icc s b) (γ s)) : 0 ≤ r := by
  obtain ⟨f, -, hf⟩ := exists_dual_vector ℝ (deriv γ s) (norm_ne_zero_iff.2 hd)
  have hf0 : 0 < f (deriv γ s) := by
    rw [hf]
    exact norm_pos_iff.2 hd
  have h1 : HasDerivAt (fun s => f (γ s)) (f (deriv γ s)) s :=
    f.hasFDerivAt.comp_hasDerivAt s (differentiableAt_of_deriv_ne_zero hd).hasDerivAt
  obtain ⟨ε, hε, h2⟩ : ∃ ε > 0, ∀ s' ∈ Ioo s (s + ε), f (γ s) < f (γ s') := by
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 (eventually_nhdsWithin_iff.1
      ((hasDerivAt_iff_tendsto_slope.1 h1).eventually (lt_mem_nhds hf0)))
    refine ⟨ε, hε, fun s' hs' => ?_⟩
    have h4 := h3 (y := s') (by
      rw [Real.dist_eq, abs_lt]
      constructor <;> linarith [hs'.1, hs'.2]) hs'.1.ne'
    rw [slope_def_field, div_pos_iff_of_pos_right (sub_pos.2 hs'.1)] at h4
    exact sub_pos.1 h4
  have h3 : IsLocalMinOn f (γ '' Icc s b) (γ s) := by
    have h4 : γ s ∉ γ '' Icc (s + ε) b := by
      rintro ⟨s', hs', h5⟩
      exact hne s' ⟨by linarith [hs'.1], hs'.2⟩ h5
    have h5 : (γ '' Icc (s + ε) b)ᶜ ∈ 𝓝 (γ s) :=
      (isCompact_Icc.image hγ).isClosed.isOpen_compl.mem_nhds h4
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds h5] with y hy hy'
    obtain ⟨s', hs', rfl⟩ := hy
    rcases hs'.1.eq_or_lt with rfl | h6
    · exact le_rfl
    · exact (h2 s' ⟨h6, not_le.1 fun h7 => hy' ⟨s', ⟨h7, hs'.2⟩, rfl⟩⟩).le
  have h4 := h3.hasFDerivWithinAt_nonneg f.hasFDerivAt.hasFDerivWithinAt hw
  rw [map_smul, smul_eq_mul] at h4
  exact nonneg_of_mul_nonneg_left h4 hf0

/-- Where a surface is a product of a curve and times near the time `t`, its orientation by the
direction of the curve followed by that of the time is that of any tangent vector of the part of the
curve in front of a point, followed by the direction of the time. -/
theorem exists_tangentBivector_level {M : Set (((ℝ × ℝ) × ℝ) × ℝ)}
    {c : ((ℝ × ℝ) × ℝ) × ℝ → ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ) × ((((ℝ × ℝ) × ℝ) × ℝ) →L[ℝ] ℝ)}
    (hM : ∀ p ∈ M, ∃ V φ, IsPositiveChart M c V φ ∧ p ∈ φ '' V) {γ : ℝ → (ℝ × ℝ) × ℝ} {s b t : ℝ}
    (hγ : Continuous γ) (hd : deriv γ s ≠ 0) (hs : ∀ s, (γ s, t) ∈ M)
    (ht : ∀ᶠ τ in 𝓝 t, (γ s, τ) ∈ M) (hpos : 0 < wedge (c (γ s, t)) (deriv γ s, 0) (0, 1))
    (hne : ∀ s' ∈ Ioc s b, γ s' ≠ γ s) {w : (ℝ × ℝ) × ℝ}
    (hw : w ∈ posTangentConeAt (γ '' Icc s b) (γ s)) (hw0 : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ tangentBivector M c (γ s, t) = r • bivector (w, 0) (0, 1) := by
  obtain ⟨V, φ, hφ, q, hq, hqs⟩ := hM _ (hs s)
  have h1 : HasDerivAt (fun s => (γ s, t)) (deriv γ s, (0 : ℝ)) s :=
    (differentiableAt_of_deriv_ne_zero hd).hasDerivAt.prodMk (hasDerivAt_const s t)
  have h2 : HasDerivAt (fun τ => (γ s, τ)) ((0 : (ℝ × ℝ) × ℝ), (1 : ℝ)) t :=
    (hasDerivAt_const t (γ s)).prodMk (hasDerivAt_id t)
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1 ht
  have hu : (deriv γ s, (0 : ℝ)) ∈ tangentConeAt ℝ M (γ s, t) := by
    have h3 := mem_tangentConeAt_of_curve (J := univ) h1 ((accPt_Icc (lt_add_one s)
      (left_mem_Icc.2 (lt_add_one s).le)).mono (principal_mono.2 (subset_univ _))) fun s _ => hs s
    exact h3
  have hv : ((0 : (ℝ × ℝ) × ℝ), (1 : ℝ)) ∈ tangentConeAt ℝ M (γ s, t) :=
    mem_tangentConeAt_of_curve (J := Icc t (t + ε / 2)) h2 (accPt_Icc (by linarith)
      (left_mem_Icc.2 (by linarith))) fun τ hτ => hε' (by
        rw [Real.dist_eq, abs_lt]
        constructor <;> linarith [hτ.1, hτ.2])
  have hw1 : (w, (0 : ℝ)) ∈ tangentConeAt ℝ M (γ s, t) := by
    have h3 : HasFDerivAt (fun v : (ℝ × ℝ) × ℝ => (v, t))
        ((ContinuousLinearMap.id ℝ ((ℝ × ℝ) × ℝ)).prod 0) (γ s) :=
      (hasFDerivAt_id (γ s)).prodMk (hasFDerivAt_const t (γ s))
    refine tangentConeAt_mono ?_ (h3.hasFDerivWithinAt.mapsTo_tangent_cone
      (tangentConeAt_mono_field hw))
    rintro _ ⟨_, ⟨s', -, rfl⟩, rfl⟩
    exact hs s'
  have huv : LinearIndependent ℝ ![(deriv γ s, (0 : ℝ)), ((0 : (ℝ × ℝ) × ℝ), (1 : ℝ))] := by
    rw [LinearIndependent.pair_iff]
    intro x y hxy
    obtain ⟨h5, h6⟩ := Prod.ext_iff.1 hxy
    exact ⟨(smul_eq_zero.1 (by simpa using h5)).resolve_right hd, by simpa using h6⟩
  rw [← hqs] at hu hv hw1 hpos ⊢
  obtain ⟨x, y, hxy⟩ := exists_eq_smul_add_smul hφ hq hu hv huv hw1
  obtain ⟨r, hr, hr'⟩ := exists_tangentBivector_eq hφ hq hu hv hpos
  have hx : x • deriv γ s = w := by simpa using (Prod.ext_iff.1 hxy).1
  have hx0 : 0 < x := by
    refine (nonneg_of_mem_posTangentConeAt hγ hd hne (hx ▸ hw)).lt_of_ne' ?_
    rintro rfl
    exact hw0 (by rw [← hx, zero_smul])
  refine ⟨r / x, div_pos hr hx0, ?_⟩
  have h3 := bivector_comb (deriv γ s, (0 : ℝ)) ((0 : (ℝ × ℝ) × ℝ), (1 : ℝ)) x 0 0 1
  have h4 : x • (deriv γ s, (0 : ℝ)) = (w, (0 : ℝ)) := by
    rw [Prod.smul_mk, hx, smul_zero]
  rw [h4, zero_smul, zero_smul, add_zero, zero_add, one_smul, mul_one, zero_mul, sub_zero] at h3
  rw [hr', h3, smul_smul, div_mul_cancel₀ _ hx0.ne']

/-! ### The cobordism in the ball -/

variable {k l k' l' : ℕ} {T₀ : TangleB k l} {T : TangleB k' l'} {a b : Fin k' ≃ Fin k}

/-- The part of the image of a tangle in front of a point is a piece of a curve. -/
theorem exists_image_forwardArc (hT : HasStraightEnds T) (he : EndsAgree T₀ T a b)
    (hw : T.width = T₀.width) (x : (ballTangle hT he hw).N.space) : ∃ i s b',
      (ballTangle hT he hw).emb x = ballMap T₀ (T.curve i s) ∧
      (ballTangle hT he hw).emb '' (ballTangle hT he hw).N.forwardArc x =
        (fun s => ballMap T₀ (T.curve i s)) '' Icc s b' ∧
      deriv (T.curve i) s ≠ 0 ∧
      ∀ s' ∈ Ioc s b', ballMap T₀ (T.curve i s') ≠ ballMap T₀ (T.curve i s) := by
  rcases x with ⟨t, u⟩ | ⟨j, θ⟩
  · refine ⟨.inl (a.symm (tailEquiv t)), u, 1, rfl, ?_, T.arc_deriv_ne_zero _ u u.2,
      fun s' hs' h => ?_⟩
    · ext v
      constructor
      · rintro ⟨_, ⟨u', hu, rfl⟩, rfl⟩
        exact ⟨u', ⟨hu, u'.2.2⟩, rfl⟩
      · rintro ⟨s', hs', rfl⟩
        exact ⟨.inl ⟨t, ⟨s', u.2.1.trans hs'.1, hs'.2⟩⟩, ⟨_, hs'.1, rfl⟩, rfl⟩
    · exact hs'.1.ne' (T.arc_injective _ _ s' ⟨u.2.1.trans hs'.1.le, hs'.2⟩ u u.2
        ((ballMap T₀).injective h)).2
  · induction θ using QuotientAddGroup.induction_on with | _ s
    refine ⟨.inr j, s, s + 1 / 2, rfl, ?_, T.circle_deriv_ne_zero j s, fun s' hs' h => ?_⟩
    · ext v
      constructor
      · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
        exact ⟨s + r, ⟨by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩
      · rintro ⟨s', hs', rfl⟩
        refine ⟨.inr ⟨j, s + (s' - s : ℝ)⟩,
          ⟨s' - s, ⟨by linarith [hs'.1], by linarith [hs'.2]⟩, rfl⟩, ?_⟩
        show ballMap T₀ (T.circle j (s + (s' - s))) = ballMap T₀ (T.circle j s')
        rw [add_sub_cancel]
    · obtain ⟨-, n, hn⟩ := T.circle_eq_imp ((ballMap T₀).injective h)
      have h1 : (0 : ℝ) < n := by linarith [hs'.1]
      have h2 : (n : ℝ) < 1 := by linarith [hs'.2]
      norm_cast at h1 h2
      omega

variable (T₀) in
/-- The diffeomorphism of space, at all times. -/
noncomputable def timeMap : (ℝ × ℝ × ℝ) × ℝ ≃ₜ ((ℝ × ℝ) × ℝ) × ℝ :=
  (ballMap T₀).prodCongr (Homeomorph.refl ℝ)

theorem contDiff_timeMap : ContDiff ℝ ∞ (timeMap T₀) :=
  (contDiff_toBall.comp contDiff_fst).prodMk contDiff_snd

theorem contDiff_timeMap_symm : ContDiff ℝ ∞ (timeMap T₀).symm :=
  (contDiff_toBall_symm.comp contDiff_fst).prodMk contDiff_snd

theorem fderiv_timeMap (p : (ℝ × ℝ × ℝ) × ℝ) (u : ℝ × ℝ × ℝ) (τ : ℝ) :
    fderiv ℝ (timeMap T₀) p (u, τ) = (fderiv ℝ (ballMap T₀) p.1 u, τ) := by
  have h1 : HasFDerivAt (timeMap T₀)
      (((fderiv ℝ (ballMap T₀) p.1).comp (ContinuousLinearMap.fst ℝ (ℝ × ℝ × ℝ) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (ℝ × ℝ × ℝ) ℝ)) p :=
    ((contDiff_toBall.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk
      hasFDerivAt_snd
  rw [h1.fderiv]
  rfl

theorem mem_image_timeMap_iff {C : Set ((ℝ × ℝ × ℝ) × ℝ)} {q : ((ℝ × ℝ) × ℝ) × ℝ} :
    q ∈ timeMap T₀ '' C ↔ ((ballMap T₀).symm q.1, q.2) ∈ C := by
  rw [(timeMap T₀).image_eq_preimage_symm]
  rfl

theorem range_ballTangle (hT : HasStraightEnds T) (he : EndsAgree T₀ T a b)
    (hw : T.width = T₀.width) :
    range (ballTangle hT he hw).emb = ballMap T₀ '' T.carrier := by
  rw [← range_components T a b, ← range_comp]
  rfl

theorem mem_range_ballTangle_iff (hT : HasStraightEnds T) (he : EndsAgree T₀ T a b)
    (hw : T.width = T₀.width) {v : (ℝ × ℝ) × ℝ} :
    v ∈ range (ballTangle hT he hw).emb ↔ (ballMap T₀).symm v ∈ T.carrier := by
  rw [range_ballTangle, (ballMap T₀).image_eq_preimage_symm]
  rfl

theorem endsAgree_refl (T₀ : TangleB k l) : EndsAgree T₀ T₀ (Equiv.refl _) (Equiv.refl _) :=
  ⟨rfl, fun _ => rfl, fun _ => rfl⟩

variable {T₁ : TangleB k' l'} (S : TangleMovie.TangleCobordism T₀ T₁)

theorem isCompact_surface : IsCompact S.surface := by
  refine (IsCompact.prod ?_ isCompact_Icc).inter_left S.isClosed'
  rw [TangleB.BasicSanity.closure_openBox T₀.width_pos T₀.height_pos]
  exact isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

theorem exists_collar (he : EndsAgree T₀ T₁ a b) : ∃ ε > 0, ∀ q : ((ℝ × ℝ) × ℝ) × ℝ,
    (q.2 ∈ Icc 0 ε → (q ∈ timeMap T₀ '' S.surface ↔
      q.1 ∈ range (ballTangle (straight_bottom S) (endsAgree_refl T₀) rfl).emb)) ∧
    (q.2 ∈ Icc (1 - ε) 1 → (q ∈ timeMap T₀ '' S.surface ↔
      q.1 ∈ range (ballTangle (straight_top S).2.2 he (straight_top S).1).emb)) := by
  obtain ⟨δ, hδ, h⟩ := exists_bottom S
  obtain ⟨δ', hδ', h'⟩ := exists_top S
  obtain ⟨hw, hh, -⟩ := straight_top S
  have h1 := carrier_subset_closure T₁
  rw [hw, hh] at h1
  have e1 := min_le_left (min δ δ') 1
  have e2 := min_le_right (min δ δ') 1
  have e3 := min_le_left δ δ'
  have e4 := min_le_right δ δ'
  have e5 : 0 < min (min δ δ') 1 := by positivity
  refine ⟨min (min δ δ') 1 / 2, half_pos e5, fun q => ⟨fun hq => ?_, fun hq => ?_⟩⟩
  · rw [mem_image_timeMap_iff, mem_range_ballTangle_iff]
    exact ⟨fun h2 => (h q.2 (by linarith [hq.2]) _ h2.2.1).1 h2.1, fun h2 =>
      have h3 := carrier_subset_closure T₀ h2
      ⟨(h q.2 (by linarith [hq.2]) _ h3).2 h2, h3, hq.1, by linarith [hq.2]⟩⟩
  · rw [mem_image_timeMap_iff, mem_range_ballTangle_iff]
    exact ⟨fun h2 => (h' q.2 (by linarith [hq.1]) _ h2.2.1).1 h2.1, fun h2 =>
      ⟨(h' q.2 (by linarith [hq.1]) _ (h1 h2)).2 h2, h1 h2, by linarith [hq.1], hq.2⟩⟩

theorem notMem_interior_iff {x : ℝ × ℝ × ℝ}
    (hx : x ∈ closure (TangleB.openBox T₀.width T₀.height)) :
    ballMap T₀ x ∉ interior unitBall ↔ ∃ e, ballMap T₀ x = (endEmbedding T₀ e, 0) := by
  rw [(ballMap_mem hx).2]
  refine exists_congr fun e => ?_
  rw [← ballMap_endPoint, (ballMap T₀).injective.eq_iff]

/-- A chart of a set gives one of its image. -/
theorem exists_chart_timeMap {C W : Set ((ℝ × ℝ × ℝ) × ℝ)} (hW : IsOpen W) {X : Type*}
    [TopologicalSpace X] (h : (C ∩ W : Set _) ≃ₜ X) : IsOpen (timeMap T₀ '' W) ∧
      ∃ h' : (timeMap T₀ '' C ∩ timeMap T₀ '' W : Set _) ≃ₜ X,
        ∀ x, ∃ y, h' x = h y ∧ x.1 = timeMap T₀ y.1 := by
  refine ⟨(timeMap T₀).isOpenMap W hW, (Homeomorph.setCongr
    (image_inter (timeMap T₀).injective).symm).trans (((timeMap T₀).image (C ∩ W)).symm.trans h),
    fun x => ⟨((timeMap T₀).image (C ∩ W)).symm (Homeomorph.setCongr
      (image_inter (timeMap T₀).injective).symm x), rfl, ?_⟩⟩
  exact (congrArg Subtype.val (((timeMap T₀).image (C ∩ W)).apply_symm_apply
    (Homeomorph.setCongr (image_inter (timeMap T₀).injective).symm x))).symm

/-- At a level of a cobordism its orientation in the ball is that of the tangle followed by that of
the time. -/
theorem exists_orientation_level {m n : ℕ} {T : TangleB m n} {a b : Fin m ≃ Fin k}
    (hT : HasStraightEnds T) (he : EndsAgree T₀ T a b) (hw : T.width = T₀.width) {t : ℝ}
    (ht : ∀ᶠ τ in 𝓝 t, IsLevel T₀.width T₀.height S.carrier S.coframe T τ)
    (x : (ballTangle hT he hw).N.space) {w : (ℝ × ℝ) × ℝ}
    (hwx : w ∈ posTangentConeAt
      ((ballTangle hT he hw).emb '' (ballTangle hT he hw).N.forwardArc x)
      ((ballTangle hT he hw).emb x)) (hw0 : w ≠ 0) :
    ∃ r : ℝ, 0 < r ∧ tangentBivector (timeMap T₀ '' S.carrier)
      (pushCoframe (timeMap T₀) S.coframe) ((ballTangle hT he hw).emb x, t) =
        r • bivector (w, 0) (0, 1) := by
  obtain ⟨i, s, b', h1, h2, h3, h4⟩ := exists_image_forwardArc hT he hw x
  obtain ⟨-, -, -, h5, h6⟩ := ht.self_of_nhds
  rw [h1, h2] at hwx
  have h7 : ∀ s, ((fun s => ballMap T₀ (T.curve i s)) s, t) ∈ timeMap T₀ '' S.carrier := fun s =>
    ⟨(T.curve i s, t), (h5 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), rfl⟩
  have h8 : Continuous (T.curve i) := by
    rcases i with i | j
    exacts [(T.arc_contDiff i).continuous, (T.circle_contDiff j).continuous]
  rw [h1]
  refine exists_tangentBivector_level (γ := fun s => ballMap T₀ (T.curve i s)) (s := s) (b := b')
    (exists_chart_image contDiff_timeMap contDiff_timeMap_symm S.exists_chart')
    ((ballMap T₀).continuous.comp h8) (deriv_comp_ne_zero contDiff_toBall contDiff_toBall_symm h3)
    h7 ?_ ?_ h4 hwx hw0
  · filter_upwards [ht] with τ hτ
    exact ⟨(T.curve i s, τ), (hτ.2.2.2.1 _).2 (mem_iUnion.2 ⟨i, s, rfl⟩), rfl⟩
  · have h9 := h6 i s
    rw [← wedge_pushCoframe (Ψ := timeMap T₀) contDiff_timeMap contDiff_timeMap_symm,
      fderiv_timeMap, fderiv_timeMap, map_zero] at h9
    have h10 : deriv (fun s => ballMap T₀ (T.curve i s)) s =
        fderiv ℝ (ballMap T₀) (T.curve i s) (deriv (T.curve i) s) :=
      deriv_comp_eq contDiff_toBall (differentiableAt_of_deriv_ne_zero h3)
    rw [h10]
    exact h9

/-- The exterior product of a direction of space and that of the time. -/
theorem bivector_time (w : (ℝ × ℝ) × ℝ) (i j : Fin 4) :
    bivector (w, 0) (0, 1) i j =
      (![w.1.1, w.1.2, w.2, 0] : Fin 4 → ℝ) i * (if j = 3 then 1 else 0) -
        (![w.1.1, w.1.2, w.2, 0] : Fin 4 → ℝ) j * (if i = 3 then 1 else 0) := by
  have h : ∀ i, coords ((0 : (ℝ × ℝ) × ℝ), (1 : ℝ)) i = if i = 3 then 1 else 0 := by
    intro i
    fin_cases i <;> rfl
  rw [bivector, h, h]
  rfl

/-- The image in the ball of a tangle cobordism of the box. -/
noncomputable def ballCobordism (he : EndsAgree T₀ T₁ a b) :
    KhovanovRozansky.TangleCobordism (ballTangle (straight_bottom S) (endsAgree_refl T₀) rfl)
      (ballTangle (straight_top S).2.2 he (straight_top S).1) where
  carrier := timeMap T₀ '' S.surface
  isCompact := (isCompact_surface S).image (timeMap T₀).continuous
  subset := by
    rintro _ ⟨⟨x, t⟩, h, rfl⟩
    exact ⟨(ballMap_mem h.2.1).1, h.2.2⟩
  collar := exists_collar S he
  side := by
    rintro _ ⟨⟨x, t⟩, h, rfl⟩
    exact notMem_interior_iff h.2.1
  locallyEuclidean := by
    rintro _ ⟨⟨x, t⟩, h, rfl⟩ hi ht
    have hx : x ∈ TangleB.openBox T₀.width T₀.height := by
      by_contra hx
      exact (ballMap_mem h.2.1).2.2 ((mem_carrier_iff_endPoint S h.2.1 hx t).1 h.1) hi
    obtain ⟨V, φ, hφ, q, hq, hqx⟩ := S.exists_chart' _ h.1
    obtain ⟨W, hWU, hW, hqW, ⟨f⟩⟩ := exists_plane_chart hφ hq
      ((TangleB.BasicSanity.isOpen_openBox T₀.width T₀.height).prod (isOpen_Ioo (a := 0) (b := 1)))
      (hqx ▸ ⟨hx, ht⟩)
    have h1 : S.surface ∩ W = S.carrier ∩ W := by
      ext p
      exact ⟨fun hp => ⟨hp.1.1, hp.2⟩, fun hp => ⟨⟨hp.1, subset_closure (hWU hp.2).1,
        Ioo_subset_Icc_self (hWU hp.2).2⟩, hp.2⟩⟩
    obtain ⟨h2, h3, -⟩ := exists_chart_timeMap (T₀ := T₀) hW ((Homeomorph.setCongr h1).trans f)
    exact ⟨_, h2, ⟨_, hqx ▸ hqW, rfl⟩, ⟨h3⟩⟩
  sideChart := by
    rintro _ ⟨⟨x, t⟩, h, rfl⟩ hi ht
    obtain ⟨e, rfl⟩ := (ballMap_mem h.2.1).2.1 hi
    obtain ⟨W, hW, hm, f, hf⟩ := exists_side_chart S e ht
    obtain ⟨h1, h2, h3⟩ := exists_chart_timeMap (T₀ := T₀) hW f
    refine ⟨_, h1, ⟨_, hm, rfl⟩, h2, fun x hx => ?_⟩
    obtain ⟨y, hy, hxy⟩ := h3 x
    rw [hy]
    exact hf y ((timeMap T₀).injective (hxy.symm.trans hx))
  orientation := orientation (pushCoframe (timeMap T₀) S.coframe)
    (exists_chart_image contDiff_timeMap contDiff_timeMap_symm S.exists_chart')
    (image_mono inter_subset_left)
    (exists_tangents_image contDiff_timeMap contDiff_timeMap_symm fun p hp => exists_tangents S hp)
  orientation_boundary := by
    rintro ⟨⟨v, t⟩, hq⟩ L x hL hv w hw hw0
    have h1 : ∃ r : ℝ, 0 < r ∧ tangentBivector (timeMap T₀ '' S.carrier)
        (pushCoframe (timeMap T₀) S.coframe) (v, t) = r • bivector (w, 0) (0, 1) := by
      obtain rfl : v = L.emb x := hv
      rcases hL with ⟨rfl, ht⟩ | ⟨rfl, ht⟩
      · obtain rfl : t = 0 := ht
        obtain ⟨δ, hδ, h⟩ := S.bottom'
        exact exists_orientation_level S _ _ _ ((gt_mem_nhds hδ).mono h) x hw hw0
      · obtain rfl : t = 1 := ht
        obtain ⟨δ, hδ, h⟩ := S.top'
        exact exists_orientation_level S _ _ _ ((lt_mem_nhds (sub_lt_self 1 hδ)).mono h) x hw hw0
    obtain ⟨r, hr, h1⟩ := h1
    refine ⟨r, hr, h1.trans ?_⟩
    funext i j
    rw [Pi.smul_apply, Pi.smul_apply, bivector_time, smul_eq_mul]

end FurtherTheorems.TangleMovieBall
