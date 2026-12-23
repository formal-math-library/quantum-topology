import Canon.Other.Proofs.Lemmas.Knot.Alexander.TiltedBody

/-!
# The tilted surface as a graph over the disc

Tilted, the body of a capped piece within a slab has no vertical tangents, lies properly over the
open unit disc and is single over a point of the region away from the supports: it is a graph.

## Main results

* `Canon.Alexander.Slicing.SlabShear.Tilt.exists_function`
-/

noncomputable section

open Set Filter Function Metric Bornology
open scoped Manifold ContDiff Topology

namespace Canon.Alexander.Slicing.SlabShear

variable {S : Set (ℂ × ℝ)} {D : Slicing S} {T : Set (ℂ × ℝ)} {P : D.SlabShear T}
  {O j : Fin D.numCircles}

/-- A point of the frozen piece between the stops is in the body. -/
lemma IsMiddle.mem_body {q : ℂ × ℝ} (hq : P.IsMiddle q) (hO : D.Borders T O) :
    q ∈ P.body O := by
  obtain ⟨hz, p, hp, hpe⟩ := hq
  set x := (P.plane (P.freeze q.2)).symm q.1
  have hxp : (x, P.freeze q.2) = p := P.shear.injective (by
    show P.shear (x, P.freeze q.2) = P.shear p
    rw [hpe, P.shear_apply]
    exact Prod.ext ((P.plane _).apply_symm_apply _) rfl)
  refine ⟨Or.inl ⟨(x, q.2), P.middle_mem_trimmed ?_ hz,
    Prod.ext ((P.plane _).apply_symm_apply _) rfl⟩, ?_⟩
  · exact (P.mem_piece_freeze_iff (p := (x, q.2)) hz).1 (hxp ▸ hp)
  · rintro ⟨⟨y, t⟩, ⟨-, rfl : t = D.depth O⟩, e⟩
    have h2 : D.height O + D.side T O * D.depth O = q.2 := congrArg Prod.snd e
    have := D.depth_le O
    rcases P.side_of_borders hO with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] at h2 <;>
      linarith [hz.1, hz.2, D.width_pos]

namespace Tilt

variable (τ : Tilt P O)

include τ

/-- The tilt keeps heights. -/
lemma total_snd (q : ℂ × ℝ) : (τ.total q).2 = q.2 := by
  by_cases h : ∃ k, D.Borders T k ∧ q.1 ∈ τ.support 3 k
  · obtain ⟨k, hk, hq⟩ := h
    rw [τ.total_near k hk q hq]
    show D.height k + D.side T k * (τ.push k ((P.frame k).symm q)).2 = q.2
    rw [τ.push_apply]
    exact congrArg Prod.snd ((P.frame k).apply_symm_apply q)
  · rw [τ.total_far q fun k hk h' => h ⟨k, hk, τ.support_two_subset k h'⟩]

/-- The reach of a model is not negative. -/
lemma reach_nonneg (hj : D.Borders T j) : 0 ≤ τ.reach j := by
  have h := (τ.model j hj).near (D.chart j 1, D.height j)
    (P.circle_subset_inSlab hj ⟨⟨1, by simp, rfl⟩, sub_self _⟩) 1
    (by simpa using τ.κ_pos.le) rfl
  simpa using h.2.2

/-- An inner cap is in the body. -/
lemma cap_mem_body (hj : D.Borders T j) (hjO : j ≠ O) {y : ℂ} {t : ℝ}
    (hy : y ∈ D.supportShape O j (3 * τ.κ)) (hcap : (y, t) ∈ capModel (D.depth j)) :
    P.frame j (y, t) ∈ P.body O := by
  refine ⟨Or.inr (mem_iUnion₂.2 ⟨j, ⟨hj, hjO⟩, (y, t), hcap, rfl⟩), ?_⟩
  rintro ⟨⟨y', t'⟩, ⟨hy', -⟩, e⟩
  exact hjO (τ.eq_of_mem_support τ.borders_outer hj
    (τ.circle_mem_support (by norm_num) (mem_sphere_zero_iff_norm.1 hy'))
    ⟨y, hy, (congrArg Prod.fst e).symm⟩).symm

/-- Near an inner cap the tilted body has no vertical tangent. -/
lemma exists_chart_cap (hj : D.Borders T j) (hjO : j ≠ O) {y : ℂ} {t : ℝ} (hy : ‖y‖ ≤ 1)
    (ht : t ∈ Icc (D.depth j / 2) (D.depth j))
    (hcap : ‖y‖ ^ 2 = capProfile (2 - 2 * t / D.depth j)) :
    ∃ (N : Set (ℂ × ℝ)) (v : ℂ × ℝ → ℝ), IsOpen N ∧ τ.total (P.frame j (y, t)) ∈ N ∧
      ContDiffOn ℝ ∞ v N ∧ fderiv ℝ v (τ.total (P.frame j (y, t))) (0, 1) ≠ 0 ∧
      ∀ q ∈ N, q ∈ τ.total '' P.body O ↔ v q = 0 := by
  have hd := D.depth_pos j
  have hdw := D.depth_le j
  have hw := D.width_pos
  have hκ := τ.κ_pos
  set h := D.depth j
  set c : ℝ → ℝ := fun s => capProfile (2 - 2 * s / h) with hc
  have hcs : ContDiff ℝ ∞ c :=
    contDiff_capProfile.comp (contDiff_const.sub ((contDiff_const.mul contDiff_id).div_const _))
  set N : Set (ℂ × ℝ) := ball 0 (1 + 3 * τ.κ) ×ˢ Ioo (h / 4) (D.width / 2)
  have hN3 : ∀ r ∈ N, r.1 ∈ D.supportShape O j (3 * τ.κ) := fun r hr => by
    rw [supportShape, if_neg hjO]
    exact ball_subset_closedBall hr.1
  refine τ.exists_chart_of_frame hj (N := N) (isOpen_ball.prod isOpen_Ioo) hN3
    (v := fun r => ‖r.1‖ ^ 2 - c r.2)
    (((contDiff_norm_sq ℝ).comp contDiff_fst).sub (hcs.comp contDiff_snd)).contDiffOn ?_
    ⟨mem_ball_zero_iff.2 (by linarith), ⟨by linarith [ht.1], by linarith [ht.2]⟩⟩ ?_
  · rintro ⟨y', t'⟩ hr
    constructor
    · intro hb
      show ‖y'‖ ^ 2 - c t' = 0
      rcases P.body_cases hb with ⟨k, y'', t'', hk, hy'', ht'', -, e⟩ |
          ⟨k, y'', t'', hk, hkO, hy'', -, hcap', e⟩ | hm
      · obtain rfl : k = j := τ.eq_of_mem_support hk hj
          (τ.circle_mem_support (by norm_num) hy'') ⟨y', hN3 _ hr, (congrArg Prod.fst e :)⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((P.frame k).injective e)
        have : 2 * 1 ≤ 2 * t' / h := by
          rw [le_div_iff₀ hd]; linarith [ht''.1]
        simp only [hc, hy'', capProfile_of_nonpos (show 2 - 2 * t' / h ≤ 0 by linarith), one_pow,
          sub_self]
      · obtain rfl : k = j := τ.eq_of_mem_support hk hj
          (τ.disc_mem_support (by norm_num) hkO hy'') ⟨y', hN3 _ hr, (congrArg Prod.fst e :)⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((P.frame k).injective e)
        exact sub_eq_zero.2 hcap'
      · obtain ⟨-, t'', e, ht'', -⟩ := τ.middle_local hm hj (hN3 _ hr) rfl
        have := congrArg Prod.snd ((P.frame j).injective e)
        linarith [ht''.1, hr.2.2, show t' = t'' from this]
    · intro hv
      have hv' : ‖y'‖ ^ 2 = c t' := sub_eq_zero.1 hv
      rcases le_or_gt t' h with h' | h'
      · exact τ.cap_mem_body hj hjO (hN3 _ hr) ⟨h', hv'⟩
      · have : 2 * 1 ≤ 2 * t' / h := by rw [le_div_iff₀ hd]; linarith
        simp only [hc, capProfile_of_nonpos (show 2 - 2 * t' / h ≤ 0 by linarith)] at hv'
        exact τ.collar_mem_body hj ((pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 hv')
          ⟨h', hr.2.2.le⟩
  · have ht34 : t ≤ 3 * D.width / 4 := by linarith [ht.2]
    rw [(deriv_amount ht34).1 hjO ht.1, cutoff_eq_one τ.κ_pos (Or.inr ⟨hjO, hy⟩)]
    have hden := (τ.push_deriv j y t).1
    rw [cutoff_eq_one τ.κ_pos (Or.inr ⟨hjO, hy⟩)] at hden
    set cf : ℝ := -(τ.ε * 1 * 1) / (1 + τ.ε * D.amount O j t * 1 +
      τ.ε * D.amount O j t * fderiv ℝ (D.cutoff O j τ.κ_pos) y y)
    have hcf : cf < 0 := div_neg_of_neg_of_pos (by linarith [τ.ε_pos]) hden
    have hn : HasFDerivAt (fun r : ℂ × ℝ => ‖r.1‖ ^ 2)
        ((2 • (innerSL ℝ y)).comp (ContinuousLinearMap.fst ℝ ℂ ℝ)) (y, t) :=
      (hasStrictFDerivAt_norm_sq y).hasFDerivAt.comp (f := Prod.fst) (y, t) hasFDerivAt_fst
    have hct : HasFDerivAt (fun r : ℂ × ℝ => c r.2)
        ((fderiv ℝ c t).comp (ContinuousLinearMap.snd ℝ ℂ ℝ)) (y, t) :=
      (hcs.differentiable (by simp) t).hasFDerivAt.comp (f := Prod.snd) (y, t) hasFDerivAt_snd
    have hd1 : HasFDerivAt (fun r : ℂ × ℝ => ‖r.1‖ ^ 2 - c r.2)
        ((2 • (innerSL ℝ y)).comp (.fst ℝ ℂ ℝ) - (fderiv ℝ c t).comp (.snd ℝ ℂ ℝ)) (y, t) :=
      hn.sub hct
    set u := 2 - 2 * t / h
    have hu0 : 0 ≤ u := by
      have : 2 * t / h ≤ 2 * 1 := by rw [div_le_iff₀ hd]; linarith [ht.2]
      simp only [u]; linarith
    have hdc : HasDerivAt c (deriv capProfile u * -(2 * 1 / h)) t :=
      (contDiff_capProfile.differentiable (by simp) u).hasDerivAt.comp
        (h := fun s => 2 - 2 * s / h) t
        ((((hasDerivAt_id t).const_mul 2).div_const h).const_sub 2)
    have hev : (fderiv ℝ c t) 1 = deriv capProfile u * -(2 * 1 / h) := by
      rw [fderiv_apply_one_eq_deriv, hdc.deriv]
    rw [hd1.fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst',
      ContinuousLinearMap.coe_snd', smul_apply, innerSL_apply_apply,
      inner_smul_right, real_inner_self_eq_norm_sq, hev, nsmul_eq_mul, Nat.cast_ofNat]
    have h1 : deriv capProfile u ≤ 0 := antitone_capProfile.deriv_nonpos
    have h2 : 0 < 2 * 1 / h := by positivity
    intro h0
    have h3 : 0 ≤ deriv capProfile u * -(2 * 1 / h) :=
      mul_nonneg_of_nonpos_of_nonpos h1 (by linarith)
    have h4 : cf * ‖y‖ ^ 2 ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hcf.le (sq_nonneg _)
    have hy0 : ‖y‖ ^ 2 = 0 := by
      have : cf * ‖y‖ ^ 2 = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left hcf.ne
    rw [hy0] at hcap h0
    have hu : u = 1 := by
      have h6 : capProfile u = 0 := hcap.symm
      rw [capProfile_eq_mul, mul_eq_zero] at h6
      linarith [h6.resolve_right (capFactor_pos u).ne']
    have h7 := deriv_capProfile_neg (z := u) (by linarith)
    nlinarith [mul_neg_of_neg_of_pos h7 h2]

/-- Near a point of a tilted collar the tilted body has no vertical tangent. -/
lemma exists_chart_collar (hj : D.Borders T j) {y : ℂ} {t : ℝ} (hy : |‖y‖ - 1| < 3 * τ.κ)
    (ht : D.depth j < t) (ht34 : t < 3 * D.width / 4) (hs : freezeStep D.width t ≤ τ.reach j)
    (h0 : P.local' j (y, freezeStep D.width t) = 0) (hlow : t ≤ D.width / 2 → ‖y‖ = 1) :
    ∃ (N : Set (ℂ × ℝ)) (v : ℂ × ℝ → ℝ), IsOpen N ∧ τ.total (P.frame j (y, t)) ∈ N ∧
      ContDiffOn ℝ ∞ v N ∧ fderiv ℝ v (τ.total (P.frame j (y, t))) (0, 1) ≠ 0 ∧
      ∀ q ∈ N, q ∈ τ.total '' P.body O ↔ v q = 0 := by
  have hd := D.depth_pos j
  have hdw := D.depth_le j
  have hw := D.width_pos
  set F : ℂ × ℝ → ℂ × ℝ := fun r => (r.1, freezeStep D.width r.2) with hF
  have hFs : ContDiff ℝ ∞ F :=
    contDiff_fst.prodMk ((contDiff_freezeStep _).comp contDiff_snd)
  set W : Set (ℂ × ℝ) := P.frame j ⁻¹' P.sheared.dom
  have hW : IsOpen W := P.sheared.isOpen_dom.preimage (P.frame j).continuous
  have hls : ContDiffOn ℝ ∞ (P.local' j) W :=
    P.sheared.contDiffOn.comp (P.frame j).contDiff.contDiffOn fun q hq => hq
  set N : Set (ℂ × ℝ) := ({x : ℂ | |‖x‖ - 1| < 3 * τ.κ} ×ˢ Ioo (D.depth j) (3 * D.width / 4)) ∩
    F ⁻¹' W
  have hN3 : ∀ r ∈ N, r.1 ∈ D.supportShape O j (3 * τ.κ) := fun r hr => by
    have h := hr.1.1
    unfold supportShape
    split_ifs
    · exact le_of_lt (α := ℝ) h
    · rw [mem_closedBall_zero_iff]; linarith [(abs_lt.1 (show |‖r.1‖ - 1| < 3 * τ.κ from h)).2]
  have hyW : F (y, t) ∈ W := ((τ.model j hj).sign y _ hy.le (by
    rw [abs_of_nonneg ?_]
    · exact hs
    · rw [← freezeStep_of_le hw (show (0 : ℝ) ≤ D.width / 2 by linarith)]
      exact monotone_freezeStep hw (by linarith))).1
  refine τ.exists_chart_of_frame hj (N := N)
    (((isOpen_lt (continuous_norm.sub continuous_const).abs continuous_const).prod
      isOpen_Ioo).inter (hW.preimage hFs.continuous)) hN3 (v := P.local' j ∘ F)
    ((hls.comp hFs.contDiffOn fun r hr => hr).mono inter_subset_right) ?_
    ⟨⟨hy, ht, ht34⟩, hyW⟩ ?_
  · rintro ⟨y', t'⟩ hr
    obtain ⟨⟨hy' : |‖y'‖ - 1| < 3 * τ.κ, ht' : D.depth j < t', ht'34 : t' < 3 * D.width / 4⟩,
      hW' : P.frame j (y', freezeStep D.width t') ∈ P.sheared.dom⟩ := hr
    have hy'3 : y' ∈ D.supportShape O j (3 * τ.κ) := hN3 (y', t') ⟨⟨hy', ht', ht'34⟩, hW'⟩
    show _ ↔ P.local' j (y', freezeStep D.width t') = 0
    constructor
    · intro hb
      rcases P.body_cases hb with ⟨k, y'', t'', hk, hy'', ht'', -, e⟩ |
          ⟨k, y'', t'', hk, hkO, hy'', ht'', -, e⟩ | hm
      · obtain rfl : k = j := τ.eq_of_mem_support hk hj
          (τ.circle_mem_support (by norm_num) hy'') ⟨y', hy'3, (congrArg Prod.fst e :)⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj ((P.frame k).injective e)
        rw [freezeStep_of_le hw ht''.2]
        have hq : (D.chart k y', D.height k) ∈ P.inSlab := P.circle_subset_inSlab hk
          ⟨⟨y', mem_sphere_zero_iff_norm.2 hy'', rfl⟩, sub_self _⟩
        have hfr : P.frame k (y', 0) = P.shear (D.chart k y', D.height k) := by
          rw [P.shear_apply]
          exact Prod.ext rfl (show D.height k + D.side T k * 0 = D.height k by ring)
        show P.sheared.toFun (P.frame k (y', 0)) = 0
        rw [hfr]
        exact (P.sheared.mem_iff _ (P.sheared.subset_dom ⟨_, hq.1, rfl⟩)).1 ⟨_, hq.1, rfl⟩
      · obtain rfl : k = j := τ.eq_of_mem_support hk hj
          (τ.disc_mem_support (by norm_num) hkO hy'') ⟨y', hy'3, (congrArg Prod.fst e :)⟩
        have := congrArg Prod.snd ((P.frame k).injective e)
        linarith [ht''.2, show t' = t'' from this]
      · obtain ⟨-, t'', e, -, -, hz⟩ := τ.middle_local hm hj hy'3 rfl
        obtain rfl : t' = t'' := congrArg Prod.snd ((P.frame j).injective e)
        exact hz
    · intro hz
      obtain ⟨p, hp, hpe⟩ := (P.sheared.mem_iff _ hW').2 hz
      set s := freezeStep D.width t'
      have hs0 : 0 ≤ s := by
        rw [← freezeStep_of_le hw (show (0 : ℝ) ≤ D.width / 2 by linarith)]
        exact monotone_freezeStep hw (by linarith)
      have hsw : s ≤ D.width :=
        (monotone_freezeStep hw (by linarith)).trans_eq (freezeStep_of_ge hw le_rfl)
      have hp2 : p.2 = D.height j + D.side T j * s := by rw [← P.shear_snd p, hpe]; rfl
      have hgap := P.gap
      have hslab : p ∈ P.inSlab := ⟨hp, by
        rw [mem_preimage, hp2, mem_Icc]
        rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] <;>
          constructor <;> linarith⟩
      obtain ⟨⟨hc1, -⟩, -⟩ := (τ.model j hj).near p hslab y' hy'.le (by rw [hpe]; rfl)
      rcases le_or_gt t' (D.width / 2) with h2 | h2
      · have hs' : s = 0 := freezeStep_of_le hw h2
        have he : p = (D.chart j y', D.height j) := P.shear.injective (by
          show P.shear p = P.shear (D.chart j y', D.height j)
          rw [hpe, P.shear_apply, hs']
          exact Prod.ext rfl (show D.height j + D.side T j * 0 = D.height j by ring))
        obtain ⟨w, hw', e⟩ := hc1
        rw [he] at e
        rw [(D.chart j).injective e] at hw'
        exact τ.collar_mem_body hj (mem_sphere_zero_iff_norm.1 hw') ⟨ht', h2⟩
      · refine IsMiddle.mem_body ⟨?_, ?_⟩ τ.borders_outer
        · show D.height j + D.side T j * t' ∈ Ioo _ _
          rw [mem_Ioo]
          rcases P.side_of_borders hj with ⟨e1, e2, -⟩ | ⟨e1, e2, -⟩ <;> rw [e1, e2] <;>
            constructor <;> linarith
        · refine ⟨p, ?_, ?_⟩
          · obtain ⟨w, hw', e⟩ := hc1
            have hs1 : 0 < s := freezeStep_pos hw h2
            have := P.collar_subset_piece hj (mem_sphere_zero_iff_norm.1 hw') ⟨hs1, hsw⟩
            rwa [← hp2, e] at this
          · rw [hpe]
            refine Prod.ext rfl ?_
            show D.height j + D.side T j * s = P.freeze (D.height j + D.side T j * t')
            rw [P.freeze_side hj (by linarith)]
  · set s := freezeStep D.width t
    set χ := D.cutoff O j τ.κ_pos y
    have hden := (τ.push_deriv j y t).1
    set den := 1 + τ.ε * D.amount O j t * χ + τ.ε * D.amount O j t *
      fderiv ℝ (D.cutoff O j τ.κ_pos) y y
    set cf := -(τ.ε * deriv (D.amount O j) t * χ) / den
    have hd1 : HasFDerivAt (P.local' j) (fderiv ℝ (P.local' j) (y, s)) (F (y, t)) :=
      ((hls.contDiffAt (hW.mem_nhds hyW)).differentiableAt (by simp)).hasFDerivAt
    have hd2 : HasFDerivAt (P.local' j ∘ F) ((fderiv ℝ (P.local' j) (y, s)).comp
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod
          ((fderiv ℝ (freezeStep D.width) t).comp (.snd ℝ ℂ ℝ)))) (y, t) :=
      hd1.comp (y, t) (hasFDerivAt_fst.prodMk
        (((contDiff_freezeStep _).differentiable (by simp) t).hasFDerivAt.comp
          (f := Prod.snd) (y, t) hasFDerivAt_snd))
    rw [hd2.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fderiv_apply_one_eq_deriv]
    set st := deriv (freezeStep D.width) t
    rw [show (cf • y, st) = cf • ((y, 0) : ℂ × ℝ) + st • ((0 : ℂ), (1 : ℝ)) by simp, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    set R := fderiv ℝ (P.local' j) (y, s) (y, 0)
    set U := fderiv ℝ (P.local' j) (y, s) (0, 1)
    have hsign : D.outward O j * (R * U) < 0 := ((τ.model j hj).sign y s hy.le (by
      rw [abs_of_nonneg ?_]
      · exact hs
      · rw [← freezeStep_of_le hw (show (0 : ℝ) ≤ D.width / 2 by linarith)]
        exact monotone_freezeStep hw (by linarith))).2
    obtain ⟨ha, hb⟩ := deriv_amount (O := O) (j := j) ht34.le
    have hth : 0 < D.outward O j * deriv (D.amount O j) t := by
      unfold outward
      split_ifs with hjO
      · linarith [hb hjO ht]
      · rw [ha hjO (by linarith), mul_one]; exact one_pos
    have hχ0 : 0 ≤ χ := cutoff_nonneg τ.κ_pos y
    have hocf : D.outward O j * cf = -(τ.ε * (D.outward O j * deriv (D.amount O j) t) * χ) / den := by
      simp only [cf]; ring
    intro hz
    have h1 : D.outward O j * cf * R ^ 2 + st * (D.outward O j * (R * U)) = 0 := by
      linear_combination (D.outward O j * R) * hz
    have h2 : D.outward O j * cf ≤ 0 := by
      rw [hocf]
      exact div_nonpos_of_nonpos_of_nonneg
        (neg_nonpos.2 (mul_nonneg (mul_nonneg τ.ε_pos.le hth.le) hχ0)) hden.le
    have h3 : 0 ≤ st := (deriv_freezeStep hw t).1
    have h4 : st = 0 := by
      by_contra hne
      nlinarith [mul_nonpos_of_nonpos_of_nonneg h2 (sq_nonneg R),
        mul_neg_of_pos_of_neg (lt_of_le_of_ne h3 (Ne.symm hne)) hsign]
    have htw : t ≤ D.width / 2 := not_lt.1 fun h => ((deriv_freezeStep hw t).2.1 h).ne' h4
    have hχ1 : χ = 1 := cutoff_eq_one τ.κ_pos (Or.inl (hlow htw))
    have h5 : D.outward O j * cf < 0 := by
      rw [hocf, hχ1, mul_one]
      exact div_neg_of_neg_of_pos (neg_neg_of_pos (mul_pos τ.ε_pos hth)) hden
    rw [h4, zero_mul, add_zero, mul_eq_zero] at h1
    have hR : R = 0 := (pow_eq_zero_iff two_ne_zero).1 (h1.resolve_left h5.ne)
    rw [hR] at hsign
    simp at hsign

/-- Away from the supports the tilted body has no vertical tangent. -/
lemma exists_chart_middle {q : ℂ × ℝ} (hq : P.IsMiddle q)
    (hout : ∀ k, D.Borders T k → q.1 ∉ τ.support 2 k) :
    ∃ (N : Set (ℂ × ℝ)) (v : ℂ × ℝ → ℝ), IsOpen N ∧ τ.total q ∈ N ∧
      ContDiffOn ℝ ∞ v N ∧ fderiv ℝ v (τ.total q) (0, 1) ≠ 0 ∧
      ∀ x ∈ N, x ∈ τ.total '' P.body O ↔ v x = 0 := by
  obtain ⟨U, hU, hUT⟩ := P.piece.exists_open
  have hC : IsClosed (⋃ k ∈ {k | D.Borders T k}, τ.support 2 k) :=
    ((Set.toFinite _).isCompact_biUnion fun k _ =>
      (D.isCompact_supportShape O k _).image (P.image k).continuous).isClosed
  set G : ℂ × ℝ → ℂ × ℝ := fun x => (x.1, P.freeze x.2)
  have hG : ContDiff ℝ ∞ G := contDiff_fst.prodMk (P.contDiff_freeze.comp contDiff_snd)
  set N : Set (ℂ × ℝ) := ((⋃ k ∈ {k | D.Borders T k}, τ.support 2 k)ᶜ ×ˢ
    Ioo (P.bottom + D.width / 2) (P.top - D.width / 2)) ∩
      G ⁻¹' (P.sheared.dom ∩ P.shear '' U)
  have hfix : ∀ x ∈ N, τ.total x = x := fun x hx =>
    τ.total_far x fun k hk h => hx.1.1 (mem_iUnion₂.2 ⟨k, hk, h⟩)
  obtain ⟨hz, p, hp, hpe⟩ := hq
  have hqN : q ∈ N := ⟨⟨fun h => by
    obtain ⟨k, hk, h⟩ := mem_iUnion₂.1 h
    exact hout k hk h, hz⟩,
    P.sheared.subset_dom ⟨p, P.piece.subset hp, hpe⟩, p, (hUT.symm.subset hp).2, hpe⟩
  rw [hfix q hqN]
  refine ⟨N, P.sheared.toFun ∘ G, ((hC.isOpen_compl.prod isOpen_Ioo).inter
      ((P.sheared.isOpen_dom.inter (P.shear.toHomeomorph.isOpenMap _ hU)).preimage hG.continuous)),
    hqN, P.sheared.contDiffOn.comp hG.contDiffOn fun x hx => hx.2.1, ?_, fun x hx => ?_⟩
  · have hd : HasFDerivAt (P.sheared.toFun ∘ G) ((fderiv ℝ P.sheared.toFun (P.shear p)).comp
        ((ContinuousLinearMap.fst ℝ ℂ ℝ).prod ((fderiv ℝ P.freeze q.2).comp (.snd ℝ ℂ ℝ)))) q :=
      (hpe ▸ ((P.sheared.contDiffAt (P.sheared.subset_dom ⟨p, P.piece.subset hp, rfl⟩)
        ).differentiableAt (by simp)).hasFDerivAt : HasFDerivAt P.sheared.toFun
          (fderiv ℝ P.sheared.toFun (P.shear p)) (G q)).comp q
        (hasFDerivAt_fst.prodMk ((P.contDiff_freeze.differentiable (by simp) q.2).hasFDerivAt.comp q
          hasFDerivAt_snd))
    rw [hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', fderiv_apply_one_eq_deriv]
    rw [show ((0 : ℂ), deriv P.freeze q.2) = deriv P.freeze q.2 • ((0 : ℂ), (1 : ℝ)) by simp,
      map_smul, smul_eq_mul]
    exact mul_ne_zero (P.deriv_freeze_pos hz).ne' (P.vertical_ne_zero (P.subset_inSlab hp))
  · show _ ↔ P.sheared.toFun (G x) = 0
    rw [← P.sheared.mem_iff _ hx.2.1]
    conv_lhs => rw [← hfix x hx]
    rw [show τ.total x ∈ τ.total '' P.body O ↔ x ∈ P.body O from τ.total.injective.mem_set_image]
    constructor
    · intro hb
      rcases P.body_cases hb with ⟨k, y, t, hk, hy, -, -, rfl⟩ |
          ⟨k, y, t, hk, hkO, hy, -, -, rfl⟩ | ⟨-, p', hp', e⟩
      · exact absurd (mem_iUnion₂.2 ⟨k, hk, τ.circle_mem_support (by norm_num) hy⟩) hx.1.1
      · exact absurd (mem_iUnion₂.2 ⟨k, hk, τ.disc_mem_support (by norm_num) hkO hy⟩) hx.1.1
      · exact ⟨p', P.piece.subset hp', e⟩
    · rintro ⟨p', hp', e⟩
      obtain ⟨a, ha, ea⟩ := hx.2.2
      refine IsMiddle.mem_body ⟨hx.1.2, p', hUT.subset ⟨hp', ?_⟩, e⟩ τ.borders_outer
      rwa [← P.shear.injective (e.trans ea.symm)] at ha

/-- The tilted body is the graph of a smooth function over the open unit disc. -/
theorem exists_function : ∃ F : ℂ → ℝ, ContDiffOn ℝ ∞ F (ball 0 1) ∧
    τ.total '' P.body O = {p | p.1 ∈ ball 0 1 ∧ p.2 = F p.1} := by
  have hw := D.width_pos
  have hcpt := (P.isCompact_closedBody (O := O)).image τ.total.continuous
  refine exists_graph (convex_ball (0 : ℂ) 1).isPreconnected isOpen_ball
    (hcpt.isBounded.subset (image_mono sdiff_subset))
    (fun _ ⟨q, hq, e⟩ => e ▸ τ.total_fst_mem_ball hq) (fun p hp hp1 => ?_) (fun p hp => ?_)
    (τ.region_subset τ.base_mem) ?_
  · obtain ⟨q, hq, rfl⟩ := closure_minimal (image_mono sdiff_subset) hcpt.isClosed hp
    refine ⟨q, ⟨hq, fun hrim => ?_⟩, rfl⟩
    obtain ⟨e, h1⟩ := τ.total_rim hrim
    rw [e, mem_ball_zero_iff, h1] at hp1
    exact lt_irrefl _ hp1
  · obtain ⟨q, hq, rfl⟩ := hp
    rcases P.body_cases hq with ⟨j, y, t, hj, hy, ht, hjO, rfl⟩ |
        ⟨j, y, t, hj, hjO, hy, ht, hcap, rfl⟩ | hm
    · rcases ht.1.eq_or_lt with e | hlt
      · have hne : j ≠ O := fun h => (hjO h).ne e
        refine τ.exists_chart_cap hj hne hy.le ⟨by linarith [D.depth_pos j], e.ge⟩ ?_
        rw [← e, hy, one_pow, capProfile_of_nonpos]
        rw [mul_div_assoc, div_self (D.depth_pos j).ne']
        linarith
      · have h0 : freezeStep D.width t = 0 := freezeStep_of_le hw ht.2
        refine τ.exists_chart_collar hj (by rw [hy, sub_self, abs_zero]; linarith [τ.κ_pos]) hlt
          (by linarith [ht.2]) (h0 ▸ τ.reach_nonneg hj) ?_ fun _ => hy
        have hq' : (D.chart j y, D.height j) ∈ P.inSlab := P.circle_subset_inSlab hj
          ⟨⟨y, mem_sphere_zero_iff_norm.2 hy, rfl⟩, sub_self _⟩
        show P.sheared.toFun (P.frame j (y, freezeStep D.width t)) = 0
        rw [h0, show P.frame j (y, 0) = P.shear (D.chart j y, D.height j) from by
          rw [P.shear_apply]
          exact Prod.ext rfl (show D.height j + D.side T j * 0 = D.height j by ring)]
        exact (P.sheared.mem_iff _ (P.sheared.subset_dom ⟨_, hq'.1, rfl⟩)).1 ⟨_, hq'.1, rfl⟩
    · exact τ.exists_chart_cap hj hjO hy ht hcap
    · by_cases hin : ∃ j, D.Borders T j ∧ q.1 ∈ τ.support 2 j
      · obtain ⟨j, hj, y, hy, e⟩ := hin
        have hann := τ.annulus_of_region hj hy (e ▸ P.fst_mem_region_of_isMiddle hm)
        obtain ⟨-, t, rfl, ht, hs, h0⟩ :=
          τ.middle_local hm hj (supportShape_mono (by linarith [τ.κ_pos]) hy) e
        exact τ.exists_chart_collar hj (by linarith [τ.κ_pos])
          (by linarith [ht.1, D.depth_le j]) ht.2 hs h0 fun h => absurd ht.1 (not_lt.2 h)
      · simp only [not_exists, not_and] at hin
        exact τ.exists_chart_middle hm hin
  · obtain ⟨p, hp, hpb⟩ : τ.base ∈ P.region := τ.base_mem
    have hfix : ∀ z, τ.total (τ.base, z) = (τ.base, z) := fun z =>
      τ.total_far _ fun k hk h => τ.base_notMem k hk (τ.support_two_subset k h)
    obtain ⟨h1, h2⟩ := P.freeze_stops
    have hgap := P.gap
    obtain ⟨z, hz, hzp⟩ := intermediate_value_Ioo (show P.bottom + D.width / 2 ≤
      P.top - D.width / 2 by linarith) P.contDiff_freeze.continuous.continuousOn
      (show p.2 ∈ Ioo (P.freeze (P.bottom + D.width / 2)) (P.freeze (P.top - D.width / 2)) by
        rw [h1, h2]; exact P.mem_slab p hp)
    have hzm : P.IsMiddle (τ.base, z) := ⟨hz, p, hp, by
      rw [hzp]; exact Prod.ext hpb (P.shear_snd p)⟩
    refine ⟨z, ⟨_, hzm.mem_body τ.borders_outer, hfix z⟩, fun z' hz' => ?_⟩
    obtain ⟨b, hb, e⟩ := hz'
    obtain rfl : b = (τ.base, z') := τ.total.injective (e.trans (hfix z').symm)
    rcases P.body_cases hb with ⟨k, y, t, hk, hy, -, -, e⟩ |
        ⟨k, y, t, hk, hkO, hy, -, -, e⟩ | ⟨hz1, p', hp', hpe⟩
    · have hb0 : τ.base = P.image k y := (congrArg Prod.fst e :)
      exact absurd (hb0 ▸ τ.circle_mem_support (by norm_num) hy) (τ.base_notMem k hk)
    · have hb0 : τ.base = P.image k y := (congrArg Prod.fst e :)
      exact absurd (hb0 ▸ τ.disc_mem_support (by norm_num) hkO hy) (τ.base_notMem k hk)
    · have hb' : (P.shear p').1 = (P.shear p).1 := (congrArg Prod.fst hpe).trans hpb.symm
      obtain rfl : p' = p := P.injOn (P.subset_inSlab hp') (P.subset_inSlab hp) hb'
      refine P.strictMonoOn_freeze.injOn (Ioo_subset_Icc_self hz1) (Ioo_subset_Icc_self hz) ?_
      rw [hzp, ← P.shear_snd p', hpe]

end Tilt

end Canon.Alexander.Slicing.SlabShear

end
