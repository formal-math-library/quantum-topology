import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.ModelTubes
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowSurgery

/-!
# The surgery in the model

In the low part of the model the orbits through the unit sphere off the rims and those through
solid tori about the stable circles of the zeros of index two exhibit surgery on the rims along the
tubes; every other orbit is the centre or runs into a lower zero.

## Main definitions

* `Canon.DottedModel.solidTorus m`: the solid torus of a pair.

## Main results

* `Canon.DottedModel.isFlowSurgery_flow`, `Canon.DottedModel.mem_surgeryOrbits`.
-/

noncomputable section

open Set Filter Real Metric Function
open scoped ContDiff Topology Manifold

namespace Canon.DottedModel

open DottedBirth (Space highPoint highCoord torus slab torusRadius)
open FlowHandle

variable {k : ℕ}

/-- The solid torus of the `m`-th pair about the stable circle of its zero of index two. -/
def solidTorus (m : ℕ) (q : ℝ × ℂ) : EuclideanSpace ℝ (Fin 4) := place m (torus q)

/-- Near the zero of index two of a pair the model's flow is linear. -/
theorem flow_place_highPoint (j : Fin k) {a b : ℂ} {l₀ l₁ l : ℝ} (h₀ : l₀ ≤ 0) (h₁ : 0 ≤ l₁)
    (ha : exp (-l₀) * ‖a‖ ≤ 1 / 10) (hb : exp l₁ * ‖b‖ ≤ pairRadius) (hl : l ∈ Icc l₀ l₁) :
    flow k l (place j (highPoint a b)) = place j (highPoint (exp (-l) • a) (exp l • b)) := by
  have ha' : ‖a‖ ≤ 1 / 10 :=
    (le_mul_of_one_le_left (norm_nonneg a) (one_le_exp (by linarith))).trans ha
  have hb' : ‖b‖ ≤ pairRadius :=
    (le_mul_of_one_le_left (norm_nonneg b) (one_le_exp h₁)).trans hb
  have hz := abs_le.1 ((Complex.abs_im_le_norm a).trans ha')
  rw [flow_place j h₀ h₁ (p := highPoint a b) (by simp only [highPoint]; nlinarith)
    (by simp only [highPoint]; nlinarith [norm_nonneg b]) (fun u hu => ?_) hl,
    DottedBirth.flow_highPoint pairRadius h₀ h₁ ha hb hl]
  rw [DottedBirth.flow_highPoint pairRadius h₀ h₁ ha hb hu]
  refine (DottedBirth.highPoint_fst_neg ?_ _).le.trans (by norm_num)
  rw [norm_smul, norm_of_nonneg (exp_pos _).le]
  exact ((mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg hu.1)) (norm_nonneg a)).trans
    ha).trans (by norm_num)

theorem torus_mem_column (q : ℝ × ℂ) : torus q ∈ column := by
  have h := abs_le.1 ((Complex.abs_im_le_norm _).trans (DottedBirth.norm_torus_coord q.1).le)
  refine mem_column_of_cylinder ?_ ?_
  · simp only [torus, highPoint]
    nlinarith
  · have := two_le_pairRadius
    simp only [torus, highPoint]
    nlinarith [DottedBirth.norm_univUnitBall_lt q.2,
      norm_nonneg (OpenPartialHomeomorph.univUnitBall q.2)]

theorem torus_fst_bounds (q : ℝ × ℂ) : -2 ≤ (torus q).1 ∧ (torus q).1 < 0 := by
  obtain ⟨h1, h2⟩ := DottedBirth.re_bounds (DottedBirth.norm_torus_coord q.1).le
  refine ⟨?_, DottedBirth.highPoint_fst_neg
    ((DottedBirth.norm_torus_coord _).le.trans (by norm_num)) _⟩
  simp only [torus, highPoint]
  rw [le_div_iff_of_neg (by linarith)]
  linarith

/-- The solid tori keep away from the centre and lie in the low part. -/
theorem solidTorus_away (j : Fin k) (q : ℝ × ℂ) :
    exp (-5) ≤ ‖solidTorus j q‖ ∧ ‖solidTorus j q‖ < 1 ∧
      solidTorus j q ∈ lowBasin (flow k) 0 (fun i : Fin k => lowPair i) := by
  obtain ⟨h1, h2⟩ := torus_fst_bounds q
  have hn : ‖solidTorus j q‖ < 1 := by
    rw [solidTorus, norm_place, exp_lt_one_iff]
    linarith
  refine ⟨?_, hn, mem_lowBasin_iff.2 ⟨hn.trans (by norm_num), fun i => ?_⟩⟩
  · rw [solidTorus, norm_place, exp_le_exp]
    linarith
  rintro ⟨p, hp, e⟩
  obtain ⟨hc1, hc2⟩ := pairBowl_subset_cylinder pairRadius_pos hp
  obtain rfl : i = j := Fin.ext
    (eq_of_place_mem_column (mem_column_of_cylinder hc1 hc2) (torus_mem_column q) e)
  have e' := congrArg (unplace (i : ℕ)) e
  rw [solidTorus, unplace_place, unplace_place] at e'
  subst e'
  set a : ℂ := torusRadius • unitPoint q.1
  have hne : (torus q).1 ≠ -1 → False := by
    intro hy
    rcases (DottedBirth.mem_bowl_iff_profile pairRadius pairRadius_pos _).1 hp with
      h | ⟨-, t, ht, hv⟩
    · exact hy (congrArg Prod.fst h)
    rcases le_or_gt t 0 with h0 | h0
    · exact hy (ht.trans (DottedBirth.profile_of_nonpos pairRadius pairRadius_pos.le h0).1)
    · have := DottedBirth.monotone_profileRadius pairRadius pairRadius_pos h0.le
      rw [(DottedBirth.profile_of_nonpos pairRadius pairRadius_pos.le le_rfl).2, exp_zero, one_mul,
        ← hv] at this
      have hb := DottedBirth.norm_univUnitBall_lt q.2
      simp only [torus, highPoint] at this
      linarith [two_le_pairRadius]
  have hz : (torus q).2.1 = 0 := by
    rcases (DottedBirth.mem_bowl_iff_profile pairRadius pairRadius_pos _).1 hp with h | ⟨hz, -⟩
    exacts [congrArg (fun p : Space => p.2.1) h, hz]
  refine hne fun hy => ?_
  simp only [torus, highPoint] at hy hz
  have h1 : a.re - 1 ≠ 0 := by
    linarith [(DottedBirth.re_bounds (DottedBirth.norm_torus_coord q.1).le).2]
  rw [div_eq_iff h1] at hy
  change a.re + 1 = -1 * (a.re - 1) at hy
  have h0 : torusRadius • unitPoint q.1 = 0 := Complex.ext (show a.re = 0 by linarith) hz
  have := DottedBirth.norm_torus_coord q.1
  rw [h0, norm_zero] at this
  norm_num at this

/-- The orbits through the sphere are coordinates. -/
theorem isLocalDiffeomorphAt_orbit_sphere (t : ℝ) (q : SphereThree) :
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (orbitMap (flow k) (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4))) (t, q) := by
  have h0 : IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞
      (orbitMap (flow k) (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4))) ((0 : ℝ), q) := by
    refine (isLocalDiffeomorphAt_exp_smul ((0 : ℝ), q)).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show (-(3 / 4) : ℝ) < 0 by norm_num)),
      ((continuous_exp.comp continuous_fst).tendsto' ((0 : ℝ), q) 1 (by simp)).eventually
        (Iic_mem_nhds one_lt_two)] with w h1 h2
    exact flow_sphere w.2 h1 h2
  let T : (ℝ × SphereThree) ≃ₘ⟮𝓘(ℝ, ℝ).prod (𝓡 3), 𝓘(ℝ, ℝ).prod (𝓡 3)⟯ (ℝ × SphereThree) :=
    { toFun := fun w => (w.1 - t, w.2)
      invFun := fun w => (w.1 + t, w.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp
      contMDiff_toFun := (contMDiff_fst.sub contMDiff_const).prodMk contMDiff_snd
      contMDiff_invFun := (contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd }
  have hT : T (t, q) = ((0 : ℝ), q) := Prod.ext (sub_self t) rfl
  refine (((T.isLocalDiffeomorph (t, q)).comp (K := 𝓡 4) (P := EuclideanSpace ℝ (Fin 4))
    (g := orbitMap (flow k) Subtype.val) (hg := hT.symm ▸ h0)).comp (K := 𝓡 4)
      (P := EuclideanSpace ℝ (Fin 4)) (g := flow k t)
        (hg := (DottedModel.isLowSystem k).isFlow.isLocalDiffeomorph_time t _)
      ).congr_of_eventuallyEq (.of_forall fun w => ?_)
  change flow k w.1 w.2 = flow k t (flow k (w.1 - t) w.2)
  rw [← flow_add, add_sub_cancel]

/-- The orbits through a solid torus are coordinates. -/
theorem isLocalDiffeomorphAt_orbit_solidTorus (j : Fin k) (x : ℝ × ℝ × ℂ) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞
      (fun x : ℝ × ℝ × ℂ => flow k x.1 (solidTorus j x.2)) x := by
  obtain ⟨a, q⟩ := x
  set Φ : ℝ × ℝ × ℂ → Space := fun x => DottedBirth.flow pairRadius x.1 (torus x.2) with hΦ
  have hd := DottedBirth.contDiff_flow_comp pairRadius DottedBirth.contDiff_torus
  have hpl := (contDiff_place (j : ℕ)).comp hd
  have hinj : Injective (fderiv ℝ (place (j : ℕ) ∘ Φ) (0, q)) := by
    have hP := ((contDiff_place (j : ℕ)).differentiable (by simp) (Φ (0, q))).hasFDerivAt
    have hu := (contDiffAt_unplace (j : ℕ) (place_mem_chartSet (j : ℕ) (Φ (0, q))))
    rw [fderiv_comp _ hP.differentiableAt (hd.differentiable (by simp) _),
      ContinuousLinearMap.coe_comp]
    exact Injective.comp (g := fderiv ℝ (place (j : ℕ)) (Φ (0, q)))
      (injective_fderiv_of_leftInverse hP.differentiableAt (hu.differentiableAt (by simp))
        (.of_forall (unplace_place _)))
      (DottedBirth.injective_fderiv_flow_torus pairRadius two_le_pairRadius q)
  have h0 : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ × ℂ) (𝓡 4) ∞
      (fun x : ℝ × ℝ × ℂ => flow k x.1 (solidTorus j x.2)) ((0 : ℝ), q) := by
    refine IsLocalDiffeomorphAt.congr_of_eventuallyEq
      (f := place (j : ℕ) ∘ Φ) (isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
        hpl.contMDiff.contMDiffOn (mem_univ _) ?_) ?_
    · rw [mfderiv_eq_fderiv]
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        (f := ((fderiv ℝ (place (j : ℕ) ∘ Φ) (0, q) : ℝ × ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4)) :
          ℝ × ℝ × ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 4))) (by simp [Module.finrank_prod])).1 hinj⟩
    · have hl : 0 < log 2 := log_pos one_lt_two
      filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds (neg_lt_zero.2 hl) hl)] with x hx
      have ha : exp (-(-log 2)) * ‖torusRadius • unitPoint x.2.1‖ ≤ 1 / 10 := by
        rw [neg_neg, exp_log two_pos, DottedBirth.norm_torus_coord]
        norm_num
      have hb : exp (log 2) * ‖OpenPartialHomeomorph.univUnitBall x.2.2‖ ≤ pairRadius := by
        rw [exp_log two_pos]
        linarith [DottedBirth.norm_univUnitBall_lt x.2.2, two_le_pairRadius]
      simp only [solidTorus, comp_apply, hΦ, torus]
      rw [flow_place_highPoint j (neg_nonpos.2 hl.le) hl.le ha hb hx,
        DottedBirth.flow_highPoint pairRadius (neg_nonpos.2 hl.le) hl.le ha hb hx]
  let T : (ℝ × ℝ × ℂ) ≃ₘ⟮𝓘(ℝ, ℝ × ℝ × ℂ), 𝓘(ℝ, ℝ × ℝ × ℂ)⟯ (ℝ × ℝ × ℂ) :=
    { toFun := fun w => (w.1 - a, w.2)
      invFun := fun w => (w.1 + a, w.2)
      left_inv := fun w => by simp
      right_inv := fun w => by simp
      contMDiff_toFun := ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd).contMDiff
      contMDiff_invFun := ((contDiff_fst.add contDiff_const).prodMk contDiff_snd).contMDiff }
  have hT : T (a, q) = ((0 : ℝ), q) := Prod.ext (sub_self a) rfl
  refine (((T.isLocalDiffeomorph (a, q)).comp (K := 𝓡 4) (P := EuclideanSpace ℝ (Fin 4))
    (g := fun x : ℝ × ℝ × ℂ => flow k x.1 (solidTorus j x.2)) (hg := hT.symm ▸ h0)).comp
      (K := 𝓡 4) (P := EuclideanSpace ℝ (Fin 4)) (g := flow k a)
        (hg := (DottedModel.isLowSystem k).isFlow.isLocalDiffeomorph_time a _)
      ).congr_of_eventuallyEq (.of_forall fun w => ?_)
  change flow k w.1 _ = flow k a (flow k (w.1 - a) _)
  rw [← flow_add, add_sub_cancel]
  rfl

/-- Forwards the core of a solid torus stays in the pair. -/
theorem flow_core (j : Fin k) (t : ℝ) {a : ℝ} (ha : 0 ≤ a) :
    flow k a (solidTorus j (t, 0)) = place j (DottedBirth.flow pairRadius a (torus (t, 0))) ∧
      (DottedBirth.flow pairRadius a (torus (t, 0))).1 < 0 ∧
        DottedBirth.flow pairRadius a (torus (t, 0)) ∈ column := by
  have h1 : exp (-0) * ‖torusRadius • unitPoint t‖ ≤ 1 / 10 := by
    rw [DottedBirth.norm_torus_coord]; norm_num
  have h2 : exp a * ‖(0 : ℂ)‖ ≤ pairRadius := by simpa using pairRadius_pos.le
  have e := DottedBirth.flow_highPoint pairRadius le_rfl ha h1 h2 ⟨ha, le_rfl⟩
  have hn : ‖exp (-a) • torusRadius • unitPoint t‖ ≤ 1 / 20 := by
    rw [norm_smul, DottedBirth.norm_torus_coord, norm_of_nonneg (exp_pos _).le]
    linarith [exp_le_one_iff.2 (neg_nonpos.2 ha)]
  have hz := abs_le.1 ((Complex.abs_im_le_norm _).trans hn)
  simp only [solidTorus, torus, OpenPartialHomeomorph.univUnitBall_apply_zero]
  rw [flow_place_highPoint j le_rfl ha h1 h2 ⟨ha, le_rfl⟩, e]
  refine ⟨rfl, DottedBirth.highPoint_fst_neg (hn.trans (by norm_num)) _, ?_⟩
  refine mem_column_of_cylinder ?_ ?_
  · simp only [highPoint]
    nlinarith
  · simp [highPoint]
    positivity

/-- The orbits through the sphere and the solid tori exhibit the surgery. -/
theorem isFlowSurgery_flow :
    IsFlowSurgery (flow k) (Link.unlink k) (fun i => tube (i : ℕ))
      (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) fun i => solidTorus (i : ℕ) where
  tubes := isOpenTubeFamily_tube
  exterior_localDiffeomorph q _ t := isLocalDiffeomorphAt_orbit_sphere t q
  exterior_injective := by
    rintro ⟨s, a⟩ - ⟨s', b⟩ - h
    change flow k s a = flow k s' b at h
    have hab : flow k (-s + s') b = (a : EuclideanSpace ℝ (Fin 4)) := by
      rw [flow_add, ← h, ← flow_add, neg_add_cancel, flow_zero]
    have := eq_of_norm_eq_one (k := k) (x := (b : EuclideanSpace ℝ (Fin 4))) (s := -s + s')
      (t := 0) (by rw [hab]; exact norm_eq_of_mem_sphere a)
      (by rw [flow_zero]; exact norm_eq_of_mem_sphere b)
    rw [this, flow_zero] at hab
    exact Prod.ext (by linarith) (Subtype.ext hab.symm)
  solid_localDiffeomorph i x := isLocalDiffeomorphAt_orbit_solidTorus i x
  solid_periodic i t z := by simp [solidTorus, torus, unitPoint_add_one]
  gluing i t u r hr := by
    obtain ⟨c, hc0, hc1, e₁, e₂⟩ := DottedBirth.exists_torus_eq t u hr
    obtain ⟨l, hl⟩ := exists_flow_eq_tube (k := k) i (u, r * unitPoint t)
    have hc : 0 ≤ -log c := neg_nonneg.2 (log_nonpos hc0.le hc1)
    have e : flow k (-log c) (solidTorus i (t, r * unitPoint u)) =
        place i (slab (u, r * unitPoint t)) := by
      rw [solidTorus, e₁, e₂, flow_place_highPoint (k := k) i le_rfl hc
        (by rw [DottedBirth.norm_torus_coord]; norm_num) ?_ ⟨hc, le_rfl⟩, neg_neg, exp_log hc0,
        exp_neg, exp_log hc0, smul_smul c⁻¹, inv_mul_cancel₀ hc0.ne', one_smul]
      rw [exp_neg, exp_log hc0, norm_smul, norm_unitPoint, mul_one, norm_of_nonneg hc0.le,
        inv_mul_cancel₀ hc0.ne']
      linarith [two_le_pairRadius]
    refine ⟨-(l + -log c), ?_⟩
    rw [← hl, ← e, ← flow_add, ← flow_add, add_assoc, neg_add_cancel, flow_zero]
  core_eq_imp i j t u a h := by
    have key : ∀ {i j : Fin k} {t u a : ℝ}, 0 ≤ a →
        flow k a (solidTorus i (t, 0)) = solidTorus j (u, 0) →
        a = 0 ∧ i = j ∧ ∃ n : ℤ, u = t + n := by
      intro i j t u a ha h
      obtain ⟨e, -, hc⟩ := flow_core i t ha
      rw [e, solidTorus] at h
      obtain rfl : i = j := Fin.ext (eq_of_place_mem_column hc (torus_mem_column _) h)
      have h' := congrArg (unplace (i : ℕ)) h
      rw [unplace_place, unplace_place] at h'
      obtain ⟨h1, h2⟩ := DottedBirth.flow_core_eq_core pairRadius pairRadius_pos.le h'
      exact ⟨h1, rfl, h2⟩
    rcases le_total 0 a with ha | ha
    · exact key ha h
    · obtain ⟨h1, h2, n, h3⟩ := key (neg_nonneg.2 ha) (i := j) (j := i) (t := u) (u := t)
        (by rw [← h, ← flow_add, neg_add_cancel, flow_zero])
      exact ⟨neg_eq_zero.1 h1, h2.symm, -n, by rw [h3]; push_cast; ring⟩
  core_notMem i t a := by
    rintro ⟨q, -, hq⟩
    have hn : ‖(q : EuclideanSpace ℝ (Fin 4))‖ = 1 := norm_eq_of_mem_sphere q
    rcases le_total 0 a with ha | ha
    · obtain ⟨e, hy, -⟩ := flow_core (k := k) i t ha
      rw [hq, e, norm_place, exp_eq_one_iff] at hn
      linarith
    · have h := le_norm_flow (k := k) (x := (q : EuclideanSpace ℝ (Fin 4)))
        (hn.symm ▸ radialRadius_lt_one) (neg_nonneg.2 ha)
      rw [hn, hq, ← flow_add, neg_add_cancel, flow_zero] at h
      exact h.not_gt (solidTorus_away (k := k) i _).2.1

/-- The core of a solid torus does not run into a lower zero. -/
theorem not_tendsto_lowPair_core (i : Fin k) (t : ℝ) (j : Fin k) :
    ¬ Tendsto (fun a => flow k a (solidTorus i (t, 0))) atTop (𝓝 (lowPair j)) := by
  intro h
  refine lowPair_ne_highPair j i (tendsto_nhds_unique h ?_)
  have he : Tendsto (fun a => exp (-a) • torusRadius • unitPoint t) atTop (𝓝 0) := by
    simpa using tendsto_exp_neg_atTop_nhds_zero.smul_const (torusRadius • unitPoint t)
  have hc : ContinuousAt (fun a : ℂ => place (i : ℕ) (highPoint a 0)) 0 := by
    refine (contDiff_place (i : ℕ)).continuous.continuousAt.comp ?_
    simp only [highPoint]
    exact ((Complex.continuous_re.continuousAt.add continuousAt_const).div
      (Complex.continuous_re.continuousAt.sub continuousAt_const) (by simp)).prodMk
        (Complex.continuous_im.continuousAt.prodMk continuousAt_const)
  have h' := hc.tendsto.comp he
  rw [show place (i : ℕ) (highPoint 0 0) = highPair i by simp [highPair, highPoint]] at h'
  refine h'.congr' ((eventually_ge_atTop 0).mono fun a ha => ?_)
  simp only [solidTorus, torus, OpenPartialHomeomorph.univUnitBall_apply_zero, comp_apply]
  rw [flow_place_highPoint i le_rfl ha (by rw [DottedBirth.norm_torus_coord]; norm_num)
    (by simpa using pairRadius_pos.le) ⟨ha, le_rfl⟩, smul_zero]

/-- An orbit of the low part other than the centre and those into the lower zeros crosses the
sphere or is a core. -/
theorem mem_surgeryOrbits {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ lowBasin (flow k) 0 (fun j : Fin k => lowPair j)) (hx0 : x ≠ 0)
    (hv : ∀ j : Fin k, ¬ Tendsto (fun t => flow k t x) atTop (𝓝 (lowPair j))) :
    x ∈ surgeryOrbits (flow k) (Link.unlink k)
      (Subtype.val : SphereThree → EuclideanSpace ℝ (Fin 4)) fun i => solidTorus (i : ℕ) := by
  obtain ⟨h3, hb⟩ := mem_lowBasin_iff.1 hx
  rcases exists_norm_eq_one_or (k := k) h3 hx0 with ⟨t, ht⟩ | ⟨j, p, hp, rfl, -, hpv, hlim | hlim⟩
  · let q : SphereThree := ⟨flow k t x, mem_sphere_zero_iff_norm.2 ht⟩
    refine ⟨q, .inl ⟨q, ?_, rfl⟩, -t, by simp [q, ← flow_add, flow_zero]⟩
    rw [mem_compl_iff, sphereImage_unlink, notMem_rims_iff]
    exact flow_mem_lowBasin hx t
  · exact absurd hlim (hv j)
  -- the orbit follows the pair down the axis into the zero of index two
  have hy : ∀ u, 0 ≤ u → (DottedBirth.flow pairRadius u p).1 ≤ 18 / 5 := by
    by_contra! h
    obtain ⟨u, hu, h⟩ := h
    have h0 : p.1 ≤ 7 / 2 := by
      by_contra! h0
      obtain ⟨T, -, e⟩ := exists_flow_place_down (k := k) j h0.le h3
      have h' : 1 < ‖flow k T (place j p)‖ := by
        rw [e, norm_place]; exact one_lt_exp_iff.2 (by norm_num)
      have hlim' := hlim.norm
      obtain ⟨w, hw, hw'⟩ := ((hlim'.eventually (gt_mem_nhds (show ‖highPair (j : ℕ)‖ < 1 by
        rw [highPair, norm_place, exp_lt_one_iff]; norm_num))).and (eventually_ge_atTop T)).exists
      have := le_norm_flow (k := k) (radialRadius_lt_one.trans h') (sub_nonneg.2 hw')
      rw [← flow_add, sub_add_cancel] at this
      linarith
    obtain ⟨w, hw, he : (DottedBirth.flow pairRadius w p).1 = 7 / 2⟩ :=
      intermediate_value_Icc hu (fun v _ =>
        (DottedBirth.hasDerivAt_height pairRadius p v).continuousAt.continuousWithinAt)
        (show (7 / 2 : ℝ) ∈ Icc _ _ from ⟨by simpa [DottedBirth.flow_zero] using h0, by linarith⟩)
    have hbelow : ∀ v ∈ Icc 0 w, (DottedBirth.flow pairRadius v p).1 ≤ 18 / 5 := fun v hv => by
      by_contra! h
      have := DottedBirth.height_add_le pairRadius p hv.2 (by nlinarith) (by linarith)
      linarith [hv.2]
    have h' : 1 < ‖flow k w (place j p)‖ := by
      rw [flow_place j le_rfl hw.1 hp.1 hp.2 hbelow (right_mem_Icc.2 hw.1), norm_place, he]
      exact one_lt_exp_iff.2 (by norm_num)
    obtain ⟨v, hv1, hv2⟩ := ((hlim.norm.eventually (gt_mem_nhds (show ‖highPair (j : ℕ)‖ < 1 by
      rw [highPair, norm_place, exp_lt_one_iff]; norm_num))).and (eventually_ge_atTop w)).exists
    have := le_norm_flow (k := k) (radialRadius_lt_one.trans h') (sub_nonneg.2 hv2)
    rw [← flow_add, sub_add_cancel] at this
    linarith
  have hflow : ∀ u, 0 ≤ u →
      flow k u (place j p) = place j (DottedBirth.flow pairRadius u p) := fun u hu =>
    flow_place j le_rfl hu hp.1 hp.2 (fun v hv => hy v hv.1) (right_mem_Icc.2 hu)
  have hpair : Tendsto (fun u => DottedBirth.flow pairRadius u p) atTop (𝓝 (-1, 0, 0)) := by
    have h' := ((contDiffAt_unplace (j : ℕ) (place_mem_chartSet _ _)).continuousAt.tendsto.comp
      (show Tendsto (fun u => flow k u (place j p)) atTop (𝓝 (place j (-1, 0, 0))) from hlim))
    rw [unplace_place] at h'
    refine h'.congr' ((eventually_ge_atTop 0).mono fun u hu => ?_)
    simp [hflow u hu, unplace_place]
  have hc : ContinuousAt (fun p : Space => (highCoord p).1) (-1, 0, 0) := by
    simp only [highCoord]
    exact (Complex.continuous_ofReal.continuousAt.comp
      ((continuousAt_fst.add continuousAt_const).div
      (continuousAt_fst.sub continuousAt_const) (by norm_num))).add
      ((Complex.continuous_ofReal.continuousAt.comp continuous_snd.fst.continuousAt).mul
        continuousAt_const)
  have hA : Tendsto (fun u => ‖(highCoord (DottedBirth.flow pairRadius u p)).1‖) atTop (𝓝 0) := by
    simpa [highCoord] using (hc.tendsto.comp hpair).norm
  obtain ⟨T, ⟨hTa, hTy⟩, hT0⟩ := (((hA.eventually
    (ge_mem_nhds (show (0 : ℝ) < 1 / 20 by norm_num))).and
    (((continuous_fst.tendsto _).comp hpair).eventually (eventually_ne_nhds
      (show (-1 : ℝ) ≠ 1 by norm_num)))).and (eventually_ge_atTop 0)).exists
  set P := DottedBirth.flow pairRadius T p
  set a := (highCoord P).1
  have hP : P = highPoint a 0 := by
    have := DottedBirth.highPoint_highCoord hTy
    rwa [show (highCoord P).2 = 0 from DottedBirth.flow_plane_eq_zero pairRadius hpv T, eq_comm]
      at this
  have ha0 : a ≠ 0 := by
    intro h0
    have e : flow k T (place j p) = highPair j := by
      rw [hflow T hT0]
      change place j P = place j (-1, 0, 0)
      rw [hP, h0]
      simp [highPoint]
    refine (mem_lowBasin_iff.1 (flow_mem_lowBasin hx T)).2 j ?_
    rw [e]
    exact ⟨_, DottedBirth.plateau_mem_bowl pairRadius (v := 0) (by simp [pairRadius_pos.le]), rfl⟩
  set l := log ((1 / 20) / ‖a‖)
  have hn := norm_pos_iff.2 ha0
  have hl : 0 ≤ l := log_nonneg ((one_le_div hn).2 hTa)
  refine ⟨solidTorus j (a.arg / (2 * π), 0), .inr (mem_iUnion.2 ⟨j, _, rfl⟩), -T + l, ?_⟩
  rw [flow_add, (flow_core j _ hl).1]
  have e : DottedBirth.flow pairRadius l (torus (a.arg / (2 * π), 0)) = P := by
    rw [torus, OpenPartialHomeomorph.univUnitBall_apply_zero,
      DottedBirth.flow_highPoint pairRadius le_rfl hl
        (by rw [DottedBirth.norm_torus_coord]; norm_num) (by simpa using pairRadius_pos.le)
        ⟨hl, le_rfl⟩, hP, smul_zero]
    congr 1
    rw [exp_neg, exp_log (by positivity), smul_smul, torusRadius]
    conv_rhs => rw [← norm_mul_unitPoint_arg a]
    rw [Complex.real_smul]
    congr 1
    push_cast
    field_simp
  rw [e, ← hflow T hT0, ← flow_add, neg_add_cancel, flow_zero]

end Canon.DottedModel

end
