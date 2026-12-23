import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.Dotted.Bowl
import Canon.Other.Proofs.Lemmas.Manifold.SurfacePatch.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CoreFinger
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Orbits past the zero of index two

Near the zero of index two the field of a cancelling pair is linear in the coordinates
`a = (y + 1)/(y - 1) + iz` and `b = v`. The orbits through the solid torus `‖a‖ = 1/20, ‖b‖ < 1`
are, off its core, those through the slab `‖a‖ < 1/20, ‖b‖ = 1` less its core, with the two circle
factors exchanged; all those of the slab rise above the box.

## Main definitions

* `Canon.DottedBirth.highPoint`, `Canon.DottedBirth.highCoord`: the linear coordinates;
* `Canon.DottedBirth.slab`, `Canon.DottedBirth.torus`: the two solid tori;
* `Canon.DottedBirth.exit R`: the place where an orbit of the slab rises.

## Main results

* `Canon.DottedBirth.exists_torus_eq`: the exchange of the circle factors;
* `Canon.DottedBirth.exit_eq_imp`, `Canon.DottedBirth.bijective_fderiv_exit`: the exit embeds.
-/

noncomputable section

open Set Filter Real Metric Function
open scoped ContDiff Topology

namespace Canon.DottedBirth

variable (R : ℝ)

/-- A curve with the field as velocity between two times is an orbit there. -/
theorem eqOn_flow {γ : ℝ → Space} {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (hγ : ∀ t ∈ Icc a b, HasDerivAt γ (field R (γ t)) t) :
    EqOn (fun t => flow R t (γ 0)) γ (Icc a b) := by
  obtain ⟨K, hK⟩ := (((contDiff_field R).sub (contDiff_const (c := ((1, 0, 0) : Space)))).of_le
    (by simp : (1 : ℕ∞ω) ≤ ∞)).lipschitzWith_of_hasCompactSupport
      (hasCompactSupport_sub_vertical R) one_ne_zero
  have hV : LipschitzWith K (field R) := LipschitzWith.of_dist_le_mul fun x y => by
    simpa [dist_sub_right] using hK.dist_le_mul x y
  exact Canon.eqOn_flow hV (flow_zero R) (hasDerivAt_flow R) ha hb hγ

/-- Above the box an orbit is vertical, for as long as it stays above. -/
theorem flow_of_high {p : Space} (hp : 3 ≤ p.1) {t : ℝ} (ht : 3 ≤ p.1 + t) :
    flow R t p = (p.1 + t, p.2.1, p.2.2) := by
  have h := eqOn_flow R (γ := fun u => ((p.1 + u, p.2.1, p.2.2) : Space)) (min_le_left 0 t)
    (le_max_left 0 t) (fun u hu => by
      have h3 : 3 ≤ p.1 + u := by
        rcases min_choice 0 t with e | e <;> rw [e] at hu <;> linarith [hu.1]
      rw [field_eq_vertical (p := (p.1 + u, p.2.1, p.2.2)) (cut_eq_zero (.inl (by nlinarith)))]
      exact ((hasDerivAt_id u).const_add _).prodMk ((hasDerivAt_const _ _).prodMk
        (hasDerivAt_const _ _)))
    (show t ∈ Icc _ _ from ⟨min_le_right _ _, le_max_right _ _⟩)
  simpa using h

/-- The linear coordinates at the zero of index two, read in `(y, z, v)`. -/
def highPoint (a b : ℂ) : Space := ((a.re + 1) / (a.re - 1), a.im, b)

/-- The linear coordinates at the zero of index two. -/
def highCoord (p : Space) : ℂ × ℂ :=
  (((p.1 + 1) / (p.1 - 1) : ℝ) + (p.2.1 : ℂ) * Complex.I, p.2.2)

theorem re_bounds {a : ℂ} {r : ℝ} (ha : ‖a‖ ≤ r) : -r ≤ a.re ∧ a.re ≤ r :=
  abs_le.1 ((Complex.abs_re_le_norm a).trans ha)

theorem highCoord_highPoint {a : ℂ} (ha : a.re ≠ 1) (b : ℂ) :
    highCoord (highPoint a b) = (a, b) := by
  have h := sub_ne_zero.2 ha
  have e : ((a.re + 1) / (a.re - 1) + 1) / ((a.re + 1) / (a.re - 1) - 1) = a.re := by
    field_simp
    ring
  simp only [highCoord, highPoint, e, Complex.re_add_im]

theorem highPoint_highCoord {p : Space} (h : p.1 ≠ 1) :
    highPoint (highCoord p).1 (highCoord p).2 = p := by
  have h1 := sub_ne_zero.2 h
  have e : ((p.1 + 1) / (p.1 - 1) + 1) / ((p.1 + 1) / (p.1 - 1) - 1) = p.1 := by
    field_simp
    ring
  simp only [highPoint, highCoord, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_zero,
    add_zero, zero_add, e]

theorem highPoint_fst_neg {a : ℂ} (ha : ‖a‖ ≤ 1 / 2) (b : ℂ) : (highPoint a b).1 < 0 := by
  obtain ⟨h1, h2⟩ := re_bounds ha
  exact div_neg_of_pos_of_neg (by linarith) (by linarith)

theorem cut_highPoint {a b : ℂ} (ha : ‖a‖ ≤ 1 / 10) (hb : ‖b‖ ≤ R) :
    cut R (highPoint a b) = 1 := by
  obtain ⟨h1, h2⟩ := re_bounds ha
  refine cut_eq_one ?_ ?_ hb
  · simp only [highPoint, div_pow]
    rw [div_le_iff₀ (by nlinarith)]
    nlinarith
  · have := abs_le.1 ((Complex.abs_im_le_norm a).trans ha)
    simp only [highPoint]
    nlinarith

/-- Near the zero of index two the flow is linear. -/
theorem flow_highPoint {a b : ℂ} {l₀ l₁ l : ℝ} (h₀ : l₀ ≤ 0) (h₁ : 0 ≤ l₁)
    (ha : exp (-l₀) * ‖a‖ ≤ 1 / 10) (hb : exp l₁ * ‖b‖ ≤ R) (hl : l ∈ Icc l₀ l₁) :
    flow R l (highPoint a b) = highPoint (exp (-l) • a) (exp l • b) := by
  have h := eqOn_flow R (γ := fun u => highPoint (exp (-u) • a) (exp u • b)) h₀ h₁
    (fun u hu => ?_) hl
  · simpa using h
  have hA : ‖exp (-u) • a‖ ≤ 1 / 10 := by
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.2 (neg_le_neg hu.1)) (norm_nonneg a)).trans ha
  have hB : ‖exp u • b‖ ≤ R := by
    rw [norm_smul, norm_of_nonneg (exp_pos _).le]
    exact (mul_le_mul_of_nonneg_right (exp_le_exp.2 hu.2) (norm_nonneg b)).trans hb
  rw [field_eq_of_cut_eq_one (cut_highPoint R hA hB)]
  have hne : exp (-u) * a.re - 1 ≠ 0 := by
    have := (re_bounds hA).2
    rw [Complex.smul_re, smul_eq_mul] at this
    linarith
  have he : HasDerivAt (fun u => exp (-u)) (-exp (-u)) u := by
    simpa using (hasDerivAt_neg u).exp
  simp only [highPoint, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul]
  refine HasDerivAt.prodMk ?_ (HasDerivAt.prodMk ?_ ?_)
  · refine (((he.mul_const a.re).add_const 1).fun_div ((he.mul_const a.re).sub_const 1)
      hne).congr_deriv ?_
    field_simp
    ring
  · exact (he.mul_const a.im).congr_deriv (by ring)
  · simpa [Complex.real_smul] using (hasDerivAt_exp u).smul_const b

/-- The radius of the solid torus around the stable sphere at the zero of index two. -/
def torusRadius : ℝ := 1 / 20

/-- The slab about the circle `‖b‖ = 1` of the unstable plane. -/
def slab (q : ℝ × ℂ) : Space :=
  highPoint (torusRadius • OpenPartialHomeomorph.univUnitBall q.2) (unitPoint q.1)

/-- The solid torus about the circle `‖a‖ = 1/20` of the stable plane. -/
def torus (q : ℝ × ℂ) : Space :=
  highPoint (torusRadius • unitPoint q.1) (OpenPartialHomeomorph.univUnitBall q.2)

theorem norm_univUnitBall_lt (w : ℂ) : ‖OpenPartialHomeomorph.univUnitBall w‖ < 1 :=
  mem_ball_zero_iff.1 (OpenPartialHomeomorph.univUnitBall.map_source (mem_univ w))

theorem norm_slab_coord_lt (w : ℂ) :
    ‖torusRadius • OpenPartialHomeomorph.univUnitBall w‖ < 1 / 20 := by
  rw [norm_smul, torusRadius, norm_of_nonneg (by norm_num)]
  linarith [norm_univUnitBall_lt w]

theorem norm_torus_coord (t : ℝ) : ‖torusRadius • unitPoint t‖ = 1 / 20 := by
  rw [norm_smul, torusRadius, norm_of_nonneg (by norm_num), norm_unitPoint, mul_one]

/-- A point of the punctured torus and one of the punctured slab differ by an exchange of
expansion and contraction. -/
theorem exists_torus_eq (t u : ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧
      torus (t, r * unitPoint u) = highPoint (torusRadius • unitPoint t) (c • unitPoint u) ∧
        slab (u, r * unitPoint t) = highPoint (c • torusRadius • unitPoint t) (unitPoint u) := by
  set c : ℝ := (√(1 + r ^ 2))⁻¹ * r with hc
  have hc0 : 0 < c := by positivity
  have hφ : ∀ s, OpenPartialHomeomorph.univUnitBall ((r : ℂ) * unitPoint s) = c • unitPoint s := by
    intro s
    rw [OpenPartialHomeomorph.univUnitBall_apply, norm_mul, norm_unitPoint, mul_one,
      Complex.norm_real, norm_of_nonneg hr.le, hc, mul_smul, Complex.real_smul (x := r)]
  refine ⟨c, hc0, ?_, by rw [torus, hφ], by rw [slab, hφ, smul_comm]⟩
  have := norm_univUnitBall_lt ((r : ℂ) * unitPoint u)
  rw [hφ, norm_smul, norm_unitPoint, mul_one, norm_of_nonneg hc0.le] at this
  exact this.le

/-- The orbits of the closed slab all rise above height four by one time. -/
theorem exists_riseTime : ∃ T, 2 ≤ R → ∀ a b : ℂ, ‖a‖ ≤ 1 / 20 → ‖b‖ = 1 →
    4 < (flow R T (highPoint a b)).1 := by
  by_cases hR : 2 ≤ R
  swap; · exact ⟨0, fun h => absurd h hR⟩
  set K : Set (ℂ × ℂ) := closedBall (0 : ℂ) (1 / 20) ×ˢ sphere (0 : ℂ) 1 with hK
  have hmono : ∀ p : Space, ∀ {s t : ℝ}, s ≤ t → 4 < (flow R s p).1 → 4 < (flow R t p).1 := by
    intro p s t hst h
    linarith [height_add_le R p hst (by nlinarith) (by linarith)]
  have hU : ∀ n : ℕ, IsOpen {x : ℂ × ℂ | x.1.re < 1 ∧ 4 < (flow R n (highPoint x.1 x.2)).1} := by
    intro n
    have hc : Continuous fun p : Space => (flow R n p).1 :=
      ((contDiff_flow R).continuous.comp (continuous_const.prodMk continuous_id)).fst
    refine ContinuousOn.isOpen_inter_preimage (s := {x : ℂ × ℂ | x.1.re < 1}) ?_
      (isOpen_lt (by fun_prop) continuous_const) isOpen_Ioi
    refine hc.comp_continuousOn (ContinuousOn.prodMk ?_ (by fun_prop))
    refine ContinuousOn.div (by fun_prop) (by fun_prop) fun x hx => ?_
    simp only [mem_ofPred_eq] at hx
    exact (sub_neg.2 hx).ne
  have hcov : K ⊆ ⋃ n : ℕ,
      {x : ℂ × ℂ | x.1.re < 1 ∧ 4 < (flow R n (highPoint x.1 x.2)).1} := by
    intro x hx
    obtain ⟨hx1, hx2⟩ := hx
    rw [mem_closedBall_zero_iff] at hx1
    rw [mem_sphere_zero_iff_norm] at hx2
    have hv : (highPoint x.1 x.2).2.2 ≠ 0 := norm_ne_zero_iff.1 (by simp [highPoint, hx2])
    rcases tendsto_atTop_trichotomy R (by linarith) (highPoint x.1 x.2) with h | ⟨h, -⟩
    · obtain ⟨t, ht⟩ := (h.eventually_gt_atTop 4).exists
      exact mem_iUnion.2 ⟨⌈t⌉₊, by linarith [(re_bounds hx1).2], hmono _ (Nat.le_ceil t) ht⟩
    · exact absurd h hv
  obtain ⟨n, hn⟩ := ((isCompact_closedBall (0 : ℂ) (1 / 20)).prod
    (isCompact_sphere (0 : ℂ) 1)).elim_directed_cover _ hU hcov
    (Monotone.directed_le fun m n hmn x hx => ⟨hx.1, hmono _ (Nat.cast_le.2 hmn) hx.2⟩)
  · exact ⟨n, fun _ a b ha hb => (hn (show (a, b) ∈ K from
      ⟨mem_closedBall_zero_iff.2 ha, mem_sphere_zero_iff_norm.2 hb⟩)).2⟩

/-- A time by which the slab has risen. -/
def riseTime : ℝ := (exists_riseTime R).choose

/-- The place `(z, v)` where an orbit of the slab rises. -/
def exit (q : ℝ × ℂ) : ℝ × ℂ := (flow R (riseTime R) (slab q)).2

theorem four_lt_flow_slab (hR : 2 ≤ R) (q : ℝ × ℂ) : 4 < (flow R (riseTime R) (slab q)).1 :=
  (exists_riseTime R).choose_spec hR _ _ (norm_slab_coord_lt q.2).le (norm_unitPoint q.1)

theorem slab_mem_cylinder (q : ℝ × ℂ) :
    (slab q).2.1 ^ 2 ≤ 5 ∧ ‖(slab q).2.2‖ ^ 2 ≤ R ^ 2 + 1 := by
  have h := abs_le.1 ((Complex.abs_im_le_norm _).trans (norm_slab_coord_lt q.2).le)
  refine ⟨?_, ?_⟩
  · simp only [slab, highPoint]
    nlinarith
  · simp only [slab, highPoint, norm_unitPoint]
    nlinarith

/-- The orbit of a point of the slab reaches height three, first at a positive time, at its
exit. -/
theorem exists_flow_slab_eq (hR : 2 ≤ R) (q : ℝ × ℂ) :
    ∃ t, 0 < t ∧ flow R t (slab q) = (3, exit R q) ∧
      ∀ u ∈ Icc 0 t, (flow R u (slab q)).1 ≤ 3 := by
  set T := riseTime R with hT
  have h4 := four_lt_flow_slab R hR q
  set Y := (flow R T (slab q)).1 with hY
  have e : flow R (T - (Y - 3)) (slab q) = (3, exit R q) := by
    rw [show T - (Y - 3) = -(Y - 3) + T by ring, flow_add,
      flow_of_high R (by linarith) (by linarith)]
    exact Prod.ext (by simp [← hY]) rfl
  have h0 : (slab q).1 < 0 :=
    highPoint_fst_neg ((norm_slab_coord_lt q.2).le.trans (by norm_num)) _
  refine ⟨_, ?_, e, fun u hu => ?_⟩
  · by_contra! hneg
    have := height_add_le R (slab q) hneg (by rw [e]; norm_num) (by rw [e]; norm_num)
    rw [e, flow_zero] at this
    linarith
  · by_contra! h
    have := height_add_le R (slab q) hu.2 (by nlinarith) (by linarith)
    rw [e] at this
    linarith [hu.2]

theorem contDiff_slab : ContDiff ℝ ∞ slab := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => torusRadius • OpenPartialHomeomorph.univUnitBall q.2 :=
    (OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_snd).const_smul _
  have hre := Complex.reCLM.contDiff.comp h
  refine ((hre.add contDiff_const).div (hre.sub contDiff_const) fun q => ?_).prodMk
    ((Complex.imCLM.contDiff.comp h).prodMk (contDiff_unitPoint.comp contDiff_fst))
  have := (re_bounds (norm_slab_coord_lt q.2).le).2
  simp only [comp_apply, Complex.reCLM_apply]
  linarith

theorem contDiff_torus : ContDiff ℝ ∞ torus := by
  have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => torusRadius • unitPoint q.1 :=
    (contDiff_unitPoint.comp contDiff_fst).const_smul _
  have hre := Complex.reCLM.contDiff.comp h
  refine ((hre.add contDiff_const).div (hre.sub contDiff_const) fun q => ?_).prodMk
    ((Complex.imCLM.contDiff.comp h).prodMk
      (OpenPartialHomeomorph.contDiff_univUnitBall.comp contDiff_snd))
  have := (re_bounds (norm_torus_coord q.1).le).2
  simp only [comp_apply, Complex.reCLM_apply]
  linarith

theorem contDiff_exit : ContDiff ℝ ∞ (exit R) :=
  contDiff_snd.comp ((contDiff_flow R).comp (contDiff_const.prodMk contDiff_slab))

theorem exit_periodic (θ : ℝ) (w : ℂ) : exit R (θ + 1, w) = exit R (θ, w) := by
  simp only [exit, slab, unitPoint_add_one]

/-- The plane's length never decreases along an orbit. -/
theorem monotone_planeSq (p : Space) : Monotone fun t => ‖(flow R t p).2.2‖ ^ 2 :=
  monotone_of_deriv_nonneg (fun t => (hasDerivAt_planeSq R p t).differentiableAt) fun t => by
    rw [(hasDerivAt_planeSq R p t).deriv]
    exact mul_nonneg (mul_nonneg zero_le_two (cut_nonneg _)) (sq_nonneg _)

theorem exists_int_of_unitPoint_eq {s t : ℝ} (h : unitPoint s = unitPoint t) :
    ∃ n : ℤ, s = t + n := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.ext h :
    Circle.exp (2 * π * s) = Circle.exp (2 * π * t))
  exact ⟨m, mul_left_cancel₀ two_pi_pos.ne' (hm.trans (by ring))⟩

theorem slab_injective {q q' : ℝ × ℂ} (h : slab q = slab q') :
    q.2 = q'.2 ∧ ∃ n : ℤ, q'.1 = q.1 + n := by
  have hne : ∀ q : ℝ × ℂ, (torusRadius • OpenPartialHomeomorph.univUnitBall q.2).re ≠ 1 := fun q =>
    ((re_bounds (norm_slab_coord_lt q.2).le).2.trans_lt (by norm_num)).ne
  have h' := congrArg highCoord h
  rw [slab, slab, highCoord_highPoint (hne q), highCoord_highPoint (hne q'), Prod.mk.injEq] at h'
  refine ⟨OpenPartialHomeomorph.univUnitBall.injOn (mem_univ _) (mem_univ _)
    (smul_right_injective ℂ (show torusRadius ≠ 0 by norm_num [torusRadius]) h'.1), ?_⟩
  exact exists_int_of_unitPoint_eq h'.2.symm

/-- An orbit meets the slab once. -/
theorem flow_slab_eq_slab (hR : 2 ≤ R) {q q' : ℝ × ℂ} {t : ℝ} (h : flow R t (slab q) = slab q') :
    t = 0 ∧ q.2 = q'.2 ∧ ∃ n : ℤ, q'.1 = q.1 + n := by
  have key : ∀ {q q' : ℝ × ℂ} {t : ℝ}, 0 ≤ t → flow R t (slab q) = slab q' → t = 0 := by
    intro q q' t ht h
    by_contra hne
    set δ := min t (log 2)
    have hδ : 0 < δ := lt_min (lt_of_le_of_ne ht (Ne.symm hne)) (log_pos one_lt_two)
    have e := flow_highPoint R (a := torusRadius • OpenPartialHomeomorph.univUnitBall q.2)
      (b := unitPoint q.1) (l := δ) le_rfl hδ.le
      (by rw [neg_zero, exp_zero, one_mul]; linarith [norm_slab_coord_lt q.2])
      (by
        rw [norm_unitPoint, mul_one]
        exact ((exp_le_exp.2 (min_le_right t (log 2))).trans_eq (exp_log two_pos)).trans hR)
      ⟨hδ.le, le_rfl⟩
    have hm : ‖(flow R δ (slab q)).2.2‖ ^ 2 ≤ ‖(flow R t (slab q)).2.2‖ ^ 2 :=
      monotone_planeSq R (slab q) (min_le_left t (log 2))
    rw [h, show slab q = highPoint (torusRadius • OpenPartialHomeomorph.univUnitBall q.2)
      (unitPoint q.1) from rfl, e] at hm
    simp only [slab, highPoint, norm_smul, norm_unitPoint, mul_one, one_pow,
      norm_of_nonneg (exp_pos _).le] at hm
    nlinarith [one_lt_exp_iff.2 hδ]
  suffices t = 0 by
    subst this
    rw [flow_zero] at h
    exact ⟨rfl, slab_injective h⟩
  rcases le_total 0 t with ht | ht
  · exact key ht h
  · exact neg_eq_zero.1 (key (neg_nonneg.2 ht) (q := q') (q' := q)
      (by rw [← h, ← flow_add, neg_add_cancel, flow_zero]))

/-- Different orbits of the slab rise at different places. -/
theorem exit_eq_imp (hR : 2 ≤ R) {q q' : ℝ × ℂ} (h : exit R q = exit R q') :
    q.2 = q'.2 ∧ ∃ n : ℤ, q'.1 = q.1 + n := by
  obtain ⟨t, -, ht, -⟩ := exists_flow_slab_eq R hR q
  obtain ⟨t', -, ht', -⟩ := exists_flow_slab_eq R hR q'
  refine (flow_slab_eq_slab R hR (t := -t' + t) ?_).2
  rw [flow_add, ht, h, ← ht', ← flow_add, neg_add_cancel, flow_zero]

/-- An orbit meets the core of the torus once. -/
theorem flow_core_eq_core (hR : 0 ≤ R) {t u a : ℝ} (h : flow R a (torus (t, 0)) = torus (u, 0)) :
    a = 0 ∧ ∃ n : ℤ, u = t + n := by
  have hre : ∀ c : ℝ, c ≤ 1 → 0 ≤ c → ∀ t, (c • torusRadius • unitPoint t).re ≠ 1 :=
    fun c hc hc0 t => by
    refine ((re_bounds (r := 1 / 20) ?_).2.trans_lt (by norm_num)).ne
    rw [norm_smul, norm_torus_coord, norm_of_nonneg hc0]
    linarith
  have key : ∀ {t u a : ℝ}, 0 ≤ a → flow R a (torus (t, 0)) = torus (u, 0) →
      a = 0 ∧ ∃ n : ℤ, u = t + n := by
    intro t u a ha h
    rw [torus, OpenPartialHomeomorph.univUnitBall_apply_zero, flow_highPoint R le_rfl ha
      (by rw [norm_torus_coord]; norm_num) (by simpa using hR) ⟨ha, le_rfl⟩, torus,
      OpenPartialHomeomorph.univUnitBall_apply_zero, smul_zero] at h
    have h' := congrArg highCoord h
    rw [highCoord_highPoint (hre _ (exp_le_one_iff.2 (neg_nonpos.2 ha)) (exp_pos _).le t),
      highCoord_highPoint (by simpa using hre 1 le_rfl zero_le_one u), Prod.mk.injEq] at h'
    obtain ⟨h', -⟩ := h'
    have hn := congrArg norm h'
    rw [norm_smul, norm_torus_coord, norm_torus_coord, norm_of_nonneg (exp_pos _).le] at hn
    obtain rfl : a = 0 := by simpa using (mul_eq_right₀ (by norm_num : (1 / 20 : ℝ) ≠ 0)).1 hn
    rw [neg_zero, exp_zero, one_smul] at h'
    exact ⟨rfl, exists_int_of_unitPoint_eq
      (smul_right_injective ℂ (show torusRadius ≠ 0 by norm_num [torusRadius]) h').symm⟩
  rcases le_total 0 a with ha | ha
  · exact key ha h
  · obtain ⟨h1, n, h2⟩ := key (t := u) (u := t) (neg_nonneg.2 ha)
      (by rw [← h, ← flow_add, neg_add_cancel, flow_zero])
    exact ⟨neg_eq_zero.1 h1, -n, by rw [h2]; push_cast; ring⟩

/-- Two turns about complementary axes, one expanded and one shrunk, with the disc, have injective
derivative. -/
theorem exists_injective_orbitCoord {σ d : ℝ} (hσ : σ ≠ 0) (hd : d ≠ 0) (x : ℝ × ℝ × ℂ) :
    ∃ F' : ℝ × ℝ × ℂ →L[ℝ] ℂ × ℂ, Injective F' ∧ HasFDerivAt (𝕜 := ℝ) (fun x : ℝ × ℝ × ℂ =>
      (exp (σ * x.1) • unitPoint x.2.1,
        (exp (-(σ * x.1)) * d) • OpenPartialHomeomorph.univUnitBall x.2.2)) F' x := by
  set φ : ℂ → ℂ := ⇑(OpenPartialHomeomorph.univUnitBall : OpenPartialHomeomorph ℂ ℂ) with hφ
  have h1 : HasFDerivAt (𝕜 := ℝ) (fun x : ℝ × ℝ × ℂ => x.1)
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℂ)) x :=
    hasFDerivAt_fst (𝕜 := ℝ)
  have h2 : HasFDerivAt (𝕜 := ℝ) (fun x : ℝ × ℝ × ℂ => x.2.1)
      ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) x :=
    (hasFDerivAt_snd (𝕜 := ℝ)).fst
  have h3 : HasFDerivAt (𝕜 := ℝ) (fun x : ℝ × ℝ × ℂ => x.2.2)
      ((ContinuousLinearMap.snd ℝ ℝ ℂ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℂ))) x :=
    (hasFDerivAt_snd (𝕜 := ℝ)).snd
  have hφd : HasFDerivAt φ (fderiv ℝ φ x.2.2) x.2.2 :=
    ((OpenPartialHomeomorph.contDiff_univUnitBall (n := ⊤)).differentiable (by simp) _).hasFDerivAt
  have hφi : Injective (fderiv ℝ φ x.2.2) := by
    have hb : φ x.2.2 ∈ ball (0 : ℂ) 1 := mem_ball_zero_iff.2 (norm_univUnitBall_lt _)
    exact injective_fderiv_of_leftInverse hφd.differentiableAt
      (((OpenPartialHomeomorph.contDiffOn_univUnitBall_symm (n := ⊤)).contDiffAt
        (isOpen_ball.mem_nhds hb)).differentiableAt (by simp))
      (.of_forall fun w => OpenPartialHomeomorph.univUnitBall.left_inv (mem_univ w))
  have hA := ((h1.const_mul σ).exp).smul ((hasDerivAt_unitPoint x.2.1).hasFDerivAt.comp x h2)
  have hB := (((h1.const_mul σ).neg.exp).mul_const d).smul (hφd.comp x h3)
  refine ⟨_, ?_, hA.prodMk hB⟩
  rw [injective_iff_map_eq_zero]
  rintro ⟨vl, vθ, vw⟩ hv
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero] at hv
  obtain ⟨hv1, hv2⟩ := hv
  simp at hv1 hv2
  have hu : unitPoint x.2.1 ≠ 0 := norm_ne_zero_iff.1 (by simp [norm_unitPoint])
  have he := exp_pos (σ * x.1)
  have hv1' : ((σ * vl : ℝ) : ℂ) + (vθ : ℂ) * (2 * π * Complex.I) = 0 := by
    refine (mul_eq_zero.1 (?_ : (exp (σ * x.1) : ℂ) * unitPoint x.2.1 *
      (((σ * vl : ℝ) : ℂ) + (vθ : ℂ) * (2 * π * Complex.I)) = 0)).resolve_left
        (mul_ne_zero (by exact_mod_cast he.ne') hu)
    rw [← hv1]
    push_cast
    ring
  have e1 := congrArg Complex.re hv1'
  have e2 := congrArg Complex.im hv1'
  simp [hσ, pi_ne_zero] at e1 e2
  subst e1 e2
  simp [hd] at hv2
  simp [hφi (show fderiv ℝ φ x.2.2 vw = fderiv ℝ φ x.2.2 0 by rw [hv2, map_zero])]

/-- A map that is linear in the coordinates at the zero of index two after an injective one has
injective derivative. -/
theorem injective_fderiv_of_highCoord {Φ : ℝ × ℝ × ℂ → Space} {G : ℝ × ℝ × ℂ → ℂ × ℂ}
    {G' : ℝ × ℝ × ℂ →L[ℝ] ℂ × ℂ} {x : ℝ × ℝ × ℂ} (hΦ : DifferentiableAt ℝ Φ x) (hne : (Φ x).1 ≠ 1)
    (h : highCoord ∘ Φ =ᶠ[𝓝 x] G) (hG : HasFDerivAt G G' x) (hG' : Injective G') :
    Injective (fderiv ℝ Φ x) := by
  have hc : DifferentiableAt ℝ highCoord (Φ x) := by
    have hq : DifferentiableAt ℝ (fun p : Space => (p.1 + 1) / (p.1 - 1)) (Φ x) := by
      have h1 : DifferentiableAt ℝ (fun p : Space => p.1 + 1) (Φ x) :=
        differentiableAt_fst.add_const 1
      have h2 : DifferentiableAt ℝ (fun p : Space => p.1 - 1) (Φ x) :=
        differentiableAt_fst.sub_const 1
      simp only [div_eq_mul_inv]
      exact h1.mul (h2.inv (sub_ne_zero.2 hne))
    exact (((Complex.ofRealCLM.differentiableAt.comp _ hq).add
      ((Complex.ofRealCLM.differentiableAt.comp _ differentiableAt_snd.fst).mul_const _))).prodMk
        differentiableAt_snd.snd
  exact injective_fderiv_of_comp hΦ hc h.symm (by rwa [hG.fderiv])

theorem exp_le_two {l : ℝ} (h : l ≤ log 2) : exp l ≤ 2 :=
  (exp_le_exp.2 h).trans_eq (exp_log two_pos)

theorem contDiff_flow_comp {f : ℝ × ℂ → Space} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ fun x : ℝ × ℝ × ℂ => flow R x.1 (f x.2) :=
  (contDiff_flow R).comp (contDiff_fst.prodMk (hf.comp contDiff_snd))

/-- The orbits of the slab form a four-dimensional family. -/
theorem injective_fderiv_flow_slab (hR : 2 ≤ R) (q : ℝ × ℂ) :
    Injective (fderiv ℝ (fun x : ℝ × ℝ × ℂ => flow R x.1 (slab x.2)) (0, q)) := by
  obtain ⟨F', hF', hF⟩ := exists_injective_orbitCoord one_ne_zero
    (show torusRadius ≠ 0 by norm_num [torusRadius]) (0, q)
  refine injective_fderiv_of_highCoord
    ((contDiff_flow_comp R contDiff_slab).differentiable (by simp) _) ?_ ?_
    ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).toContinuousLinearMap.hasFDerivAt.comp _ hF)
    ((ContinuousLinearEquiv.prodComm ℝ ℂ ℂ).injective.comp hF')
  · rw [flow_zero]
    exact ((highPoint_fst_neg ((norm_slab_coord_lt _).le.trans (by norm_num)) _).trans one_pos).ne
  · have hl : 0 < log 2 := log_pos one_lt_two
    filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds (neg_lt_zero.2 hl) hl)] with x hx
    have he : exp (-(-log 2)) = 2 := by rw [neg_neg, exp_log two_pos]
    have hn := norm_slab_coord_lt x.2.2
    simp only [comp_apply, slab]
    rw [flow_highPoint R (neg_nonpos.2 hl.le) hl.le (by rw [he]; linarith)
      (by rw [norm_unitPoint, mul_one, exp_log two_pos]; exact hR) hx, highCoord_highPoint]
    · simp [mul_assoc]
    · refine ((re_bounds (r := 1 / 10) ?_).2.trans_lt (by norm_num)).ne
      rw [norm_smul, norm_of_nonneg (exp_pos _).le]
      nlinarith [exp_le_two (show -x.1 ≤ log 2 by linarith [hx.1]),
        norm_nonneg (torusRadius • OpenPartialHomeomorph.univUnitBall x.2.2)]

/-- The orbits of the torus form a four-dimensional family. -/
theorem injective_fderiv_flow_torus (hR : 2 ≤ R) (q : ℝ × ℂ) :
    Injective (fderiv ℝ (fun x : ℝ × ℝ × ℂ => flow R x.1 (torus x.2)) (0, q)) := by
  obtain ⟨F', hF', hF⟩ := exists_injective_orbitCoord (σ := -1) (by norm_num) one_ne_zero (0, q)
  set L : ℂ × ℂ →L[ℝ] ℂ × ℂ :=
    (torusRadius • ContinuousLinearMap.id ℝ ℂ).prodMap (ContinuousLinearMap.id ℝ ℂ)
  have hL : Injective L := fun a b h => by
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    simp [L, torusRadius] at h1 h2
    exact Prod.ext h1 h2
  refine injective_fderiv_of_highCoord
    ((contDiff_flow_comp R contDiff_torus).differentiable (by simp) _) ?_ ?_
    (L.hasFDerivAt.comp _ hF) (hL.comp hF')
  · rw [flow_zero]
    exact ((highPoint_fst_neg ((norm_torus_coord _).le.trans (by norm_num)) _).trans one_pos).ne
  · have hl : 0 < log 2 := log_pos one_lt_two
    filter_upwards [continuousAt_fst.eventually (Icc_mem_nhds (neg_lt_zero.2 hl) hl)] with x hx
    simp only [comp_apply, torus]
    rw [flow_highPoint R (neg_nonpos.2 hl.le) hl.le
      (by rw [neg_neg, exp_log two_pos, norm_torus_coord]; norm_num)
      (by rw [exp_log two_pos]; linarith [norm_univUnitBall_lt x.2.2]) hx, highCoord_highPoint]
    · simp [L, mul_left_comm]
    · refine ((re_bounds (r := 1 / 10) ?_).2.trans_lt (by norm_num)).ne
      rw [norm_smul, norm_torus_coord, norm_of_nonneg (exp_pos _).le]
      linarith [exp_le_two (show -x.1 ≤ log 2 by linarith [hx.1])]

/-- The exit embeds the slab. -/
theorem bijective_fderiv_exit (hR : 2 ≤ R) (q : ℝ × ℂ) : Bijective (fderiv ℝ (exit R) q) := by
  set T := riseTime R
  set Φ : ℝ × ℝ × ℂ → Space := fun x => flow R x.1 (slab x.2)
  have hf : ∀ t, ContDiff ℝ ∞ (flow R t) := fun t =>
    (contDiff_flow R).comp (contDiff_const.prodMk contDiff_id)
  have hΦ := ((contDiff_flow_comp R contDiff_slab).differentiable (by simp) (0, q)).hasFDerivAt
  have hT : Injective (fderiv ℝ (flow R T) (Φ (0, q))) :=
    injective_fderiv_of_leftInverse ((hf T).differentiable (by simp) _)
      ((hf (-T)).differentiable (by simp) _)
      (.of_forall fun p => by simp [← flow_add, flow_zero])
  have hs : Surjective ((fderiv ℝ (flow R T) (Φ (0, q))).comp (fderiv ℝ Φ (0, q))) :=
    (LinearMap.injective_iff_surjective (f := (((fderiv ℝ (flow R T) (Φ (0, q))).comp
      (fderiv ℝ Φ (0, q)) : ℝ × ℝ × ℂ →L[ℝ] Space) : ℝ × ℝ × ℂ →ₗ[ℝ] Space))).1
      (hT.comp (injective_fderiv_flow_slab R hR q))
  have he : Prod.snd ∘ flow R T ∘ Φ =ᶠ[𝓝 (0, q)] exit R ∘ Prod.snd := by
    filter_upwards [continuousAt_fst.eventually (lt_mem_nhds (show (-1 : ℝ) < 0 by norm_num))]
      with x hx
    have h4 := four_lt_flow_slab R hR x.2
    simp only [comp_apply, Φ]
    rw [← flow_add, add_comm, flow_add, flow_of_high R (by linarith) (by linarith)]
    rfl
  have hd := (hasFDerivAt_snd (𝕜 := ℝ) (p := flow R T (Φ (0, q)))).comp ((0 : ℝ), q)
    (((hf T).differentiable (by simp) _).hasFDerivAt.comp ((0 : ℝ), q) hΦ)
  have hd' := ((contDiff_exit R).differentiable (by simp) q).hasFDerivAt.comp ((0 : ℝ), q)
    (hasFDerivAt_snd (𝕜 := ℝ) (p := ((0 : ℝ), q)))
  have e := (hd.congr_of_eventuallyEq he.symm).unique hd'
  have hsurj : Surjective (fderiv ℝ (exit R) q) := fun y => by
    obtain ⟨x, hx⟩ := hs (0, y)
    refine ⟨x.2, ?_⟩
    have h := DFunLike.congr_fun e x
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd'] at h hx
    rw [hx] at h
    exact h.symm
  exact ⟨(LinearMap.injective_iff_surjective
    (f := (fderiv ℝ (exit R) q : ℝ × ℂ →ₗ[ℝ] ℝ × ℂ))).2 hsurj, hsurj⟩

/-- Complex conjugation of the plane. -/
def conjugation : Space →L[ℝ] Space :=
  (ContinuousLinearMap.id ℝ ℝ).prodMap
    ((ContinuousLinearMap.id ℝ ℝ).prodMap Complex.conjCLE.toContinuousLinearMap)

/-- A positive real plane coordinate stays positive and real. -/
theorem flow_plane_real {p : Space} {r : ℝ} (hr : 0 < r) (h : p.2.2 = r) (t : ℝ) :
    (flow R t p).2.2 = ‖(flow R t p).2.2‖ := by
  have hA : ∀ q, field R (conjugation q) = conjugation (field R q) := fun q => by
    have hc : cut R (conjugation q) = cut R q := by
      simp [cut, conjugation, Complex.normSq_conj]
    rw [field, hc, field]
    simp [conjugation, Complex.real_smul]
  have him : ∀ u, (flow R u p).2.2.im = 0 := fun u => by
    have e := flow_map R hA u p
    rw [show conjugation p = p from Prod.ext rfl (Prod.ext rfl (by simp [conjugation, h]))] at e
    have e' := congrArg (fun q : Space => q.2.2.im) e
    simp [conjugation] at e'
    linarith
  have hne : ∀ u, (flow R u p).2.2.re ≠ 0 := fun u h0 =>
    mt (flow_plane_eq_zero_iff R p u).1 (by simp [h, hr.ne']) (Complex.ext h0 (him u))
  have hpos : 0 < (flow R t p).2.2.re := by
    by_contra! hle
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := (0 : ℝ)) (b := t)
      (f := fun u => (flow R u p).2.2.re)
      (Complex.continuous_re.comp ((contDiff_flow R).continuous.comp
        (continuous_id.prodMk continuous_const)).snd.snd).continuousOn
      (show (0 : ℝ) ∈ uIcc _ _ from mem_uIcc.2 (.inr ⟨hle, by simp [flow_zero, h, hr.le]⟩))
    exact hne u hu
  refine Complex.ext ?_ (by simp [him t])
  rw [Complex.ofReal_re, Complex.norm_def, Complex.normSq_apply, him t, mul_zero, add_zero,
    sqrt_mul_self hpos.le]

/-- Over a real point of the disc the exit is a horizontal circle. -/
theorem exit_of_real (θ r : ℝ) :
    exit R (θ, r) = (0, ‖(exit R (0, r)).2‖ • unitPoint θ) := by
  set c : ℝ := torusRadius * (√(1 + ‖(r : ℂ)‖ ^ 2))⁻¹ * r with hc
  have ha : torusRadius • OpenPartialHomeomorph.univUnitBall (r : ℂ) = (c : ℂ) := by
    rw [OpenPartialHomeomorph.univUnitBall_apply, hc, smul_smul, Complex.real_smul]
    push_cast; ring
  have h1 : unitPoint 0 = 1 := by simp [unitPoint]
  have hs : ∀ θ, slab (θ, (r : ℂ)) = symmetry 1 (unitPoint θ) (slab (0, (r : ℂ))) := fun θ => by
    simp [slab, ha, highPoint, symmetry_apply, h1]
  have hz : (flow R (riseTime R) (slab (0, (r : ℂ)))).2.1 = 0 :=
    flow_normal_eq_zero R (by simp [slab, ha, highPoint]) _
  have hv := flow_plane_real R (p := slab (0, (r : ℂ))) one_pos (by simp [slab, highPoint, h1])
    (riseTime R)
  have e := flow_symmetry R (one_pow 2) (norm_unitPoint θ) (riseTime R) (slab (0, (r : ℂ)))
  rw [← hs θ] at e
  rw [exit, e, exit, Complex.real_smul]
  simp only [symmetry_apply, hz, mul_zero]
  rw [← hv, mul_comm]

/-- The core of the slab rises at the rim. -/
theorem norm_exit_zero (hR : 2 ≤ R) : ‖(exit R (0, 0)).2‖ = rimRadius R := by
  have hR0 : 0 < R := by linarith
  have hs : slab (0, 0) = flow R (log R⁻¹) (-1, 0, (R : ℂ)) := by
    rw [flow_plateau R (by simp [abs_of_pos hR0]) (by
      rw [log_inv]; exact neg_nonpos.2 (log_nonneg (by linarith))), exp_log (inv_pos.2 hR0)]
    simp [slab, highPoint, unitPoint, Complex.real_smul, hR0.ne']
  have h4 := four_lt_flow_slab R hR (0, 0)
  rw [hs, ← flow_add] at h4
  simp only [exit, hs, ← flow_add]
  exact profileRadius_eq_rimRadius R hR0 (show 0 ≤ profileHeight R _ by
    rw [profileHeight]; linarith) (by rw [profileHeight]; nlinarith)

end Canon.DottedBirth

end
