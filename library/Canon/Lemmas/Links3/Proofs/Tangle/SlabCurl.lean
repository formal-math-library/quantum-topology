import Canon.Other.Proofs.Lemmas.Knot.Tangle.Examples
import Canon.Published3.Tangle.CurlTangle
import Canon.Tangle.IsotopicPlaneDiagram

/-!
# The curl in the slab and the strand with a curl

The tangle `Canon.Tangle.curl s` is a vertical strand with one curl to its right.  The official
strand with a curl has its curl on the left.  Half a turn about a vertical line takes the first to a
tangle whose diagram is isotopic to that of the second, with a positive crossing for `0 < s` and a
negative one for `s < 0`.

## Main result

* `Published3.Links.exists_hasIsotopicPlaneDiagram_curl`
-/

noncomputable section

open Set Canon
open scoped ContDiff

namespace Published3.Links

/-! ### The bump and its derivative -/

private theorem bump_lt {u v : ℝ} (h : |u| < |v|) (h' : |u| < 1 / 4) :
    tangleBump v < tangleBump u := by
  have even (x : ℝ) : tangleBump |x| = tangleBump x := by
    rcases abs_choice x with e | e <;> simp [e]
  rw [← even u, ← even v]
  exact tangleBump_strictAnti (abs_nonneg u) h h'

private theorem bump_le {u v : ℝ} (h : |u| < |v|) : tangleBump v ≤ tangleBump u := by
  rcases lt_or_ge |u| (1 / 4) with h' | h'
  · exact (bump_lt h h').le
  · rw [tangleBump_eq_zero (h'.trans h.le)]
    exact tangleBump_nonneg u

private theorem deriv_bump_nonpos {u : ℝ} (h : 0 < u) : deriv tangleBump u ≤ 0 := by
  rcases lt_or_ge |u| (1 / 4) with h' | h'
  · rw [deriv_tangleBump h']
    have : 0 < 1 / 16 - u ^ 2 := by
      rw [abs_of_pos h] at h'
      nlinarith
    exact mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)) (tangleBump_nonneg u)
  · exact (deriv_tangleBump_of_eq_zero (tangleBump_eq_zero h')).le

private theorem deriv_bump_neg {u : ℝ} (h : 0 < u) (h' : u < 1 / 4) : deriv tangleBump u < 0 :=
  lt_of_le_of_ne (deriv_bump_nonpos h) (deriv_tangleBump_ne_zero (by rwa [abs_of_pos h]) h.ne')

/-! ### From one curve to the other -/

/-- The curves between the official strand with a curl, for `σ = 0`, and the turned curl of the
slab, for `σ = 1`. -/
private def family (s R σ t : ℝ) : ℝ × ℝ × ℝ :=
  ((1 - σ) * (1 + 4 * (t - 1 / 2) ^ 2) + σ * (2 - tangleBump (t - 1 / 2) / 8),
    (1 - σ) * ((if 0 < s then -1 else 1) * ((t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2))) +
      σ * (-(s * (tangleBump (t - 1 / 2) * (t - 1 / 2))) / R),
    (1 - σ) * TangleB.Curve.curlZ true t + σ * (1 / 2 + curlHeight (t - 1 / 2)))

private theorem contDiff_curlHeight : ContDiff ℝ ∞ curlHeight :=
  contDiff_id.mul (contDiff_const.sub (contDiff_const.mul contDiff_tangleBump))

private theorem contDiff_family (s R : ℝ) : ContDiff ℝ ∞ fun p : ℝ × ℝ => family s R p.1 p.2 := by
  have hb : ContDiff ℝ ∞ fun p : ℝ × ℝ => tangleBump (p.2 - 1 / 2) :=
    contDiff_tangleBump.comp (contDiff_snd.sub contDiff_const)
  have hh : ContDiff ℝ ∞ fun p : ℝ × ℝ => curlHeight (p.2 - 1 / 2) :=
    contDiff_curlHeight.comp (contDiff_snd.sub contDiff_const)
  have hz : ContDiff ℝ ∞ fun p : ℝ × ℝ => TangleB.Curve.curlZ true p.2 :=
    (TangleB.Curve.curlZ_contDiff true).comp contDiff_snd
  unfold family
  fun_prop

/-- The velocity of the projection. -/
private def velocity (σ t : ℝ) : ℝ × ℝ :=
  ((1 - σ) * (8 * (t - 1 / 2)) - σ * (deriv tangleBump (t - 1 / 2) / 8),
    (1 - σ) * deriv (TangleB.Curve.curlZ true) t + σ * deriv curlHeight (t - 1 / 2))

private theorem proj_deriv_family (s R σ t : ℝ) :
    TangleB.proj (deriv (family s R σ) t) = velocity σ t := by
  have h1 : HasDerivAt (fun t : ℝ => t - 1 / 2) 1 t := (hasDerivAt_id' t).sub_const _
  have hb : HasDerivAt (fun t : ℝ => tangleBump (t - 1 / 2)) (deriv tangleBump (t - 1 / 2)) t :=
    (contDiff_tangleBump.differentiable (by simp) _).hasDerivAt.comp_sub_const _ _
  have hh : HasDerivAt (fun t : ℝ => curlHeight (t - 1 / 2)) (deriv curlHeight (t - 1 / 2)) t :=
    (contDiff_curlHeight.differentiable (by simp) _).hasDerivAt.comp_sub_const _ _
  have hz : HasDerivAt (TangleB.Curve.curlZ true) (deriv (TangleB.Curve.curlZ true) t) t :=
    ((TangleB.Curve.curlZ_contDiff true).differentiable (by simp) t).hasDerivAt
  have hx := (((h1.fun_pow 2).const_mul 4).const_add 1).const_mul (1 - σ) |>.fun_add
    (((hb.div_const 8).const_sub 2).const_mul σ)
  have hy : DifferentiableAt ℝ (fun t : ℝ => (family s R σ t).2.1) t := by
    have := ((contDiff_family s R).comp (contDiff_const.prodMk contDiff_id : ContDiff ℝ ∞
      fun t : ℝ => (σ, t))).snd.fst
    exact this.differentiable (by simp) t
  have hz' := (hz.const_mul (1 - σ)).fun_add ((hh.const_add (1 / 2)).const_mul σ)
  have h : deriv (family s R σ) t = _ := (hx.prodMk (hy.hasDerivAt.prodMk hz')).deriv
  rw [h]
  refine Prod.ext ?_ ?_ <;> simp only [TangleB.proj, velocity]
  ring

variable {s R σ t : ℝ}

/-- Half a turn about a horizontal line takes the curve to itself. -/
private theorem family_symm (s R σ t : ℝ) : family s R σ (1 - t) =
    ((family s R σ t).1, -(family s R σ t).2.1, 1 - (family s R σ t).2.2) := by
  have e : 1 - t - 1 / 2 = -(t - 1 / 2) := by ring
  simp only [family, e, tangleBump_neg, TangleB.Curve.curlZ_symm, curlHeight, neg_sq]
  refine Prod.ext rfl (Prod.ext ?_ ?_) <;> ring

/-- The velocity after half a turn. -/
private theorem velocity_symm (σ t : ℝ) :
    velocity σ (1 - t) = (-(velocity σ t).1, (velocity σ t).2) := by
  have e : 1 - t - 1 / 2 = -(t - 1 / 2) := by ring
  have hz : deriv (TangleB.Curve.curlZ true) (1 - t) = deriv (TangleB.Curve.curlZ true) t := by
    have h := deriv_comp_const_sub (TangleB.Curve.curlZ true) 1 t
    rw [show (fun x => TangleB.Curve.curlZ true (1 - x)) = fun x => 1 - TangleB.Curve.curlZ true x
      from funext (TangleB.Curve.curlZ_symm true), deriv_const_sub] at h
    linarith
  simp only [velocity, e, hz, (hasDerivAt_curlHeight _).deriv, deriv_tangleBump_neg, tangleBump_neg]
  refine Prod.ext ?_ ?_ <;> ring

/-- The second pass of a double point. -/
private theorem double_point (hσ : σ ∈ Icc (0 : ℝ) 1) (ht : 1 / 2 < t)
    (h : (family s R σ t).2.2 = 1 / 2) (hR : 0 < R) (hs : s ≠ 0) :
    0 < (velocity σ t).1 ∧ 0 < (velocity σ t).2 ∧ (family s R σ t).2.1 ≠ 0 := by
  obtain ⟨u, hu, rfl⟩ : ∃ u, 0 < u ∧ t = u + 1 / 2 := ⟨t - 1 / 2, by linarith, by ring⟩
  have hb := tangleBump_nonneg u
  have hσ' : 0 ≤ 1 - σ := by linarith [hσ.2]
  have hu4 : u ≤ 1 / 4 := by
    by_contra hn
    have hz := (TangleB.Curve.curlZ_bounds true ht.le).1
    rw [family] at h
    simp only [add_sub_cancel_right, curlHeight] at h hz
    rw [tangleBump_eq_zero (by rw [abs_of_pos hu]; linarith)] at h
    have h1 : 0 < TangleB.Curve.curlZ true (u + 1 / 2) - 1 / 2 := by
      have : 0 < u * (u - 1 / 4) := mul_pos hu (by linarith)
      nlinarith [mul_pos this (by linarith : 0 < u + 1 / 4)]
    rcases eq_or_lt_of_le hσ.1 with rfl | h0
    · linarith
    · nlinarith [mul_nonneg hσ' h1.le, mul_pos h0 hu]
  have hsq : (u + 1 / 2 - 1 / 2) ^ 2 < 1 / 12 := by
    rw [add_sub_cancel_right]
    nlinarith
  have hG : (1 - σ) * (-(1 / 8) + 2 * u ^ 2) + σ * (1 - 2 * tangleBump u) = 0 := by
    rw [family, TangleB.Curve.curlZ_of_sq_le hsq.le] at h
    simp only [add_sub_cancel_right, curlHeight] at h
    refine (mul_eq_zero.1 (?_ : u * _ = 0)).resolve_left hu.ne'
    linarith
  have hb' := deriv_bump_nonpos hu
  have hone : σ = 1 → tangleBump u = 1 / 2 ∧ deriv tangleBump u < 0 := by
    rintro rfl
    have hb2 : tangleBump u = 1 / 2 := by linarith
    refine ⟨hb2, deriv_bump_neg hu (lt_of_le_of_ne hu4 fun e => ?_)⟩
    rw [tangleBump_eq_zero (by rw [abs_of_pos hu, e])] at hb2
    norm_num at hb2
  simp only [velocity, family, (TangleB.Curve.hasDerivAt_curlZ_true hsq).deriv,
    (hasDerivAt_curlHeight _).deriv, add_sub_cancel_right]
  refine ⟨?_, ?_, ?_⟩
  · rcases eq_or_lt_of_le hσ' with h1 | h1
    · have := (hone (by linarith)).2
      rw [← h1, show σ = 1 by linarith]
      linarith
    · nlinarith [mul_pos h1 hu, mul_nonneg hσ.1 (neg_nonneg.2 hb')]
  · rcases eq_or_lt_of_le hσ' with h1 | h1
    · have := (hone (by linarith)).2
      rw [← h1] at hG ⊢
      nlinarith [mul_pos hu (neg_pos.2 this)]
    · nlinarith [mul_pos h1 (mul_pos hu hu), mul_nonneg hσ.1 (mul_nonneg hu.le (neg_nonneg.2 hb'))]
  · have hA : 0 ≤ (1 - σ) * (u * (1 - 4 * u ^ 2)) :=
      mul_nonneg hσ' (mul_nonneg hu.le (by nlinarith))
    have hB : 0 ≤ σ * (tangleBump u * u / R) := by
      have := hσ.1
      positivity
    have hAB : 0 < (1 - σ) * (u * (1 - 4 * u ^ 2)) ∨ 0 < σ * (tangleBump u * u / R) := by
      rcases eq_or_lt_of_le hσ' with h1 | h1
      · right
        obtain rfl : σ = 1 := by linarith
        rw [(hone rfl).1]
        positivity
      · exact Or.inl (mul_pos h1 (mul_pos hu (by nlinarith)))
    have hAB' : 0 < (1 - σ) * (u * (1 - 4 * u ^ 2)) + |s| * (σ * (tangleBump u * u / R)) := by
      have := abs_pos.2 hs
      rcases hAB with h | h <;> positivity
    rw [show σ * (-(s * (tangleBump u * u)) / R) = -(s * (σ * (tangleBump u * u / R))) by ring]
    rcases lt_or_gt_of_ne hs with h0 | h0
    · rw [abs_of_neg h0] at hAB'
      rw [if_neg h0.not_gt]
      exact ne_of_gt (by linarith)
    · rw [abs_of_pos h0] at hAB'
      rw [if_pos h0]
      exact ne_of_lt (by linarith)

/-- The projection is an immersed curve. -/
private theorem velocity_ne_zero (hσ : σ ∈ Icc (0 : ℝ) 1) (t : ℝ) : velocity σ t ≠ 0 := by
  have hpos : ∀ t, 1 / 2 < t → velocity σ t ≠ 0 := by
    intro t ht h
    have hu : 0 < t - 1 / 2 := by linarith
    have hb := deriv_bump_nonpos hu
    have h1 := congrArg Prod.fst h
    simp only [velocity, Prod.fst_zero] at h1
    have hσ1 : σ = 1 := by
      by_contra hne
      have : 0 < 1 - σ := by linarith [lt_of_le_of_ne hσ.2 hne]
      nlinarith [mul_pos this hu, mul_nonneg hσ.1 (neg_nonneg.2 hb)]
    subst hσ1
    have hu4 : 1 / 4 ≤ |t - 1 / 2| := by
      rw [abs_of_pos hu]
      by_contra hn
      linarith [deriv_bump_neg hu (not_le.1 hn)]
    have h2 := congrArg Prod.snd h
    rw [velocity, (hasDerivAt_curlHeight _).deriv, tangleBump_eq_zero hu4,
      deriv_tangleBump_of_eq_zero (tangleBump_eq_zero hu4)] at h2
    norm_num at h2
  rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
  · intro h
    refine hpos (1 - t) (by linarith) ?_
    rw [velocity_symm, h]
    simp
  · intro h
    have h2 := congrArg Prod.snd h
    rw [velocity, (TangleB.Curve.hasDerivAt_curlZ_true (by norm_num)).deriv,
      (hasDerivAt_curlHeight _).deriv] at h2
    norm_num at h2
    linarith [hσ.1, hσ.2]
  · exact hpos t ht

/-- Two parameters over one point of the plane. -/
private theorem eq_or_eq_of_proj_eq (hσ : σ ∈ Icc (0 : ℝ) 1) {t' : ℝ}
    (h : TangleB.proj (family s R σ t) = TangleB.proj (family s R σ t')) :
    t = t' ∨ (t' = 1 - t ∧ (family s R σ t).2.2 = 1 / 2) := by
  have key : ∀ t t' : ℝ, TangleB.proj (family s R σ t) = TangleB.proj (family s R σ t') →
      ¬ |t - 1 / 2| < |t' - 1 / 2| := by
    intro t t' h hlt
    have hx := congrArg Prod.fst h
    have hz := congrArg Prod.snd h
    simp only [TangleB.proj, family] at hx hz
    have hb := bump_le hlt
    have hsq : (t - 1 / 2) ^ 2 < (t' - 1 / 2) ^ 2 := sq_lt_sq.2 hlt
    have hσ1 : σ = 1 := by
      by_contra hne
      have : 0 < 1 - σ := by linarith [lt_of_le_of_ne hσ.2 hne]
      nlinarith [mul_pos this (sub_pos.2 hsq), mul_nonneg hσ.1 (sub_nonneg.2 hb)]
    subst hσ1
    have hu : 1 / 4 ≤ |t - 1 / 2| := by
      by_contra hn
      linarith [bump_lt hlt (not_le.1 hn)]
    rw [curlHeight, curlHeight, tangleBump_eq_zero hu, tangleBump_eq_zero (hu.trans hlt.le)] at hz
    exact hlt.ne (congrArg abs (by linarith))
  have habs : |t - 1 / 2| = |t' - 1 / 2| :=
    le_antisymm (not_lt.1 (key t' t h.symm)) (not_lt.1 (key t t' h))
  rcases abs_eq_abs.1 habs with e | e
  · exact Or.inl (by linarith)
  · obtain rfl : t' = 1 - t := by linarith
    have hz := congrArg Prod.snd h
    rw [family_symm] at hz
    simp only [TangleB.proj] at hz
    exact Or.inr ⟨rfl, by linarith⟩

private theorem family_injective (hσ : σ ∈ Icc (0 : ℝ) 1) (hR : 0 < R) (hs : s ≠ 0) :
    Function.Injective (family s R σ) := by
  intro t t' h
  rcases eq_or_eq_of_proj_eq hσ (congrArg TangleB.proj h) with e | ⟨rfl, hz⟩
  · exact e
  by_contra hne
  have hy := congrArg (fun p : ℝ × ℝ × ℝ => p.2.1) h
  rw [family_symm] at hy
  simp only at hy
  have hy0 : (family s R σ t).2.1 = 0 := by linarith
  rcases lt_or_gt_of_ne (show t ≠ 1 / 2 by rintro rfl; norm_num at hne) with ht | ht
  · refine (double_point hσ (by linarith : 1 / 2 < 1 - t) ?_ hR hs).2.2 ?_ <;>
      rw [family_symm] <;> simp only <;> linarith
  · exact (double_point hσ ht hz hR hs).2.2 hy0

private theorem family_mem_openBox (hσ : σ ∈ Icc (0 : ℝ) 1) (hR : |s| < R)
    (ht : t ∈ Ioo (0 : ℝ) 1) : family s R σ t ∈ TangleB.openBox 3 1 := by
  have hcomb {a b x y : ℝ} (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) :
      (1 - σ) * x + σ * y ∈ Ioo a b :=
    convex_Ioo a b hx hy (by linarith [hσ.2]) hσ.1 (by ring)
  have hu : |t - 1 / 2| < 1 / 2 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hsq : (t - 1 / 2) ^ 2 < 1 / 4 := by nlinarith [abs_lt.1 hu]
  have hb0 := tangleBump_nonneg (t - 1 / 2)
  have hb1 := tangleBump_le_one (t - 1 / 2)
  have hR0 : 0 < R := (abs_nonneg s).trans_lt hR
  have hw : |(t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2)| < 1 := by
    rw [abs_mul]
    have : |1 - 4 * (t - 1 / 2) ^ 2| ≤ 1 :=
      abs_le.2 ⟨by linarith, by linarith [sq_nonneg (t - 1 / 2)]⟩
    nlinarith [abs_nonneg (t - 1 / 2), abs_nonneg (1 - 4 * (t - 1 / 2) ^ 2)]
  have hv : |-(s * (tangleBump (t - 1 / 2) * (t - 1 / 2))) / R| < 1 := by
    rw [abs_div, abs_neg, abs_mul, abs_mul, abs_of_pos hR0, div_lt_one hR0, abs_of_nonneg hb0]
    have h1 : tangleBump (t - 1 / 2) * |t - 1 / 2| ≤ 1 := by nlinarith [abs_nonneg (t - 1 / 2)]
    exact (mul_le_of_le_one_right (abs_nonneg s) h1).trans_lt hR
  have hh : |curlHeight (t - 1 / 2)| < 1 / 2 := by
    rw [curlHeight, abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)).trans_lt hu
  obtain ⟨h1, h2⟩ := hcomb (a := 0) (b := 3) (x := 1 + 4 * (t - 1 / 2) ^ 2)
    (y := 2 - tangleBump (t - 1 / 2) / 8) ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩
  obtain ⟨h3, h4⟩ := hcomb (a := -1) (b := 1)
    (x := (if 0 < s then -1 else 1) * ((t - 1 / 2) * (1 - 4 * (t - 1 / 2) ^ 2)))
    (by split_ifs <;> constructor <;> linarith [abs_lt.1 hw]) (abs_lt.1 hv)
  obtain ⟨h5, h6⟩ := hcomb (TangleB.Curve.curlZ_mem_Ioo true ht.1 ht.2)
    (y := 1 / 2 + curlHeight (t - 1 / 2))
    ⟨by linarith [(abs_lt.1 hh).1], by linarith [(abs_lt.1 hh).2]⟩
  exact ⟨h1, h2, h3, h4, h5, h6⟩

private theorem family_end (s R σ : ℝ) {t : ℝ} (ht : t = 0 ∨ t = 1) :
    family s R σ t = (2, 0, t) := by
  have hsq : (t - 1 / 2) ^ 2 = 1 / 4 := by rcases ht with rfl | rfl <;> norm_num
  have hb : tangleBump (t - 1 / 2) = 0 := tangleBump_eq_zero (by
    rcases ht with rfl | rfl <;> norm_num [abs_of_nonneg, abs_of_neg])
  have hz : TangleB.Curve.curlZ true t = t := by
    rcases ht with rfl | rfl
    · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (TangleB.curlArc_zero true true)
    · exact congrArg (fun p : ℝ × ℝ × ℝ => p.2.2) (TangleB.curlArc_one true true)
  simp only [family, hsq, hb, hz, curlHeight]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

/-- The tangles between the official strand with a curl and the turned curl of the slab. -/
private def member (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : s ≠ 0) (hR : |s| < R) : TangleB 1 0 :=
  TangleB.ofStrands 3 1 (by norm_num) one_pos (fun _ => family s R σ)
    (fun _ => (contDiff_family s R).comp (contDiff_const.prodMk contDiff_id))
    (fun _ t _ h => velocity_ne_zero hσ t (by rw [← proj_deriv_family s R, h]; rfl))
    (fun _ _ _ _ _ _ h =>
      ⟨Subsingleton.elim _ _, family_injective hσ ((abs_nonneg s).trans_lt hR) hs h⟩)
    (fun _ _ ht => family_mem_openBox hσ hR ht)
    (fun _ => by
      rw [family_end s R σ (Or.inl rfl)]
      exact ⟨by norm_num, by norm_num, rfl, Or.inl rfl⟩)
    (fun _ => by
      rw [family_end s R σ (Or.inr rfl)]
      exact ⟨by norm_num, by norm_num, rfl, Or.inr rfl⟩)

private theorem hasGenericProjection_member (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : s ≠ 0) (hR : |s| < R) :
    (member hσ hs hR).HasGenericProjection := by
  have hjet : ∀ j ∈ (member hσ hs hR).jets,
      ∃ t, j = (family s R σ t, deriv (family s R σ) t) := by
    rintro j (⟨i, t, -, rfl⟩ | ⟨k, -⟩)
    exacts [⟨t, rfl⟩, k.elim0]
  have hcar : ∀ p ∈ (member hσ hs hR).carrier, ∃ t, p = family s R σ t := by
    rintro p (hp | hp)
    · obtain ⟨i, t, -, rfl⟩ := mem_iUnion.1 hp
      exact ⟨t, rfl⟩
    · obtain ⟨k, -⟩ := mem_iUnion.1 hp
      exact k.elim0
  refine ⟨fun j hj => ?_, fun j hj j' hj' hne h => ?_, fun p hp q hq r hr hpq hqr => ?_⟩
  · obtain ⟨t, rfl⟩ := hjet j hj
    rw [proj_deriv_family]
    exact velocity_ne_zero hσ t
  · obtain ⟨t, rfl⟩ := hjet j hj
    obtain ⟨t', rfl⟩ := hjet j' hj'
    rcases eq_or_eq_of_proj_eq hσ h with rfl | ⟨rfl, hz⟩
    · exact absurd rfl hne
    have hd : (velocity σ t).1 * (velocity σ t).2 ≠ 0 := by
      rcases lt_trichotomy t (1 / 2) with ht | rfl | ht
      · have := double_point (t := 1 - t) hσ (by linarith)
          (by rw [family_symm]; simp only; linarith) ((abs_nonneg s).trans_lt hR) hs
        rw [velocity_symm] at this
        exact mul_ne_zero (by linarith [this.1]) this.2.1.ne'
      · norm_num at hne
      · have := double_point hσ ht hz ((abs_nonneg s).trans_lt hR) hs
        exact (mul_pos this.1 this.2.1).ne'
    simp only [proj_deriv_family, velocity_symm, TangleB.det2]
    intro h0
    exact hd (by linarith)
  · obtain ⟨t, rfl⟩ := hcar p hp
    obtain ⟨t', rfl⟩ := hcar q hq
    obtain ⟨t'', rfl⟩ := hcar r hr
    rcases eq_or_eq_of_proj_eq hσ hpq with rfl | ⟨rfl, -⟩
    · exact Or.inl rfl
    rcases eq_or_eq_of_proj_eq hσ hqr with rfl | ⟨rfl, -⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (by rw [sub_sub_cancel]))

private theorem carrier_member (hσ : σ ∈ Icc (0 : ℝ) 1) (hs : s ≠ 0) (hR : |s| < R) :
    (member hσ hs hR).carrier = family s R σ '' Icc 0 1 := by
  ext p
  constructor
  · rintro (hp | hp)
    · obtain ⟨i, hp⟩ := mem_iUnion.1 hp
      exact hp
    · obtain ⟨k, -⟩ := mem_iUnion.1 hp
      exact k.elim0
  · exact fun hp => Or.inl (mem_iUnion.2 ⟨0, hp⟩)

private theorem diagramIsotopic_member (hσ : (1 : ℝ) ∈ Icc (0 : ℝ) 1) (hs : s ≠ 0) (hR : |s| < R) :
    (member hσ hs hR).DiagramIsotopic (curlTangle (decide (0 < s))) := by
  have hmem (x : ℝ) : Real.smoothTransition x ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg x, Real.smoothTransition.le_one x⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => family s R (Real.smoothTransition (1 - p.1)) p.2 :=
    (contDiff_family s R).comp ((Real.smoothTransition.contDiff.comp
      (contDiff_const.sub contDiff_fst)).prodMk contDiff_snd)
  refine ⟨rfl, rfl, fun τ => member (hmem (1 - τ)) hs hR, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨fun _ => rfl, fun _ => rfl, fun _ => hsm, fun k => k.elim0⟩
  · exact fun τ i => ⟨(family_end s R _ (Or.inl rfl)).trans (family_end s R _ (Or.inl rfl)).symm,
      (family_end s R _ (Or.inr rfl)).trans (family_end s R _ (Or.inr rfl)).symm⟩
  · exact fun τ => hasGenericProjection_member _ hs hR
  · rfl
  · rfl
  · simp only [carrier_member, sub_zero, Real.smoothTransition.one]
  · have h (t : ℝ) : family s R 0 t = TangleB.curlArc true (decide (0 < s)) t := by
      simp [family, TangleB.curlArc]
    ext p
    simp only [carrier_member, sub_self, Real.smoothTransition.zero, curlTangle,
      TangleB.mem_carrier_curlTangle, mem_image, h, eq_comm]

/-- **The curl of the slab and the official strand with a curl.**  Half a turn,
`(x, y, z) ↦ (3 - x, -y, z)`, takes the tangle `Canon.Tangle.curl s`, shrunk by a factor `R` in the
direction of `y` so that it fits into the box, to a tangle whose plane diagram is isotopic to that
of the official strand with a curl, with a positive crossing for `0 < s` and a negative one for
`s < 0`. -/
theorem exists_hasIsotopicPlaneDiagram_curl (hs : s ≠ 0) (hR : |s| < R) :
    ∃ K : TangleB 1 0,
      (∀ i t, K.arc i t = (3 - (Canon.Tangle.curl s hs).arc i t 0,
        -(Canon.Tangle.curl s hs).arc i t 1 / R, (Canon.Tangle.curl s hs).arc i t 2)) ∧
      K.HasIsotopicPlaneDiagram (curlTangle (decide (0 < s))) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨member h1 hs hR, fun i t => ?_, hasGenericProjection_member h1 hs hR,
    TangleB.hasGenericProjection_curlTangle _ _, diagramIsotopic_member h1 hs hR⟩
  change family s R 1 t = (3 - Canon.Tangle.curlCurve s t 0, -Canon.Tangle.curlCurve s t 1 / R,
    Canon.Tangle.curlCurve s t 2)
  simp only [family, Canon.Tangle.curlCurve, Matrix.cons_val]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp only <;> ring

end Published3.Links
