import Canon.Other.Proofs.Lemmas.Braid.Braiding.Origin
import Canon.Other.Proofs.Lemmas.Braid.Braiding.Secant
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Topology.Order.Compact

/-!
# Estimates for a link about a well placed origin

A centred link in general position has position, velocity and acceleration in the plane bounded,
the first two away from zero as well. So the cross product of a nearby position with the velocity
is the angular momentum up to a quadratic error, and where the angular momentum is small the
distance to the origin is strictly monotone.
-/

noncomputable section

open Set Filter Topology Function

namespace Canon.Braiding

open Link (planeCross)

/-- Bounds on the shadow and its first two derivatives. -/
structure Bounds (L : Link) (m M : ℝ) : Prop where
  pos : 0 < m
  pos' : 0 < M
  le_shadow : ∀ i t, m ≤ ‖L.shadow i t‖
  le_deriv : ∀ i t, m ≤ ‖deriv (L.shadow i) t‖
  shadow_le : ∀ i t, ‖L.shadow i t‖ ≤ M
  deriv_le : ∀ i t, ‖deriv (L.shadow i) t‖ ≤ M
  deriv_deriv_le : ∀ i t, ‖deriv (deriv (L.shadow i)) t‖ ≤ M

variable {L : Link}

private lemma eventually_le_norm {g : ℝ → ℝ × ℝ} (hg : Continuous g) (hper : Periodic g 1)
    (h0 : ∀ t, g t ≠ 0) : ∀ᶠ m in 𝓝[>] (0 : ℝ), ∀ t, m ≤ ‖g t‖ := by
  obtain ⟨t₀, -, ht₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_isMinOn
    (nonempty_Icc.2 zero_le_one) hg.norm.continuousOn
  filter_upwards [(eventually_le_nhds (norm_pos_iff.2 (h0 t₀))).filter_mono nhdsWithin_le_nhds]
    with m hm t
  obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ one_pos t
  exact he ▸ hm.trans (ht₀ (Ico_subset_Icc_self hy))

private lemma eventually_norm_le {g : ℝ → ℝ × ℝ} (hg : Continuous g) (hper : Periodic g 1) :
    ∀ᶠ M in atTop, ∀ t, ‖g t‖ ≤ M := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1))
  filter_upwards [eventually_ge_atTop C] with M hM t
  obtain ⟨y, hy, he⟩ := hper.exists_mem_Ico₀ one_pos t
  exact he ▸ (hC y (Ico_subset_Icc_self hy)).trans hM

theorem exists_bounds (hL : L.IsGeneric) (hc : L.IsCentred) : ∃ m M, Bounds L m M := by
  have hd : ∀ i, Periodic (deriv (deriv (L.shadow i))) 1 := fun i t => by
    have h : (fun u => deriv (L.shadow i) (u + 1)) = deriv (L.shadow i) :=
      funext (L.deriv_shadow_periodic i)
    rw [← deriv_comp_add_const (deriv (L.shadow i)) 1 t, h]
  obtain ⟨m, hm, h₁, h₂⟩ := (eventually_mem_nhdsWithin.and
    ((eventually_all.2 fun i => eventually_le_norm (L.contDiff_shadow_infty i).continuous
      (L.shadow_periodic i) (hc.ne_zero i)).and
    (eventually_all.2 fun i => eventually_le_norm (L.contDiff_deriv_shadow i).continuous
      (L.deriv_shadow_periodic i) (hL.immersed i)))).exists
  obtain ⟨M, hM, h₃, h₄, h₅⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    ((eventually_all.2 fun i => eventually_norm_le (L.contDiff_shadow_infty i).continuous
      (L.shadow_periodic i)).and
    ((eventually_all.2 fun i => eventually_norm_le (L.contDiff_deriv_shadow i).continuous
      (L.deriv_shadow_periodic i)).and
    (eventually_all.2 fun i => eventually_norm_le
      (contDiff_infty_iff_deriv.1 (L.contDiff_deriv_shadow i)).2.continuous (hd i))))).exists
  exact ⟨m, M, hm, hM, h₁, h₂, h₃, h₄, h₅⟩

/-- The squared distance from the origin. -/
def sqRadius (L : Link) (i : Fin L.numComponents) (t : ℝ) : ℝ :=
  planeDot (L.shadow i t) (L.shadow i t)

theorem hasDerivAt_planeDot {u v : ℝ → ℝ × ℝ} {u' v' : ℝ × ℝ} {t : ℝ} (hu : HasDerivAt u u' t)
    (hv : HasDerivAt v v' t) : HasDerivAt (fun x => planeDot (u x) (v x))
      (planeDot u' (v t) + planeDot (u t) v') t := by
  have h₁ : ∀ {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ}, HasDerivAt u u' t →
      HasDerivAt (fun x => (u x).1) u'.1 t := fun h =>
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  have h₂ : ∀ {u : ℝ → ℝ × ℝ} {u' : ℝ × ℝ}, HasDerivAt u u' t →
      HasDerivAt (fun x => (u x).2) u'.2 t := fun h =>
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h
  refine (((h₁ hu).mul (h₁ hv)).add ((h₂ hu).mul (h₂ hv))).congr_deriv ?_
  simp [planeDot]
  ring

theorem hasDerivAt_sqRadius (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (sqRadius L i) (2 * planeDot (L.shadow i t) (deriv (L.shadow i) t)) t :=
  (hasDerivAt_planeDot (L.hasDerivAt_shadow i t) (L.hasDerivAt_shadow i t)).congr_deriv
    (by rw [planeDot_comm]; ring)

theorem hasDerivAt_planeCross_const (u : ℝ × ℝ) (i : Fin L.numComponents) (t : ℝ) :
    HasDerivAt (fun x => planeCross u (L.shadow i x)) (planeCross u (deriv (L.shadow i) t)) t :=
  (Link.hasDerivAt_planeCross (hasDerivAt_const t u) (L.hasDerivAt_shadow i t)).congr_deriv
    (by simp [planeCross])

variable {m M : ℝ} (h : Bounds L m M) {i : Fin L.numComponents}
include h

theorem Bounds.norm_shadow_sub_le (x y : ℝ) : ‖L.shadow i y - L.shadow i x‖ ≤ M * |y - x| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (L.hasDerivAt_shadow i t).differentiableAt) (fun t _ => h.deriv_le i t)
    (mem_univ x) (mem_univ y)

theorem Bounds.norm_deriv_sub_le (x y : ℝ) :
    ‖deriv (L.shadow i) y - deriv (L.shadow i) x‖ ≤ M * |y - x| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun t _ => (L.hasDerivAt_deriv_shadow i t).differentiableAt)
    (fun t _ => h.deriv_deriv_le i t) (mem_univ x) (mem_univ y)

theorem Bounds.abs_planeCross_sub_turn_le_linear (x y : ℝ) :
    |planeCross (L.shadow i y) (deriv (L.shadow i) x) - L.turn i x| ≤ 2 * M ^ 2 * |y - x| := by
  rw [Link.turn, ← planeCross_sub_left]
  calc _ ≤ 2 * ‖L.shadow i y - L.shadow i x‖ * ‖deriv (L.shadow i) x‖ := abs_planeCross_le _ _
    _ ≤ 2 * (M * |y - x|) * M := by
      have := h.pos'.le
      gcongr
      exacts [h.norm_shadow_sub_le x y, h.deriv_le i x]
    _ = _ := by ring

/-- The cross product of a nearby position with the velocity is the angular momentum up to a
quadratic error. -/
theorem Bounds.abs_planeCross_sub_turn_le (x y : ℝ) :
    |planeCross (L.shadow i y) (deriv (L.shadow i) x) - L.turn i x| ≤
      2 * M ^ 2 * |y - x| ^ 2 := by
  have hd : ∀ t ∈ uIcc x y, HasDerivWithinAt
      (fun t => L.shadow i t - t • deriv (L.shadow i) x)
      (deriv (L.shadow i) t - deriv (L.shadow i) x) (uIcc x y) t := fun t _ =>
    ((L.hasDerivAt_shadow i t).sub
      (((hasDerivAt_id t).smul_const _).congr_deriv (one_smul ℝ _))).hasDerivWithinAt
  have hT : ‖L.shadow i y - L.shadow i x - (y - x) • deriv (L.shadow i) x‖ ≤
      M * |y - x| * |y - x| := by
    have := (convex_uIcc x y).norm_image_sub_le_of_norm_hasDerivWithin_le hd
      (fun t ht => (h.norm_deriv_sub_le x t).trans
        (mul_le_mul_of_nonneg_left (abs_sub_left_of_mem_uIcc ht) h.pos'.le))
      left_mem_uIcc right_mem_uIcc
    rw [sub_smul]
    rw [Real.norm_eq_abs] at this
    refine le_trans (le_of_eq (congrArg norm ?_)) this
    abel
  rw [Link.turn, ← planeCross_sub_left]
  calc |planeCross (L.shadow i y - L.shadow i x) (deriv (L.shadow i) x)|
      = |planeCross (L.shadow i y - L.shadow i x - (y - x) • deriv (L.shadow i) x)
          (deriv (L.shadow i) x)| := by
        rw [planeCross_sub_left (L.shadow i y - L.shadow i x), planeCross_smul_left,
          planeCross_self, mul_zero, sub_zero]
    _ ≤ 2 * ‖L.shadow i y - L.shadow i x - (y - x) • deriv (L.shadow i) x‖ *
          ‖deriv (L.shadow i) x‖ := abs_planeCross_le _ _
    _ ≤ 2 * (M * |y - x| * |y - x|) * M := by
      have := h.pos'.le
      gcongr
      exact h.deriv_le i x
    _ = _ := by ring

theorem Bounds.sq_le_sqRadius (t : ℝ) : m ^ 2 ≤ sqRadius L i t :=
  (pow_le_pow_left₀ h.pos.le (h.le_shadow i t) 2).trans (sq_norm_le_planeDot_self _)

theorem Bounds.abs_planeDot_shadow_deriv_le (t : ℝ) :
    |planeDot (L.shadow i t) (deriv (L.shadow i) t)| ≤ 2 * M ^ 2 := by
  calc _ ≤ 2 * ‖L.shadow i t‖ * ‖deriv (L.shadow i) t‖ := abs_planeDot_le _ _
    _ ≤ 2 * M * M := by
      have := h.pos'.le
      gcongr
      exacts [h.shadow_le i t, h.deriv_le i t]
    _ = _ := by ring

theorem Bounds.abs_sqRadius_sub_le (x y : ℝ) :
    |sqRadius L i y - sqRadius L i x| ≤ 4 * M ^ 2 * |y - x| := by
  simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4 * M ^ 2)
    (fun t _ => (hasDerivAt_sqRadius i t).hasDerivWithinAt)
    (fun t _ => by
      rw [Real.norm_eq_abs, abs_mul, abs_two]
      linarith [h.abs_planeDot_shadow_deriv_le (i := i) t])
    (mem_univ x) (mem_univ y)

/-- Where the angular momentum is small, the distance to the origin is strictly monotone. -/
theorem Bounds.strictMonoOn_or_strictAntiOn {z R : ℝ} (hz : |L.turn i z| ≤ m ^ 2 / 2)
    (hR : 8 * M ^ 2 * R < m ^ 2) :
    StrictMonoOn (sqRadius L i) (Icc (z - R) (z + R)) ∨
      StrictAntiOn (sqRadius L i) (Icc (z - R) (z + R)) := by
  set g : ℝ → ℝ := fun t => planeDot (L.shadow i t) (deriv (L.shadow i) t) with hg
  have hg' : ∀ t, HasDerivAt g (planeDot (deriv (L.shadow i) t) (deriv (L.shadow i) t) +
      planeDot (L.shadow i t) (deriv (deriv (L.shadow i)) t)) t := fun t =>
    hasDerivAt_planeDot (L.hasDerivAt_shadow i t) (L.hasDerivAt_deriv_shadow i t)
  have hlip : ∀ t, |g t - g z| ≤ 4 * M ^ 2 * |t - z| := fun t => by
    simpa using convex_univ.norm_image_sub_le_of_norm_hasDerivWithin_le (C := 4 * M ^ 2)
      (fun t _ => (hg' t).hasDerivWithinAt)
      (fun t _ => by
        have := h.pos'.le
        rw [Real.norm_eq_abs]
        calc _ ≤ 2 * ‖deriv (L.shadow i) t‖ * ‖deriv (L.shadow i) t‖ +
              2 * ‖L.shadow i t‖ * ‖deriv (deriv (L.shadow i)) t‖ :=
              (abs_add_le _ _).trans (add_le_add (abs_planeDot_le _ _) (abs_planeDot_le _ _))
          _ ≤ 2 * M * M + 2 * M * M := by
            gcongr
            exacts [h.deriv_le i t, h.deriv_le i t, h.shadow_le i t, h.deriv_deriv_le i t]
          _ = _ := by ring)
      (mem_univ z) (mem_univ t)
  have hgz : m ^ 2 / 2 < |g z| := by
    have h₁ := planeCross_sq_add_planeDot_sq (L.shadow i z) (deriv (L.shadow i) z)
    have h₂ : m ^ 2 * m ^ 2 ≤ planeDot (L.shadow i z) (L.shadow i z) *
        planeDot (deriv (L.shadow i) z) (deriv (L.shadow i) z) :=
      mul_le_mul (h.sq_le_sqRadius z)
        ((pow_le_pow_left₀ h.pos.le (h.le_deriv i z) 2).trans (sq_norm_le_planeDot_self _))
        (by positivity) ((sq_nonneg m).trans (h.sq_le_sqRadius z))
    have h₃ : L.turn i z ^ 2 ≤ (m ^ 2 / 2) ^ 2 := by
      rw [← sq_abs (L.turn i z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hz 2
    have hm : 0 < m ^ 2 * m ^ 2 := by have := h.pos; positivity
    refine lt_of_pow_lt_pow_left₀ 2 (abs_nonneg _) ?_
    rw [sq_abs]
    simp only [Link.turn] at h₃
    simp only [hg]
    nlinarith
  have hne : ∀ t ∈ Icc (z - R) (z + R), |g t - g z| < |g z| := fun t ht => by
    have : |t - z| ≤ R := abs_sub_le_iff.2 ⟨by linarith [ht.2], by linarith [ht.1]⟩
    nlinarith [hlip t, sq_nonneg M]
  have hcont : ContinuousOn (sqRadius L i) (Icc (z - R) (z + R)) := fun t _ =>
    (hasDerivAt_sqRadius i t).continuousAt.continuousWithinAt
  rcases lt_or_gt_of_ne (a := g z) (b := 0) (fun e => by rw [e, abs_zero] at hgz; nlinarith [h.pos])
    with hneg | hpos
  · refine .inr (strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc _ _) hcont
      (fun t _ => (hasDerivAt_sqRadius i t).hasDerivWithinAt) fun t ht => ?_)
    have := abs_lt.1 (hne t (interior_subset ht))
    rw [abs_of_neg hneg] at this
    simp only [hg] at this ⊢
    linarith [this.2]
  · refine .inl (strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _) hcont
      (fun t _ => (hasDerivAt_sqRadius i t).hasDerivWithinAt) fun t ht => ?_)
    have := abs_lt.1 (hne t (interior_subset ht))
    rw [abs_of_pos hpos] at this
    simp only [hg] at this ⊢
    linarith [this.1]

end Canon.Braiding
