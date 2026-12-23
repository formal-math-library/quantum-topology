/-
A closed ribbon with small circles around some of its points, and their deformations.
-/
import Canon.Lemmas.RibbonGraph.Det3
import Canon.Lemmas.RibbonGraph.LoopSystem
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Small circles around a closed ribbon

A framed closed curve moving in the open cube without double points carries along, around some of
its moving points, small ellipses in moving planes transversal to it: for all sufficiently small
sizes they are a system of framed closed curves at every time, so the two ends are deformable
into each other.

## Main definitions

* `RibbonGraphB.meridianCircle c a b`: the ellipse with centre `c` and radii `a`, `b`.
* `RibbonGraphB.withMeridians γ p a b ε`: the curve `γ` followed by the ellipses around its points.

## Main results

* `RibbonGraphB.exists_isLoopSystem_withMeridians`: for all small sizes they are a loop system at
  every time.
-/

open CategoryTheory MonoidalCategory Set Metric Filter Topology
open scoped ContDiff

noncomputable section

namespace RibbonGraphB

/-- The ellipse with centre `c` and radii `a`, `b`, of period `1`. -/
def meridianCircle (c a b : ℝ × ℝ × ℝ) (s : ℝ) : ℝ × ℝ × ℝ :=
  c + Real.cos (2 * Real.pi * s) • a + Real.sin (2 * Real.pi * s) • b

/-- The curve `γ` followed by the ellipses of the radii `ε • a j`, `ε • b j` around its points of
parameters `p j`. -/
def withMeridians {n : ℕ} (γ : ℝ → ℝ × ℝ × ℝ) (p : Fin n → ℝ) (a b : Fin n → ℝ × ℝ × ℝ) (ε : ℝ) :
    Fin (n + 1) → ℝ → ℝ × ℝ × ℝ :=
  Fin.cons γ fun j => meridianCircle (γ (p j)) (ε • a j) (ε • b j)

/-- The framings of a curve and the constant framings of the ellipses around its points. -/
def withNormals {n : ℕ} (ν : ℝ → ℝ × ℝ × ℝ) (c : Fin n → ℝ × ℝ × ℝ) :
    Fin (n + 1) → ℝ → ℝ × ℝ × ℝ :=
  Fin.cons ν fun j _ => c j

theorem contDiff_meridianCircle (c a b : ℝ × ℝ × ℝ) : ContDiff ℝ ∞ (meridianCircle c a b) := by
  unfold meridianCircle
  fun_prop

theorem periodic_meridianCircle (c a b : ℝ × ℝ × ℝ) :
    Function.Periodic (meridianCircle c a b) 1 := by
  intro s
  simp only [meridianCircle, mul_add, mul_one, Real.cos_add_two_pi, Real.sin_add_two_pi]

theorem hasDerivAt_meridianCircle (c a b : ℝ × ℝ × ℝ) (s : ℝ) :
    HasDerivAt (meridianCircle c a b)
      ((-(2 * Real.pi * Real.sin (2 * Real.pi * s))) • a +
        (2 * Real.pi * Real.cos (2 * Real.pi * s)) • b) s := by
  have h : HasDerivAt (fun s : ℝ => 2 * Real.pi * s) (2 * Real.pi) s := by
    simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
  refine (((hasDerivAt_const s c).add (h.cos.smul_const a)).add
    (h.sin.smul_const b)).congr_deriv ?_
  rw [zero_add, neg_mul, mul_comm (Real.sin _), mul_comm (Real.cos _)]

/-- Three vectors with nonzero determinant are independent: only the trivial combination of them
vanishes. -/
theorem eq_zero_of_det3_ne_zero {a b c : ℝ × ℝ × ℝ} (h : det3 c a b ≠ 0) {x y z : ℝ}
    (e : x • a + y • b + z • c = 0) : x = 0 ∧ y = 0 ∧ z = 0 := by
  simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at e
  obtain ⟨e1, e2, e3⟩ := e
  refine ⟨?_, ?_, ?_⟩
  all_goals
    refine (mul_eq_zero.1 ?_).resolve_right h
    simp only [det3]
  · linear_combination
      (b.2.1 * c.2.2 - b.2.2 * c.2.1) * e1 + (b.2.2 * c.1 - b.1 * c.2.2) * e2 +
        (b.1 * c.2.1 - b.2.1 * c.1) * e3
  · linear_combination
      (c.2.1 * a.2.2 - c.2.2 * a.2.1) * e1 + (c.2.2 * a.1 - c.1 * a.2.2) * e2 +
        (c.1 * a.2.1 - c.2.1 * a.1) * e3
  · linear_combination
      (a.2.1 * b.2.2 - a.2.2 * b.2.1) * e1 + (a.2.2 * b.1 - a.1 * b.2.2) * e2 +
        (a.1 * b.2.1 - a.2.1 * b.1) * e3

/-- The plane of an ellipse: the determinant of its offsets from the centre with the radii
vanishes. -/
theorem det3_offset_eq_zero (a b : ℝ × ℝ × ℝ) (x y : ℝ) : det3 (x • a + y • b) a b = 0 := by
  simp only [det3, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- An ellipse with independent radii passes through its centre for size `0` only. -/
theorem meridianCircle_smul_ne_centre {v a b c : ℝ × ℝ × ℝ} (h : det3 v a b ≠ 0) {ε : ℝ} {s : ℝ}
    (e : meridianCircle c (ε • a) (ε • b) s = c) : ε = 0 := by
  have e' : (Real.cos (2 * Real.pi * s) * ε) • a + (Real.sin (2 * Real.pi * s) * ε) • b +
      (0 : ℝ) • v = 0 := by
    rw [zero_smul, add_zero, mul_smul, mul_smul]
    simpa [meridianCircle, add_assoc] using e
  obtain ⟨hx, hy, -⟩ := eq_zero_of_det3_ne_zero h e'
  nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * s), mul_self_nonneg ε]

/-- An ellipse with independent radii has no double point. -/
theorem meridianCircle_injective {v a b c : ℝ × ℝ × ℝ} (h : det3 v a b ≠ 0) {ε : ℝ} (hε : ε ≠ 0)
    {s s' : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (hs' : s' ∈ Icc (0 : ℝ) 1)
    (e : meridianCircle c (ε • a) (ε • b) s = meridianCircle c (ε • a) (ε • b) s') :
    s = s' ∨ |s - s'| = 1 := by
  have e0 : ((Real.cos (2 * Real.pi * s) - Real.cos (2 * Real.pi * s')) * ε) • a +
      ((Real.sin (2 * Real.pi * s) - Real.sin (2 * Real.pi * s')) * ε) • b + (0 : ℝ) • v = 0 := by
    rw [← sub_eq_zero.2 e, zero_smul]
    simp only [meridianCircle, mul_smul, sub_smul]
    abel
  obtain ⟨hx, hy, -⟩ := eq_zero_of_det3_ne_zero h e0
  have hcos := sub_eq_zero.1 ((mul_eq_zero.1 hx).resolve_right hε)
  have hsin := sub_eq_zero.1 ((mul_eq_zero.1 hy).resolve_right hε)
  obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 (Real.Angle.cos_sin_inj hcos hsin)
  have hk' : s - s' = k := mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)
  have h1 : |s - s'| ≤ 1 := abs_le.2 ⟨by linarith [hs.1, hs'.2], by linarith [hs.2, hs'.1]⟩
  rw [hk'] at h1 ⊢
  have h2 : |k| ≤ 1 := by exact_mod_cast h1
  have h3 := abs_le.1 h2
  rcases (show k = 0 ∨ k = 1 ∨ k = -1 by omega) with rfl | rfl | rfl
  · exact Or.inl (sub_eq_zero.1 (by simpa using hk'))
  · exact Or.inr (by norm_num)
  · exact Or.inr (by norm_num)

/-- An ellipse with independent radii and a framing out of their plane is nowhere tangent to the
framing. -/
theorem independent_meridianCircle {v a b c : ℝ × ℝ × ℝ} (h : det3 v a b ≠ 0) {ε : ℝ} (hε : ε ≠ 0)
    (s : ℝ) : LinearIndependent ℝ ![deriv (meridianCircle c (ε • a) (ε • b)) s, v] := by
  rw [(hasDerivAt_meridianCircle _ _ _ s).deriv, LinearIndependent.pair_iff]
  intro x y e
  have e' : (-(x * (2 * Real.pi * Real.sin (2 * Real.pi * s)) * ε)) • a +
      (x * (2 * Real.pi * Real.cos (2 * Real.pi * s)) * ε) • b + y • v = 0 := by
    rw [← e]
    simp only [smul_add, smul_smul, smul_neg, neg_smul, neg_mul, mul_assoc]
  obtain ⟨hx, hy, hz⟩ := eq_zero_of_det3_ne_zero h e'
  refine ⟨(mul_eq_zero.1 (?_ : x * (2 * Real.pi * ε) = 0)).resolve_right
    (mul_ne_zero Real.two_pi_pos.ne' hε), hz⟩
  linear_combination Real.cos (2 * Real.pi * s) * hy - Real.sin (2 * Real.pi * s) * hx -
    x * (2 * Real.pi * ε) * Real.sin_sq_add_cos_sq (2 * Real.pi * s)

/-- A framed closed curve moving smoothly without double points, with ellipses of small size in
moving planes transversal to it around moving points of it, is a system of framed closed curves at
every time, for all sufficiently small sizes. -/
theorem exists_isLoopSystem_withMeridians {n : ℕ} {γ ν : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1,
      IsLoopSystem (fun _ : Fin 1 => fun s => γ (t, s)) fun _ s => ν (t, s))
    {p : Fin n → ℝ → ℝ} {a b c : Fin n → ℝ → ℝ × ℝ × ℝ} (hp : ∀ j, Continuous (p j))
    (ha : ∀ j, Continuous (a j)) (hb : ∀ j, Continuous (b j))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j k, γ (t, p j t) = γ (t, p k t) → j = k)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j,
      det3 (deriv (fun s => γ (t, s)) (p j t)) (a j t) (b j t) ≠ 0)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, det3 (c j t) (a j t) (b j t) ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ t ∈ Icc (0 : ℝ) 1,
      IsLoopSystem
        (withMeridians (fun s => γ (t, s)) (fun j => p j t) (fun j => a j t) (fun j => b j t) ε)
        (withNormals (fun s => ν (t, s)) fun j => c j t) := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hopen : IsOpen openCube :=
    ((isOpen_Ioo.prod isOpen_Ioo).preimage (continuous_fst.prodMk continuous_snd.fst)).inter
      (isOpen_Ioo.preimage continuous_snd.snd)
  have hγc : Continuous γ := hγ.continuous
  -- the circle of size `ε`, at the time `t` and the parameter `s`
  set O : Fin n → ℝ × ℝ × ℝ → ℝ × ℝ × ℝ := fun j w =>
    meridianCircle (γ (w.2.1, p j w.2.1)) (w.1 • a j w.2.1) (w.1 • b j w.2.1) w.2.2 with hO
  have hOc : ∀ j, Continuous (O j) := fun j => by
    have h1 := hp j
    have h2 := ha j
    have h3 := hb j
    simp only [hO, meridianCircle]
    fun_prop
  have hO0 : ∀ j t s, O j (0, t, s) = γ (t, p j t) := fun j t s => by
    simp [hO, meridianCircle]
  -- the circles stay in the cube
  have hcube : ∀ j, ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      O j (ε, x) ∈ openCube := fun j =>
    (hI.prod hI).eventually_forall_of_forall_eventually fun x hx => by
      refine (hOc j).continuousAt.preimage_mem_nhds (hopen.mem_nhds ?_)
      rw [hO0]
      have hper := ((hK x.1 hx.1).periodic 0).1
      obtain ⟨y, hy, e⟩ := hper.exists_mem_Ico₀ one_pos (p j x.1)
      rw [e]
      exact (hK x.1 hx.1).mem_openCube 0 y (Ico_subset_Icc_self hy)
  -- two circles do not meet
  have hdisj : ∀ j k, j ≠ k → ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
        O j (ε, x.1, x.2.1) ≠ O k (ε, x.1, x.2.2) := fun j k hjk =>
    (hI.prod (hI.prod hI)).eventually_forall_of_forall_eventually fun x hx => by
      refine (isOpen_ne_fun ((hOc j).comp ?_) ((hOc k).comp ?_)).mem_nhds ?_
      · fun_prop
      · fun_prop
      · show O j (0, x.1, x.2.1) ≠ O k (0, x.1, x.2.2)
        rw [hO0, hO0]
        exact fun e => hjk (hne x.1 hx.1 j k e)
  -- a circle does not meet the curve
  have hapart : ∀ j, ∀ᶠ ε in 𝓝 (0 : ℝ),
      ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)),
        x.1 ∈ Icc (0 : ℝ) 1 → O j (ε, x.1, x.2.1) = γ (x.1, p j x.1 + x.2.2) → ε = 0 := fun j =>
    (hI.prod (hI.prod isCompact_Icc)).eventually_forall_of_forall_eventually fun x hx => by
      obtain ⟨t, s, u⟩ := x
      obtain ⟨ht, -, hu⟩ := hx
      rcases eq_or_ne u 0 with rfl | hu0
      · -- near the point itself the curve leaves the plane of the circle
        set g : ℝ × ℝ → ℝ := fun y =>
          det3 (fderiv ℝ γ (y.1, p j y.1 + y.2) (0, 1)) (a j y.1) (b j y.1) with hg
        have hgc : Continuous g := by
          have hd := (hγ.continuous_fderiv (by simp)).comp
            (continuous_fst.prodMk (((hp j).comp continuous_fst).add continuous_snd))
          have hd' : Continuous fun y : ℝ × ℝ =>
              fderiv ℝ γ (y.1, p j y.1 + y.2) ((0 : ℝ), (1 : ℝ)) := hd.clm_apply continuous_const
          have h2 := ha j
          have h3 := hb j
          simp only [hg, det3]
          fun_prop
        have hd : ∀ (t v : ℝ), HasDerivAt (fun v => γ (t, v)) (fderiv ℝ γ (t, v) (0, 1)) v :=
          fun t v => (hγ.differentiable (by simp) (t, v)).hasFDerivAt.comp_hasDerivAt v
            ((hasDerivAt_const v t).prodMk (hasDerivAt_id v))
        have hg0 : g (t, 0) ≠ 0 := by
          simpa [hg, (hd t (p j t)).deriv] using htr t ht j
        obtain ⟨δ, hδ, hball⟩ :=
          Metric.eventually_nhds_iff.1 (hgc.continuousAt.eventually_ne hg0)
        have hlim : ∀ᶠ z in 𝓝 ((0 : ℝ), t, s, (0 : ℝ)),
            dist (z.2.1, z.2.2.2) (t, (0 : ℝ)) < δ :=
          (isOpen_lt (by fun_prop) continuous_const).mem_nhds (by simpa using hδ)
        filter_upwards [hlim] with z hz hzI e
        obtain ⟨ε, t', s', u'⟩ := z
        dsimp only at hz hzI e ⊢
        set F : ℝ → ℝ := fun v => det3 (γ (t', p j t' + v) - γ (t', p j t')) (a j t') (b j t')
          with hF
        have hF' : ∀ v, HasDerivAt F (g (t', v)) v := fun v => by
          have h : HasDerivAt (fun v => γ (t', p j t' + v) - γ (t', p j t'))
              (fderiv ℝ γ (t', p j t' + v) (0, 1)) v :=
            ((hd t' (p j t' + v)).comp_const_add (p j t') v).sub_const (γ (t', p j t'))
          have h1 : HasDerivAt (fun v => (γ (t', p j t' + v) - γ (t', p j t')).1)
              (fderiv ℝ γ (t', p j t' + v) (0, 1)).1 v :=
            (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt v h
          have h23 : HasDerivAt (fun v => (γ (t', p j t' + v) - γ (t', p j t')).2)
              (fderiv ℝ γ (t', p j t' + v) (0, 1)).2 v :=
            (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)).hasFDerivAt.comp_hasDerivAt v h
          have h2 : HasDerivAt (fun v => (γ (t', p j t' + v) - γ (t', p j t')).2.1)
              (fderiv ℝ γ (t', p j t' + v) (0, 1)).2.1 v :=
            (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v h23
          have h3 : HasDerivAt (fun v => (γ (t', p j t' + v) - γ (t', p j t')).2.2)
              (fderiv ℝ γ (t', p j t' + v) (0, 1)).2.2 v :=
            (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt v h23
          exact (((h1.mul_const ((a j t').2.1 * (b j t').2.2 - (a j t').2.2 * (b j t').2.1)).sub
            (h2.mul_const ((a j t').1 * (b j t').2.2 - (a j t').2.2 * (b j t').1))).add
            (h3.mul_const ((a j t').1 * (b j t').2.1 - (a j t').2.1 * (b j t').1)))
        have hFu : F u' = 0 := by
          simp only [hF, ← e, hO, meridianCircle, add_sub_cancel_left, add_assoc, smul_smul]
          exact det3_offset_eq_zero _ _ _ _
        have hu' : u' = 0 := by
          by_contra hne'
          have hdist : ∀ v ∈ uIcc (0 : ℝ) u', dist (t', v) (t, (0 : ℝ)) < δ := fun v hv => by
            refine lt_of_le_of_lt ?_ hz
            rw [Prod.dist_eq, Prod.dist_eq]
            refine max_le_max le_rfl ?_
            simp only [Real.dist_eq, sub_zero]
            simpa using abs_sub_left_of_mem_uIcc hv
          have hF0 : F 0 = 0 := by simp [hF, det3_zero_left]
          rcases lt_or_gt_of_ne hne' with hlt | hlt
          · obtain ⟨v, hv, hv0⟩ := exists_hasDerivAt_eq_zero hlt
              (fun v _ => (hF' v).continuousAt.continuousWithinAt) (hFu.trans hF0.symm)
              (fun v _ => hF' v)
            exact hball (hdist v (by rw [uIcc_of_ge hlt.le]; exact Ioo_subset_Icc_self hv)) hv0
          · obtain ⟨v, hv, hv0⟩ := exists_hasDerivAt_eq_zero hlt
              (fun v _ => (hF' v).continuousAt.continuousWithinAt) (hF0.trans hFu.symm)
              (fun v _ => hF' v)
            exact hball (hdist v (by rw [uIcc_of_le hlt.le]; exact Ioo_subset_Icc_self hv)) hv0
        rw [hu', add_zero] at e
        exact meridianCircle_smul_ne_centre (hc t' hzI j) e
      · -- away from it the curve stays away from the centre
        have hne0 : O j (0, t, s) ≠ γ (t, p j t + u) := by
          rw [hO0]
          intro e
          have hper := ((hK t ht).periodic 0).1
          have hf : ∀ y, γ (t, y) = γ (t, Int.fract y) := fun y => by
            have := Function.Periodic.sub_int_mul_eq (x := y) hper ⌊y⌋
            rw [mul_one] at this
            exact this.symm
          rw [hf (p j t), hf (p j t + u)] at e
          have h := ((hK t ht).injective 0 0 _ ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ _
            ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩ e).2
          have h' : Int.fract (p j t) = Int.fract (p j t + u) := by
            rcases h with h | h
            · exact h
            · exfalso
              rcases abs_cases (Int.fract (p j t) - Int.fract (p j t + u)) with ⟨h', -⟩ | ⟨h', -⟩
              all_goals
                linarith [Int.fract_nonneg (p j t), Int.fract_lt_one (p j t),
                  Int.fract_nonneg (p j t + u), Int.fract_lt_one (p j t + u)]
          obtain ⟨k, hk⟩ := Int.fract_eq_fract.1 h'
          have hk' : (k : ℝ) = -u := by linarith
          have hk1 : |(k : ℝ)| < 1 := by
            rw [hk', abs_neg, abs_lt]
            constructor <;> linarith [hu.1, hu.2]
          have hk2 : |k| < 1 := by exact_mod_cast hk1
          rw [Int.abs_lt_one_iff.1 hk2] at hk'
          exact hu0 (by simpa [eq_comm] using hk')
        have hpc : Continuous fun z : ℝ × ℝ × ℝ × ℝ => γ (z.2.1, p j z.2.1 + z.2.2.2) := by
          have h1 := hp j
          fun_prop
        have h := (isOpen_ne_fun ((hOc j).comp (show Continuous fun z : ℝ × ℝ × ℝ × ℝ =>
          (z.1, z.2.1, z.2.2.1) by fun_prop)) hpc).mem_nhds
          (show ((0 : ℝ), t, s, u) ∈ _ from hne0)
        filter_upwards [h] with z hz _ e using absurd e hz
  -- all conditions at one size
  have hall : ∀ᶠ ε in 𝓝 (0 : ℝ), (∀ j, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      O j (ε, x) ∈ openCube) ∧
      (∀ j k, j ≠ k → ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1),
        O j (ε, x.1, x.2.1) ≠ O k (ε, x.1, x.2.2)) ∧
      ∀ j, ∀ x ∈ Icc (0 : ℝ) 1 ×ˢ (Icc (0 : ℝ) 1 ×ˢ Icc (-1 / 2 : ℝ) (1 / 2)),
        x.1 ∈ Icc (0 : ℝ) 1 → O j (ε, x.1, x.2.1) = γ (x.1, p j x.1 + x.2.2) → ε = 0 := by
    refine ((eventually_all.2 hcube).and
      ((eventually_all.2 fun j => eventually_all.2 fun k => ?_).and (eventually_all.2 hapart)))
    rcases eq_or_ne j k with h | h
    · exact Eventually.of_forall fun _ h' => absurd h h'
    · exact (hdisj j k h).mono fun _ h' _ => h'
  obtain ⟨δ, hδ, hsmall⟩ := Metric.eventually_nhds_iff.1 hall
  refine ⟨δ / 2, by linarith, fun ε hε t ht => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hsmall (show dist ε 0 < δ by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε.1]; linarith [hε.2])
  have hloop := hK t ht
  have hmeet : ∀ j, ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1, O j (ε, t, s') ≠ γ (t, s) := by
    intro j s _ s' hs' e
    refine hε.1.ne' (h3 j (t, s', (s - p j t) - round (s - p j t)) ⟨ht, hs', ?_⟩ ht ?_)
    · have := abs_le.1 (abs_sub_round (s - p j t))
      exact ⟨by linarith [this.1], by linarith [this.2]⟩
    · refine e.trans ?_
      rw [show p j t + (s - p j t - round (s - p j t)) = s - round (s - p j t) by ring]
      have := Function.Periodic.sub_int_mul_eq (x := s) (hloop.periodic 0).1 (round (s - p j t))
      rw [mul_one] at this
      exact this.symm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine Fin.cases (hloop.strand_contDiff 0) fun j => ?_
    exact contDiff_meridianCircle _ _ _
  · refine Fin.cases (hloop.framing_contDiff 0) fun j => ?_
    exact contDiff_const
  · refine Fin.cases (hloop.periodic 0) fun j => ?_
    exact ⟨periodic_meridianCircle _ _ _, fun _ => rfl⟩
  · refine Fin.cases (hloop.independent 0) fun j s _ => ?_
    exact independent_meridianCircle (hc t ht j) hε.1.ne' s
  · refine Fin.cases (fun r' s hs => ?_) fun j r' s hs => ?_
    · refine Fin.cases (fun s' hs' e => ⟨rfl, (hloop.injective 0 0 s hs s' hs' e).2⟩)
        (fun k s' hs' e => absurd e.symm (hmeet k s hs s' hs')) r'
    · refine Fin.cases (fun s' hs' e => absurd e (hmeet j s' hs' s hs))
        (fun k s' hs' e => ?_) r'
      rcases eq_or_ne j k with rfl | h
      · exact ⟨rfl, meridianCircle_injective (hc t ht j) hε.1.ne' hs hs' e⟩
      · exact absurd e (h2 j k h (t, s, s') ⟨ht, hs, hs'⟩)
  · refine Fin.cases (hloop.mem_openCube 0) fun j s hs => ?_
    exact h1 j (t, s) ⟨ht, hs⟩

/-- The two ends of a framed closed curve moving with small ellipses around some of its points are
deformable into each other, for all sufficiently small sizes of the ellipses at both ends. -/
theorem exists_isDeformableTo_withMeridians {C : Type*} [Category C] [MonoidalCategory C]
    [RightRigidCategory C] {n : ℕ} {γ ν : ℝ × ℝ → ℝ × ℝ × ℝ}
    (hγ : ContDiff ℝ ∞ γ) (hν : ContDiff ℝ ∞ ν)
    (hK : ∀ t ∈ Icc (0 : ℝ) 1,
      IsLoopSystem (fun _ : Fin 1 => fun s => γ (t, s)) fun _ s => ν (t, s))
    {p : Fin n → ℝ → ℝ} {a b c : Fin n → ℝ → ℝ × ℝ × ℝ} (hp : ∀ j, ContDiff ℝ ∞ (p j))
    (ha : ∀ j, ContDiff ℝ ∞ (a j)) (hb : ∀ j, ContDiff ℝ ∞ (b j)) (hcs : ∀ j, ContDiff ℝ ∞ (c j))
    (hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j k, γ (t, p j t) = γ (t, p k t) → j = k)
    (htr : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j,
      det3 (deriv (fun s => γ (t, s)) (p j t)) (a j t) (b j t) ≠ 0)
    (hc : ∀ t ∈ Icc (0 : ℝ) 1, ∀ j, det3 (c j t) (a j t) (b j t) ≠ 0) :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Ioc 0 ε₀, ∀ ε' ∈ Ioc 0 ε₀, ∀ col : Fin (n + 1) → C,
      ∃ (h0 : IsLoopSystem
          (withMeridians (fun s => γ (0, s)) (fun j => p j 0) (fun j => a j 0) (fun j => b j 0) ε)
          (withNormals (fun s => ν (0, s)) fun j => c j 0))
        (h1 : IsLoopSystem
          (withMeridians (fun s => γ (1, s)) (fun j => p j 1) (fun j => a j 1) (fun j => b j 1) ε')
          (withNormals (fun s => ν (1, s)) fun j => c j 1)),
        (Diagram.ofLoops h0 col).IsDeformableTo (Diagram.ofLoops h1 col) := by
  obtain ⟨ε₀, h0, h⟩ := exists_isLoopSystem_withMeridians hγ hK (fun j => (hp j).continuous)
    (fun j => (ha j).continuous) (fun j => (hb j).continuous) hne htr hc
  refine ⟨ε₀, h0, fun ε hε ε' hε' col =>
    ⟨h ε hε 0 (left_mem_Icc.2 zero_le_one), h ε' hε' 1 (right_mem_Icc.2 zero_le_one), ?_⟩⟩
  have hsize : ∀ t ∈ Icc (0 : ℝ) 1, (1 - t) * ε + t * ε' ∈ Ioc 0 ε₀ := fun t ht =>
    convex_Ioc 0 ε₀ hε hε' (by linarith [ht.2]) ht.1 (by ring)
  have hd := Diagram.isDeformableTo_ofLoops
    (γ := fun r z => withMeridians (fun s => γ (z.1, s)) (fun j => p j z.1) (fun j => a j z.1)
      (fun j => b j z.1) ((1 - z.1) * ε + z.1 * ε') r z.2)
    (ν := fun r z => withNormals (fun s => ν (z.1, s)) (fun j => c j z.1) r z.2)
    (Fin.cases hγ fun j => by
      have h1 := hγ.comp (contDiff_fst.prodMk ((hp j).comp contDiff_fst) :
        ContDiff ℝ ∞ fun z : ℝ × ℝ => (z.1, p j z.1))
      have h2 := (ha j).comp (contDiff_fst (E := ℝ) (F := ℝ))
      have h3 := (hb j).comp (contDiff_fst (E := ℝ) (F := ℝ))
      simp only [Function.comp_def] at h1 h2 h3
      show ContDiff ℝ ∞ fun z : ℝ × ℝ =>
        meridianCircle (γ (z.1, p j z.1)) (((1 - z.1) * ε + z.1 * ε') • a j z.1)
          (((1 - z.1) * ε + z.1 * ε') • b j z.1) z.2
      unfold meridianCircle
      fun_prop)
    (Fin.cases hν fun j => (hcs j).comp contDiff_fst)
    (fun t ht => h _ (hsize t ht) t ht) col
  simpa only [sub_zero, one_mul, zero_mul, add_zero, sub_self, zero_add] using hd

end RibbonGraphB

end
