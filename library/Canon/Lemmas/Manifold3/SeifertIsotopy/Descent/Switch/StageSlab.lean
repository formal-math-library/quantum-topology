/-
Turning the fibre coordinate so that the wide middle level becomes a slab.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StageWide

/-!
# The slab

The wide graph lies between the ovals `log ‖1 - s²‖ = ± 5/2`, and between them it is an even
function of the fibre coordinate, monotone from `0` to `π`. Turning the fibre coordinate over each
point of the base carries it, between the ovals, to the two values `± π/2`: the lower side becomes
the outside of the outer oval with half of the fibre over the rest outside the inner ones.

## Main definitions

* `Manifold3.SeifertBlocks.ovalLog`: `log ‖1 - s²‖` as a function on the pants.

## Main results

* `Manifold3.SeifertBlocks.exists_stage_slab`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Filter Topology Metric unitInterval
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertBlocks

open SeifertIsotopy

/-- The logarithm of `‖1 - s²‖` at the point `z` of the pants. -/
def ovalLog (z : ℂ) : ℝ :=
  Real.log (64 / 9 * (‖z‖ * ‖z - Sweep.hole‖))

theorem ovalLog_saddlePoint (s : ℂ) :
    ovalLog (Sweep.saddlePoint s) = Real.log ‖1 - s ^ 2‖ := by
  rw [ovalLog, Sweep.norm_mul_saddlePoint, ← mul_assoc]
  norm_num

theorem continuousAt_ovalLog {z : ℂ} (hz : z ∈ domain) : ContinuousAt ovalLog z := by
  obtain ⟨h0, h1, -⟩ := Sweep.pos_of_mem_domain hz
  exact ContinuousAt.comp (g := Real.log) (Real.continuousAt_log (by positivity)) (by fun_prop)

/-- Two values of the cosine over half a turn. -/
theorem cos_two_pi_le_iff {x y : ℝ} (hx : x ∈ Icc 0 (1 / 2)) (hy : y ∈ Icc 0 (1 / 2)) :
    Real.cos (2 * π * x) ≤ Real.cos (2 * π * y) ↔ y ≤ x := by
  have hm : ∀ {v : ℝ}, v ∈ Icc (0 : ℝ) (1 / 2) → 2 * π * v ∈ Icc 0 π := fun hv =>
    ⟨mul_nonneg Real.two_pi_pos.le hv.1, by nlinarith [hv.2, Real.pi_pos]⟩
  rw [Real.strictAntiOn_cos.le_iff_ge (hm hx) (hm hy)]
  exact mul_le_mul_iff_of_pos_left Real.two_pi_pos

/-- An odd shift keeps the sign of the sine over a turn. -/
theorem sin_sign_oddShift {p q c : ℝ} (hp : p ∈ Ioo (0 : ℝ) (1 / 2)) (hq : q ∈ Ioo (0 : ℝ) (1 / 2))
    (c0 : -(1 / 2) ≤ c) (c1 : c ≤ 1 / 2) :
    (0 ≤ Real.sin (2 * π * c) ↔ 0 ≤ Real.sin (2 * π * oddShift p q (1 / 2) c)) ∧
      (Real.sin (2 * π * c) ≤ 0 ↔ Real.sin (2 * π * oddShift p q (1 / 2) c) ≤ 0) := by
  have hm := strictMono_oddShift hp hq
  have h0 := oddShift_zero p q (1 / 2 : ℝ)
  have hend : ∀ x : ℝ, |x| = 1 / 2 → oddShift p q (1 / 2) x = x := fun x hx =>
    oddShift_of_ge hp hx.ge
  have hpi := Real.two_pi_pos
  rcases lt_trichotomy c 0 with h | rfl | h
  · rcases eq_or_lt_of_le c0 with rfl | h'
    · rw [hend _ (by norm_num)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have g1 := hm h
      have g2 := hm h'
      rw [h0] at g1
      rw [hend _ (by norm_num)] at g2
      have a1 := Real.sin_neg_of_neg_of_neg_pi_lt (x := 2 * π * c) (by nlinarith) (by nlinarith)
      have a2 := Real.sin_neg_of_neg_of_neg_pi_lt (x := 2 * π * oddShift p q (1 / 2) c)
        (by nlinarith) (by nlinarith)
      exact ⟨iff_of_false a1.not_ge a2.not_ge, iff_of_true a1.le a2.le⟩
  · rw [h0]
    exact ⟨Iff.rfl, Iff.rfl⟩
  · rcases eq_or_lt_of_le c1 with rfl | h'
    · rw [hend _ (by norm_num)]
      exact ⟨Iff.rfl, Iff.rfl⟩
    · have g1 := hm h
      have g2 := hm h'
      rw [h0] at g1
      rw [hend (1 / 2) (by norm_num)] at g2
      have a1 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * c) (by nlinarith) (by nlinarith)
      have a2 := Real.sin_pos_of_pos_of_lt_pi (x := 2 * π * oddShift p q (1 / 2) c)
        (by nlinarith) (by nlinarith)
      exact ⟨iff_of_true a1.le a2.le, iff_of_false a1.not_ge a2.not_ge⟩

/-- The half width of the arc over a point of the base. -/
def slabWidth (l : ℝ) : ℝ :=
  1 / 4 + (Real.arccos (max (-(√2 / 2)) (min (√2 / 2) (√2 / 5 * l))) / (2 * π) - 1 / 4) *
    max 0 (min 1 ((4 - |l|) / (3 / 2)))

theorem arccos_clamp_mem (x : ℝ) :
    Real.arccos (max (-(√2 / 2)) (min (√2 / 2) x)) / (2 * π) ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg _
  have ha : Real.arccos (√2 / 2) = π / 4 := by
    rw [← Real.cos_pi_div_four, Real.arccos_cos] <;> linarith [Real.pi_pos]
  have hb : Real.arccos (-(√2 / 2)) = 3 * π / 4 := by
    rw [Real.arccos_neg, ha]
    ring
  have h1 : Real.arccos (√2 / 2) ≤ Real.arccos (max (-(√2 / 2)) (min (√2 / 2) x)) :=
    Real.arccos_le_arccos (max_le (by linarith) (min_le_left _ _))
  have h3 : Real.arccos (max (-(√2 / 2)) (min (√2 / 2) x)) ≤ Real.arccos (-(√2 / 2)) :=
    Real.arccos_le_arccos (le_max_left _ _)
  rw [ha] at h1
  rw [hb] at h3
  constructor
  · rw [le_div_iff₀ Real.two_pi_pos]
    linarith
  · rw [div_le_iff₀ Real.two_pi_pos]
    linarith

theorem slabWidth_mem (l : ℝ) : slabWidth l ∈ Icc (1 / 8 : ℝ) (3 / 8) := by
  obtain ⟨h1, h2⟩ := arccos_clamp_mem (√2 / 5 * l)
  have hc0 : 0 ≤ max 0 (min 1 ((4 - |l|) / (3 / 2))) := le_max_left _ _
  have hc1 : max 0 (min 1 ((4 - |l|) / (3 / 2))) ≤ 1 := max_le zero_le_one (min_le_left _ _)
  constructor <;> rw [slabWidth] <;> nlinarith

theorem slabWidth_of_ge {l : ℝ} (h : 4 ≤ |l|) : slabWidth l = 1 / 4 := by
  rw [slabWidth, max_eq_left ((min_le_right _ _).trans
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (by norm_num)))]
  ring

theorem continuous_slabWidth : Continuous slabWidth := by
  unfold slabWidth
  exact continuous_const.add ((((Real.continuous_arccos.comp (by fun_prop)).div_const _).sub
    continuous_const).mul (by fun_prop))

theorem slabWidth_spec {l : ℝ} (h : |l| ≤ 5 / 2) :
    Real.cos (2 * π * slabWidth l) = √2 / 5 * l ∧ (l = 5 / 2 → slabWidth l = 1 / 8) := by
  have h2 : 0 ≤ √2 := Real.sqrt_nonneg _
  have hcl : max (-(√2 / 2)) (min (√2 / 2) (√2 / 5 * l)) = √2 / 5 * l := by
    obtain ⟨h1, h1'⟩ := abs_le.1 h
    rw [min_eq_right (by nlinarith), max_eq_right (by nlinarith)]
  have hone : max 0 (min 1 ((4 - |l|) / (3 / 2))) = 1 := by
    rw [min_eq_left (by rw [le_div_iff₀ (by norm_num)]; linarith), max_eq_right zero_le_one]
  have hw : slabWidth l = Real.arccos (√2 / 5 * l) / (2 * π) := by
    rw [slabWidth, hone, hcl]
    ring
  have hsq : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
  have hb : |√2 / 5 * l| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ √2 / 5)]
    nlinarith [abs_nonneg l]
  refine ⟨?_, fun hl => ?_⟩
  · rw [hw, mul_div_cancel₀ _ Real.two_pi_pos.ne', Real.cos_arccos (abs_le.1 hb).1 (abs_le.1 hb).2]
  · rw [hw, hl, show √2 / 5 * (5 / 2) = √2 / 2 by ring, ← Real.cos_pi_div_four,
      Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
    field_simp
    norm_num

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] {o : Manifold.Orientation (𝓡 3) M} {α β a b : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b)

/-- **The slab.** An isotopy turning the fibre coordinate over each point of the base carries the
sides of the wide graph to half of the fibre between the ovals, with what lies beyond them. -/
theorem exists_stage_slab :
    ∃ k : M ≃ₜ M, Homeomorph.IsotopicThrough ⊤ k 1 ∧
      (∀ i t, k (B.torus i (t, 0)) = B.torus i (t, 0)) ∧
      ∀ φ, ∀ z ∈ domain, ∃ φ', k (B.pants (φ, z)) = B.pants (φ', z) ∧
        (wideRadius φ ≤ ovalLog z ↔
          5 / 2 ≤ ovalLog z ∨ (-(5 / 2) ≤ ovalLog z ∧ Real.cos φ' ≤ 0)) ∧
        (ovalLog z ≤ wideRadius φ ↔
          ovalLog z ≤ -(5 / 2) ∨ (ovalLog z ≤ 5 / 2 ∧ 0 ≤ Real.cos φ')) ∧
        (ovalLog z = wideRadius φ → (Real.cos φ' ≤ 0 ↔ √2 * Real.cos φ ≤ 1)) ∧
        (ovalLog z = 5 / 2 → |φ| ≤ π / 4 → φ' = 2 * φ) ∧
        ((0 ≤ Real.sin φ ↔ 0 ≤ Real.sin φ') ∧ (Real.sin φ ≤ 0 ↔ Real.sin φ' ≤ 0)) := by
  let width : I → ℂ → ℝ := fun t z =>
    (1 - (t : ℝ)) * slabWidth (ovalLog z) + (t : ℝ) * (1 / 4)
  let F : I → ℝ × ℂ → ℝ × ℂ := fun t x =>
    (2 * π * circleShift (slabWidth (ovalLog x.2)) (width t x.2) (x.1 / (2 * π)), x.2)
  have hw : ∀ l, slabWidth l ∈ Ioo (0 : ℝ) (1 / 2) := fun l =>
    ⟨lt_of_lt_of_le (by norm_num) (slabWidth_mem l).1,
      (slabWidth_mem l).2.trans_lt (by norm_num)⟩
  have hwt : ∀ t z, width t z ∈ Ioo (0 : ℝ) (1 / 2) := fun t z =>
    (convex_Ioo (0 : ℝ) (1 / 2)) (hw _) (show (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) by norm_num)
      (sub_nonneg.2 t.2.2) t.2.1 (by ring)
  set K : Set ℂ := closedBall 0 4 ∩
    {z | ‖z‖ * ‖z - Sweep.hole‖ ∈ Icc (9 / 64 * Real.exp (-4)) (9 / 64 * Real.exp 4)}
  have hK : IsCompact K :=
    (isCompact_closedBall _ _).inter_right (isClosed_Icc.preimage (by fun_prop))
  have hKd : K ⊆ domain := fun z hz => by
    have hp : 0 < ‖z‖ * ‖z - Sweep.hole‖ := lt_of_lt_of_le (by positivity) hz.2.1
    refine ⟨mem_ball_zero_iff.2 (lt_of_le_of_ne (mem_closedBall_zero_iff.1 hz.1) fun h4 => ?_), ?_⟩
    · have h1 := norm_sub_norm_le z Sweep.hole
      rw [Sweep.norm_hole] at h1
      have h55 : Real.exp 4 ≤ 55 := by
        rw [show (4 : ℝ) = (4 : ℕ) * 1 by norm_num, Real.exp_nat_mul]
        exact le_trans (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 4) (by norm_num)
      nlinarith [hz.2.2]
    · rintro (h | h)
      · simp [h] at hp
      · rw [mem_singleton_iff.1 h] at hp
        simp [Sweep.hole] at hp
  obtain ⟨k, hk, hkp, hko⟩ := B.exists_isotopic_of_family (F := F) (by
    refine ContinuousOn.prodMk ?_ (by fun_prop)
    refine continuous_const.continuousOn.mul ?_
    have hcs : Continuous fun q : ℝ × I × ℝ =>
        circleShift (slabWidth q.1) ((1 - (q.2.1 : ℝ)) * slabWidth q.1 + (q.2.1 : ℝ) * (1 / 4))
          q.2.2 := by
      have h1 : Continuous fun q : ℝ × I × ℝ => slabWidth q.1 :=
        continuous_slabWidth.comp continuous_fst
      exact continuous_circleShift h1 (by fun_prop) (by fun_prop) fun q => hw q.1
    exact hcs.comp_continuousOn
      (f := fun x : I × ℝ × ℂ => (ovalLog x.2.2, x.1, x.2.1 / (2 * π)))
      ((ContinuousOn.comp (g := ovalLog) (fun z hz => (continuousAt_ovalLog hz).continuousWithinAt)
        (by fun_prop) fun x hx => hx.2.2).prodMk (by fun_prop)))
    (fun t => BijOn.mk (fun x hx => ⟨mem_univ _, hx.2⟩)
      (fun x _ y _ h => by
        simp only [F, Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        refine Prod.ext ?_ h2
        rw [h2, mul_right_inj' Real.two_pi_pos.ne'] at h1
        have := congrArg (circleShift (width t y.2) (slabWidth (ovalLog y.2))) h1
        rwa [circleShift_circleShift (hw _) (hwt t _), circleShift_circleShift (hw _) (hwt t _),
          div_left_inj' Real.two_pi_pos.ne'] at this)
      fun x hx => ⟨(2 * π * circleShift (width t x.2) (slabWidth (ovalLog x.2)) (x.1 / (2 * π)), x.2),
        ⟨mem_univ _, hx.2⟩, by
          simp only [F]
          rw [mul_div_cancel_left₀ _ Real.two_pi_pos.ne', circleShift_circleShift (hwt t _) (hw _),
            mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩)
    (fun t φ z _ n => by
      simp only [F, Prod.mk.injEq, and_true]
      rw [show (φ + n * (2 * π)) / (2 * π) = φ / (2 * π) + n by field_simp, circleShift_add_int]
      ring)
    (fun φ z _ => by
      simp only [F, width, Set.Icc.coe_zero, sub_zero, one_mul, zero_mul, add_zero, circleShift_self,
        mul_div_cancel₀ _ Real.two_pi_pos.ne'])
    hK hKd (fun t φ z hz hzK => by
      have h : 4 ≤ |ovalLog z| := by
        by_contra hlt
        rw [not_le, abs_lt] at hlt
        obtain ⟨h0, h1, -⟩ := Sweep.pos_of_mem_domain hz
        refine hzK ⟨mem_closedBall_zero_iff.2 (mem_ball_zero_iff.1 hz.1).le, ?_⟩
        show ‖z‖ * ‖z - Sweep.hole‖ ∈ Icc (9 / 64 * Real.exp (-4)) (9 / 64 * Real.exp 4)
        have e : Real.exp (ovalLog z) = 64 / 9 * (‖z‖ * ‖z - Sweep.hole‖) :=
          Real.exp_log (by positivity)
        have e1 := Real.exp_lt_exp.2 hlt.1
        have e2 := Real.exp_lt_exp.2 hlt.2
        rw [e] at e1 e2
        constructor <;> linarith
      simp only [F, width, slabWidth_of_ge h]
      rw [show (1 - (t : ℝ)) * (1 / 4) + (t : ℝ) * (1 / 4) = 1 / 4 by ring, circleShift_self,
        mul_div_cancel₀ _ Real.two_pi_pos.ne'])
  refine ⟨k, hk, fun i t => hko _ ?_, fun φ z hz => ?_⟩
  · rintro ⟨⟨φ, z⟩, ⟨-, hz⟩, he⟩
    exact B.torus_zero_ne i t φ z (hKd hz) he.symm
  set l := ovalLog z
  set p := slabWidth l
  set ψ := φ / (2 * π) with hψ
  set ψ' := circleShift p (1 / 4) ψ with hψ'
  have hφ : φ = 2 * π * ψ := by
    rw [hψ]
    field_simp
  have hq : (1 / 4 : ℝ) ∈ Ioo (0 : ℝ) (1 / 2) := by norm_num
  refine ⟨2 * π * ψ', ?_, ?_⟩
  · rw [hkp φ z hz]
    simp [F, width, hψ', hψ, p, l]
  have hv : ∀ x, |centredFract x| ∈ Icc (0 : ℝ) (1 / 2) := fun x =>
    ⟨abs_nonneg _, abs_le.2 ⟨(centredFract_mem x).1, (centredFract_mem x).2.le⟩⟩
  have hodd : |centredFract ψ'| = oddShift p (1 / 4) (1 / 2) |centredFract ψ| := by
    rw [hψ', centredFract_circleShift (hw l) hq]
    have hm := (strictMono_oddShift (hw l) hq).monotone
    rcases le_total 0 (centredFract ψ) with h | h
    · rw [abs_of_nonneg h, abs_of_nonneg]
      simpa [oddShift_zero] using hm h
    · rw [abs_of_nonpos h, abs_of_nonpos, oddShift_neg]
      simpa [oddShift_zero] using hm h
  have hp : oddShift p (1 / 4) (1 / 2) p = 1 / 4 := by
    rw [oddShift_of_abs_le (hw l) (abs_of_pos (hw l).1).le, div_mul_cancel₀ _ (hw l).1.ne']
  have hquarter : Real.cos (2 * π * (1 / 4)) = 0 := by
    rw [show 2 * π * (1 / 4) = π / 2 by ring, Real.cos_pi_div_two]
  have key : |l| ≤ 5 / 2 → (Real.cos (2 * π * ψ') ≤ 0 ↔ Real.cos φ ≤ √2 / 5 * l) ∧
      (0 ≤ Real.cos (2 * π * ψ') ↔ √2 / 5 * l ≤ Real.cos φ) := by
    intro hl
    have hm := strictMono_oddShift (hw l) hq
    have hp' : p ∈ Icc (0 : ℝ) (1 / 2) := ⟨(hw l).1.le, (hw l).2.le⟩
    have hq' : (1 / 4 : ℝ) ∈ Icc (0 : ℝ) (1 / 2) := by norm_num
    rw [← (slabWidth_spec hl).1, hφ, cos_centredFract ψ, cos_centredFract ψ', ← hquarter,
      cos_two_pi_le_iff (hv _) hq', cos_two_pi_le_iff hq' (hv _), cos_two_pi_le_iff (hv _) hp',
      cos_two_pi_le_iff hp' (hv _), hodd]
    exact ⟨Iff.trans (by rw [hp]) (hm.le_iff_le (a := p) (b := |centredFract ψ|)),
      Iff.trans (by rw [hp]) (hm.le_iff_le (a := |centredFract ψ|) (b := p))⟩
  set x := √2 * Real.cos φ with hx
  have h2 : 0 < √2 := Real.sqrt_pos.2 two_pos
  have hconv : √2 / 5 * l = l / (5 / 2) / √2 := by
    field_simp
    rw [Real.sq_sqrt zero_le_two]
    ring
  have hle : ∀ y : ℝ, (Real.cos φ ≤ y / √2 ↔ x ≤ y) ∧ (y / √2 ≤ Real.cos φ ↔ y ≤ x) := fun y =>
    ⟨by rw [le_div_iff₀ h2, hx, mul_comm], by rw [div_le_iff₀ h2, hx, mul_comm]⟩
  have hwide : wideRadius φ = 5 / 2 * max (-1) (min 1 x) := rfl
  obtain ⟨hw1, hw2⟩ := abs_le.1 (abs_wideRadius_le φ)
  have hrange : ∀ {y : ℝ}, y ∈ Icc (-(5 / 2) : ℝ) (5 / 2) → y / (5 / 2) ∈ Icc (-1 : ℝ) 1 :=
    fun hy => ⟨by rw [le_div_iff₀ (by norm_num)]; linarith [hy.1],
      by rw [div_le_iff₀ (by norm_num)]; linarith [hy.2]⟩
  refine ⟨?_, ?_, fun hl => ?_, fun hl hφ4 => ?_, ?_⟩
  · rcases le_or_gt (5 / 2) l with h1 | h1
    · exact iff_of_true (hw2.trans h1) (Or.inl h1)
    rcases lt_or_ge l (-(5 / 2)) with h3 | h3
    · refine iff_of_false (fun h => absurd (hw1.trans h) h3.not_ge) ?_
      rintro (h | ⟨h, -⟩) <;> linarith
    rw [(key (abs_le.2 ⟨h3, h1.le⟩)).1, hconv, (hle _).1, hwide]
    obtain ⟨hy1, hy2⟩ := hrange ⟨h3, h1.le⟩
    refine ⟨fun h => Or.inr ⟨h3, ?_⟩, fun h => ?_⟩
    · have hy : max (-1) (min 1 x) ≤ l / (5 / 2) := by
        rw [le_div_iff₀ (by norm_num)]
        linarith
      rcases le_or_gt x 1 with hx1 | hx1
      · rw [min_eq_right hx1] at hy
        exact (le_max_right _ _).trans hy
      · rw [min_eq_left hx1.le, max_eq_right (by norm_num)] at hy
        rw [le_div_iff₀ (by norm_num)] at hy
        linarith
    · obtain ⟨-, h⟩ := h.resolve_left h1.not_ge
      have hy : max (-1) (min 1 x) ≤ l / (5 / 2) := max_le hy1 ((min_le_right _ _).trans h)
      rw [le_div_iff₀ (by norm_num)] at hy
      linarith
  · rcases le_or_gt l (-(5 / 2)) with h1 | h1
    · exact iff_of_true (h1.trans hw1) (Or.inl h1)
    rcases lt_or_ge (5 / 2) l with h3 | h3
    · refine iff_of_false (fun h => absurd (h.trans hw2) h3.not_ge) ?_
      rintro (h | ⟨h, -⟩) <;> linarith
    rw [(key (abs_le.2 ⟨h1.le, h3⟩)).2, hconv, (hle _).2, hwide]
    obtain ⟨hy1, hy2⟩ := hrange ⟨h1.le, h3⟩
    refine ⟨fun h => Or.inr ⟨h3, ?_⟩, fun h => ?_⟩
    · have hy : l / (5 / 2) ≤ max (-1) (min 1 x) := by
        rw [div_le_iff₀ (by norm_num)]
        linarith
      rcases lt_or_ge x (-1) with hx1 | hx1
      · rw [max_eq_left ((min_le_right _ _).trans hx1.le), div_le_iff₀ (by norm_num)] at hy
        linarith
      · rw [max_eq_right (le_min (by norm_num) hx1)] at hy
        exact hy.trans (min_le_right _ _)
    · obtain ⟨-, h⟩ := h.resolve_left h1.not_ge
      have hy : l / (5 / 2) ≤ max (-1) (min 1 x) := le_max_of_le_right (le_min hy2 h)
      rw [div_le_iff₀ (by norm_num)] at hy
      linarith
  · have hl' : |l| ≤ 5 / 2 := hl ▸ abs_wideRadius_le φ
    rw [(key hl').1, hconv, (hle _).1, hl, hwide,
      show 5 / 2 * max (-1) (min 1 x) / (5 / 2) = max (-1) (min 1 x) by ring]
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hlt
      rw [not_le] at hlt
      rw [min_eq_left hlt.le, max_eq_right (by norm_num)] at h
      linarith
    · rw [min_eq_right h]
      exact le_max_right _ _
  · have hp8 : p = 1 / 8 := (slabWidth_spec (by rw [hl]; norm_num [abs_of_pos])).2 hl
    have hψ8 : |ψ| ≤ 1 / 8 := by
      rw [hψ, abs_div, abs_of_pos Real.two_pi_pos, div_le_iff₀ Real.two_pi_pos]
      linarith
    have hc : centredFract ψ = ψ := by
      obtain ⟨h1, h3⟩ := abs_le.1 hψ8
      simpa using centredFract_eq (v := ψ) ⟨by linarith, by linarith⟩ 0
    rw [hψ', circleShift, hc, hp8, oddShift_of_abs_le (by norm_num) hψ8, hφ]
    ring
  · have hsin : ∀ x, Real.sin (2 * π * x) = Real.sin (2 * π * centredFract x) := fun x => by
      obtain ⟨n, hn⟩ := sub_centredFract x
      rw [show 2 * π * x = 2 * π * centredFract x + n * (2 * π) by
        linear_combination (2 * π) * hn, Real.sin_add_int_mul_two_pi]
    rw [hφ, hsin ψ, hsin ψ', hψ', centredFract_circleShift (hw l) hq]
    obtain ⟨c0, c1⟩ := centredFract_mem ψ
    exact sin_sign_oddShift (hw l) hq c0 c1.le

end Manifold3.SeifertBlocks

end
