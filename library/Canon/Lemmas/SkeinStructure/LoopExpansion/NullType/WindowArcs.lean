/-
The three cores of a node in its window.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowModel
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# The arcs of the cores in a window

Each core of a node is a circle of radius `2`.  With the angle measured from the axis of the lens
its height in the window increases near the lens, so it passes the window in one arc, well inside
the disc and never horizontally; the cores at the slots `0` and `1` go up and that at the slot `2`
goes down.

## Main definitions

* `SkeinStructure.NullType.nodeCore`: the core at a slot of a node.
* `SkeinStructure.NullType.coreAngle`, `arcTurn`, `arcLevel`: the core by the angle.
* `SkeinStructure.NullType.coreSign`: the direction of the core in the window.

## Main results

* `SkeinStructure.NullType.coreSign_mul_deriv_pos`: a core is never horizontal in the disc.
* `SkeinStructure.NullType.exists_coreInterval`: the times in the window.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The core at the slot `k` of a node. -/
def nodeCore (k : Fin 3) (t : ℝ) : ℝ × ℂ := slotRot k (stdTube (t, 0))

/-- One for a core that goes up in the window, minus one for the one that goes down. -/
def coreSign : Fin 3 → ℝ := ![1, 1, -1]

/-- The time shift of the angle. -/
def coreShift : Fin 3 → ℝ := ![5 * π / 6, π, 5 * π / 6]

/-- The angle of a core at a time. -/
def coreAngle (k : Fin 3) (t : ℝ) : ℝ := coreSign k * t + coreShift k

/-- A core in the turned frame, by its angle. -/
def arcTurn (k : Fin 3) (a : ℝ) : ℂ :=
  ![⟨1 / 2 + 2 * sin a, √3 / 2 - 2 * cos a⟩, ⟨-1 + 2 * cos a, 2 * sin a⟩,
    ⟨1 / 2 + 2 * sin a, -(√3 / 2) + 2 * cos a⟩] k

/-- The height of a core over the plane of the node, by its angle. -/
def arcLevel (k : Fin 3) (a : ℝ) : ℝ :=
  ![cos (3 * a) / 4, sin (3 * a) / 4, -(cos (3 * a) / 4)] k

/-- The sign squares to one. -/
theorem coreSign_mul_self (k : Fin 3) : coreSign k * coreSign k = 1 := by
  fin_cases k <;> simp [coreSign]

/-- A core in the turned frame is the arc at its angle. -/
theorem windowTurn_nodeCore (k : Fin 3) (t : ℝ) :
    windowTurn (nodeCore k t).2 = arcTurn k (coreAngle k t) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨-, hre, him⟩ := stdTube_coords t 0
  have hc : cos (5 * π / 6) = -(√3 / 2) ∧ sin (5 * π / 6) = 1 / 2 := by
    rw [show 5 * π / 6 = π - π / 6 by ring, cos_pi_sub, sin_pi_sub, cos_pi_div_six,
      sin_pi_div_six]
    exact ⟨rfl, rfl⟩
  obtain ⟨h1, h2⟩ := windowTurn_coords (nodeCore k t).2
  refine Complex.ext ?_ ?_
  · rw [h1]
    simp only [nodeCore, slotRot, Complex.mul_re, Complex.mul_im, hre, him, Complex.zero_re,
      slotDir_eq_cases k]
    fin_cases k <;>
      simp [arcTurn, coreAngle, coreSign, coreShift, sin_add, cos_add, hc.1, hc.2] <;>
      ring_nf <;> simp only [h3] <;> ring
  · rw [h2]
    simp only [nodeCore, slotRot, Complex.mul_re, Complex.mul_im, hre, him, Complex.zero_re,
      slotDir_eq_cases k]
    fin_cases k <;>
      simp [arcTurn, coreAngle, coreSign, coreShift, sin_add, cos_add, hc.1, hc.2] <;>
      ring_nf <;> simp only [h3] <;> ring

/-- The height of a core over the plane of the node is the level at its angle. -/
theorem nodeCore_fst (k : Fin 3) (t : ℝ) : (nodeCore k t).1 = arcLevel k (coreAngle k t) := by
  have h : (nodeCore k t).1 = -(sin (3 * t) / 4) := by
    simpa [nodeCore, slotRot] using (stdTube_coords t 0).1
  rw [h]
  have e : 3 * (5 * π / 6) = π / 2 + 2 * π := by ring
  fin_cases k <;> simp [arcLevel, coreAngle, coreSign, coreShift, mul_add]
  · rw [e, cos_add, cos_add_two_pi, sin_add_two_pi]
    simp [neg_div]
  · rw [show 3 * π = π + 2 * π by ring, sin_add, cos_add_two_pi, sin_add_two_pi]
    simp [neg_div]
  · rw [e, cos_add, cos_add_two_pi, sin_add_two_pi]
    simp

/-- The squared distance of an arc from the centre of the disc. -/
theorem sq_norm_arcTurn_sub (k : Fin 3) (a : ℝ) : ‖arcTurn k a - 1 / 2‖ ^ 2 =
    ![19 / 4 - 4 * (√3 / 2) * cos a, 25 / 4 - 6 * cos a, 19 / 4 - 4 * (√3 / 2) * cos a] k := by
  have hs := sqrt_three_half_mem.2
  have h1 := sin_sq_add_cos_sq a
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  fin_cases k <;> simp [arcTurn] <;> nlinarith

/-- The least cosine of the angle in the disc. -/
def discCos : Fin 3 → ℝ := ![27 / 100, 2 / 5, 27 / 100]

/-- The cosine of the angle where a core is surely out of the band. -/
def edgeCos : Fin 3 → ℝ := ![385 / 1000, 472 / 1000, 385 / 1000]

/-- The disc reaches further round each core than the edge of the band. -/
theorem discCos_lt_edgeCos (k : Fin 3) :
    0 < discCos k ∧ discCos k < edgeCos k ∧ edgeCos k < 1 := by
  fin_cases k <;> norm_num [discCos, edgeCos]

/-- In the disc the cosine of the angle is bounded below. -/
theorem discCos_le_cos {k : Fin 3} {a : ℝ} (h : ‖arcTurn k a - 1 / 2‖ < 39 / 20) :
    discCos k ≤ cos a := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  have h2 : ‖arcTurn k a - 1 / 2‖ ^ 2 < (39 / 20) ^ 2 := by gcongr
  rw [sq_norm_arcTurn_sub] at h2
  fin_cases k <;> simp [discCos] at h2 ⊢ <;> nlinarith

/-- Up to the edge of the band a core is well inside the disc. -/
theorem norm_le_of_edgeCos_le {k : Fin 3} {a : ℝ} (h : edgeCos k ≤ cos a) :
    ‖arcTurn k a - 1 / 2‖ ≤ 37 / 20 := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  have h2 : ‖arcTurn k a - 1 / 2‖ ^ 2 ≤ (37 / 20) ^ 2 := by
    rw [sq_norm_arcTurn_sub]
    fin_cases k <;> simp [edgeCos] at h ⊢ <;> nlinarith
  exact (sq_le_sq₀ (norm_nonneg _) (by norm_num)).1 h2

/-- The inequality behind the slope of the cores of the outer pair. -/
theorem abs_sin_mul_lt {c S : ℝ} (h1 : c ^ 2 + S ^ 2 = 1) (hc : 27 / 100 ≤ c) :
    |S| * (1 / 10 + 3 / 2 * (√3 / 2 - 2 * c) ^ 2) < c := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  have hc1 : c ≤ 1 := by nlinarith [sq_nonneg S]
  have key : ∀ lo hi m σ : ℝ, lo ≤ c → c ≤ hi → 0 < lo → 0 ≤ σ → 1 - lo ^ 2 ≤ σ ^ 2 →
      |√3 / 2 - 2 * c| ≤ m → σ * (1 / 10 + 3 / 2 * m ^ 2) < lo →
      |S| * (1 / 10 + 3 / 2 * (√3 / 2 - 2 * c) ^ 2) < c := fun lo hi m σ h2 h3 h4 h5 h6 h7 h8 => by
    have e1 : |S| ≤ σ := by
      refine abs_le_of_sq_le_sq ?_ h5
      nlinarith
    have e2 : (√3 / 2 - 2 * c) ^ 2 ≤ m ^ 2 := by
      rw [← sq_abs (√3 / 2 - 2 * c)]
      exact pow_le_pow_left₀ (abs_nonneg _) h7 2
    calc |S| * (1 / 10 + 3 / 2 * (√3 / 2 - 2 * c) ^ 2)
        ≤ σ * (1 / 10 + 3 / 2 * m ^ 2) := mul_le_mul e1 (by linarith) (by positivity) h5
      _ < lo := h8
      _ ≤ c := h2
  rcases le_total c (35 / 100) with h | h
  · exact key (27 / 100) _ (33 / 100) (963 / 1000) hc h (by norm_num) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
  rcases le_total c (6 / 10) with h' | h'
  · exact key (35 / 100) _ (335 / 1000) (94 / 100) h h' (by norm_num) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
  rcases le_total c (75 / 100) with h'' | h''
  · exact key (6 / 10) _ (64 / 100) (8 / 10) h' h'' (by norm_num) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
  rcases le_total c (82 / 100) with h3 | h3
  · exact key (75 / 100) _ (78 / 100) (67 / 100) h'' h3 (by norm_num) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
  rcases le_total c (88 / 100) with h4 | h4
  · exact key (82 / 100) _ (9 / 10) (58 / 100) h3 h4 (by norm_num) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
  rcases le_total c (94 / 100) with h5 | h5
  · exact key (88 / 100) _ (102 / 100) (48 / 100) h4 h5 (by norm_num) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)
  exact key (94 / 100) _ (114 / 100) (35 / 100) h5 hc1 (by norm_num) (by norm_num) (by norm_num)
      (abs_le.2 ⟨by linarith, by linarith⟩) (by norm_num)

/-- The inequality behind the slope of the middle core. -/
theorem two_mul_lt_mul {c S : ℝ} (h1 : c ^ 2 + S ^ 2 = 1) (hc : 2 / 5 ≤ c) :
    2 * S < c * (1 / 5 + 12 * S ^ 2) := by
  rcases le_total c (65 / 100) with h | h
  · have hS : 57 / 100 ≤ S ^ 2 := by nlinarith
    have hS1 : S ≤ 1 := by nlinarith [sq_nonneg c]
    nlinarith
  · nlinarith [sq_nonneg (S - 13 / 100), sq_nonneg S]

/-- The height of a core in the window, by its angle. -/
def arcHeight (k : Fin 3) (a : ℝ) : ℝ := windowShear (arcTurn k a)

/-- Its derivative. -/
def arcSlope (k : Fin 3) (a : ℝ) : ℝ :=
  ![2 * cos a + sin a / 5 + 3 * sin a * (√3 / 2 - 2 * cos a) ^ 2,
    -2 * sin a + cos a / 5 + 12 * sin a ^ 2 * cos a,
    2 * cos a - sin a / 5 - 3 * sin a * (√3 / 2 - 2 * cos a) ^ 2] k

/-- The derivative of the height by the angle. -/
theorem hasDerivAt_arcHeight (k : Fin 3) (a : ℝ) :
    HasDerivAt (arcHeight k) (arcSlope k a) a := by
  have hS := hasDerivAt_sin a
  have hC := hasDerivAt_cos a
  fin_cases k
  · have hy := (hC.const_mul (2 : ℝ)).const_sub (√3 / 2)
    exact ((((hS.const_mul (2 : ℝ)).const_add (1 / 2 : ℝ)).add (hy.div_const 10)).add
      ((hy.pow 3).div_const 2)).congr_deriv (by simp [arcSlope]; ring)
  · have hy := hS.const_mul (2 : ℝ)
    exact ((((hC.const_mul (2 : ℝ)).const_add (-1 : ℝ)).add (hy.div_const 10)).add
      ((hy.pow 3).div_const 2)).congr_deriv (by simp [arcSlope]; ring)
  · have hy := (hC.const_mul (2 : ℝ)).const_add (-(√3 / 2))
    exact ((((hS.const_mul (2 : ℝ)).const_add (1 / 2 : ℝ)).add (hy.div_const 10)).add
      ((hy.pow 3).div_const 2)).congr_deriv (by simp [arcSlope]; ring)

/-- In the disc the height grows with the angle. -/
theorem arcSlope_pos {k : Fin 3} {a : ℝ} (h : discCos k ≤ cos a) : 0 < arcSlope k a := by
  have h1 : cos a ^ 2 + sin a ^ 2 = 1 := by linarith [sin_sq_add_cos_sq a]
  have ha := le_abs_self (sin a)
  have hb := neg_abs_le (sin a)
  fin_cases k <;> simp only [arcSlope] <;> simp [discCos] at h ⊢
  · have := abs_sin_mul_lt h1 h
    nlinarith [mul_nonneg (sub_nonneg.2 hb) (sq_nonneg (√3 / 2 - 2 * cos a))]
  · have := two_mul_lt_mul h1 h
    linarith
  · have := abs_sin_mul_lt h1 h
    nlinarith [mul_nonneg (sub_nonneg.2 ha) (sq_nonneg (√3 / 2 - 2 * cos a))]

/-- A core is smooth. -/
theorem contDiff_nodeCore (k : Fin 3) : ContDiff ℝ ∞ (nodeCore k) :=
  (contDiff_slotRot k).comp (contDiff_stdTube.comp (contDiff_id.prodMk contDiff_const))

/-- The height of a core in the window is the height at its angle. -/
theorem windowHeight_nodeCore (k : Fin 3) (t : ℝ) :
    windowHeight (nodeCore k t).2 = arcHeight k (coreAngle k t) := by
  rw [windowHeight, windowTurn_nodeCore, arcHeight]

/-- The speed of a core in height. -/
theorem hasDerivAt_windowHeight_nodeCore (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun t => windowHeight (nodeCore k t).2)
      (arcSlope k (coreAngle k t) * coreSign k) t := by
  have h : HasDerivAt (coreAngle k) (coreSign k) t :=
    (((hasDerivAt_id t).const_mul (coreSign k)).add_const _).congr_deriv (mul_one _)
  exact ((hasDerivAt_arcHeight k _).comp t h).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun s => windowHeight_nodeCore k s)

/-- **A core is never horizontal in the disc**: it goes the way of its sign. -/
theorem coreSign_mul_deriv_pos {k : Fin 3} {t : ℝ}
    (h : ‖(nodeCore k t).2 - lensCentre‖ < 39 / 20) :
    0 < coreSign k * deriv (fun t => windowHeight (nodeCore k t).2) t := by
  rw [← norm_windowTurn_sub, windowTurn_nodeCore] at h
  rw [(hasDerivAt_windowHeight_nodeCore k t).deriv, mul_left_comm, coreSign_mul_self, mul_one]
  exact arcSlope_pos (discCos_le_cos h)

/-- The angle is within a half turn of a whole number of turns. -/
theorem exists_int_abs_le_arccos {c a : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (h : c ≤ cos a) :
    ∃ n : ℤ, |a + n * (2 * π)| ≤ arccos c := by
  have hp : (0 : ℝ) < 2 * π := by positivity
  obtain ⟨h0, h1⟩ := toIocMod_mem_Ioc hp (-π) a
  refine ⟨-toIocDiv hp (-π) a, ?_⟩
  have e : a + ((-toIocDiv hp (-π) a : ℤ) : ℝ) * (2 * π) = toIocMod hp (-π) a := by
    rw [toIocMod, zsmul_eq_mul]; push_cast; ring
  rw [e]
  have hle : |toIocMod hp (-π) a| ≤ π := abs_le.2 ⟨h0.le, by linarith⟩
  have hcos : cos |toIocMod hp (-π) a| = cos a := by
    rw [cos_abs, ← e, cos_add_int_mul_two_pi]
  by_contra hlt
  have := strictAntiOn_cos ⟨arccos_nonneg c, arccos_le_pi c⟩ ⟨abs_nonneg _, hle⟩ (not_le.1 hlt)
  rw [hcos, cos_arccos hc.1 hc.2] at this
  linarith

/-- An angle at most `arccos c` in size has cosine at least `c`. -/
theorem le_cos_of_abs_le_arccos {c a : ℝ} (hc : c ∈ Icc (-1 : ℝ) 1) (h : |a| ≤ arccos c) :
    c ≤ cos a := by
  rw [← cos_abs, ← cos_arccos hc.1 hc.2]
  exact strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, h.trans (arccos_le_pi c)⟩
    ⟨arccos_nonneg c, arccos_le_pi c⟩ h

/-- The height increases along the part of a core in the disc. -/
theorem strictMonoOn_arcHeight (k : Fin 3) :
    StrictMonoOn (arcHeight k) (Icc (-arccos (discCos k)) (arccos (discCos k))) := by
  obtain ⟨h0, h1, h2⟩ := discCos_lt_edgeCos k
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun a _ => (hasDerivAt_arcHeight k a).continuousAt.continuousWithinAt) fun a ha => ?_
  rw [interior_Icc] at ha
  rw [(hasDerivAt_arcHeight k a).deriv]
  exact arcSlope_pos (le_cos_of_abs_le_arccos ⟨by linarith, by linarith⟩
    (abs_le.2 ⟨ha.1.le, ha.2.le⟩))

/-- Beyond the band at the edge. -/
theorem arcHeight_edge (k : Fin 3) :
    arcHeight k (-arccos (edgeCos k)) < -(33 / 25) ∧
      (58 / 25 : ℝ) < arcHeight k (arccos (edgeCos k)) := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  obtain ⟨h0, h1, h2⟩ := discCos_lt_edgeCos k
  have hsin : sin (arccos (edgeCos k)) = √(1 - edgeCos k ^ 2) := sin_arccos _
  have hcos : cos (arccos (edgeCos k)) = edgeCos k := cos_arccos (by linarith) h2.le
  simp only [arcHeight, windowShear, arcTurn, cos_neg, sin_neg, hsin, hcos]
  have hq : √(1 - edgeCos k ^ 2) ^ 2 = 1 - edgeCos k ^ 2 := sq_sqrt (by nlinarith)
  have hq0 := sqrt_nonneg (1 - edgeCos k ^ 2)
  generalize √(1 - edgeCos k ^ 2) = S at *
  fin_cases k <;> simp [edgeCos] at hq ⊢
  · have e1 : 92291 / 100000 ≤ S := by nlinarith
    have e2 : S ≤ 92292 / 100000 := by nlinarith
    have e3 : 0 ≤ √3 / 2 - 2 * (385 / 1000) := by linarith
    have e4 : (√3 / 2 - 2 * (385 / 1000)) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ e3 (by linarith) 3
    have e5 : 0 ≤ (√3 / 2 - 2 * (385 / 1000)) ^ 3 := pow_nonneg e3 3
    constructor <;> linarith
  · have e1 : 88 / 100 ≤ S := by nlinarith
    have e4 : (88 / 100 : ℝ) ^ 3 ≤ S ^ 3 := pow_le_pow_left₀ (by norm_num) e1 3
    constructor <;> nlinarith
  · have e1 : 92291 / 100000 ≤ S := by nlinarith
    have e2 : S ≤ 92292 / 100000 := by nlinarith
    have e3 : 0 ≤ √3 / 2 - 2 * (385 / 1000) := by linarith
    have e4 : (√3 / 2 - 2 * (385 / 1000)) ^ 3 ≤ (1 / 10 : ℝ) ^ 3 :=
      pow_le_pow_left₀ e3 (by linarith) 3
    have e5 : 0 ≤ (√3 / 2 - 2 * (385 / 1000)) ^ 3 := pow_nonneg e3 3
    have e6 : (-(√3 / 2) + 2 * (385 / 1000)) ^ 3 = -(√3 / 2 - 2 * (385 / 1000)) ^ 3 := by ring
    constructor <;> linarith

/-- The times in the window, by the angle. -/
theorem inWindow_nodeCore_iff (k : Fin 3) (t : ℝ) : InWindow (nodeCore k t).2 ↔
    ‖arcTurn k (coreAngle k t) - 1 / 2‖ < 39 / 20 ∧
      arcHeight k (coreAngle k t) ∈ Icc (-(33 / 25) : ℝ) (58 / 25) := by
  rw [InWindow, ← norm_windowTurn_sub, windowTurn_nodeCore, windowHeight_nodeCore]

/-- The angles in the window are those of one interval inside that of the edge. -/
theorem exists_arcInterval (k : Fin 3) : ∃ p q : ℝ, p < q ∧ arcHeight k p = -(33 / 25) ∧
    arcHeight k q = 58 / 25 ∧ Icc p q ⊆ Ioo (-arccos (edgeCos k)) (arccos (edgeCos k)) ∧
    ∀ a, (‖arcTurn k a - 1 / 2‖ < 39 / 20 ∧ arcHeight k a ∈ Icc (-(33 / 25) : ℝ) (58 / 25)) ↔
      ∃ n : ℤ, a + n * (2 * π) ∈ Icc p q := by
  obtain ⟨h0, h1, h2⟩ := discCos_lt_edgeCos k
  set α := arccos (edgeCos k) with hα
  set β := arccos (discCos k) with hβ
  have hαβ : α < β := strictAntiOn_arccos ⟨by linarith, by linarith⟩ ⟨by linarith, h2.le⟩ h1
  have hα0 : 0 ≤ α := arccos_nonneg _
  have hm := strictMonoOn_arcHeight k
  obtain ⟨hlo, hhi⟩ := arcHeight_edge k
  have hcont : ContinuousOn (arcHeight k) (Icc (-α) α) := fun a _ =>
    (hasDerivAt_arcHeight k a).continuousAt.continuousWithinAt
  obtain ⟨p, hp, hpH⟩ := intermediate_value_Ioo (by linarith) hcont
    (show -(33 / 25 : ℝ) ∈ Ioo _ _ from ⟨hlo, by linarith⟩)
  obtain ⟨q, hq, hqH⟩ := intermediate_value_Ioo (by linarith) hcont
    (show (58 / 25 : ℝ) ∈ Ioo _ _ from ⟨by linarith, hhi⟩)
  have hpm : p ∈ Icc (-β) β := ⟨by linarith [hp.1], by linarith [hp.2]⟩
  have hqm : q ∈ Icc (-β) β := ⟨by linarith [hq.1], by linarith [hq.2]⟩
  have hpq : p < q := (hm.lt_iff_lt hpm hqm).1 (by rw [hpH, hqH]; norm_num)
  refine ⟨p, q, hpq, hpH, hqH, fun a ha => ⟨hp.1.trans_le ha.1, ha.2.trans_lt hq.2⟩, fun a => ?_⟩
  have hper : ∀ n : ℤ, arcTurn k (a + n * (2 * π)) = arcTurn k a := fun n => by
    simp only [arcTurn, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  constructor
  · rintro ⟨hd, hH⟩
    obtain ⟨n, hn⟩ := exists_int_abs_le_arccos
      (show discCos k ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩) (discCos_le_cos hd)
    rw [← hβ, abs_le] at hn
    have hH' : arcHeight k (a + n * (2 * π)) = arcHeight k a := by
      rw [arcHeight, arcHeight, hper]
    exact ⟨n, (hm.le_iff_le hpm hn).1 (by rw [hpH, hH']; exact hH.1),
      (hm.le_iff_le hn hqm).1 (by rw [hqH, hH']; exact hH.2)⟩
  · rintro ⟨n, hn⟩
    rw [← hper n, arcHeight, ← hper n, ← arcHeight]
    have hmem : a + n * (2 * π) ∈ Icc (-β) β :=
      ⟨by linarith [hn.1, hp.1], by linarith [hn.2, hq.2]⟩
    refine ⟨(norm_le_of_edgeCos_le (le_cos_of_abs_le_arccos ⟨by linarith, h2.le⟩
      (abs_le.2 ⟨?_, ?_⟩))).trans_lt (by norm_num),
      hpH ▸ hm.monotoneOn hpm hmem hn.1, hqH ▸ hm.monotoneOn hmem hqm hn.2⟩
    · linarith [hn.1, hp.1]
    · linarith [hn.2, hq.2]

/-- **A core passes the window in one arc**, from one end of the band to the other. -/
theorem exists_coreInterval (k : Fin 3) : ∃ a b : ℝ, a < b ∧ b < a + 2 * π ∧
    windowHeight (nodeCore k a).2 = (if k = 2 then 58 / 25 else -(33 / 25)) ∧
    windowHeight (nodeCore k b).2 = (if k = 2 then -(33 / 25) else 58 / 25) ∧
    ∀ t, InWindow (nodeCore k t).2 ↔ ∃ n : ℤ, t + n * (2 * π) ∈ Icc a b := by
  obtain ⟨p, q, hpq, hpH, hqH, hsub, hiff⟩ := exists_arcInterval k
  obtain ⟨h0, h1, h2⟩ := discCos_lt_edgeCos k
  have hα : arccos (edgeCos k) < π / 2 := arccos_lt_pi_div_two.2 (by linarith)
  have hlen : q < p + 2 * π := by
    linarith [(hsub (left_mem_Icc.2 hpq.le)).1, (hsub (right_mem_Icc.2 hpq.le)).2, pi_pos]
  have ht : ∀ a, coreAngle k (coreSign k * (a - coreShift k)) = a := fun a => by
    rw [coreAngle, ← mul_assoc, coreSign_mul_self, one_mul, sub_add_cancel]
  simp only [inWindow_nodeCore_iff, hiff, windowHeight_nodeCore]
  by_cases hk : k = 2
  · subst hk
    have hσ : coreSign 2 = -1 := rfl
    refine ⟨coreSign 2 * (q - coreShift 2), coreSign 2 * (p - coreShift 2), by rw [hσ]; linarith,
      by rw [hσ]; linarith, by rw [ht, hqH, if_pos rfl], by rw [ht, hpH, if_pos rfl], fun t => ?_⟩
    simp only [coreAngle, hσ]
    constructor <;> rintro ⟨n, h3, h4⟩ <;> refine ⟨-n, ?_, ?_⟩ <;> push_cast at * <;> linarith
  · have hσ : coreSign k = 1 := by fin_cases k <;> first | rfl | exact absurd rfl hk
    refine ⟨coreSign k * (p - coreShift k), coreSign k * (q - coreShift k), by rw [hσ]; linarith,
      by rw [hσ]; linarith, by rw [ht, hpH, if_neg hk], by rw [ht, hqH, if_neg hk], fun t => ?_⟩
    simp only [coreAngle, hσ]
    constructor <;> rintro ⟨n, h3, h4⟩ <;> refine ⟨n, ?_, ?_⟩ <;> linarith

end SkeinStructure.NullType

end
