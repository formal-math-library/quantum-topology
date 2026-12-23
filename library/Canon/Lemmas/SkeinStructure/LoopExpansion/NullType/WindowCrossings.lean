/-
The crossings of the cores of a node in its window.
-/
import Canon.Lemmas.SkeinStructure.LoopExpansion.NullType.WindowArcs

/-!
# The crossings in a window

Over the window the cores at a node cross four times: at the two ends of the lens those at the
slots `0` and `2`, between them each of these with the core at the slot `1`.  At each crossing the
first branch is the one with the greater slope.  The lift of the trivial state exchanges the
branch in front at the ends of the lens only.

## Main definitions

* `SkeinStructure.NullType.crossPoint`: the four crossings in the turned frame.
* `SkeinStructure.NullType.crossPair`: their two branches.
* `SkeinStructure.NullType.crossFront`: whether the first branch is in front, in either state.

## Main results

* `SkeinStructure.NullType.exists_crossPoint`: there are no other crossings.
* `SkeinStructure.NullType.crossSlope_lt`, `crossDepth`: the kinds of the crossings.
* `SkeinStructure.NullType.bottom_order`, `top_order`: the order at the ends of the band.
-/

open Set Real
open scoped ContDiff

noncomputable section

namespace SkeinStructure.NullType

open Clasper

/-- The centre of the circle of a core in the turned frame. -/
def arcCentre : Fin 3 → ℂ := ![⟨1 / 2, √3 / 2⟩, ⟨-1, 0⟩, ⟨1 / 2, -(√3 / 2)⟩]

/-- The crossings in the window, from the bottom up. -/
def crossPoint : Fin 4 → ℂ :=
  ![⟨1 / 2 - √13 / 2, 0⟩, ⟨(√13 - 1) / 4, -√3 * ((√13 - 1) / 4)⟩,
    ⟨(√13 - 1) / 4, √3 * ((√13 - 1) / 4)⟩, ⟨1 / 2 + √13 / 2, 0⟩]

/-- The slots of the first and of the second branch at each crossing. -/
def crossPair : Fin 4 → Fin 3 × Fin 3 := ![(0, 2), (0, 1), (2, 1), (2, 0)]

/-- Whether the first branch is in front, in the trivial state for `b`. -/
def crossFront (b : Bool) : Fin 4 → Bool := ![b, true, false, !b]

/-- The square roots in the coordinates of the crossings. -/
theorem sqrt_thirteen_mem :
    √13 ∈ Ioo (36055 / 10000 : ℝ) (36056 / 10000) ∧ √13 ^ 2 = 13 := by
  have h : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  have h0 := Real.sqrt_nonneg 13
  exact ⟨⟨by nlinarith, by nlinarith⟩, h⟩

/-- The abscissa and the ordinate of a middle crossing and the cube of the latter. -/
theorem crossPoint_bounds :
    √3 * ((√13 - 1) / 4) ∈ Icc (112 / 100 : ℝ) (114 / 100) ∧
      (√3 * ((√13 - 1) / 4)) ^ 3 ∈ Icc (14 / 10 : ℝ) (149 / 100) := by
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  obtain ⟨⟨hr0, hr1⟩, -⟩ := sqrt_thirteen_mem
  have h : √3 * ((√13 - 1) / 4) ∈ Icc (112 / 100 : ℝ) (114 / 100) :=
    ⟨by nlinarith, by nlinarith⟩
  have h1 := pow_le_pow_left₀ (by norm_num) h.1 3
  have h2 := pow_le_pow_left₀ (by linarith [h.1]) h.2 3
  exact ⟨h, by linarith, by linarith⟩

/-- The turned arc of a core runs on the circle of radius two round its centre. -/
theorem normSq_arcTurn_sub (k : Fin 3) (a : ℝ) :
    Complex.normSq (arcTurn k a - arcCentre k) = 4 := by
  have h := sin_sq_add_cos_sq a
  fin_cases k <;> simp [arcTurn, arcCentre, Complex.normSq_apply] <;> nlinarith

/-- A point of the circle of a core is passed by it. -/
theorem exists_nodeCore_eq {k : Fin 3} {w : ℂ} (h : Complex.normSq (w - arcCentre k) = 4) :
    ∃ t, windowTurn (nodeCore k t).2 = w := by
  suffices ∃ a, arcTurn k a = w by
    obtain ⟨a, ha⟩ := this
    refine ⟨coreSign k * (a - coreShift k), ?_⟩
    rw [windowTurn_nodeCore, coreAngle, ← mul_assoc, coreSign_mul_self, one_mul, sub_add_cancel,
      ha]
  obtain ⟨⟨x, y⟩, hu⟩ : ∃ u : ℂ, w - arcCentre k = 2 * u := ⟨(w - arcCentre k) / 2, by ring⟩
  have h1 : x ^ 2 + y ^ 2 = 1 := by
    rw [hu, map_mul] at h
    simp [Complex.normSq_apply] at h
    nlinarith
  have he : w = arcCentre k + 2 * ⟨x, y⟩ := by rw [← hu]; ring
  have hex : ∀ c S : ℝ, c ^ 2 + S ^ 2 = 1 → ∃ a, cos a = c ∧ sin a = S := fun c S hcS => by
    have hn : ‖(⟨c, S⟩ : ℂ)‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, show c * c + S * S = 1 by nlinarith, sqrt_one]
    refine ⟨Complex.arg ⟨c, S⟩, ?_, ?_⟩
    · rw [Complex.cos_arg (by rw [← norm_ne_zero_iff, hn]; exact one_ne_zero), hn, div_one]
    · rw [Complex.sin_arg, hn, div_one]
  fin_cases k
  · obtain ⟨a, hc, hS⟩ := hex (-y) x (by linarith [h1, neg_sq y])
    exact ⟨a, by rw [he]; apply Complex.ext <;> simp [arcTurn, arcCentre, hc, hS]⟩
  · obtain ⟨a, hc, hS⟩ := hex x y h1
    exact ⟨a, by rw [he]; apply Complex.ext <;> simp [arcTurn, arcCentre, hc, hS]⟩
  · obtain ⟨a, hc, hS⟩ := hex y x (by linarith)
    exact ⟨a, by rw [he]; apply Complex.ext <;> simp [arcTurn, arcCentre, hc, hS]⟩

/-- Both branches pass a crossing. -/
theorem exists_time_crossPoint (i : Fin 4) :
    (∃ t, windowTurn (nodeCore (crossPair i).1 t).2 = crossPoint i) ∧
      ∃ t, windowTurn (nodeCore (crossPair i).2 t).2 = crossPoint i := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h13 : √13 ^ 2 = 13 := Real.sq_sqrt (by norm_num)
  constructor <;> apply exists_nodeCore_eq <;>
    fin_cases i <;> simp [crossPoint, crossPair, arcCentre, Complex.normSq_apply] <;>
      ring_nf <;> simp only [h3, h13] <;> ring

/-- The height of a crossing, inside the part of the band with the full lift. -/
theorem windowShear_crossPoint (i : Fin 4) :
    windowShear (crossPoint i) ∈ Ioo (-(131 / 100) : ℝ) (231 / 100) ∧
      ‖crossPoint i - 1 / 2‖ ≤ 37 / 20 := by
  obtain ⟨⟨hs0, hs1⟩, hs⟩ := sqrt_three_half_mem
  obtain ⟨⟨hr0, hr1⟩, hr⟩ := sqrt_thirteen_mem
  constructor
  · obtain ⟨⟨hq0, hq1⟩, hc0, hc1⟩ := crossPoint_bounds
    fin_cases i <;> simp [crossPoint, windowShear, Odd.neg_pow (show Odd 3 by decide)] <;>
      constructor <;> linarith
  · rw [← sq_le_sq₀ (norm_nonneg _) (by norm_num), ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    fin_cases i <;> simp [crossPoint] <;> nlinarith

/-- The crossings are listed from the bottom up. -/
theorem strictMono_windowShear_crossPoint : StrictMono fun i => windowShear (crossPoint i) := by
  obtain ⟨⟨hs0, hs1⟩, hs⟩ := sqrt_three_half_mem
  obtain ⟨⟨hr0, hr1⟩, hr⟩ := sqrt_thirteen_mem
  obtain ⟨⟨hq0, hq1⟩, hc0, hc1⟩ := crossPoint_bounds
  refine Fin.strictMono_iff_lt_succ.2 fun i => ?_
  fin_cases i <;> simp [crossPoint, windowShear, Odd.neg_pow (show Odd 3 by decide)] <;> linarith

/-- Over the window two circles meet at one of the crossings. -/
theorem exists_crossPoint_of_mem {j k : Fin 3} (hjk : j ≠ k) {w : ℂ}
    (hd : ‖w - 1 / 2‖ < 39 / 20) (hj : Complex.normSq (w - arcCentre j) = 4)
    (hk : Complex.normSq (w - arcCentre k) = 4) :
    ∃ i, w = crossPoint i ∧ (crossPair i = (j, k) ∨ crossPair i = (k, j)) := by
  obtain ⟨⟨hr0, hr1⟩, hr⟩ := sqrt_thirteen_mem
  obtain ⟨⟨hs0, hs1⟩, hs⟩ := sqrt_three_half_mem
  have hd2 : Complex.normSq (w - 1 / 2) < (39 / 20) ^ 2 := by
    rw [Complex.normSq_eq_norm_sq]; gcongr
  obtain ⟨x, y⟩ := w
  simp [Complex.normSq_apply] at hd2
  have h02 : Complex.normSq (⟨x, y⟩ - arcCentre 0) = 4 → Complex.normSq (⟨x, y⟩ - arcCentre 2) = 4 →
      ∃ i, (⟨x, y⟩ : ℂ) = crossPoint i ∧ (i = 0 ∨ i = 3) := fun h0 h2 => by
    simp [arcCentre, Complex.normSq_apply] at h0 h2
    have hy : y = 0 := mul_left_cancel₀ (show √3 ≠ 0 by positivity) (by linarith)
    have hx : (x - (1 / 2 - √13 / 2)) * (x - (1 / 2 + √13 / 2)) = 0 := by
      rw [hy] at h0; linear_combination h0 - hs - hr / 4
    rcases mul_eq_zero.1 hx with h | h
    · exact ⟨0, Complex.ext (by simp [crossPoint]; linarith) (by simp [crossPoint, hy]), Or.inl rfl⟩
    · exact ⟨3, Complex.ext (by simp [crossPoint]; linarith) (by simp [crossPoint, hy]), Or.inr rfl⟩
  have hroot : ∀ {ε : ℝ}, ε ^ 2 = 3 → y = ε * x → (x + 1) * (x + 1) + y * y = 4 →
      x = (√13 - 1) / 4 := fun {ε} hε hy h1 => by
    have hx : (x - (√13 - 1) / 4) * (x - (-√13 - 1) / 4) = 0 := by
      rw [hy] at h1; linear_combination h1 / 4 - x ^ 2 * hε / 4 - hr / 16
    rcases mul_eq_zero.1 hx with h | h
    · linarith
    · exfalso
      have hx' : x = (-√13 - 1) / 4 := by linarith
      have hyy : y * y = 3 * x ^ 2 := by rw [hy]; linear_combination x ^ 2 * hε
      nlinarith
  have h01 : Complex.normSq (⟨x, y⟩ - arcCentre 0) = 4 → Complex.normSq (⟨x, y⟩ - arcCentre 1) = 4 →
      (⟨x, y⟩ : ℂ) = crossPoint 1 := fun h0 h1 => by
    simp [arcCentre, Complex.normSq_apply] at h0 h1
    have hy : y = -√3 * x := mul_left_cancel₀ (show √3 ≠ 0 by positivity) (by
      have : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination h1 - h0 + hs + x * this)
    have hx := hroot (by rw [neg_sq]; exact Real.sq_sqrt (by norm_num)) hy h1
    exact Complex.ext (by simp [crossPoint, hx]) (by simp [crossPoint, hy, hx])
  have h21 : Complex.normSq (⟨x, y⟩ - arcCentre 2) = 4 → Complex.normSq (⟨x, y⟩ - arcCentre 1) = 4 →
      (⟨x, y⟩ : ℂ) = crossPoint 2 := fun h0 h1 => by
    simp [arcCentre, Complex.normSq_apply] at h0 h1
    have hy : y = √3 * x := mul_left_cancel₀ (show √3 ≠ 0 by positivity) (by
      have : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
      linear_combination h0 - h1 - hs - x * this)
    have hx := hroot (Real.sq_sqrt (by norm_num)) hy h1
    exact Complex.ext (by simp [crossPoint, hx]) (by simp [crossPoint, hy, hx])
  fin_cases j <;> fin_cases k <;> simp at hjk
  · exact ⟨1, h01 hj hk, Or.inl rfl⟩
  · obtain ⟨i, hi, rfl | rfl⟩ := h02 hj hk
    · exact ⟨_, hi, Or.inl rfl⟩
    · exact ⟨_, hi, Or.inr rfl⟩
  · exact ⟨1, h01 hk hj, Or.inr rfl⟩
  · exact ⟨2, h21 hk hj, Or.inr rfl⟩
  · obtain ⟨i, hi, rfl | rfl⟩ := h02 hk hj
    · exact ⟨_, hi, Or.inr rfl⟩
    · exact ⟨_, hi, Or.inl rfl⟩
  · exact ⟨2, h21 hj hk, Or.inl rfl⟩

/-- **There are no other crossings**: two cores over one point of the window are at one of the
four crossings. -/
theorem exists_crossPoint {j k : Fin 3} (hjk : j ≠ k) {t t' : ℝ}
    (h : (nodeCore j t).2 = (nodeCore k t').2) (hw : InWindow (nodeCore j t).2) :
    ∃ i, windowTurn (nodeCore j t).2 = crossPoint i ∧
      (crossPair i = (j, k) ∨ crossPair i = (k, j)) := by
  refine exists_crossPoint_of_mem hjk (by rw [norm_windowTurn_sub]; exact hw.1) ?_ ?_
  · rw [windowTurn_nodeCore]; exact normSq_arcTurn_sub _ _
  · rw [h, windowTurn_nodeCore]; exact normSq_arcTurn_sub _ _

/-- A crossing is inside the window, where the lift is full. -/
theorem windowLift_crossPoint {i : Fin 4} {k : Fin 3} {t : ℝ}
    (h : windowTurn (nodeCore k t).2 = crossPoint i) (v : ℝ) :
    InWindow (nodeCore k t).2 ∧
      windowLift k v (nodeCore k t) = ((nodeCore k t).1 + layer k * v, (nodeCore k t).2) := by
  obtain ⟨⟨h0, h1⟩, hd⟩ := windowShear_crossPoint i
  rw [← h, norm_windowTurn_sub] at hd
  rw [← h] at h0 h1
  exact ⟨⟨hd.trans_lt (by norm_num), show _ ≤ windowShear _ by linarith,
    show windowShear _ ≤ _ by linarith⟩, windowLift_eq k v hd ⟨h0.le, h1.le⟩⟩

/-- The abscissa of an arc changes with the angle at this rate. -/
def arcShift (k : Fin 3) (a : ℝ) : ℝ := ![-2 * sin a, -2 * cos a, 2 * sin a] k

/-- The speed of the abscissa of a core. -/
theorem hasDerivAt_windowCoord_nodeCore (k : Fin 3) (t : ℝ) :
    HasDerivAt (fun t => (windowCoord (nodeCore k t)).1)
      (arcShift k (coreAngle k t) * coreSign k) t := by
  have e : (fun t => (windowCoord (nodeCore k t)).1) =
      (fun a => -(arcTurn k a).im) ∘ coreAngle k :=
    funext fun t => by simp [windowCoord, windowTurn_nodeCore]
  have h : HasDerivAt (coreAngle k) (coreSign k) t :=
    (((hasDerivAt_id t).const_mul (coreSign k)).add_const _).congr_deriv (mul_one _)
  rw [e]
  refine HasDerivAt.comp t ?_ h
  fin_cases k
  · exact (((hasDerivAt_cos _).const_mul (2 : ℝ)).const_sub (√3 / 2)).neg.congr_deriv
      (by simp [arcShift])
  · exact ((hasDerivAt_sin _).const_mul (2 : ℝ)).neg.congr_deriv (by simp [arcShift])
  · exact (((hasDerivAt_cos _).const_mul (2 : ℝ)).const_add (-(√3 / 2))).neg.congr_deriv
      (by simp [arcShift])

/-- **The first branch has the greater slope.** -/
theorem crossSlope_lt {i : Fin 4} {j k : Fin 3} (hp : crossPair i = (j, k)) {t t' : ℝ}
    (h : windowTurn (nodeCore j t).2 = crossPoint i)
    (h' : windowTurn (nodeCore k t').2 = crossPoint i) :
    deriv (fun s => (windowCoord (nodeCore k s)).1) t' /
        deriv (fun s => windowHeight (nodeCore k s).2) t' <
      deriv (fun s => (windowCoord (nodeCore j s)).1) t /
        deriv (fun s => windowHeight (nodeCore j s).2) t := by
  rw [(hasDerivAt_windowCoord_nodeCore k t').deriv, (hasDerivAt_windowCoord_nodeCore j t).deriv,
    (hasDerivAt_windowHeight_nodeCore k t').deriv, (hasDerivAt_windowHeight_nodeCore j t).deriv,
    mul_div_mul_right _ _ (left_ne_zero_of_mul_eq_one (coreSign_mul_self k)),
    mul_div_mul_right _ _ (left_ne_zero_of_mul_eq_one (coreSign_mul_self j))]
  rw [windowTurn_nodeCore] at h h'
  obtain ⟨-, hd⟩ := windowShear_crossPoint i
  have hdj : discCos j ≤ cos (coreAngle j t) :=
    discCos_le_cos (by rw [h]; exact hd.trans_lt (by norm_num))
  have hdk : discCos k ≤ cos (coreAngle k t') :=
    discCos_le_cos (by rw [h']; exact hd.trans_lt (by norm_num))
  have hj := arcSlope_pos hdj
  have hk := arcSlope_pos hdk
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  obtain ⟨⟨hr0, hr1⟩, -⟩ := sqrt_thirteen_mem
  rw [div_lt_div_iff₀ hk hj]
  generalize coreAngle j t = a at *
  generalize coreAngle k t' = a' at *
  have hre := congrArg Complex.re h
  have hre' := congrArg Complex.re h'
  have him := congrArg Complex.im h
  have him' := congrArg Complex.im h'
  fin_cases i <;> simp [crossPair] at hp <;> obtain ⟨rfl, rfl⟩ := hp <;>
    simp [arcTurn, crossPoint] at hre hre' him him' <;>
    simp [discCos] at hdj hdk <;> simp only [arcShift] <;> simp
  · nlinarith [mul_neg_of_neg_of_pos (show sin a < 0 by linarith) hk,
      mul_neg_of_neg_of_pos (show sin a' < 0 by linarith) hj]
  · have e : cos a' ≥ 82 / 100 := by linarith
    have e2 : sin a ≤ 77 / 1000 := by linarith
    have e3 : 0 ≤ sin a := by linarith
    have e4 : 99 / 100 ≤ cos a := by nlinarith
    have e5 : 198 / 100 ≤ arcSlope 0 a := by
      simp [arcSlope]
      nlinarith [mul_nonneg e3 (sq_nonneg (√3 / 2 - 2 * cos a))]
    have hq : √3 * ((√13 - 1) / 4) ∈ Icc (112 / 100 : ℝ) (114 / 100) :=
      ⟨by nlinarith, by nlinarith⟩
    have e6 : arcSlope 1 a' ≤ 48 / 10 := by
      simp [arcSlope]
      nlinarith [hq.1, hq.2, cos_le_one a']
    nlinarith [mul_le_mul e e5 (by norm_num) (by linarith), mul_le_mul e2 e6 hk.le (by norm_num)]
  · nlinarith [mul_pos (show 0 < sin a by linarith) hk,
      mul_pos (show 0 < cos a' by linarith) hj]
  · nlinarith [mul_pos (show 0 < sin a by linarith) hk,
      mul_pos (show 0 < sin a' by linarith) hj]

/-- The heights of the two branches over the plane of the node at a crossing. -/
theorem arcLevel_crossPoint {i : Fin 4} {a a' : ℝ} (h : arcTurn (crossPair i).1 a = crossPoint i)
    (h' : arcTurn (crossPair i).2 a' = crossPoint i) :
    if i = 1 ∨ i = 3 then arcLevel (crossPair i).2 a' < arcLevel (crossPair i).1 a ∧
        arcLevel (crossPair i).1 a - arcLevel (crossPair i).2 a' < 5 / 4
      else arcLevel (crossPair i).1 a < arcLevel (crossPair i).2 a' ∧
        arcLevel (crossPair i).2 a' - arcLevel (crossPair i).1 a < 5 / 4 := by
  obtain ⟨⟨hs0, hs1⟩, hs⟩ := sqrt_three_half_mem
  obtain ⟨⟨hr0, hr1⟩, -⟩ := sqrt_thirteen_mem
  have hre := congrArg Complex.re h
  have hre' := congrArg Complex.re h'
  have him := congrArg Complex.im h
  have him' := congrArg Complex.im h'
  have p1 := sin_sq_add_cos_sq a
  have p2 := sin_sq_add_cos_sq a'
  have hq : √3 * ((√13 - 1) / 4) ∈ Icc (112 / 100 : ℝ) (114 / 100) :=
    ⟨by nlinarith, by nlinarith⟩
  fin_cases i <;> simp [arcTurn, crossPair, crossPoint] at hre hre' him him' <;>
    simp [arcLevel, crossPair, cos_three_mul, sin_three_mul]
  · have e : cos a = √3 / 4 := by linarith
    have e' : cos a' = √3 / 4 := by linarith
    rw [e, e']
    constructor <;> nlinarith
  · have e : 99 / 100 ≤ cos a := by linarith [hq.1]
    have e' : sin a' ≤ -(55 / 100) := by linarith [hq.1]
    have e2 : -(58 / 100) ≤ sin a' := by linarith [hq.2]
    constructor <;> nlinarith [cos_le_one a]
  · have e : 99 / 100 ≤ cos a := by linarith [hq.1]
    have e' : 55 / 100 ≤ sin a' := by linarith [hq.1]
    have e2 : sin a' ≤ 58 / 100 := by linarith [hq.2]
    constructor <;> nlinarith [cos_le_one a]
  · have e : cos a = √3 / 4 := by linarith
    have e' : cos a' = √3 / 4 := by linarith
    rw [e, e']
    constructor <;> nlinarith

/-- **Which branch is in front**: in the states `b` the depths at a crossing differ and the first
branch has the smaller one exactly for `crossFront b`. -/
theorem crossDepth {i : Fin 4} {j k : Fin 3} (hp : crossPair i = (j, k)) {t t' : ℝ}
    (h : windowTurn (nodeCore j t).2 = crossPoint i)
    (h' : windowTurn (nodeCore k t').2 = crossPoint i) (b : Bool) :
    let v : ℝ := if b then 1 else 0
    let y := (windowCoord (windowLift j v (nodeCore j t))).2.1
    let y' := (windowCoord (windowLift k v (nodeCore k t'))).2.1
    y ≠ y' ∧ (crossFront b i = true ↔ y < y') := by
  intro v y y'
  have hy : y = -(arcLevel j (coreAngle j t) + layer j * v) := by
    simp only [y, windowCoord, (windowLift_crossPoint h v).2, nodeCore_fst]
  have hy' : y' = -(arcLevel k (coreAngle k t') + layer k * v) := by
    simp only [y', windowCoord, (windowLift_crossPoint h' v).2, nodeCore_fst]
  rw [windowTurn_nodeCore] at h h'
  obtain ⟨rfl, rfl⟩ : (crossPair i).1 = j ∧ (crossPair i).2 = k := by simp [hp]
  have hlevel := arcLevel_crossPoint h h'
  rw [hy, hy', ← lt_or_lt_iff_ne]
  fin_cases i <;> simp [crossPair, crossFront, layer] at hlevel ⊢ <;> cases b <;> simp [v] <;>
    (try constructor) <;> (try intro) <;>
    first
      | linarith [hlevel.1, hlevel.2]
      | (left; linarith [hlevel.1, hlevel.2])
      | (right; linarith [hlevel.1, hlevel.2])

/-- The outer cores are on either side of the axis of the lens beyond its ends. -/
theorem cos_lt_of_mem_band {k : Fin 3} (hk : k ≠ 1) {a : ℝ}
    (hd : ‖arcTurn k a - 1 / 2‖ < 39 / 20)
    (hH : arcHeight k a = -(33 / 25) ∨ arcHeight k a = 58 / 25) : cos a < √3 / 4 := by
  obtain ⟨⟨hs0, hs1⟩, hs⟩ := sqrt_three_half_mem
  obtain ⟨⟨hr0, hr1⟩, hr⟩ := sqrt_thirteen_mem
  by_contra hc
  rw [not_lt] at hc
  have hdisc : discCos k ∈ Icc (-1 : ℝ) 1 := by
    fin_cases k <;> norm_num [discCos]
  obtain ⟨n, hn⟩ := exists_int_abs_le_arccos
    (show √3 / 4 ∈ Icc (-1 : ℝ) 1 from ⟨by linarith, by linarith⟩) hc
  set γ := arccos (√3 / 4)
  have hper : arcHeight k (a + n * (2 * π)) = arcHeight k a := by
    simp only [arcHeight, arcTurn, cos_add_int_mul_two_pi, sin_add_int_mul_two_pi]
  have hγ : γ ≤ arccos (discCos k) := by
    refine arccos_le_arccos ?_
    fin_cases k <;> simp [discCos] at hk ⊢ <;> linarith
  rw [abs_le] at hn
  have hm := (strictMonoOn_arcHeight k).monotoneOn
  have h0 : 0 ≤ γ := arccos_nonneg _
  have e1 := hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hn.1
  have e2 := hm ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hn.2
  have hc' : cos γ = √3 / 4 := cos_arccos (by linarith) (by linarith)
  have hsin : sin γ ^ 2 = 13 / 16 := by
    rw [sin_sq, hc']; nlinarith
  have hsin0 : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi h0 (arccos_le_pi _)
  have hS : sin γ = √13 / 4 := by nlinarith
  rw [hper] at e1 e2
  have hval : arcHeight k (-γ) = 1 / 2 - √13 / 2 ∧ arcHeight k γ = 1 / 2 + √13 / 2 := by
    fin_cases k <;> simp at hk <;>
      simp [arcHeight, windowShear, arcTurn, hc', hS] <;> constructor <;> ring
  rcases hH with hH | hH <;> rw [hH] at e1 e2 <;> linarith [hval.1, hval.2]

/-- The middle core is on the right below the band and on the left above it. -/
theorem sin_of_mem_band {a : ℝ} (hd : ‖arcTurn 1 a - 1 / 2‖ < 39 / 20) :
    (arcHeight 1 a = -(33 / 25) → sin a < -(435 / 1000)) ∧
      (arcHeight 1 a = 58 / 25 → 435 / 1000 < sin a) := by
  have hc := discCos_le_cos hd
  simp [discCos] at hc
  have hc1 := cos_le_one a
  simp [arcHeight, windowShear, arcTurn]
  constructor <;> intro hH <;> by_contra hS <;> rw [not_lt] at hS
  · have e : (-(435 / 1000) : ℝ) ^ 3 ≤ sin a ^ 3 := (Odd.strictMono_pow (by decide)).monotone hS
    nlinarith
  · have e : sin a ^ 3 ≤ (435 / 1000 : ℝ) ^ 3 := (Odd.strictMono_pow (by decide)).monotone hS
    nlinarith

/-- **The order from left to right below the crossings**: the slots `0`, `2`, `1`. -/
theorem bottom_order {t : Fin 3 → ℝ} (hw : ∀ k, InWindow (nodeCore k (t k)).2)
    (hH : ∀ k, windowHeight (nodeCore k (t k)).2 = -(33 / 25)) :
    (windowCoord (nodeCore 0 (t 0))).1 < (windowCoord (nodeCore 2 (t 2))).1 ∧
      (windowCoord (nodeCore 2 (t 2))).1 < (windowCoord (nodeCore 1 (t 1))).1 := by
  simp only [inWindow_nodeCore_iff, windowHeight_nodeCore] at hw hH
  have h0 := cos_lt_of_mem_band (by decide) (hw 0).1 (Or.inl (hH 0))
  have h2 := cos_lt_of_mem_band (by decide) (hw 2).1 (Or.inl (hH 2))
  have h1 := (sin_of_mem_band (hw 1).1).1 (hH 1)
  have hc := discCos_le_cos (hw 2).1
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  simp [discCos] at hc
  simp [windowCoord, windowTurn_nodeCore, arcTurn]
  constructor <;> linarith

/-- **The order from left to right above the crossings**: the slots `1`, `0`, `2`. -/
theorem top_order {t : Fin 3 → ℝ} (hw : ∀ k, InWindow (nodeCore k (t k)).2)
    (hH : ∀ k, windowHeight (nodeCore k (t k)).2 = 58 / 25) :
    (windowCoord (nodeCore 1 (t 1))).1 < (windowCoord (nodeCore 0 (t 0))).1 ∧
      (windowCoord (nodeCore 0 (t 0))).1 < (windowCoord (nodeCore 2 (t 2))).1 := by
  simp only [inWindow_nodeCore_iff, windowHeight_nodeCore] at hw hH
  have h0 := cos_lt_of_mem_band (by decide) (hw 0).1 (Or.inr (hH 0))
  have h2 := cos_lt_of_mem_band (by decide) (hw 2).1 (Or.inr (hH 2))
  have h1 := (sin_of_mem_band (hw 1).1).2 (hH 1)
  have hc := discCos_le_cos (hw 0).1
  obtain ⟨⟨hs0, hs1⟩, -⟩ := sqrt_three_half_mem
  simp [discCos] at hc
  simp [windowCoord, windowTurn_nodeCore, arcTurn]
  constructor <;> linarith

end SkeinStructure.NullType

end
