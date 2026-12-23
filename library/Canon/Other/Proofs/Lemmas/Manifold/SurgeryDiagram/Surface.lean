import Canon.Other.Proofs.Lemmas.Manifold.Regular.LevelSet
import Canon.Other.Proofs.Lemmas.Manifold.SurgeryDiagram.HandleChart
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# The surface of surgery on a closed braid

The plane with a handle at each letter of a closed braid, closed up by a cap far away: the zero
set of a smooth function on space without critical zeros. Where the function is negative is the
side of the meridians, above the plane and in the hanging handles.

## Main definitions

* `Canon.SurgeryDiagram.surfaceFun`, `Canon.SurgeryDiagram.surfaceFunction`.

## Main results

* `Canon.SurgeryDiagram.surfaceFun_handlePoint`: the function at a handle;
* `Canon.SurgeryDiagram.surfaceFun_eq_neg`: the plane away from the handles;
* `Canon.SurgeryDiagram.isBounded_surfaceFun_zeroSet`: the surface is bounded.
-/

noncomputable section

open Real Set Filter
open scoped ContDiff Topology

namespace Canon.SurgeryDiagram

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The height of the cap over the squared distance from the origin. -/
def capHeight (u : ℝ) : ℝ := (u - 2) * smoothTransition (u - 2)

theorem contDiff_capHeight : ContDiff ℝ ∞ capHeight :=
  (contDiff_id.sub contDiff_const).mul (smoothTransition.contDiff.comp (by fun_prop))

theorem capHeight_eq_zero {u : ℝ} (h : u ≤ 2) : capHeight u = 0 := by
  rw [capHeight, smoothTransition.zero_of_nonpos (by linarith), mul_zero]

theorem capHeight_nonneg (u : ℝ) : 0 ≤ capHeight u := by
  rcases le_or_gt u 2 with h | h
  · rw [capHeight_eq_zero h]
  · exact mul_nonneg (by linarith) (smoothTransition.nonneg _)

theorem le_capHeight (u : ℝ) : u - 3 ≤ capHeight u := by
  rcases le_or_gt u 3 with h | h
  · linarith [capHeight_nonneg u]
  · rw [capHeight, smoothTransition.one_of_one_le (by linarith)]
    linarith

/-- The slope of the cap, times the height, is at least one where the cap is as high as it. -/
theorem exists_hasDerivAt_capHeight (u : ℝ) :
    ∃ d, HasDerivAt capHeight d u ∧ (2 < u → smoothTransition (u - 2) ≤ d) := by
  have hS : HasDerivAt smoothTransition (deriv smoothTransition (u - 2)) (u - 2) :=
    ((smoothTransition.contDiff (n := 1)).differentiable one_ne_zero _).hasDerivAt
  refine ⟨_, ((hasDerivAt_id' u).sub_const 2).mul (hS.comp_sub_const u 2), fun h => ?_⟩
  have := smoothTransition.monotone.deriv_nonneg (x := u - 2)
  nlinarith

variable {n : ℕ} (w : BraidWord (n + 1))

/-- The function whose zero set is the surface. -/
def surfaceFun (p : E3) : ℝ :=
  capHeight (‖p‖ ^ 2) - p 2 + handleScale * ∑ k : Fin (codeWord w).length, handleBump w k p

theorem contDiff_surfaceFun : ContDiff ℝ ∞ (surfaceFun w) :=
  ((contDiff_capHeight.comp (contDiff_norm_sq ℝ)).sub (by fun_prop)).add
    (contDiff_const.mul (ContDiff.sum fun k _ => contDiff_handleBump w k))

theorem handleBump_nonneg (k : Fin (codeWord w).length) (p : E3) : 0 ≤ handleBump w k p := by
  unfold handleBump
  split_ifs
  exacts [bump_nonneg _ _ _, le_rfl]

theorem handleBump_eq_zero_of_notMem {k : Fin (codeWord w).length} {p : E3}
    (h : p ∉ handleWindow w k) : handleBump w k p = 0 :=
  (handleBump_eventually_eq_zero w k h).self_of_nhds

theorem one_le_letterMid (k : Fin (codeWord w).length) : 1 ≤ letterMid (codeWord w) k := by
  have h := ((codeWord w).get k).1.isLt
  have : ((((codeWord w).get k).1 : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast h
  rw [letterMid]
  linarith

theorem norm_sq_lt_of_mem_handleWindow {k : Fin (codeWord w).length} {p : E3}
    (h : p ∈ handleWindow w k) : ‖p‖ ^ 2 < 2 := by
  obtain ⟨hp, -, hr, hz⟩ := h
  have e : alongRay w k p ^ 2 + acrossRay w k p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
    simp only [alongRay, acrossRay]
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * sin_sq_add_cos_sq (crossingAngle w k)
  have h1 : p 0 ^ 2 + p 1 ^ 2 ≤ 1 := by
    rw [← e]
    refine (log_nonpos_iff (by positivity)).1 ?_
    have h' := (abs_lt.1 hr).1
    simp only [radialOffset, handleScale, lt_div_iff₀ (by norm_num : (0 : ℝ) < 1 / 64)] at h'
    linarith [one_le_letterMid w k]
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [Real.norm_eq_abs, sq_abs]
  have : p 2 ^ 2 ≤ (5 * handleScale) ^ 2 := sq_le_sq' (abs_lt.1 hz).1.le (abs_lt.1 hz).2.le
  norm_num [handleScale] at this
  linarith

theorem sum_handleBump_eq {k : Fin (codeWord w).length} {p : E3} (h : p ∈ handleWindow w k) :
    ∑ j : Fin (codeWord w).length, handleBump w j p = handleBump w k p :=
  Finset.sum_eq_single k (fun j _ hj => handleBump_eq_zero_of_notMem w
    (disjoint_left.1 (disjoint_handleWindow w k hj.symm) h)) (by simp)

/-- In a window the function is that of the handle. -/
theorem surfaceFun_of_mem_handleWindow {k : Fin (codeWord w).length} {p : E3}
    (h : p ∈ handleWindow w k) :
    surfaceFun w p = handleScale * (bump (handleCoords w k p).1 (handleCoords w k p).2.1
      (handleCoords w k p).2.2 - (handleCoords w k p).2.2) := by
  rw [surfaceFun, sum_handleBump_eq w h, handleBump, if_pos (show 0 < alongRay w k p from h.1),
    capHeight_eq_zero (norm_sq_lt_of_mem_handleWindow w h).le, mul_sub]
  simp [handleCoords, mul_div_cancel₀ _ handleScale_pos.ne']
  ring

/-- Small coordinates give points of the window. -/
theorem handlePoint_mem_handleWindow (k : Fin (codeWord w).length) {q : ℝ × ℝ × ℝ}
    (h : |q.1| + |q.2.1| < 4 ∧ |q.2.2| < 5) : handlePoint w k q ∈ handleWindow w k := by
  obtain ⟨hpos, e⟩ := handleCoords_handlePoint w k (q := q)
    ⟨by linarith [abs_nonneg q.2.1], by linarith [abs_nonneg q.1]⟩
  refine ⟨hpos, ?_⟩
  set p := handlePoint w k q
  have h1 : (handleCoords w k p).1 = q.1 := congrArg Prod.fst e
  have h2 : (handleCoords w k p).2.1 = q.2.1 := congrArg (fun z => z.2.1) e
  have h3 : (handleCoords w k p).2.2 = q.2.2 := congrArg (fun z => z.2.2) e
  have ht : timeOffset w k p = q.1 - handleSign (codeWord w) k * q.2.1 := by
    rw [← h1, ← h2]
    simp only [handleCoords]
    linear_combination -(timeOffset w k p / 2) * handleSign_mul_self w k
  have hr : radialOffset w k p = handleSign (codeWord w) k * q.1 + q.2.1 := by
    rw [← h1, ← h2]
    simp only [handleCoords]
    linear_combination -(radialOffset w k p / 2) * handleSign_mul_self w k
  refine ⟨?_, ?_, ?_⟩
  · rw [ht]
    refine (abs_sub _ _).trans_lt ?_
    rw [abs_mul, abs_handleSign, one_mul]
    exact h.1
  · rw [hr]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_handleSign, one_mul]
    exact h.1
  · rw [show p 2 = handleScale * q.2.2 by
      rw [← h3]; simp [handleCoords, mul_div_cancel₀ _ handleScale_pos.ne'], abs_mul,
      abs_of_pos handleScale_pos, mul_comm 5]
    exact mul_lt_mul_of_pos_left h.2 handleScale_pos

/-- The function in handle coordinates. -/
theorem surfaceFun_handlePoint (k : Fin (codeWord w).length) {q : ℝ × ℝ × ℝ}
    (h : |q.1| + |q.2.1| < 4 ∧ |q.2.2| < 5) :
    surfaceFun w (handlePoint w k q) = handleScale * (bump q.1 q.2.1 q.2.2 - q.2.2) := by
  rw [surfaceFun_of_mem_handleWindow w (handlePoint_mem_handleWindow w k h),
    (handleCoords_handlePoint w k
      ⟨by linarith [abs_nonneg q.2.1], by linarith [abs_nonneg q.1]⟩).2]

/-- Within the unit cylinder and off the handles the function is minus the height. -/
theorem surfaceFun_eq_neg {p : E3} (hp : ‖p‖ ^ 2 ≤ 2) (h : ∀ k, handleBump w k p = 0) :
    surfaceFun w p = -p 2 := by
  simp [surfaceFun, capHeight_eq_zero hp, Finset.sum_eq_zero fun k _ => h k]

/-- The zeros are regular. -/
theorem fderiv_surfaceFun_ne_zero (p : E3) (hp : surfaceFun w p = 0) :
    fderiv ℝ (surfaceFun w) p ≠ 0 := by
  intro h0
  have key : ∀ (γ : ℝ → E3) (v : E3), HasDerivAt γ v 0 → γ 0 = p →
      ∀ d, HasDerivAt (fun s => surfaceFun w (γ s)) d 0 → d = 0 := fun γ v hγ hγ0 d hd => by
    have h := ((contDiff_surfaceFun w).differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
      (0 : ℝ) hγ hγ0.symm
    rw [h0] at h
    simpa using hd.unique h
  by_cases hk : ∃ k, p ∈ handleWindow w k
  · obtain ⟨k, hk⟩ := hk
    rw [surfaceFun_of_mem_handleWindow w hk, mul_eq_zero, sub_eq_zero] at hp
    obtain ⟨γ, d, hγ, hγ0, hd, hder⟩ := exists_hasDerivAt_bump_sub_ne_zero
      (hp.resolve_left handleScale_pos.ne')
    have hc : ContDiff ℝ ∞ (handlePoint w k) := by
      unfold handlePoint
      exact StrandSystem.contDiff_sweep (by fun_prop) (by fun_prop)
    have hγd : DifferentiableAt ℝ (fun s => handlePoint w k (γ s)) 0 :=
      (hc.differentiable (by simp) _).comp 0 (hγ 0)
    refine mul_ne_zero handleScale_pos.ne' hd
      (key (fun s => handlePoint w k (γ s)) _ hγd.hasDerivAt ?_ _ ?_)
    · show handlePoint w k (γ 0) = p
      rw [hγ0]
      exact handlePoint_handleCoords w k hk.1
    · refine (hder.const_mul handleScale).congr_of_eventuallyEq ?_
      have hγc := hγ.continuous
      have hmem : ∀ᶠ s in 𝓝 (0 : ℝ), handlePoint w k (γ s) ∈ handleWindow w k ∧
          |(γ s).1| < 4 ∧ |(γ s).2.1| < 4 := by
        refine ((hc.continuous.comp hγc).continuousAt.eventually
          ((isOpen_handleWindow w k).mem_nhds ?_)).and (.and ?_ ?_)
        · show handlePoint w k (γ 0) ∈ handleWindow w k
          rw [hγ0, handlePoint_handleCoords w k hk.1]
          exact hk
        all_goals
          refine ContinuousAt.eventually_lt (by fun_prop) continuousAt_const ?_
          rw [hγ0]
          obtain ⟨-, ht, hr, -⟩ := hk
          simp only [handleCoords, abs_div, abs_two]
          rw [div_lt_iff₀ two_pos]
        · exact (abs_add_le _ _).trans_lt (by rw [abs_mul, abs_handleSign]; linarith)
        · exact (abs_sub _ _).trans_lt (by rw [abs_mul, abs_handleSign]; linarith)
      filter_upwards [hmem] with s hs
      rw [surfaceFun_of_mem_handleWindow w hs.1,
        (handleCoords_handlePoint w k ⟨hs.2.1.le, hs.2.2.le⟩).2]
  · simp only [not_exists] at hk
    have hev : ∀ᶠ q in 𝓝 p, surfaceFun w q = capHeight (‖q‖ ^ 2) - q 2 := by
      filter_upwards [eventually_all.2 fun k => handleBump_eventually_eq_zero w k (hk k)] with q hq
      simp [surfaceFun, hq]
    have hcap : capHeight (‖p‖ ^ 2) = p 2 := sub_eq_zero.1 (hev.self_of_nhds ▸ hp)
    obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_capHeight (‖p‖ ^ 2)
    have hdir : ∀ i : Fin 3, d * (2 * p i) - (if i = 2 then 1 else 0) = 0 := fun i => by
      set γ : ℝ → E3 := fun s => p + s • EuclideanSpace.single i 1
      have hγ : HasDerivAt γ (EuclideanSpace.single i 1) 0 :=
        (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add p).congr_deriv (one_smul _ _)
      have hγ0 : γ 0 = p := by simp [γ]
      have htend : Tendsto γ (𝓝 0) (𝓝 p) := hγ0 ▸ hγ.continuousAt.tendsto
      have heq : (fun s => surfaceFun w (γ s)) =ᶠ[𝓝 0] fun s => capHeight (‖γ s‖ ^ 2) - γ s 2 :=
        htend.eventually hev
      refine key γ _ hγ hγ0 _ (HasDerivAt.congr_of_eventuallyEq ?_ heq)
      have hn := hγ.norm_sq
      have hz := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hγ
      refine ((hd.comp_of_eq (0 : ℝ) hn (by simp [γ])).sub hz).congr_deriv ?_
      fin_cases i <;> simp [γ, PiLp.inner_apply]
    have e0 := hdir 0
    have e1 := hdir 1
    have e2 := hdir 2
    simp only [Fin.reduceEq, if_false, if_true, sub_zero] at e0 e1 e2
    have hne : d ≠ 0 := by rintro rfl; simp at e2
    have hx0 : p 0 = 0 := by simpa [hne] using e0
    have hx1 : p 1 = 0 := by simpa [hne] using e1
    have hu : ‖p‖ ^ 2 = p 2 ^ 2 := by
      simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, hx0, hx1]
    rcases le_or_gt (‖p‖ ^ 2) 2 with h | h
    · rw [capHeight_eq_zero h] at hcap
      rw [← hcap] at e2
      simp at e2
    · have hd'' := hd' h
      have hpos : 0 < smoothTransition (‖p‖ ^ 2 - 2) := smoothTransition.pos_of_pos (by linarith)
      have hz : 0 < p 2 := hcap ▸ mul_pos (by linarith) hpos
      rw [capHeight] at hcap
      nlinarith [mul_le_mul_of_nonneg_left hd'' hz.le]

/-- The function as a regular function. -/
def surfaceFunction : RegularFunction :=
  ⟨surfaceFun w, contDiff_surfaceFun w, fderiv_surfaceFun_ne_zero w⟩

/-- The surface lies in the ball of squared radius nine. -/
theorem norm_sq_le_nine {p : E3} (hp : surfaceFun w p ≤ 0) : ‖p‖ ^ 2 ≤ 9 := by
  have h1 : 0 ≤ handleScale * ∑ k : Fin (codeWord w).length, handleBump w k p :=
    mul_nonneg handleScale_pos.le (Finset.sum_nonneg fun k _ => handleBump_nonneg w k p)
  have h2 := le_capHeight (‖p‖ ^ 2)
  have h3 : |p 2| ≤ ‖p‖ := PiLp.norm_apply_le p 2
  rw [surfaceFun] at hp
  nlinarith [le_abs_self (p 2), sq_nonneg (‖p‖ - 3), norm_nonneg p]

/-- The surface is bounded. -/
theorem isBounded_surfaceFun_zeroSet :
    Bornology.IsBounded {p | (surfaceFunction w).toFun p = 0} :=
  (Metric.isBounded_closedBall (x := (0 : E3)) (r := 3)).subset fun p hp => by
    rw [Metric.mem_closedBall, dist_zero_right]
    have := norm_sq_le_nine w (le_of_eq hp)
    nlinarith [norm_nonneg p]

end Canon.SurgeryDiagram
