/-
A height of the branches of a plane diagram that depends on the point and the direction.
-/
import Canon.Lemmas.StandardForms.OddMutation.ParallelBranch
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# A height given by the direction

For a finite set of crossings off the unit circle there is a function of a point of the plane and
a direction that does not depend on the length or the sign of the direction, vanishes near the
unit circle and gives at each crossing the greater value to the over branch.  Read along a curve
of a diagram it is a smooth height; two curves tangent at a point get one height there.

* `StandardForms.OddMutation.exists_directionHeight`: the function and its properties.
-/

open Set Filter Diagram
open scoped ContDiff Topology

noncomputable section

namespace StandardForms.OddMutation

/-- The squared sine of the angle between two directions, times the squared length of the first. -/
theorem planeDet_sq_div_smul (w v : EuclideanSpace ℝ (Fin 2)) {c : ℝ} (hc : c ≠ 0) :
    planeDet w (c • v) ^ 2 / ‖c • v‖ ^ 2 = planeDet w v ^ 2 / ‖v‖ ^ 2 := by
  have h1 : planeDet w (c • v) = c * planeDet w v := by
    simp [planeDet]
    ring
  rw [h1, norm_smul, mul_pow, mul_pow, Real.norm_eq_abs, sq_abs,
    mul_div_mul_left _ _ (pow_ne_zero 2 hc)]

/-- **The height of a direction at a point.** -/
theorem exists_directionHeight {n : ℕ} (D : PlaneDiagram n)
    (hcirc : ∀ q ∈ D.crossings, ‖q‖ ≠ 1) :
    ∃ (w : ℝ) (H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ), 0 < w ∧
      (∀ q v, |‖q‖ - 1| ≤ w → H q v = 0) ∧
      (∀ q v (c : ℝ), c ≠ 0 → H q (c • v) = H q v) ∧
      (∀ γ : ℝ → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ γ → (∀ t, deriv γ t ≠ 0) →
        ContDiff ℝ ∞ fun t => H (γ t) (deriv γ t)) ∧
      ∀ i j s t, D i s = D j t → ¬ SameParam i j s t →
        (D.IsOver i s ↔ H (D j t) (deriv (D j) t) < H (D i s) (deriv (D i) s)) := by
  classical
  have hex : ∀ q, ∃ v : EuclideanSpace ℝ (Fin 2), q ∈ D.crossings →
      ∃ i s, D i s = q ∧ ¬ D.IsOver i s ∧ deriv (D i) s = v := by
    intro q
    by_cases hq : q ∈ D.crossings
    · obtain ⟨i, j, s, t, hi, hj, hne⟩ := hq
      by_cases ho : D.IsOver i s
      · exact ⟨_, fun _ => ⟨j, t, hj, (D.isOver_xor (hi.trans hj.symm) hne).1 ho, rfl⟩⟩
      · exact ⟨_, fun _ => ⟨i, s, hi, ho, rfl⟩⟩
    · exact ⟨0, fun h => absurd h hq⟩
  choose u hu using hex
  have hfin := D.finite_crossings
  obtain ⟨r, ⟨hr1, hr2⟩, hr0⟩ :=
    ((((Set.Finite.eventually_all hfin).2 fun q hq =>
        eventually_le_nhds (abs_pos.2 (sub_ne_zero.2 (hcirc q hq)))).and
      ((Set.Finite.eventually_all hfin).2 fun q hq =>
        (Set.Finite.eventually_all hfin).2 fun q' hq' => (eq_or_ne q' q).elim
          (fun h => Eventually.of_forall fun r (h' : q' ≠ q) => absurd h h')
          fun h => (eventually_le_nhds (dist_pos.2 h)).mono fun r hr (_ : q' ≠ q) => hr)
      : ∀ᶠ r in 𝓝 (0 : ℝ), (∀ q ∈ D.crossings, r ≤ |‖q‖ - 1|) ∧
          ∀ q ∈ D.crossings, ∀ q' ∈ D.crossings, q' ≠ q → r ≤ dist q' q).filter_mono
        (nhdsWithin_le_nhds (s := Ioi 0)) |>.and self_mem_nhdsWithin).exists
  replace hr0 : 0 < r := hr0
  let χ : (q : EuclideanSpace ℝ (Fin 2)) → ContDiffBump q := fun _ =>
    ⟨r / 4, r / 2, by positivity, by linarith⟩
  let H : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → ℝ := fun q v =>
    ∑ p ∈ hfin.toFinset, χ p q * (planeDet (u p) v ^ 2 / ‖v‖ ^ 2)
  refine ⟨r / 2, H, half_pos hr0, fun q v hq => Finset.sum_eq_zero fun p hp => ?_,
    fun q v c hc => Finset.sum_congr rfl fun p _ => by rw [planeDet_sq_div_smul _ _ hc],
    fun γ hγ h0 => ?_, ?_⟩
  · have h1 := hr1 p (hfin.mem_toFinset.1 hp)
    have h2 : |‖p‖ - ‖q‖| ≤ ‖p - q‖ := abs_norm_sub_norm_le p q
    have h3 := abs_sub_abs_le_abs_sub (‖p‖ - 1) (‖q‖ - 1)
    rw [show ‖p‖ - 1 - (‖q‖ - 1) = ‖p‖ - ‖q‖ by ring] at h3
    rw [(χ p).zero_of_le_dist (show r / 2 ≤ dist q p by rw [dist_comm, dist_eq_norm]; linarith),
      zero_mul]
  · have hd : ContDiff ℝ ∞ (deriv γ) := (contDiff_infty_iff_deriv.1 hγ).2
    refine ContDiff.sum fun p _ => ((χ p).contDiff.comp hγ).mul (ContDiff.div ?_ ?_ fun t => ?_)
    · have hk : ∀ k, ContDiff ℝ ∞ fun t => deriv γ t k := contDiff_euclidean.1 hd
      exact ((contDiff_const.mul (hk 1)).sub (contDiff_const.mul (hk 0))).pow 2
    · exact hd.norm_sq ℝ
    · exact pow_ne_zero 2 (norm_ne_zero_iff.2 (h0 t))
  · intro i j s t hst hne
    have hc : D i s ∈ D.crossings := ⟨i, j, s, t, rfl, hst.symm, hne⟩
    have hval : ∀ v, H (D i s) v = planeDet (u (D i s)) v ^ 2 / ‖v‖ ^ 2 := fun v => by
      refine (Finset.sum_eq_single (D i s) (fun p hp hne' => ?_) fun h =>
        absurd (hfin.mem_toFinset.2 hc) h).trans ?_
      · rw [(χ p).zero_of_le_dist (show r / 2 ≤ dist (D i s) p by
          have := hr2 (D i s) hc p (hfin.mem_toFinset.1 hp) hne'
          rw [dist_comm] at this; linarith), zero_mul]
      · rw [(χ (D i s)).one_of_mem_closedBall (Metric.mem_closedBall_self (by positivity)),
          one_mul]
    obtain ⟨k, x, hk, hko, hkd⟩ := hu _ hc
    have hzero : ∀ (l : Fin n) y, D l y = D i s → ¬ D.IsOver l y →
        H (D l y) (deriv (D l) y) = 0 := by
      intro l y hl ho
      have hsp : SameParam k l x y := by
        by_contra hn
        exact hko ((D.isOver_xor (hk.trans hl.symm) hn).2 ho)
      rw [hl, hval, ← hkd, D.deriv_eq_of_sameParam hsp, Reidemeister.planeDet_self]
      simp
    have hpos : ∀ (l : Fin n) y, D l y = D i s → D.IsOver l y →
        0 < H (D l y) (deriv (D l) y) := by
      intro l y hl ho
      have hsp : ¬ SameParam k l x y := fun h => hko ((D.over_iff_of_sameParam h).2 ho)
      rw [hl, hval, ← hkd]
      exact div_pos (pow_two_pos_of_ne_zero (D.planeDet_deriv_ne_zero (hk.trans hl.symm) hsp))
        (pow_pos (norm_pos_iff.2 (D.deriv_ne_zero l y)) 2)
    by_cases ho : D.IsOver i s
    · rw [hzero j t hst.symm ((D.isOver_xor hst hne).1 ho)]
      exact iff_of_true ho (hpos i s rfl ho)
    · rw [hzero i s rfl ho]
      exact iff_of_false ho
        (hpos j t hst.symm (by_contra fun h => ho ((D.isOver_xor hst hne).2 h))).asymm

end StandardForms.OddMutation
