/-
Maps to the circle on the outer side of a compact set are flat far away.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.SidePeriods.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Flattening at infinity

A map to the circle lifts over a round sphere of space: it lifts over the two hemispheres, and
these meet in a circle, which is connected.  So outside a ball it may be replaced by one that is
constant far away.

## Main results

* `LowDimensionalTopology.Tower.exists_circleLift_sphere`.
* `LowDimensionalTopology.Tower.exists_flat_far`.
-/

open Set Metric

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The square of the norm of a point of space. -/
theorem norm_sq_space (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp [sq_abs]

/-- **Maps to the circle lift over a sphere.** -/
theorem exists_circleLift_sphere {R : ℝ} (hR : 0 ≤ R) {f : EuclideanSpace ℝ (Fin 3) → Circle}
    (hf : ContinuousOn f (sphere 0 R)) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → ℝ, ContinuousOn φ (sphere 0 R) ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) R, Circle.exp (2 * Real.pi * φ x) = f x := by
  classical
  let lift : ℝ → ℂ → EuclideanSpace ℝ (Fin 3) := fun s z =>
    !₂[z.re, z.im, s * Real.sqrt (R ^ 2 - ‖z‖ ^ 2)]
  have hlc : ∀ s, Continuous (lift s) := fun s => by fun_prop
  have hz : ∀ z ∈ closedBall (0 : ℂ) R, ∀ s : ℝ, s ^ 2 = 1 → lift s z ∈ sphere 0 R := by
    intro z hz s hs
    have hle : ‖z‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg z)
      (mem_closedBall_zero_iff.1 hz) 2
    have h : ‖lift s z‖ ^ 2 = R ^ 2 := by
      have hn : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        ring
      rw [norm_sq_space]
      simp [lift, mul_pow, hs, Real.sq_sqrt (sub_nonneg.2 hle)]
      linarith
    exact mem_sphere_zero_iff_norm.2 ((pow_left_inj₀ (norm_nonneg _) hR two_ne_zero).1 h)
  have hlift : ∀ s : ℝ, s ^ 2 = 1 → ∃ φ : ℂ → ℝ, ContinuousOn φ (closedBall 0 R) ∧
      ∀ z ∈ closedBall (0 : ℂ) R, Circle.exp (2 * Real.pi * φ z) = f (lift s z) := fun s hs =>
    exists_circleLift_of_isCompact_convex (isCompact_closedBall 0 R) (convex_closedBall _ _)
      (f := fun z => f (lift s z)) (hf.comp (hlc s).continuousOn fun z hz' => hz z hz' s hs)
  obtain ⟨φ₁, hφ₁, h₁⟩ := hlift 1 (one_pow 2)
  obtain ⟨φ₂, hφ₂, h₂⟩ := hlift (-1) (by norm_num)
  -- on the equator the two differ by an integer
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ z ∈ sphere (0 : ℂ) R, φ₁ z = φ₂ z + m := by
    have hint : ∀ z ∈ sphere (0 : ℂ) R, ∃ m : ℤ, φ₁ z = φ₂ z + m := fun z hzR => by
      have hzc := sphere_subset_closedBall hzR
      refine exp_turn_eq.1 ?_
      rw [h₁ z hzc, h₂ z hzc]
      simp [lift, mem_sphere_zero_iff_norm.1 hzR]
    have : PreconnectedSpace (sphere (0 : ℂ) R) := isPreconnected_iff_preconnectedSpace.1
      (isPreconnected_sphere (by simp [← Module.finrank_eq_rank, Complex.finrank_real_complex])
        0 R)
    rcases (sphere (0 : ℂ) R).eq_empty_or_nonempty with he | ⟨z₀, hz₀⟩
    · exact ⟨0, by simp [he]⟩
    obtain ⟨m, hm⟩ := hint z₀ hz₀
    refine ⟨m, fun z hzR => ?_⟩
    have h := eq_of_intValued (H := fun p : sphere (0 : ℂ) R => φ₁ p - φ₂ p)
      (((hφ₁.mono sphere_subset_closedBall).domRestrict).sub
        ((hφ₂.mono sphere_subset_closedBall).domRestrict))
      (fun p => by obtain ⟨n, hn⟩ := hint p p.2; exact ⟨n, by linarith⟩) ⟨z, hzR⟩ ⟨z₀, hz₀⟩
    simp only at h
    linarith
  let q : EuclideanSpace ℝ (Fin 3) → ℂ := fun x => ⟨x 0, x 1⟩
  have hq : Continuous q := Complex.equivRealProdCLM.symm.continuous.comp
    (((EuclideanSpace.proj 0).continuous).prodMk (EuclideanSpace.proj 1).continuous)
  have key : ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin 3)) R,
      q x ∈ closedBall (0 : ℂ) R ∧ Real.sqrt (R ^ 2 - ‖q x‖ ^ 2) = |x 2| := fun x hx => by
    have h := norm_sq_space x
    rw [mem_sphere_zero_iff_norm.1 hx] at h
    have hn : ‖q x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    refine ⟨mem_closedBall_zero_iff.2 ((pow_le_pow_iff_left₀ (norm_nonneg _) hR two_ne_zero).1
      (by nlinarith [sq_nonneg (x 2)])), ?_⟩
    rw [← Real.sqrt_sq_eq_abs]
    congr 1
    linarith
  refine ⟨fun x => if 0 ≤ x 2 then φ₁ (q x) else φ₂ (q x) + m, ?_, fun x hx => ?_⟩
  · have hc2 : Continuous fun x : EuclideanSpace ℝ (Fin 3) => x 2 :=
      (EuclideanSpace.proj 2).continuous
    rw [show sphere (0 : EuclideanSpace ℝ (Fin 3)) R =
      sphere 0 R ∩ {x | 0 ≤ x 2} ∪ sphere 0 R ∩ {x | x 2 ≤ 0} by
        rw [← inter_union_distrib_left]; exact (inter_eq_left.2 fun x _ => le_total 0 (x 2)).symm]
    refine ContinuousOn.union_of_isClosed ?_ ?_
      (isClosed_sphere.inter (isClosed_le continuous_const hc2))
      (isClosed_sphere.inter (isClosed_le hc2 continuous_const))
    · exact (hφ₁.comp hq.continuousOn fun x hx => (key x hx.1).1).congr fun x hx => if_pos hx.2
    · refine ((hφ₂.comp hq.continuousOn fun x hx => (key x hx.1).1).add
        (continuousOn_const (c := (m : ℝ)))).congr
        fun x hx => ?_
      split_ifs with h
      · refine hm _ (mem_sphere_zero_iff_norm.2 ?_)
        have h0 : x 2 = 0 := le_antisymm hx.2 h
        have hk := (key x hx.1).2
        rw [h0, abs_zero, Real.sqrt_eq_zero'] at hk
        exact le_antisymm (mem_closedBall_zero_iff.1 (key x hx.1).1)
          ((pow_le_pow_iff_left₀ hR (norm_nonneg _) two_ne_zero).1 (by linarith))
      · rfl
  · obtain ⟨hqR, hsq⟩ := key x hx
    have hxeq : ∀ s : ℝ, s * |x 2| = x 2 → lift s (q x) = x := fun s hs => by
      ext j
      fin_cases j <;> simp [lift, hsq, hs, q]
    dsimp only
    split_ifs with h
    · rw [h₁ _ hqR, hxeq 1 (by rw [one_mul, abs_of_nonneg h])]
    · rw [show φ₂ (q x) + m = φ₂ (q x) + (m : ℤ) from rfl,
        exp_turn_eq.2 ⟨m, rfl⟩, h₂ _ hqR, hxeq (-1) (by rw [abs_of_neg (not_le.1 h)]; ring)]

/-- **Flattening.**  Outside a ball a map to the circle on a set holding the outside may be made
constant far away. -/
theorem exists_flat_far {X : Set (EuclideanSpace ℝ (Fin 3))} {R : ℝ} (hR : 0 < R)
    (hX : IsClosed X) (hout : (ball 0 R)ᶜ ⊆ X) {f : EuclideanSpace ℝ (Fin 3) → Circle}
    (hf : ContinuousOn f X) :
    ∃ f' : EuclideanSpace ℝ (Fin 3) → Circle, ContinuousOn f' X ∧
      EqOn f' f (closedBall 0 R) ∧ ∀ x, 2 * R ≤ ‖x‖ → f' x = 1 := by
  classical
  obtain ⟨φ, hφ, hφf⟩ := exists_circleLift_sphere hR.le (hf.mono fun x hx => hout (by
    simp [mem_sphere_zero_iff_norm.1 hx]))
  let p : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun x => (R / ‖x‖) • x
  let F : EuclideanSpace ℝ (Fin 3) → Circle := fun x =>
    Circle.exp (2 * Real.pi * (max 0 (2 - ‖x‖ / R) * φ (p x)))
  have hp : MapsTo p (ball 0 R)ᶜ (sphere 0 R) := fun x hx => by
    have hx0 : 0 < ‖x‖ := hR.trans_le (not_lt.1 fun h => hx (mem_ball_zero_iff.2 h))
    simp [p, norm_smul, abs_of_pos hR, div_mul_cancel₀ _ hx0.ne']
  have hFc : ContinuousOn F (ball 0 R)ᶜ := by
    have hpc : ContinuousOn p (ball 0 R)ᶜ := (continuousOn_const.div continuous_norm.continuousOn
      fun x (hx : x ∉ ball (0 : EuclideanSpace ℝ (Fin 3)) R) h =>
        hx (mem_ball_zero_iff.2 (h ▸ hR))).smul continuousOn_id
    refine Circle.exp.continuous.comp_continuousOn (continuousOn_const.mul
      (ContinuousOn.mul ?_ (hφ.comp hpc hp)))
    fun_prop
  have hFR : ∀ x, ‖x‖ = R → F x = f x := fun x hx => by
    have hpx : p x = x := by simp [p, hx, hR.ne']
    simp only [F, hx, div_self hR.ne', hpx]
    norm_num
    exact hφf x (mem_sphere_zero_iff_norm.2 hx)
  refine ⟨fun x => if ‖x‖ ≤ R then f x else F x, ?_, fun x hx => if_pos
    (mem_closedBall_zero_iff.1 hx), fun x hx => ?_⟩
  · rw [show X = X ∩ closedBall 0 R ∪ (ball 0 R)ᶜ by
      ext x
      refine ⟨fun hx => ?_, fun hx => hx.elim (fun h => h.1) fun h => hout h⟩
      by_cases h : x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) R
      · exact Or.inl ⟨hx, ball_subset_closedBall h⟩
      · exact Or.inr h]
    refine ContinuousOn.union_of_isClosed ((hf.mono inter_subset_left).congr
      fun x hx => if_pos (mem_closedBall_zero_iff.1 hx.2)) (hFc.congr fun x hx => ?_)
      (hX.inter isClosed_closedBall) isOpen_ball.isClosed_compl
    split_ifs with h
    · exact (hFR x (le_antisymm h (not_lt.1 fun h' => hx (mem_ball_zero_iff.2 h')))).symm
    · rfl
  · have h2 : max 0 (2 - ‖x‖ / R) = 0 :=
      max_eq_left (sub_nonpos.2 ((le_div_iff₀ hR).2 (by linarith)))
    have hn : ¬ ‖x‖ ≤ R := by linarith
    simp [if_neg hn, F, h2]

end LowDimensionalTopology.Tower
