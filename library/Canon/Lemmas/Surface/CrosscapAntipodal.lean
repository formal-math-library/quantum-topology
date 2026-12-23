/-
The sphere modulo the antipodal map as the polygon with one crosscap.
-/
import Canon.Surface.Nonorientable
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The projective plane as a surface with one crosscap

A closed hemisphere meets every antipodal pair, and twice only on its rim, where opposite points
are paired as the two sides of the polygon `a a`.

## Main results

* `Surface.isNonorientableOfGenus_one_of_antipodal`: a Hausdorff quotient of the 2-sphere by the
  antipodal map has one crosscap.
-/

open Real Set Metric Topology Relation

namespace Surface

/-- **One crosscap.** A Hausdorff space onto which the 2-sphere maps with the antipodal pairs as
fibres is the closed non-orientable surface of genus one. -/
theorem isNonorientableOfGenus_one_of_antipodal {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y} (hq : IsQuotientMap q)
    (hker : ∀ x y, q x = q y ↔ x = y ∨ x = -y) : IsNonorientableOfGenus Y 1 := by
  have hdisc : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let cap : closedBall (0 : ℂ) 1 → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun z =>
    ⟨!₂[(z : ℂ).re, (z : ℂ).im, √(1 - Complex.normSq z)], by
      have h : 0 ≤ 1 - Complex.normSq z := by
        rw [Complex.normSq_eq_norm_sq]
        nlinarith [norm_nonneg (z : ℂ), mem_closedBall_zero_iff.1 z.2]
      rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three]
      have h' := sq_sqrt h
      simp [Complex.normSq_apply] at h' ⊢
      linarith⟩
  have hcap : Continuous cap := by
    refine Continuous.subtype_mk ?_ _
    fun_prop
  have hcoord : ∀ z, ((cap z).1 0 = (z : ℂ).re) ∧ ((cap z).1 1 = (z : ℂ).im) ∧
      (cap z).1 2 = √(1 - Complex.normSq z) := fun z => ⟨rfl, rfl, rfl⟩
  have hrim : ∀ z w : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → (w : ℂ) = -(z : ℂ) →
      cap w = -cap z := fun z w hz hw => by
    have hz' : 1 - Complex.normSq (z : ℂ) = 0 := by rw [Complex.normSq_eq_norm_sq, hz]; norm_num
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [cap, hw, hz', Complex.normSq_neg]
  refine ⟨one_pos, q ∘ cap, ?_, fun z w => ⟨fun h => ?_, fun h => ?_⟩⟩
  · refine (hq.continuous.comp hcap).isClosedMap.isQuotientMap (hq.continuous.comp hcap) fun y => ?_
    obtain ⟨x, rfl⟩ := hq.surjective y
    obtain ⟨x', hx', hx2⟩ : ∃ x', q x' = q x ∧ 0 ≤ x'.1 2 := by
      rcases le_total 0 (x.1 2) with h | h
      · exact ⟨x, rfl, h⟩
      · refine ⟨-x, (hker _ _).2 (Or.inr rfl), ?_⟩
        show 0 ≤ -(x.1 2)
        linarith
    have hsum : (x'.1 0) ^ 2 + (x'.1 1) ^ 2 + (x'.1 2) ^ 2 = 1 := by
      have h := mem_sphere_zero_iff_norm.1 x'.2
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three] at h
      simpa using h
    refine ⟨⟨⟨x'.1 0, x'.1 1⟩, ?_⟩, ?_⟩
    · rw [mem_closedBall_zero_iff, ← sq_le_one_iff₀ (norm_nonneg _), ← Complex.normSq_eq_norm_sq,
        Complex.normSq_mk]
      nlinarith [sq_nonneg (x'.1 2)]
    · refine Eq.trans (congrArg q (Subtype.ext ?_)) hx'
      ext i
      fin_cases i <;> simp [cap, Complex.normSq_mk]
      rw [show 1 - (x'.1 0 * x'.1 0 + x'.1 1 * x'.1 1) = x'.1 2 * x'.1 2 by linarith,
        Real.sqrt_mul_self hx2]
  · rcases (hker _ _).1 h with he | he
    · obtain rfl : z = w := by
        refine Subtype.ext (Complex.ext ?_ ?_)
        · rw [← (hcoord z).1, ← (hcoord w).1, he]
        · rw [← (hcoord z).2.1, ← (hcoord w).2.1, he]
      exact EqvGen.refl _
    · have e : ∀ i, (cap z).1 i = -((cap w).1 i) := fun i => by rw [he]; rfl
      have hzw : (w : ℂ) = -(z : ℂ) := by
        refine Complex.ext ?_ ?_
        · rw [Complex.neg_re, ← (hcoord w).1, ← (hcoord z).1, e, neg_neg]
        · rw [Complex.neg_im, ← (hcoord w).2.1, ← (hcoord z).2.1, e, neg_neg]
      have hz : ‖(z : ℂ)‖ = 1 := by
        have h2 := e 2
        rw [(hcoord z).2.2, (hcoord w).2.2, hzw, Complex.normSq_neg] at h2
        have h0 : √(1 - Complex.normSq (z : ℂ)) = 0 := by linarith
        have h1 := Real.sqrt_eq_zero'.1 h0
        rw [Complex.normSq_eq_norm_sq] at h1
        nlinarith [mem_closedBall_zero_iff.1 z.2, norm_nonneg (z : ℂ)]
      obtain ⟨θ₀, hθ₀⟩ := Circle.exp_surjective ⟨(z : ℂ), mem_sphere_zero_iff_norm.2 hz⟩
      obtain ⟨θ, hθ, hθe⟩ := Circle.periodic_exp.exists_mem_Ico₀ two_pi_pos θ₀
      have hzθ : (z : ℂ) = Circle.exp θ := by rw [← hθe, hθ₀]
      have hturn : ∀ t : ℝ, ((Circle.exp (t + π) : Circle) : ℂ) = -(Circle.exp t : ℂ) := fun t => by
        rw [Circle.exp_add, Circle.coe_mul]
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      have side : ∀ t : ℝ, π * (2 * ((0 : Fin 1) : ℕ) + t) / ((1 : ℕ) : ℝ) = π * t ∧
          π * (2 * ((0 : Fin 1) : ℕ) + 1 + t) / ((1 : ℕ) : ℝ) = π * t + π := fun t => by
        exact ⟨by simp, by simp; ring⟩
      rcases le_total θ π with hle | hge
      · refine EqvGen.rel _ _ ⟨0, θ / π, ⟨div_nonneg hθ.1 pi_pos.le, (div_le_one pi_pos).2 hle⟩,
          ?_, ?_⟩
        · rw [(side _).1, mul_div_cancel₀ _ pi_ne_zero, hzθ]
        · rw [(side _).2, mul_div_cancel₀ _ pi_ne_zero, hturn, hzw, hzθ]
      · refine EqvGen.symm _ _ (EqvGen.rel _ _ ⟨0, (θ - π) / π,
          ⟨div_nonneg (by linarith) pi_pos.le, (div_le_one pi_pos).2 (by linarith [hθ.2])⟩, ?_, ?_⟩)
        · rw [(side _).1, mul_div_cancel₀ _ pi_ne_zero, hzw, hzθ]
          have := hturn (θ - π)
          rw [sub_add_cancel] at this
          rw [this, neg_neg]
        · rw [(side _).2, mul_div_cancel₀ _ pi_ne_zero, sub_add_cancel, hzθ]
  · induction h with
    | rel a b hab =>
      obtain ⟨j, s, -, ha, hb⟩ := hab
      have hab' : (b : ℂ) = -(a : ℂ) := by
        rw [ha, hb, show π * (2 * (j : ℕ) + 1 + s) / ((1 : ℕ) : ℝ) =
          π * (2 * (j : ℕ) + s) / ((1 : ℕ) : ℝ) + π by simp; ring, Circle.exp_add, Circle.coe_mul]
        simp [Circle.coe_exp, Complex.exp_pi_mul_I]
      refine (hker _ _).2 (Or.inr ?_)
      rw [hrim a b (by rw [ha, Circle.norm_coe]) hab', neg_neg]
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

end Surface
