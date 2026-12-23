/-
Shi's local derivative estimates of every order.
-/
import Canon.Lemmas.Riemannian.Surgery.Shi.Step

/-!
# Local derivative estimates of every order

Cutoffs `η 0, η 1, …` are nested: where `η (j + 1)` is positive `η j` is at least `θ`.  If
`|Rm|² ≤ B` where `η 0` is positive, then after the time `a + k θ` the squares `|∇ʲRm|²`, `j ≤ k`,
are bounded where `η k` is positive, with a constant that does not depend on the flow.

* `Riemannian.Shi.exists_derivSq_le`.
-/

open scoped Manifold ContDiff Topology
open Bundle Set

namespace Riemannian

namespace Shi

/-- **Shi's local derivative estimates.** A bound of the curvature on the support of the first of
a nested sequence of cutoffs with barriers bounds the derivatives of order at most `k` on the
support of the `k`-th, from the time `a + k θ` on. -/
theorem exists_derivSq_le (n : ℕ) (B : ℝ) {A τ θ : ℝ} (hA : 0 ≤ A) (hτ : 0 ≤ τ) (hθ : 0 < θ)
    (k : ℕ) :
    ∃ C : ℝ, ∀ {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [IsManifold (𝓡 n) ∞ M]
      (g : ℝ → ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
        (fun x : M => TangentSpace (𝓡 n) x)) (a b : ℝ) (η : ℕ → ℝ → M → ℝ),
      IsRicciFlowOn g (Icc a b) → b - a ≤ τ →
      (∀ j < k, IsBarrierCutoff g (a + j * θ) b A (η j)) →
      (∀ j < k, ∀ t ∈ Icc (a + (j + 1) * θ) b, ∀ x, 0 < η (j + 1) t x → θ ≤ η j t x) →
      (∀ t ∈ Icc a b, ∀ x, 0 < η 0 t x → Global.derivSq (g t) 0 x ≤ B) →
      ∀ j ≤ k, ∀ t ∈ Icc (a + k * θ) b, ∀ x, 0 < η k t x → Global.derivSq (g t) j x ≤ C := by
  induction k with
  | zero =>
    refine ⟨B, fun g a b η _ _ _ _ h0 j hj t ht x hx => ?_⟩
    rw [Nat.le_zero.1 hj]
    exact h0 t (by simpa using ht) x hx
  | succ k ih =>
    obtain ⟨C, hC⟩ := ih
    obtain ⟨C', hC'⟩ := exists_le_of_lower_bounds n k (B := C) hA hτ
    refine ⟨max C (C' / (θ * θ)), fun {M} _ _ _ g a b η hg hab hη hnest h0 j hj t ht x hx => ?_⟩
    have hk : (k : ℝ) * θ < (k + 1 : ℕ) * θ := by push_cast; linarith
    have hkθ : 0 ≤ k * θ := by positivity
    have htk : t ∈ Icc (a + k * θ) b := ⟨le_trans (by linarith) ht.1, ht.2⟩
    have hθη : θ ≤ η k t x := hnest k k.lt_succ_self t (by simpa using ht) x hx
    have hlow : ∀ i ≤ k, ∀ s ∈ Icc (a + k * θ) b, ∀ z, 0 < η k s z →
        Global.derivSq (g s) i z ≤ C :=
      hC g a b η hg hab (fun i hi => hη i (hi.trans k.lt_succ_self))
        (fun i hi => hnest i (hi.trans k.lt_succ_self)) h0
    rcases Nat.le_succ_iff.1 hj with hj' | rfl
    · exact (hlow j hj' t htk x (hθ.trans_le hθη)).trans (le_max_left _ _)
    refine le_trans ?_ (le_max_right _ _)
    have hflow : IsRicciFlowOn g (Icc (a + k * θ) b) :=
      hg.mono (Icc_subset_Icc (by linarith) le_rfl) ordConnected_Icc
        ⟨a + k * θ, ⟨le_rfl, htk.1.trans ht.2⟩, b, ⟨htk.1.trans ht.2, le_rfl⟩,
          ne_of_lt (by push_cast at hk ht; linarith [ht.1, ht.2])⟩
    have key := hC' g (a + k * θ) b (η k) hflow (by linarith) (hη k k.lt_succ_self) hlow t htk x
    rw [le_div_iff₀' (mul_pos hθ hθ)]
    refine le_trans ?_ key
    rw [mul_assoc]
    exact mul_le_mul (by have := ht.1; push_cast at this; linarith)
      (mul_le_mul_of_nonneg_right hθη (Global.derivSq_nonneg (g t) _ x))
      (mul_nonneg hθ.le (Global.derivSq_nonneg (g t) _ x)) (sub_nonneg.2 htk.1)

end Shi

end Riemannian
