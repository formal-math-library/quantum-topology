/-
The trace that short loops put in split Chern–Simons theory.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.SingleUnimodular

/-!
# Split Chern–Simons theory without short loops

The short loops of split Chern–Simons theory put a trace of the adjoint representation composed
with the projection to one half of the adapted basis. If they vanish, then so does the trace.

## Main results

* `StatementNotions.BVBFV.sum_bilin_lie_eq_zero_of_isUnimodular`: **the trace vanishes.**
-/

open scoped Manifold ContDiff
open BVBFV QuantisationTheory.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace StatementNotions.BVBFV

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- **Without short loops the trace that they put vanishes.** If split Chern–Simons theory is
unimodular, then the sum of the pairings of the first half of the adapted basis with the brackets
of the second half with any element of the Lie algebra is zero. -/
theorem sum_bilin_lie_eq_zero_of_isUnimodular {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] [Nonempty M] (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤) (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (hU : (Interaction.splitChernSimons M B e).IsUnimodular) (z : 𝔤) :
    ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), z⁆ = 0 := by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hd (a : ι ⊕ ι) : fieldDegree 2 a = 1 := by cases a <;> rfl
  have hw (r : ℝ) : wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin (2 + 1))) (Fin 0) r⟩ : HomForm (EuclideanSpace ℝ (Fin (2 + 1))))]
        (fun i : Fin 0 => i.elim0) = r := by
    rw [wedgeValue_cons _ [] (d := 0) (N := 0) rfl rfl]
    simp [wedgeValue_nil]
  have hc : ∀ a b : Fin 3, a ≠ b → Fintype.card {p : Fin 3 // ¬p = a ∧ ¬p = b} = 1 := by decide
  have key (t : ι ⊕ ι) : ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), e t⁆ = 0 := by
    have h := hU [t] x 0 (fun i => i.elim0)
    change ∑ i : ι, ∑ t : (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι), ∑ a : Fin 3, ∑ c : Fin 3,
      ∑ σ : {p : Fin 3 // p ≠ a ∧ p ≠ c} → Fin 1, _ = 0 at h
    simp only [Interaction.coeffAt, Interaction.splitChernSimons, constantForm, hw,
      Fin.sum_univ_three] at h
    simp [-Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, Subtype.forall,
      Fin.forall_fin_succ, List.finRange, hd, hc, Finset.sum_add_distrib, sortingSign,
      sortingParity, ← Finset.mul_sum] at h
    have s₁ (a b : 𝔤) : B a ⁅e t, b⁆ = -B a ⁅b, e t⁆ := by rw [← lie_skew, map_neg]
    have s₂ (a b : 𝔤) : B b ⁅a, e t⁆ = -B a ⁅b, e t⁆ := by
      rw [← (hB b a _).2, ← (hB a b _).2, ← lie_skew, map_neg, LinearMap.neg_apply]
    have s₃ (a b : 𝔤) : B (e t) ⁅a, b⁆ = B a ⁅b, e t⁆ := by rw [(hB _ _ 0).1, (hB a b _).2]
    have s₄ (a b : 𝔤) : B b ⁅e t, a⁆ = B a ⁅b, e t⁆ := by rw [s₁, s₂, neg_neg]
    have s₅ (a b : 𝔤) : B (e t) ⁅b, a⁆ = -B a ⁅b, e t⁆ := by rw [s₃, s₂]
    rw [Finset.sum_congr rfl fun i _ => s₁ (e (Sum.inl i)) (e (Sum.inr i)),
      Finset.sum_congr rfl fun i _ => s₂ (e (Sum.inl i)) (e (Sum.inr i)),
      Finset.sum_congr rfl fun i _ => s₃ (e (Sum.inl i)) (e (Sum.inr i)),
      Finset.sum_congr rfl fun i _ => s₄ (e (Sum.inl i)) (e (Sum.inr i)),
      Finset.sum_congr rfl fun i _ => s₅ (e (Sum.inl i)) (e (Sum.inr i)),
      Finset.sum_neg_distrib] at h
    linarith
  have h : ∑ i, B (e (Sum.inl i)) ∘ₗ LieAlgebra.ad ℝ 𝔤 (e (Sum.inr i)) = 0 :=
    e.ext fun t => by simpa using key t
  simpa using congr($h z)

end StatementNotions.BVBFV
