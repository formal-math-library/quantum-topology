/-
Unimodularity of split Chern–Simons theory.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Unimodular
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-!
# Unimodularity of split Chern–Simons theory

* `QuantisationTheory.BVBFV.isUnimodular_splitChernSimons`: a short loop puts a trace of the adjoint representation
  composed with the projection to one half of the adapted basis.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {ι : Type} [Fintype ι] [DecidableEq ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

/-- The trace of `ad y` composed with the projection to the first half of an adapted basis, in
terms of the pairing. -/
theorem sum_bilin_lie_eq_zero (B : LinearMap.BilinForm ℝ 𝔤) (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hr : ∀ i j, B (e (Sum.inr i)) (e (Sum.inr j)) = 0)
    (hd : ∀ i j, B (e (Sum.inl i)) (e (Sum.inr j)) = if i = j then 1 else 0)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x ∘ₗ
      e.constr ℝ (Sum.elim (fun i => e (Sum.inl i)) 0)) = 0) (y : 𝔤) :
    ∑ i, B ⁅y, e (Sum.inl i)⁆ (e (Sum.inr i)) = 0 := by
  have hcoord : ∀ (v : 𝔤) (i : ι), B v (e (Sum.inr i)) = e.repr v (Sum.inl i) := fun v i => by
    conv_lhs => rw [← e.sum_repr v, LinearMap.BilinForm.sum_left, Fintype.sum_sum_type]
    simp [hr, hd]
  have h := htr y
  rw [LinearMap.trace_eq_matrix_trace ℝ e] at h
  simpa [Matrix.trace, LinearMap.toMatrix_apply, Fintype.sum_sum_type, hcoord] using h

/-- **Split Chern–Simons theory is unimodular** when the traces of `ad x` composed with the
projection to the first half of the adapted basis vanish. -/
theorem isUnimodular_splitChernSimons {M : Type*} [TopologicalSpace M]
    [ChartedSpace (EuclideanHalfSpace (2 + 1)) M] (B : LinearMap.BilinForm ℝ 𝔤)
    (e : Module.Basis (ι ⊕ ι) ℝ 𝔤)
    (hB : ∀ x y z : 𝔤, B x y = B y x ∧ B ⁅x, y⁆ z = B x ⁅y, z⁆)
    (he : ∀ i j, B (e (Sum.inl i)) (e (Sum.inl j)) = 0 ∧
      B (e (Sum.inr i)) (e (Sum.inr j)) = 0 ∧
      B (e (Sum.inl i)) (e (Sum.inr j)) = if i = j then 1 else 0)
    (htr : ∀ x : 𝔤, LinearMap.trace ℝ 𝔤 (LieAlgebra.ad ℝ 𝔤 x ∘ₗ
      e.constr ℝ (Sum.elim (fun i => e (Sum.inl i)) 0)) = 0) :
    (Interaction.splitChernSimons M B e).IsUnimodular := by
  have hs : ∀ x y, B x y = B y x := fun x y => (hB x y x).1
  have hi : ∀ x y z, B ⁅x, y⁆ z = B x ⁅y, z⁆ := fun x y z => (hB x y z).2
  have h₀ : ∀ y, ∑ i, B ⁅y, e (Sum.inl i)⁆ (e (Sum.inr i)) = 0 :=
    sum_bilin_lie_eq_zero B e (fun i j => (he i j).2.1) (fun i j => (he i j).2.2) htr
  have hn : ∀ y, ∑ i, B ⁅e (Sum.inl i), y⁆ (e (Sum.inr i)) = 0 := fun y => by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (h₀ y)
    rw [← lie_skew y, map_neg, LinearMap.neg_apply]
  have p₁ : ∀ y, ∑ i, B (e (Sum.inl i)) ⁅e (Sum.inr i), y⁆ = 0 := fun y =>
    (Finset.sum_congr rfl fun i _ => by rw [hs, hi, hs]).trans (h₀ y)
  have p₂ : ∀ y, ∑ i, B (e (Sum.inl i)) ⁅y, e (Sum.inr i)⁆ = 0 := fun y =>
    (Finset.sum_congr rfl fun i _ => by rw [← hi]).trans (hn y)
  have p₃ : ∀ y, ∑ i, B (e (Sum.inr i)) ⁅e (Sum.inl i), y⁆ = 0 := fun y =>
    (Finset.sum_congr rfl fun i _ => hs _ _).trans (hn y)
  have p₄ : ∀ y, ∑ i, B (e (Sum.inr i)) ⁅y, e (Sum.inl i)⁆ = 0 := fun y =>
    (Finset.sum_congr rfl fun i _ => hs _ _).trans (h₀ y)
  have p₅ : ∀ y, ∑ i, B y ⁅e (Sum.inl i), e (Sum.inr i)⁆ = 0 := fun y =>
    (Finset.sum_congr rfl fun i _ => by rw [← hi]).trans (h₀ y)
  have p₆ : ∀ y, ∑ i, B y ⁅e (Sum.inr i), e (Sum.inl i)⁆ = 0 := fun y => by
    rw [← neg_eq_zero, ← Finset.sum_neg_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (p₅ y)
    rw [← lie_skew (e (Sum.inl i)), map_neg]
  intro w x q v
  have hw : ∀ r : ℝ, wedgeValue [(⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ
      (EuclideanSpace ℝ (Fin (2 + 1))) (Fin 0) r⟩ : HomForm (EuclideanSpace ℝ (Fin (2 + 1))))] v =
      if q = 0 then r else 0 := fun r => by
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · rw [wedgeValue_cons _ [] (d := 0) (N := 0) rfl rfl]
      simp [wedgeValue_nil]
    · rw [if_neg hq.ne', wedgeValue_of_degree_ne _ (by simp [degreeSum]; omega)]
  show ∑ i : ι, ∑ t : (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι), ∑ a : Fin 3, ∑ c : Fin 3,
    ∑ σ : {p : Fin 3 // p ≠ a ∧ p ≠ c} → Fin w.length, _ = 0
  simp only [Interaction.coeffAt, Interaction.splitChernSimons, constantForm, hw]
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
    (Eq.trans Finset.sum_comm (Finset.sum_eq_zero fun a _ => ?_))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
    (Eq.trans Finset.sum_comm (Finset.sum_eq_zero fun c _ => ?_))
  refine Eq.trans (Finset.sum_congr rfl fun i _ => Finset.sum_comm)
    (Eq.trans Finset.sum_comm (Finset.sum_eq_zero fun σ _ => ?_))
  show ∑ i : ι, ∑ t : (ι ⊕ ι) × (ι ⊕ ι) × (ι ⊕ ι), _ = 0
  fin_cases a <;> fin_cases c <;>
    simp [-Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, Subtype.forall,
      Fin.forall_fin_succ, List.finRange, fieldDegree]
  all_goals
    intro _
    simp [← Finset.mul_sum, p₁, p₂, p₃, p₄, p₅, p₆]

end QuantisationTheory.BVBFV
