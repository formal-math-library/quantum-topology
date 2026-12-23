import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Step.Basic
import Canon.Other.Proofs.Manifold.EulerCharacteristic
import Mathlib.Topology.Separation.Lemmas

/-!
# Step sheets

A step sheet is a representative, with every component meeting the edge and without trivial
boundary circle, which no representative with one more copy of `R₊` beats by more than the Euler
characteristic of `R₊`. A sheet swapped for one that is equal on the edge, has the same class and
no smaller Euler characteristic is again a step sheet.

## Main definitions

* `Canon.Sutured.Piece.IsStepSheet`

## Main results

* `Canon.Sutured.Piece.IsStepSheet.swap`
* `Canon.Sutured.Piece.IsShifted.hasLift_iff`
-/

noncomputable section

open Set Metric Function
open scoped Manifold ContDiff Real

namespace Canon.Sutured.Piece

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- A sheet that no representative with one more copy of `R₊` beats by more than `χ R₊`, every
component meeting the edge and no boundary circle trivial. -/
def IsStepSheet (P : Piece N) (φ : N → ℂ) : Prop :=
  P.MeetsEdge φ ∧ ¬ P.HasTrivialCircle (P.rim φ) ∧ ∃ φ₀ δ o k, P.IsStraight φ₀ δ ∧
    P.IsSideChoice δ o ∧ P.IsRepresentative φ₀ δ o k φ ∧
      ∀ φ', P.IsRepresentative φ₀ δ o (k + 1) φ' →
      eulerCharacteristic ↥(P.sheet φ') ≤
        eulerCharacteristic P.rPlus + eulerCharacteristic ↥(P.sheet φ)

variable {P : Piece N} {φ₀ φ φ' : N → ℂ} {δ : ℝ} {o : N → ℝ} {k : ℕ}

/-- A sheet equal to a shifted one on a connected edge and of the same class is shifted alike. -/
theorem IsShifted.of_eqOn_edge (hE : IsPreconnected P.edge) (hφs : P.IsSheet φ)
    (h : P.IsShifted φ₀ δ o k φ) (hedge : EqOn φ' φ P.edge) {θ : N → ℝ}
    (hθ : ContinuousOn θ P.side) (hφ' : ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ)) :
    P.IsShifted φ₀ δ o k φ' := by
  have hone : ∀ x ∈ P.edge, ∃ n : ℤ, θ x = n * (2 * π) := fun x hx => by
    refine Circle.exp_eq_one.1 (Subtype.ext ?_)
    refine mul_left_cancel₀ (norm_ne_zero_iff.1 (?_ : ‖φ x‖ ≠ 0)) ?_
    · rw [hφs.norm_eq_one x (edge_subset_side hx)]
      exact one_ne_zero
    · rw [← hφ' x (edge_subset_side hx), hedge hx, Circle.coe_one, mul_one]
  obtain ⟨n, hn⟩ : ∃ n : ℤ, ∀ x ∈ P.edge, θ x = n * (2 * π) := by
    rcases P.edge.eq_empty_or_nonempty with he | ⟨z, hz⟩
    · exact ⟨0, fun x hx => absurd hx (he ▸ notMem_empty x)⟩
    · obtain ⟨n, hn⟩ := hone z hz
      refine ⟨n, fun x hx => ?_⟩
      rw [← hn]
      by_contra hne
      obtain ⟨m, hm⟩ := hone x hx
      have hcount : (θ '' P.edge).Countable :=
        (Set.countable_range fun i : ℤ => (i : ℝ) * (2 * π)).mono <| by
          rintro _ ⟨y, hy, rfl⟩
          obtain ⟨i, hi⟩ := hone y hy
          exact ⟨i, hi.symm⟩
      have hsub : (θ '' P.edge).Subsingleton :=
        hcount.isTotallyDisconnected _ subset_rfl (hE.image θ (hθ.mono edge_subset_side))
      exact hne (hsub (mem_image_of_mem θ hx) (mem_image_of_mem θ hz))
  obtain ⟨a, b, u, ha, hb, hu, hφ, hua⟩ := h
  refine ⟨a, b, fun x => u x + (θ x / (2 * π) - n), ha, hb,
    hu.add ((hθ.div_const _).sub continuousOn_const),
    fun x hx => ?_, fun x hx => ?_⟩
  · rw [hφ' x hx, hφ x hx, mul_assoc, ← Circle.coe_mul, ← Circle.exp_add]
    congr 2
    refine Circle.exp_eq_exp.2 ⟨n, ?_⟩
    field_simp
    ring
  · simp only [hn x hx, hua x hx, mul_div_cancel_right₀ _ (mul_ne_zero two_ne_zero Real.pi_ne_zero),
      sub_self, add_zero]

/-- A swap in the interior keeps step sheets. -/
theorem IsStepSheet.swap (hE : IsPreconnected P.edge) (h : P.IsStepSheet φ)
    (hφ' : P.IsSheet φ') (hm : P.MeetsEdge φ') (hedge : EqOn φ' φ P.edge)
    (hclass : ∃ θ : N → ℝ, ContinuousOn θ P.side ∧
      ∀ x ∈ P.side, φ' x = φ x * (Circle.exp (θ x) : ℂ))
    (hfree : SphereFree (P.sheet φ'))
    (hle : eulerCharacteristic ↥(P.sheet φ) ≤ eulerCharacteristic ↥(P.sheet φ')) :
    P.IsStepSheet φ' := by
  obtain ⟨-, ht, φ₀, δ, o, k, hs, ho, hφ, hnext⟩ := h
  obtain ⟨θ, hθ, hθ'⟩ := hclass
  have hrim : P.rim φ' = P.rim φ := Set.ext fun x =>
    and_congr_right fun hx => by rw [hedge hx]
  refine ⟨hm, hrim ▸ ht, φ₀, δ, o, k, hs, ho, ⟨hφ', ?_, hfree⟩,
    fun ψ hψ => (hnext ψ hψ).trans (by linarith)⟩
  exact hφ.isShifted.of_eqOn_edge hE hφ.isSheet hedge hθ hθ'

/-- Shifting does not change whether the class is zero. -/
theorem IsShifted.hasLift_iff (h : P.IsShifted φ₀ δ o k φ) :
    (∃ θ : N → ℝ, ContinuousOn θ P.side ∧ ∀ x ∈ P.side, (Circle.exp (θ x) : ℂ) = φ x) ↔
      ∃ θ : N → ℝ, ContinuousOn θ P.side ∧ ∀ x ∈ P.side, (Circle.exp (θ x) : ℂ) = φ₀ x := by
  obtain ⟨a, b, u, -, -, hu, hφ, -⟩ := h
  constructor
  · rintro ⟨θ, hθ, he⟩
    refine ⟨fun x => θ x - 2 * π * u x, hθ.sub (continuousOn_const.mul hu), fun x hx => ?_⟩
    rw [Circle.exp_sub, Circle.coe_div, he x hx, hφ x hx,
      mul_div_cancel_right₀ _ (Circle.coe_ne_zero _)]
  · rintro ⟨θ, hθ, he⟩
    refine ⟨fun x => θ x + 2 * π * u x, hθ.add (continuousOn_const.mul hu), fun x hx => ?_⟩
    rw [Circle.exp_add, Circle.coe_mul, he x hx, hφ x hx]

end Canon.Sutured.Piece

end
