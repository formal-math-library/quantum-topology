/-
A solution with a bijective linearisation persists when the equation moves with its principal part.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.CorrectedFamily

/-!
# Persistence of a solution

Let equations `v' + A_x v + B_x v + N_x v + a_x = 0` tend to one which `0` solves.  Their operators
of first order need not be close in the norm of the space: if they are uniquely solvable with one
bound, the terms of second order have one small Lipschitz constant and the defects tend to zero,
then each nearby equation has exactly one small solution, and it is of the size of the defect.

* `FarTopology.InstantonClosed.eventually_exists_persistentSolution`: the small solution.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {X S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {l : Filter X}

/-- **The small solution of the nearby equations.** -/
theorem eventually_exists_persistentSolution {A : X → ℝ → S →ₗ[ℝ] H}
    {B : X → ℝ →ᵇ (H →L[ℝ] H)} {a : X → ℝ →ᵇ H} {N : X → (ℝ →ᵇ H) → ℝ →ᵇ H} {c L ρ : ℝ}
    (hc : 0 ≤ c)
    (hinv : ∀ᶠ x in l, (∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i (A x) (B x) f v) ∧
      ∀ f v : ℝ →ᵇ H, IsWeakPath i (A x) (B x) f v → ‖v‖ ≤ c * ‖f‖)
    (hN0 : ∀ᶠ x in l, N x 0 = 0)
    (hN : ∀ᶠ x in l, ∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N x y - N x z‖ ≤ L * ‖y - z‖)
    (hsmall : 2 * (c * L) ≤ 1) (hρ : 0 < ρ) (ha : Tendsto a l (𝓝 0)) :
    ∀ᶠ x in l, ∃ v : ℝ →ᵇ H, IsWeakPath i (A x) (B x) ⇑(-(a x + N x v)) v ∧
      ‖v‖ ≤ 2 * c * ‖a x‖ ∧
      ∀ u : ℝ →ᵇ H, ‖u‖ ≤ ρ → IsWeakPath i (A x) (B x) ⇑(-(a x + N x u)) u → u = v := by
  have hsize : ∀ᶠ x in l, 2 * c * ‖a x‖ ≤ ρ := by
    have h : Tendsto (fun x => 2 * c * ‖a x‖) l (𝓝 0) := by
      simpa using ha.norm.const_mul (2 * c)
    exact (h.eventually (Iio_mem_nhds hρ)).mono fun x hx => le_of_lt hx
  filter_upwards [hinv, hN0, hN, hsize] with x ⟨hex, hlow⟩ hN0 hN hax
  obtain ⟨v, hv⟩ := exists_correctedFamily (A := A x) (s := (univ : Set Unit))
    (Y := Fin 0 → ℝ) (fun _ => B x) (fun _ => 0) (fun _ => a x) (fun _ => N x) hc
    (fun _ _ f u hu => (hlow f u hu).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) hc))
    (fun _ _ f => (hex f).imp fun u hu => ⟨hu, rfl⟩) (fun _ _ => hN0) (fun _ _ => hN) hsmall
    fun _ _ => hax
  obtain ⟨hw, -, hb, huniq, -⟩ := hv () trivial
  exact ⟨v (), hw, hb, fun u hu hu' => huniq u hu hu' rfl⟩

end FarTopology.InstantonClosed

end
