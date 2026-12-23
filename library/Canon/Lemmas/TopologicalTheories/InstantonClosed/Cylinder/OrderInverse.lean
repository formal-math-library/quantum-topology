/-
Uniquely solvable moving equations in an order stay so, with one bound, when the operator moves.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Multiplier
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.Fredholm

/-!
# The inverse in an order near a datum

Where nearby equations are bounded below on data in an order `n + 1`, are onto when they have no
kernel and their solutions gain that order with one constant, they are uniquely solvable in that
order with one bound.

* `FarTopology.InstantonClosed.Cylinder.exists_orderInverse_of_lift`: the inverse in the order.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {X S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {R : H →L[ℝ] H} {l : Filter X}
  {A : X → ℝ → S →ₗ[ℝ] H} {B : X → ℝ →ᵇ (H →L[ℝ] H)}

/-- **The inverse in an order nearby.**  If nearby equations are bounded below on data in the
order `n + 1`, are onto when they have no kernel, and gain that order with one constant, they are
uniquely solvable in that order with one bound. -/
theorem exists_orderInverse_of_lift {n : ℕ} {K C : ℝ} (hC : 0 ≤ C)
    (hR : Function.Injective (R ^ (n + 1) : H →L[ℝ] H))
    (hlow : ∀ᶠ x in l, ∀ f' v : ℝ →ᵇ H,
      IsWeakPath i (A x) (B x) (fun t => (R ^ (n + 1)) (f' t)) v → ‖v‖ ≤ K * ‖f'‖)
    (honto : ∀ᶠ x in l, (∀ v : ℝ →ᵇ H, IsWeakPath i (A x) (B x) 0 v → v = 0) →
      ∀ f : ℝ →ᵇ H, ∃ v : ℝ →ᵇ H, IsWeakPath i (A x) (B x) f v)
    (hlift : ∀ᶠ x in l, ∀ f' v : ℝ →ᵇ H,
      IsWeakPath i (A x) (B x) (fun t => (R ^ (n + 1)) (f' t)) v →
        ∃ v' : ℝ →ᵇ H, (∀ t, (R ^ (n + 1)) (v' t) = v t) ∧ ‖v'‖ ≤ C * (‖f'‖ + ‖v‖)) :
    ∀ᶠ x in l,
      (∀ f' : ℝ →ᵇ H, ∃ v' : ℝ →ᵇ H, IsWeakPath i (A x) (B x)
        (fun t => (R ^ (n + 1)) (f' t)) fun t => (R ^ (n + 1)) (v' t)) ∧
      ∀ f' v' : ℝ →ᵇ H, IsWeakPath i (A x) (B x) (fun t => (R ^ (n + 1)) (f' t))
          (fun t => (R ^ (n + 1)) (v' t)) →
        ‖v'‖ ≤ C * (1 + K) * ‖f'‖ := by
  filter_upwards [hlow, honto, hlift] with x hlow honto hlift
  let Rn : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
    mulOp (BoundedContinuousFunction.const ℝ (R ^ (n + 1)))
  have hker : ∀ v : ℝ →ᵇ H, IsWeakPath i (A x) (B x) 0 v → v = 0 := fun v hv => by
    have h := hlow 0 v (by simpa [Pi.zero_def] using hv)
    rw [norm_zero, mul_zero] at h
    exact norm_le_zero_iff.1 h
  refine ⟨fun f' => ?_, fun f' v' hv' => ?_⟩
  · obtain ⟨v, hv⟩ := honto hker (Rn f')
    obtain ⟨v', hv', -⟩ := hlift f' v hv
    have hv₁ : IsWeakPath i (A x) (B x) (fun t => (R ^ (n + 1)) (f' t)) v := hv
    exact ⟨v', by simpa only [hv'] using hv₁⟩
  · obtain ⟨w, hw, hwb⟩ := hlift f' (Rn v') hv'
    obtain rfl : w = v' := BoundedContinuousFunction.ext fun t => hR (hw t)
    refine hwb.trans ((mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (hlow f' (Rn w) hv')) hC).trans_eq ?_)
    ring

end FarTopology.InstantonClosed.Cylinder

end
