/-
Small solutions of glued nonlinear equations on the cylinder.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluedGreen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Gluing.GluingMap

/-!
# Glueing solutions of nonlinear equations on the cylinder

The equation `v' + A v + B(t) v + a + N v = 0` with a small error `a`, a Green operator of its
linear part and a remainder with a small Lipschitz constant has one small solution over each small
solution of the homogeneous linear equation.  In particular two glued equations with Green
operators give the glued nonlinear equation a solution of the size of its error.

* `FarTopology.InstantonClosed.exists_weakGluingMap`: the solutions, continuous in parameters.
* `FarTopology.InstantonClosed.exists_gluedSolution`: the glued solution.
-/

open Set Filter Topology
open scoped RealInnerProductSpace BoundedContinuousFunction
open FarTopology.InstantonClosed.Cylinder

noncomputable section

namespace FarTopology.InstantonClosed

variable {X S H : Type*} [TopologicalSpace X] [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}

/-- The small solutions of nonlinear equations on the cylinder: over each solution `k x` of the
homogeneous linear equation lies exactly one small solution, continuous in the parameter. -/
theorem exists_weakGluingMap (B : X → ℝ → H →L[ℝ] H) (a k : X → ℝ →ᵇ H)
    (R : X → (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) (N : X → (ℝ →ᵇ H) → (ℝ →ᵇ H)) {c L ρ r : ℝ} (hc : 0 ≤ c)
    (hr : 0 ≤ r) (hL : 0 ≤ L) (hR : ∀ x (f : ℝ →ᵇ H), IsWeakPath i A (B x) f (R x f))
    (hRb : ∀ x f, ‖R x f‖ ≤ c * ‖f‖) (hk0 : ∀ x, IsWeakPath i A (B x) 0 (k x))
    (hN : ∀ x y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N x y - N x z‖ ≤ L * ‖y - z‖)
    (hsmall : 2 * (c * L) ≤ 1) (hk : ∀ x, ‖k x‖ + c * r ≤ ρ)
    (hinit : ∀ x, 2 * ‖a x + N x (k x)‖ ≤ r) (hac : Continuous a) (hkc : Continuous k)
    (hRc : ∀ f, Continuous fun x => R x f)
    (hNc : ∀ y, ‖y‖ ≤ ρ → Continuous fun x => N x y) :
    ∃ v : X → ℝ →ᵇ H, Continuous v ∧ ∀ x,
      IsWeakPath i A (B x) ⇑(-(a x + N x (v x))) (v x) ∧
        ‖v x - k x‖ ≤ 2 * c * ‖a x + N x (k x)‖ ∧
        ∀ u, ‖a x + N x u‖ ≤ r → u = k x + R x (-(a x + N x u)) → u = v x := by
  obtain ⟨w, -, hv, hw⟩ := exists_gluingMap a k R N hc hr hL hRb hN hsmall hk hinit hac hkc hRc hNc
  refine ⟨fun x => k x + R x (w x), hv, fun x => ⟨?_, ?_, fun u hu hfix => ?_⟩⟩
  · have h : w x = -(a x + N x (k x + R x (w x))) :=
      eq_neg_of_add_eq_zero_left (by rw [← (hw x).2.1]; abel)
    rw [← h]
    simpa using (hk0 x).add (hR x (w x))
  · rw [add_sub_cancel_left]
    exact (hRb x _).trans ((mul_le_mul_of_nonneg_left (hw x).1 hc).trans_eq (by ring))
  · have h := (hw x).2.2 (-(a x + N x u)) (by rwa [norm_neg])
      (by rw [← hfix]; abel)
    rw [hfix, h]

/-- **The glued solution.**  If both pieces have Green operators then, for a long overlap, small
differences and a remainder with a small Lipschitz constant, the glued nonlinear equation has a
solution bounded by its error. -/
theorem exists_gluedSolution {c : ℝ} (hc : 0 ≤ c) :
    ∃ T ε : ℝ, 0 < T ∧ 0 < ε ∧ ∀ (A A₀ A₁ : ℝ → S →ₗ[ℝ] H) (B B₀ B₁ : ℝ →ᵇ (H →L[ℝ] H))
      (R₀ R₁ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)),
      (∀ f : ℝ →ᵇ H, IsWeakPath i A₀ B₀ f (R₀ f)) → (∀ f : ℝ →ᵇ H, IsWeakPath i A₁ B₁ f (R₁ f)) →
      ‖R₀‖ ≤ c → ‖R₁‖ ≤ c → (∀ t, t ≤ T → A t = A₀ t) → (∀ t, -T ≤ t → A t = A₁ t) →
      (∀ t, t ≤ T → ‖B t - B₀ t‖ ≤ ε) →
      (∀ t, -T ≤ t → ‖B t - B₁ t‖ ≤ ε) →
      ∀ (a : ℝ →ᵇ H) (N : (ℝ →ᵇ H) → (ℝ →ᵇ H)) (L ρ : ℝ), N 0 = 0 → 0 ≤ L →
        (∀ y z, ‖y‖ ≤ ρ → ‖z‖ ≤ ρ → ‖N y - N z‖ ≤ L * ‖y - z‖) → 8 * (c * L) ≤ 1 →
        8 * (c * ‖a‖) ≤ ρ →
        ∃ v : ℝ →ᵇ H, IsWeakPath i A B ⇑(-(a + N v)) v ∧ ‖v‖ ≤ 8 * c * ‖a‖ := by
  obtain ⟨T, ε, hT, hε, h⟩ := exists_gluedGreen (i := i) hc
  refine ⟨T, ε, hT, hε, fun A A₀ A₁ B B₀ B₁ R₀ R₁ h₀ h₁ hR₀ hR₁ hA₀ hA₁
    hn₀ hn₁ a N L ρ hN0 hL hN hsmall hρ => ?_⟩
  obtain ⟨R, hR, hRb⟩ := h A A₀ A₁ B B₀ B₁ R₀ R₁ h₀ h₁ hR₀ hR₁ hA₀ hA₁ hn₀ hn₁
  obtain ⟨v, -, hv⟩ := exists_weakGluingMap (X := Unit) (fun _ => B) (fun _ => a) (fun _ => 0)
    (fun _ => R) (fun _ => N) (c := 4 * c) (r := 2 * ‖a‖) (by positivity) (by positivity) hL
    (fun _ => hR) (fun _ => hRb) (fun _ φ t => by simp [hasDerivAt_const]) (fun _ => hN)
    (by linarith) (fun _ => by simp only [norm_zero, zero_add]; linarith)
    (fun _ => by simp [hN0]) continuous_const continuous_const (fun _ => continuous_const)
    (fun _ _ => continuous_const)
  refine ⟨v (), (hv ()).1, ?_⟩
  have h2 := (hv ()).2.1
  simp only [sub_zero, hN0, add_zero] at h2
  linarith

end FarTopology.InstantonClosed

end
