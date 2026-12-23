/-
The compact Möbius band is homotopy equivalent to the circle.
-/
import Canon.Lemmas.Manifold3.MoebiusCompact

/-!
# The core circle of the Möbius band

The Möbius band `Manifold3.moebiusBandIn (Metric.closedBall 0 1)` of the solid torus `D² × S¹`
shrinks to its core `{0} × S¹` along the radii of the discs.

## Main results

* `Manifold3.isConnected_moebiusBandIn_closedBall`: the Möbius band is connected.
* `Manifold3.nonempty_homotopyEquiv_moebiusBandIn_circle`: the Möbius band is homotopy equivalent to
  the circle.
-/

open Set Metric unitInterval

namespace Manifold3

/-- The compact Möbius band is connected. -/
theorem isConnected_moebiusBandIn_closedBall :
    IsConnected (moebiusBandIn (closedBall (0 : ℂ) 1)) := by
  have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
    isConnected_iff_connectedSpace.1 (isConnected_Icc (by norm_num))
  have hball : ∀ y : Icc (-1 : ℝ) 1 × Circle, ((y.1 : ℝ) : ℂ) * y.2 ∈ closedBall (0 : ℂ) 1 := by
    intro y
    rw [mem_closedBall_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
    exact abs_le.2 y.1.2
  convert isConnected_range (f := fun y : Icc (-1 : ℝ) 1 × Circle =>
    ((⟨_, hball y⟩, y.2 ^ 2) : closedBall (0 : ℂ) 1 × Circle)) (by fun_prop)
  ext p
  rw [moebiusBandIn_eq]
  constructor
  · rintro ⟨r, u, h1, h2⟩
    have hr : |r| ≤ 1 := by
      have := mem_closedBall_zero_iff.1 p.1.2
      rwa [h1, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real] at this
    exact ⟨(⟨r, abs_le.1 hr⟩, u), Prod.ext (Subtype.ext h1.symm) h2.symm⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y.1, y.2, rfl, rfl⟩

/-- The compact Möbius band is homotopy equivalent to its core circle. -/
theorem nonempty_homotopyEquiv_moebiusBandIn_circle :
    Nonempty (ContinuousMap.HomotopyEquiv ↥(moebiusBandIn (closedBall (0 : ℂ) 1)) Circle) := by
  have hball : ∀ (s : I) (z : closedBall (0 : ℂ) 1), (s : ℂ) * z ∈ closedBall (0 : ℂ) 1 := by
    intro s z
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg s.2.1]
    exact mul_le_one₀ s.2.2 (norm_nonneg _) (mem_closedBall_zero_iff.1 z.2)
  have hmem : ∀ (s : I) (p : ↥(moebiusBandIn (closedBall (0 : ℂ) 1))),
      ((⟨_, hball s p.1.1⟩, p.1.2) : closedBall (0 : ℂ) 1 × Circle) ∈
        moebiusBandIn (closedBall (0 : ℂ) 1) := by
    intro s p
    obtain ⟨r, u, h1, h2⟩ := (moebiusBandIn_eq _).le p.2
    exact (moebiusBandIn_eq _).ge ⟨s * r, u, by simp [h1, mul_assoc], h2⟩
  let H : C(I × ↥(moebiusBandIn (closedBall (0 : ℂ) 1)), ↥(moebiusBandIn (closedBall (0 : ℂ) 1))) :=
    ⟨fun q => ⟨_, hmem q.1 q.2⟩, by fun_prop⟩
  have hz : ∀ w : Circle, ((⟨0, by simp⟩, w) : closedBall (0 : ℂ) 1 × Circle) ∈
      moebiusBandIn (closedBall (0 : ℂ) 1) := fun w => by
    obtain ⟨u, hu⟩ := exists_circle_sq_eq w
    exact (moebiusBandIn_eq _).ge ⟨0, u, by simp, hu.symm⟩
  refine ⟨⟨⟨fun p => p.1.2, by fun_prop⟩, ⟨fun w => ⟨_, hz w⟩, by fun_prop⟩, ⟨⟨H, ?_, ?_⟩⟩,
    ContinuousMap.Homotopic.refl _⟩⟩
  · intro p
    exact Subtype.ext (Prod.ext (Subtype.ext (by simp [H])) rfl)
  · intro p
    exact Subtype.ext (Prod.ext (Subtype.ext (by simp [H])) rfl)

end Manifold3
