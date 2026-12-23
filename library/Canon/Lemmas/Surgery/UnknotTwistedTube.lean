/-
Surgery on the unknot of the 3-sphere, with the coefficient measured in a twisted tube.
-/
import Canon.Lemmas.Manifold3.DehnSurgery
import Canon.Lemmas.Surgery.UnknotSolidTorus
import Canon.Lemmas.Surgery.SolidTorusLensSpace
import Canon.Lemmas.Surgery.UnknotSurgery

/-!
# Surgery on the unknot along a twisted tube

The `k` times twisted tube `Knot.SphereTube.tube k` of the great circle of `S³` has the same
exterior and boundary torus as the standard tube, the same meridian `μ`, and the parallel
`λ + k μ`, where `λ` is the parallel of the standard tube. So the slope `p μ + q (λ + k μ)` of
coefficient `p/q` in the twisted tube is the slope of coefficient `(p + k q)/q` in the standard
tube: the surgery coefficient depends on the tube in which it is measured.

* `Surgery.Unknot.isDehnSurgery_tube_iff_isDehnFilling`: the surgeries with coefficient `p/q` in
  the `k` times twisted tube are the Dehn fillings of the solid torus along the curve
  `u ↦ (uᵠ, u^(p + k q))`.
* `Surgery.Unknot.isDehnSurgery_tube_iff`: they are the surgeries with coefficient `(p + k q)/q`
  in the standard tube.
* `Surgery.Unknot.isDehnSurgery_tube_sphere_iff`: the 3-sphere is obtained exactly when
  `p + k q = ± 1`.
* `Surgery.Unknot.nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube`: the fundamental
  group of the result is cyclic of order `|p + k q|`.
* `Surgery.Unknot.isDehnSurgery_tube_circle_prod_sphere_iff`: the space `S¹ × S²` is obtained
  exactly when `p + k q = 0` and `q = ± 1`.
-/

open Metric

namespace Surgery.Unknot

variable {W : Type*} [TopologicalSpace W]

/-- The spaces obtained from the 3-sphere by Dehn surgery on the great circle with coefficient
`p/q`, measured in the `k` times twisted tube, are the Dehn fillings of the solid torus `D² × S¹`
along the curve `u ↦ (uᵠ, u^(p + k q))` of its boundary torus. -/
theorem isDehnSurgery_tube_iff_isDehnFilling (k p q : ℤ) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) W ↔
      Manifold3.IsDehnFilling (closedBall (0 : ℂ) 1 × Circle)
        (fun _ : Fin 1 => {x | ‖(x.1 : ℂ)‖ = 1})
        (fun _ u => (⟨((u ^ q : Circle) : ℂ),
          mem_closedBall_zero_iff.2 (u ^ q).norm_coe.le⟩, u ^ (p + k * q))) W := by
  rw [Manifold3.isDehnSurgery_iff]
  exact isDehnFilling_exterior_tube_iff k p q _ (fun _ _ => rfl) W

/-- Change of tube. The surgery on the great circle with coefficient `p/q`, measured in the `k`
times twisted tube, is the surgery with coefficient `(p + k q)/q`, measured in the standard
tube. -/
theorem isDehnSurgery_tube_iff (k p q : ℤ) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) W ↔
      Manifold3.IsDehnSurgery (Knot.SphereTube.tube 0) (fun _ => p + k * q) (fun _ => q) W := by
  rw [isDehnSurgery_tube_iff_isDehnFilling, isDehnSurgery_tube_iff_isDehnFilling 0, zero_mul,
    add_zero]

/-- The surgery on the great circle with coefficient `p/q`, measured in the `k` times twisted
tube, gives the 3-sphere exactly when `p + k q = ± 1`. -/
theorem isDehnSurgery_tube_sphere_iff (k p q : ℤ) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q)
      (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) ↔ p + k * q = 1 ∨ p + k * q = -1 := by
  rw [isDehnSurgery_tube_iff_isDehnFilling, isDehnFilling_solidTorus_sphere_iff]

/-- The fundamental group of a space obtained from the 3-sphere by the surgery on the great
circle with coefficient `p/q`, measured in the `k` times twisted tube, is cyclic of order
`|p + k q|`, infinite cyclic for `p + k q = 0`, at every base point. -/
theorem nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube {k p q : ℤ}
    (h : Manifold3.IsDehnSurgery (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q) W) (x : W) :
    Nonempty (FundamentalGroup W x ≃* Multiplicative (ZMod (p + k * q).natAbs)) :=
  (pathConnectedSpace_and_nonempty_fundamentalGroup_mulEquiv_of_isDehnFilling
    ((isDehnSurgery_tube_iff_isDehnFilling k p q).1 h)).2 x

/-- The surgery on the great circle with coefficient `p/q`, measured in the `k` times twisted
tube, gives `S¹ × S²` exactly when `p + k q = 0` and `q = ± 1`: the slope is then the parallel of
the standard tube. -/
theorem isDehnSurgery_tube_circle_prod_sphere_iff (k p q : ℤ) :
    Manifold3.IsDehnSurgery (Knot.SphereTube.tube k) (fun _ => p) (fun _ => q)
      (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ↔ p + k * q = 0 ∧ (q = 1 ∨ q = -1) := by
  constructor
  · intro h
    have hx : EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈
        sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by simp
    obtain ⟨x⟩ : Nonempty (Circle × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) := ⟨(1, ⟨_, hx⟩)⟩
    obtain ⟨e⟩ := nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube h x
    obtain ⟨e₀⟩ := nonempty_fundamentalGroup_mulEquiv_of_isDehnSurgery_tube
      (k := 0) isDehnSurgery_tube_zero x
    have h0 : (p + k * q).natAbs = 0 := by
      have hcard := Nat.card_congr (e.symm.trans e₀).toEquiv
      rw [Nat.card_congr (Multiplicative.toAdd (α := ZMod (p + k * q).natAbs)), Nat.card_zmod,
        Nat.card_congr (Multiplicative.toAdd (α := ZMod ((0 : ℤ) + 0 * 1).natAbs)),
        Nat.card_zmod] at hcard
      simpa using hcard
    have h0' : p + k * q = 0 := Int.natAbs_eq_zero.1 h0
    refine ⟨h0', ?_⟩
    have hc := ((isDehnSurgery_tube_iff k p q).1 h).isCoprime 0
    rw [h0'] at hc
    exact Int.isUnit_iff.1 (isCoprime_zero_left.1 hc)
  · rintro ⟨h0, rfl | rfl⟩
    · rw [isDehnSurgery_tube_iff, h0]
      exact isDehnSurgery_tube_zero
    · rw [isDehnSurgery_tube_iff, h0]
      exact isDehnSurgery_tube_zero.of_neg fun _ => Or.inr ⟨by simp, rfl⟩

end Surgery.Unknot
