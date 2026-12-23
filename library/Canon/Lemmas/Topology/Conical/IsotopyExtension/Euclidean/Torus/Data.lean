/-
The data of the torus trick along a Euclidean factor.
-/
import Canon.Lemmas.Topology.Conical.IsotopyExtension.Euclidean.Fill.Shell

/-!
# Data of the torus trick

A torus chart is a periodic local diffeomorphism of the coordinates away from a cocompact
separated subgroup, with bounded image, which is the identity on a ball away from the subgroup.
A ball compression is an open embedding of all coordinates into a ball, the identity on a smaller
ball, which contracts pairs at bounded distance far away.

## Main definitions

* `Topology.IsTorusChart`, `Topology.IsBallCompression`.
-/

open Set Filter Metric

noncomputable section

namespace Topology

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The map `q` is a local diffeomorphism away from the subgroup `Γ`, periodic, with values within
`R` of `a` there, and the identity on the ball of radius `ρ` about `a`, which misses `Γ`. -/
structure IsTorusChart (q : V → V) (Γ : AddSubgroup V) (a : V) (ρ R : ℝ) : Prop where
  /-- The ball is not degenerate. -/
  pos : 0 < ρ
  /-- The subgroup is separated. -/
  separated : ∃ p > (0 : ℝ), ∀ γ ∈ Γ, γ ≠ 0 → p ≤ ‖γ‖
  /-- The subgroup is cocompact. -/
  cocompact : ∃ p₁ : ℝ, ∀ v : V, ∃ γ ∈ Γ, ‖v - γ‖ ≤ p₁
  /-- The map is smooth away from the subgroup. -/
  contDiffOn : ContDiffOn ℝ (⊤ : ℕ∞) q (punctured Γ 0)
  /-- Its derivative is invertible there. -/
  bijective_fderiv : ∀ v ∈ punctured Γ 0, Function.Bijective (fderiv ℝ q v)
  /-- It is periodic. -/
  periodic : ∀ γ ∈ Γ, ∀ v, q (v + γ) = q v
  /-- Its values are bounded. -/
  dist_le : ∀ v ∈ punctured Γ 0, dist (q v) a ≤ R
  /-- It is the identity near `a`. -/
  eq_self : ∀ v ∈ ball a ρ, q v = v
  /-- The ball misses the subgroup. -/
  ball_subset : ball a ρ ⊆ punctured Γ 0

/-- The map `ψ` is a smooth open embedding into the ball of radius `R` about `a`, the identity on
the ball of radius `r`, uniformly continuous, and contracting pairs at bounded distance far from
the origin. -/
structure IsBallCompression (ψ : V → V) (a : V) (r R : ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ (⊤ : ℕ∞) ψ
  /-- It is injective. -/
  injective : Function.Injective ψ
  /-- Its image is open. -/
  isOpen_range : IsOpen (range ψ)
  /-- Its inverse is smooth. -/
  contDiffOn_invFun : ContDiffOn ℝ (⊤ : ℕ∞) (Function.invFun ψ) (range ψ)
  /-- Its image lies in the ball. -/
  range_subset : range ψ ⊆ ball a R
  /-- It is the identity on the smaller ball. -/
  eqOn : EqOn ψ id (ball a r)
  /-- It is uniformly continuous. -/
  uniformContinuous : UniformContinuous ψ
  /-- It contracts far away. -/
  contracts : ∀ L, ∀ η > (0 : ℝ), ∃ M, ∀ v w, M ≤ ‖v‖ → dist v w ≤ L → dist (ψ v) (ψ w) < η

end Topology
