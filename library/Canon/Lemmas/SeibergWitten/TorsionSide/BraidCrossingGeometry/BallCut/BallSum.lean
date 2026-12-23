/-
A manifold in which two balls on the components of a link are joined.
-/
import Canon.Knot.Complement
import Canon.Knot.Tube
import Canon.Lemmas.Knot.CoreGeneralPosition
import Canon.Lemmas.Manifold.Orientation.PreservesAt

/-!
# Sums at two balls of a link

At two points of a link round balls in the coordinates of a tube are removed and shells about
them are identified by the inversion which reverses the core: the result is a manifold in which
the link becomes a band sum of itself.  A map is recorded as such a sum together with the link it
gives, so that the exterior and the band can be cut out of it.

## Main definitions

* `SeibergWitten.TorsionSide.BallCut.ballChart`: the coordinates of a ball on a component.
* `SeibergWitten.TorsionSide.BallCut.BallSum`: a map which is such a sum.

## Main results

* `SeibergWitten.TorsionSide.BallCut.BallSum.isOpen_outside`,
  `SeibergWitten.TorsionSide.BallCut.BallSum.compl_outside_subset`: the exterior of the balls is
  open, and they lie in the open solid tori.
-/

open scoped Manifold ContDiff
open Set Knot

noncomputable section

namespace SeibergWitten.TorsionSide.BallCut

/-- The square of the Euclidean size. -/
def sizeSq (X : ℝ × ℂ) : ℝ :=
  X.1 ^ 2 + ‖X.2‖ ^ 2

/-- Inversion in the unit sphere followed by the reflection of the axis. -/
def invertBall (X : ℝ × ℂ) : ℝ × ℂ :=
  (sizeSq X)⁻¹ • (-X.1, X.2)

/-- The square of the size is homogeneous of degree two. -/
theorem sizeSq_smul (d : ℝ) (X : ℝ × ℂ) : sizeSq (d • X) = d ^ 2 * sizeSq X := by
  simp only [sizeSq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    mul_pow, sq_abs]
  ring

theorem continuous_sizeSq : Continuous sizeSq :=
  (continuous_fst.pow 2).add (continuous_snd.norm.pow 2)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {n : ℕ}
  {L₀ : Link (𝓡 3) M n}

/-- The coordinates of size `δ` about the point `T i (t, 0)`. -/
def ballChart (T : Tube L₀) (i : Fin n) (t δ : ℝ) (X : ℝ × ℂ) : M :=
  T i (t + δ * X.1, δ • X.2)

variable [IsManifold (𝓡 3) ∞ M] {Y : Type} [TopologicalSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] {m : ℕ}

/-- A map of `M` to `Y` that makes `Y` the sum of `M` with itself at two balls about points of
`L₀`, the exterior of the two balls meeting `L'` in the image of `L₀` alone. -/
structure BallSum (T : Tube L₀) (o : Manifold.Orientation (𝓡 3) M) (L' : Link (𝓡 3) Y m)
    (oY : Manifold.Orientation (𝓡 3) Y) where
  /-- The components of the two points. -/
  comp : Fin 2 → Fin n
  /-- Their parameters. -/
  base : Fin 2 → ℝ
  /-- The size. -/
  size : ℝ
  size_pos : 0 < size
  size_le : size ≤ 1 / 4
  /-- Two points of one component are apart. -/
  apart : comp 0 = comp 1 → ∀ k : ℤ, 1 < |base 1 - base 0 + k * (2 * Real.pi)|
  /-- The map. -/
  toFun : M → Y
  /-- It is smooth off the balls of half the size, as is its inverse. -/
  isLocalDiffeomorphAt : ∀ x ∉ ⋃ k, ballChart T (comp k) (base k) size '' {X | sizeSq X ≤ 1 / 4},
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ toFun x
  /-- It preserves orientation there. -/
  preservesAt : ∀ x ∉ ⋃ k, ballChart T (comp k) (base k) size '' {X | sizeSq X ≤ 1 / 4},
    o.PreservesAt oY toFun x
  /-- The shells are identified by the inversion. -/
  apply_invert : ∀ X, 1 / 4 < sizeSq X → sizeSq X < 4 →
    toFun (ballChart T (comp 0) (base 0) size X) =
      toFun (ballChart T (comp 1) (base 1) size (invertBall X))
  /-- Off the closed first and the open second ball it is injective. -/
  injOn : InjOn toFun (ballChart T (comp 0) (base 0) size '' {X | sizeSq X ≤ 1} ∪
    ballChart T (comp 1) (base 1) size '' {X | sizeSq X < 1})ᶜ
  /-- It covers. -/
  surjOn : SurjOn toFun (ballChart T (comp 0) (base 0) size '' {X | sizeSq X ≤ 1} ∪
    ballChart T (comp 1) (base 1) size '' {X | sizeSq X < 1})ᶜ univ
  /-- Off the balls of half the size exactly `L₀` goes to `L'`. -/
  mem_carrier_iff : ∀ x ∉ ⋃ k, ballChart T (comp k) (base k) size '' {X | sizeSq X ≤ 1 / 4},
    (toFun x ∈ L'.carrier ↔ x ∈ L₀.carrier)

namespace BallSum

variable {T : Tube L₀} {o : Manifold.Orientation (𝓡 3) M} {L' : Link (𝓡 3) Y m}
  {oY : Manifold.Orientation (𝓡 3) Y} (S : BallSum T o L' oY)

/-- The complement of the two closed unit balls. -/
def outside : Set M :=
  (⋃ k, ballChart T (S.comp k) (S.base k) S.size '' {X | sizeSq X ≤ 1})ᶜ

theorem isOpen_outside [T2Space M] : IsOpen S.outside := by
  refine (isClosed_iUnion_of_finite fun k =>
    (IsCompact.image ?_ ?_).isClosed).isOpen_compl
  · refine Metric.isCompact_of_isClosed_isBounded
      (isClosed_le continuous_sizeSq continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : ℝ × ℂ)) (r := 1)).subset fun X hX => ?_
    have h : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 1 := hX
    rw [mem_closedBall_zero_iff, Prod.norm_def, Real.norm_eq_abs]
    refine max_le (abs_le_one_iff_mul_self_le_one.2 ?_) ?_ <;>
      nlinarith [norm_nonneg X.2, sq_nonneg X.1, sq_nonneg ‖X.2‖]
  · exact (T.contMDiff_self _).continuous.comp
      (((continuous_const.add (continuous_const.mul continuous_fst))).prodMk
        (continuous_snd.const_smul S.size))

/-- The balls lie in the open solid tori of their components. -/
theorem compl_outside_subset :
    S.outsideᶜ ⊆ ⋃ k, T (S.comp k) '' {p | ‖p.2‖ < 1} := by
  rw [outside, compl_compl]
  refine iUnion_mono fun k => ?_
  rintro _ ⟨X, hX, rfl⟩
  refine ⟨_, ?_, rfl⟩
  have h : X.1 ^ 2 + ‖X.2‖ ^ 2 ≤ 1 := hX
  show ‖S.size • X.2‖ < 1
  rw [norm_smul, Real.norm_of_nonneg S.size_pos.le]
  nlinarith [S.size_le, S.size_pos, norm_nonneg X.2, sq_nonneg X.1]

end BallSum

end SeibergWitten.TorsionSide.BallCut

end
