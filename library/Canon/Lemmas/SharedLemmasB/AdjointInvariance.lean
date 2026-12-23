import Canon.Lemmas.Checks.AdjointInvariantForm
import Canon.Lemmas.LieSuper.SmallExamples

/-!
# Invariance under a Lie group and under its Lie algebra

A bilinear form on the Lie algebra of a Lie group can be invariant under the adjoint action of the
group, `Gauge.IsInvariantUnderAdjointAction`, or invariant for the bracket, as a form on a Lie
superalgebra without odd part, `LieSuperalgebraB.IsInvariantForm`. The first implies the second,
and they agree when the group is connected.

## Main results

* `SharedLemmasB.AdjointInvariance.exists_bracket_eq`: the Lie algebra of a Lie group, as a Lie
  superalgebra without odd part.
* `SharedLemmasB.AdjointInvariance.isInvariantForm`: invariance under the group implies invariance
  for the bracket.
* `SharedLemmasB.AdjointInvariance.isInvariantUnderAdjointAction_iff`: for a connected group the two
  agree.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.AdjointInvariance

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

variable (I G) in
/-- The Lie algebra of a Lie group is a Lie superalgebra without odd part. -/
theorem exists_bracket_eq : ∃ g : LieSuperalgebraB ℝ E, g.part 0 = ⊤ ∧
    ∀ x y : GroupLieAlgebra I G, g.bracket x y = (⁅x, y⁆ : GroupLieAlgebra I G) := by
  have := FiniteDimensional.complete ℝ E
  let b : GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G →ₗ[ℝ] GroupLieAlgebra I G :=
    LinearMap.mk₂ ℝ (fun x y => ⁅x, y⁆) add_lie smul_lie lie_add fun c x y => lie_smul c x y
  exact ⟨LieSuperalgebraB.Witness.ofBracket (R := ℝ) (L := GroupLieAlgebra I G) b
    (fun x y => (lie_skew x y).symm)
    fun x y z => (add_right_comm _ _ _).trans (lie_jacobi x y z),
    LieSuperalgebraB.Witness.evenPart_zero, fun _ _ => rfl⟩

variable {B : LinearMap.BilinForm ℝ E} {g : LieSuperalgebraB ℝ E}

/-- A bilinear form on the Lie algebra is invariant for the bracket exactly when
`B [z, x] y + B x [z, y] = 0` for all `x`, `y`, `z`. -/
theorem isInvariantForm_iff
    (hg : ∀ x y : GroupLieAlgebra I G, g.bracket x y = (⁅x, y⁆ : GroupLieAlgebra I G)) :
    g.IsInvariantForm B ↔ ∀ x y z : GroupLieAlgebra I G,
      B (⁅z, x⁆ : GroupLieAlgebra I G) y + B x (⁅z, y⁆ : GroupLieAlgebra I G) = 0 := by
  have key (x z y : GroupLieAlgebra I G) :
      B (g.bracket x z) y = -B (⁅z, x⁆ : GroupLieAlgebra I G) y := by
    have h : g.bracket x z = -@id E (⁅z, x⁆ : GroupLieAlgebra I G) :=
      (hg x z).trans (lie_skew x z).symm
    rw [h, map_neg]
    rfl
  refine ⟨fun h x y z => ?_, fun h (x : GroupLieAlgebra I G) (z : GroupLieAlgebra I G)
    (y : GroupLieAlgebra I G) => ?_⟩
  · have h1 := (key x z y).symm.trans (h x z y)
    rw [hg z y] at h1
    rw [← h1, add_neg_cancel]
  · rw [key, hg z y]
    exact neg_eq_of_add_eq_zero_right (h x y z)

/-- A bilinear form on the Lie algebra of a Lie group that is invariant under the adjoint action of
the group is invariant for the bracket. -/
theorem isInvariantForm
    (hg : ∀ x y : GroupLieAlgebra I G, g.bracket x y = (⁅x, y⁆ : GroupLieAlgebra I G))
    (hB : Gauge.IsInvariantUnderAdjointAction I G B) : g.IsInvariantForm B :=
  (isInvariantForm_iff hg).2 fun x y z => Checks.form_lie_add_eq_zero hB z x y

/-- On a connected Lie group a bilinear form on the Lie algebra is invariant under the adjoint
action of the group exactly when it is invariant for the bracket. -/
theorem isInvariantUnderAdjointAction_iff [PreconnectedSpace G]
    (hg : ∀ x y : GroupLieAlgebra I G, g.bracket x y = (⁅x, y⁆ : GroupLieAlgebra I G)) :
    Gauge.IsInvariantUnderAdjointAction I G B ↔ g.IsInvariantForm B :=
  ⟨isInvariantForm hg, fun h => Checks.isInvariantUnderAdjointAction_iff.2 fun z x y =>
    (isInvariantForm_iff hg).1 h x y z⟩

end SharedLemmasB.AdjointInvariance
