import Canon.Lemmas.SharedLemmasB.AdjointInvariance
import Canon.Lemmas.Gauge.ChernWeilClosed

/-!
# Invariant forms of Lie groups and of Lie superalgebras

`LieGroup.InvariantQuadraticForm I G` consists of the symmetric bilinear forms on the Lie algebra of
a Lie group that the adjoint action of the group preserves. `LieSuperalgebraB.IsInvariantForm` is
the condition `B [x, y] z = B x [y, z]` on a bilinear form of a Lie superalgebra, here of a Lie
algebra. For a connected group they agree, because a function on the group whose derivative vanishes
is constant.

## Main results

* `isInvariantForm_iff`: the two kinds of invariant forms agree for a connected Lie group.
* `exists_tr_eq_iff`: the bilinear forms of the first kind, for every Lie group.
* `tr_lie`: for every Lie group the forms of the first kind are invariant under brackets.
-/

open LieGroup
open scoped Manifold ContDiff

namespace SharedLemmasB.InvariantForms

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {G : Type*} [TopologicalSpace G]
  [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

/-- Forms that the adjoint action preserves are invariant under brackets. -/
theorem tr_lie (P : InvariantQuadraticForm I G) (x y z : GroupLieAlgebra I G) :
    P.tr ⁅y, x⁆ z + P.tr x ⁅y, z⁆ = 0 := by
  have h := invariantForms.sum_lie_eq_zero P y ![x, z]
  rw [Fin.sum_univ_two] at h
  have h0 : Function.update ![x, z] 0 ⁅y, x⁆ = ![⁅y, x⁆, z] := by ext i; fin_cases i <;> rfl
  have h1 : Function.update ![x, z] 1 ⁅y, z⁆ = ![x, ⁅y, z⁆] := by ext i; fin_cases i <;> rfl
  have h2 : P.1 (Function.update ![x, z] 0 ⁅y, x⁆) + P.1 (Function.update ![x, z] 1 ⁅y, z⁆) = 0 := h
  rwa [h0, h1] at h2

omit [FiniteDimensional ℝ E] in
/-- A bilinear form carries an invariant quadratic form exactly when it is symmetric and invariant
under the adjoint action. -/
theorem exists_tr_eq_iff (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G)) :
    (∃ P : InvariantQuadraticForm I G, ∀ x y, P.tr x y = B x y) ↔
      (∀ x y, B x y = B y x) ∧ Gauge.IsInvariantUnderAdjointAction I G B := by
  refine ⟨fun ⟨P, hP⟩ => ⟨fun x y => ?_, fun a x y => ?_⟩, fun ⟨hs, hB⟩ => ?_⟩
  · refine (hP x y).symm.trans ((P.2.1 (Equiv.swap 0 1) ![x, y]).symm.trans
      ((congrArg P.1 ?_).trans (hP y x)))
    ext i; fin_cases i <;> rfl
  · refine (hP _ _).symm.trans ((congrArg P.1 ?_).trans ((P.2.2 a ![x, y]).trans (hP x y)))
    ext i; fin_cases i <;> rfl
  · let P : MultilinearMap ℝ (fun _ : Fin 2 => GroupLieAlgebra I G) ℝ :=
      (B.compMultilinearMap (MultilinearMap.ofSubsingleton ℝ (GroupLieAlgebra I G)
        (GroupLieAlgebra I G) (0 : Fin 1) LinearMap.id)).uncurryRight
    refine ⟨⟨P, fun σ v => ?_, fun g v => hB g (v 0) (v 1)⟩, fun x y => rfl⟩
    obtain rfl | rfl : σ = 1 ∨ σ = Equiv.swap 0 1 := by revert σ; decide
    · rfl
    · exact hs (v 1) (v 0)

/-- **Invariant forms of a connected Lie group.** A symmetric bilinear form on the Lie algebra is an
invariant quadratic form of the group exactly when it is an invariant form of the Lie algebra, read
as a Lie superalgebra. -/
theorem isInvariantForm_iff [ConnectedSpace G] (L : LieSuperalgebraB ℝ (GroupLieAlgebra I G))
    (hL : ∀ x y, L.bracket x y = ⁅x, y⁆) (B : LinearMap.BilinForm ℝ (GroupLieAlgebra I G))
    (hs : ∀ x y, B x y = B y x) :
    L.IsInvariantForm B ↔ ∃ P : InvariantQuadraticForm I G, ∀ x y, P.tr x y = B x y := by
  rw [exists_tr_eq_iff, and_iff_right hs]
  exact (AdjointInvariance.isInvariantUnderAdjointAction_iff hL).symm

end SharedLemmasB.InvariantForms
