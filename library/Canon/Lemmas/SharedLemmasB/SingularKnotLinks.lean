/-
A singular knot is a singular link with one component in space.
-/
import Canon.Lemmas.Knot.SingularKnotFields
import Canon.Topology.Knot.FiniteType.SingularKnot

/-!
# Singular knots are singular links with one component

A `SingularKnot` is a map of the unit circle to `ℝ³`; a `Knot.SingularLink` is given by periodic
curves and names the number `k` of its double points.  With one component in `ℝ³` they are the
same: the curve `t ↦ f (exp (i t))` of a singular knot `f` is a singular link whose `k` is the
number of double points of `f`, and every singular link with one component arises from exactly one
singular knot.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB.SingularKnotLinks

variable {k : ℕ}

/-- A singular knot whose curve is a singular link with `k` double points has `k` double
points. -/
theorem ncard_doublePoints {K : SingularKnot}
    {L : Knot.SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k}
    (h : ∀ t, L.toFun 0 t = K.toFun (Circle.exp t)) : K.doublePoints.ncard = k := by
  obtain ⟨br, hbr⟩ := L.exists_marking
  let S : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k := ⟨L, br, hbr⟩
  have hK : K.toFun = Manifold.circleDescent (S 0) :=
    Knot.eq_circleDescent_of_circleExp fun t => (h t).symm
  have hS := S.ncard_isDoublePoint_circleDescent
  rwa [← hK] at hS

/-- The curve of a singular knot is a singular link with one component, with the same double
points, and there is only one with this curve. -/
theorem existsUnique_singularLink (K : SingularKnot) :
    ∃! L : Knot.SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 K.doublePoints.ncard,
      ∀ t, L.toFun 0 t = K.toFun (Circle.exp t) := by
  obtain ⟨k, S, hS⟩ := (Knot.hasOnlyDoublePoints_iff_exists_singularLink
    (Manifold.contMDiff_circle_of_contDiff_comp_exp K.contDiff')).1
      (Knot.hasOnlyDoublePoints_of_comp_circleExp K.contDiff' K.deriv_ne_zero' K.isDoublePoint')
  obtain rfl : K.doublePoints.ncard = k := ncard_doublePoints (L := S.1) hS
  refine ⟨S.1, hS, fun L hL => ?_⟩
  have h : L.toFun = S.1.toFun := funext fun i => funext fun t => by
    rw [Subsingleton.elim i 0, hL]
    exact (hS t).symm
  revert h
  generalize S.1 = L'
  intro h
  cases L
  cases L'
  cases h
  rfl

/-- Every singular link with one component in `ℝ³` is the curve of exactly one singular knot. -/
theorem existsUnique_singularKnot
    (L : Knot.SingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k) :
    ∃! K : SingularKnot, ∀ t, L.toFun 0 t = K.toFun (Circle.exp t) := by
  obtain ⟨br, hbr⟩ := L.exists_marking
  let S : Knot.MarkedSingularLink (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1 k := ⟨L, br, hbr⟩
  have hf := Manifold.contMDiff_circleDescent_of_contDiff (S.contDiff 0) (S.periodic 0)
  have h := S.hasOnlyDoublePoints_circleDescent
  refine ⟨⟨Manifold.circleDescent (S 0), Knot.contDiff_comp_circleExp hf,
    h.deriv_comp_circleExp_ne_zero (hf.mdifferentiable (by simp)),
    fun z w hzw hfz => h.2 _ ⟨z, w, hzw, rfl, hfz.symm⟩⟩,
    fun t => (Manifold.circleDescent_exp (S.periodic 0) t).symm, fun K hK => ?_⟩
  have h : K.toFun = Manifold.circleDescent (S 0) :=
    Knot.eq_circleDescent_of_circleExp fun t => (hK t).symm
  cases K
  cases h
  rfl

end SharedLemmasB.SingularKnotLinks
