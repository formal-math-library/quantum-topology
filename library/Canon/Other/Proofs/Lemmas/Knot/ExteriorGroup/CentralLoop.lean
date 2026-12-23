import Canon.Other.Proofs.Lemmas.Topology.CircleFundamentalGroup
import Canon.Other.Proofs.Lemmas.Topology.CircleWinding
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Product
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# The orbit loop of a circle action

In a space on which the circle acts the orbit of a point is central in the fundamental group. It
lies outside the commutator subgroup when a map to the circle winds along it.
-/

noncomputable section

open scoped unitInterval

namespace Canon

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem mapOfEq_fromPath (f : C(X, Y)) {x : X} {y : Y} (h : f x = y) (p : Path x x) :
    FundamentalGroup.mapOfEq f h (FundamentalGroup.fromPath (.mk p)) =
      FundamentalGroup.fromPath (.mk ((p.map f.continuous).cast h.symm h.symm)) := by
  rw [FundamentalGroup.mapOfEq_apply]
  rfl

/-- A loop in the circle factor and one in the other factor of a product commute. -/
theorem commute_prod_inl_inr {x : X} (p : Path (1 : Circle) 1) (q : Path x x) :
    Commute (FundamentalGroup.fromPath (.mk (p.prod (Path.refl x))) :
        FundamentalGroup (Circle × X) (1, x))
      (FundamentalGroup.fromPath (.mk ((Path.refl (1 : Circle)).prod q))) := by
  show (Path.Homotopic.Quotient.mk ((Path.refl (1 : Circle)).prod q)).trans
      (Path.Homotopic.Quotient.mk (p.prod (Path.refl x))) =
    (Path.Homotopic.Quotient.mk (p.prod (Path.refl x))).trans
      (Path.Homotopic.Quotient.mk ((Path.refl (1 : Circle)).prod q))
  simp only [← Path.Homotopic.prod_lift, Path.Homotopic.comp_prod_eq_prod_comp,
    Path.Homotopic.Quotient.mk_refl, Path.Homotopic.Quotient.refl_trans,
    Path.Homotopic.Quotient.trans_refl]

/-- The orbit loop of a circle action is central, and none of its non-trivial powers is a product of
commutators if some map to the circle winds a non-zero number of times along it. -/
theorem exists_mem_center_zpow_notMem_commutator (Φ : C(Circle × X, X)) (hΦ : ∀ y, Φ (1, y) = y)
    (g : C(X, Circle)) {x : X} (hx : g x = 1) {k : ℤ} (hk : k ≠ 0)
    (hg : ∀ u : Circle, g (Φ (u, x)) = u ^ k) :
    ∃ z ∈ Subgroup.center (FundamentalGroup X x),
      ∀ n : ℤ, n ≠ 0 → z ^ n ∉ commutator (FundamentalGroup X x) := by
  let φ := FundamentalGroup.mapOfEq Φ (hΦ x)
  let z := φ (FundamentalGroup.fromPath (.mk ((Circle.powerLoop 1).prod (Path.refl x))))
  refine ⟨z, Subgroup.mem_center_iff.2 fun b => ?_, fun n hn hz => ?_⟩
  · induction b using Path.Homotopic.Quotient.ind with
    | mk q =>
    have hb : φ (FundamentalGroup.fromPath (.mk ((Path.refl (1 : Circle)).prod q))) =
        FundamentalGroup.fromPath (.mk q) := by
      rw [mapOfEq_fromPath]
      exact congrArg _ (congrArg _ (Path.ext (funext fun t => hΦ (q t))))
    have := (commute_prod_inl_inr (Circle.powerLoop 1) q).map φ
    rw [hb] at this
    exact this.eq.symm
  · obtain ⟨e⟩ := Circle.nonempty_fundamentalGroup_mulEquiv_int
    let χ := e.toMonoidHom.comp (FundamentalGroup.mapOfEq g hx)
    have hχ : χ z = 1 := by
      have h : χ z ^ n = 1 := (map_zpow χ z n).symm.trans (Abelianization.commutator_subset_ker χ hz)
      refine (toAdd_eq_zero).1 ((mul_eq_zero_iff_left hn).1 ?_)
      simpa [toAdd_zpow, mul_comm] using congrArg Multiplicative.toAdd h
    have hw : FundamentalGroup.mapOfEq g hx z =
        FundamentalGroup.fromPath (.mk (Circle.powerLoop k)) := by
      simp only [z, φ, mapOfEq_fromPath]
      refine congrArg _ (congrArg _ (Path.ext (funext fun t => (hg _).trans ?_)))
      simp only [Circle.powerLoop, Path.coe_mk', ContinuousMap.coe_mk, ← Circle.exp_zsmul]
      congr 1
      simp [zsmul_eq_mul]
      ring
    refine hk (Circle.powerLoop_eq_one_iff.1 ?_)
    rw [← hw]
    exact e.injective (hχ.trans e.map_one.symm)

end Canon

end
