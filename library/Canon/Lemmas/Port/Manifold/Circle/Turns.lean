import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Mathlib.Topology.Homotopy.Lifting

/-!
# The turns of a homology class under a map to the circle

A map to the circle gives a homomorphism from first homology to the reals: the change of angle
along a loop, read from any lift.
-/

noncomputable section

open Real

namespace Port

variable {X : Type*} [TopologicalSpace X]

/-- The number of turns, times `2π`, of a class of loops under a map to the circle. -/
def circleTurns (f : C(X, Circle)) (x : X) (a : ℝ) (ha : Circle.exp a = f x) :
    AbelianizedFundamentalGroup X x →+ ℝ :=
  (Abelianization.lift
    ({ toFun := fun γ => Multiplicative.ofAdd (((MulOpposite.unop
        (Circle.isAddQuotientCoveringMap_exp.fundamentalGroupToMulOpposite ⟨a, ha⟩
          (FundamentalGroup.map f x γ))).toAdd : AddSubgroup.zmultiples (2 * π)) : ℝ)
       map_one' := by rw [map_one, map_one]; rfl
       map_mul' := fun γ δ => by
        simp only [map_mul, MulOpposite.unop_mul, toAdd_mul, AddSubgroup.coe_add]
        exact congrArg Multiplicative.ofAdd (add_comm _ _) } :
      FundamentalGroup X x →* Multiplicative ℝ)).toAdditiveLeft

/-- The turns of a loop are read from any lift of its image. -/
lemma circleTurns_abelianizedClass (f : C(X, Circle)) (x : X) (a : ℝ) (ha : Circle.exp a = f x)
    (q : Path x x) (L : C(unitInterval, ℝ)) (h0 : L 0 = a)
    (hL : ∀ t, Circle.exp (L t) = f (q t)) :
    circleTurns f x a ha (abelianizedClass (FundamentalGroup.fromPath ⟦q⟧)) = L 1 - a := by
  have hp := Circle.isAddQuotientCoveringMap_exp
  have h1 : Circle.exp (L 1) = f x := by rw [hL, q.target]
  have hm := hp.isCoveringMap.monodromy_eq_of_map_eq
    (γ := Path.Homotopic.Quotient.mk (q.map f.continuous)) (ex := ⟨a, ha⟩)
    (ey := ⟨L 1, h1⟩) (Γ := Path.Homotopic.Quotient.mk ⟨L, h0, rfl⟩)
    (congrArg Path.Homotopic.Quotient.mk (Path.ext (funext hL)))
  have hu := hp.unop_fundamentalGroupToMulOpposite_smul (e := ⟨a, ha⟩)
    (γ := FundamentalGroup.fromPath ⟦q.map f.continuous⟧)
  have hm' : (hp.isCoveringMap.monodromy
      (FundamentalGroup.fromPath ⟦q.map f.continuous⟧) ⟨a, ha⟩ : ℝ) = L 1 :=
    congrArg Subtype.val hm
  rw [← hm', ← hu, eq_sub_iff_add_eq]
  rfl

end Port
