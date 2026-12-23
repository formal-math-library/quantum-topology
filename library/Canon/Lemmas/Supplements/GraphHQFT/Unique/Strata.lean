/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Supplements.GraphHQFT.Unique.StraightParts

/-!
# The strata of two composites

The arcs and the coupons of two composites of the same coloured cobordisms correspond to each other.

## Main definitions

* `Supplements.GraphHQFT.arcEquiv`, `Supplements.GraphHQFT.couponEquiv`: the bijections.
-/

open Set CategoryTheory MonoidalCategory TensorCat HQFT FurtherTheory.GraphHQFT

universe w w' v' v u

noncomputable section

namespace Supplements.GraphHQFT

variable {X : Type v'} [TopologicalSpace X] {x : X} {k : Type w} [Field k] {G : Type w'} [Group G]
  {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [RightRigidCategory C] {S : BraidedGCrossed k G C} {φ : FundamentalGroup.Concat X x ≃* G}
  {L M N : ColouredSurface S φ} {P : ColouredCobordism L M} {R : ColouredCobordism M N}
  {Q Q' : ColouredCobordism L N} (K : P.Composite R Q) (K' : P.Composite R Q')

/-- The arcs of two composites correspond to each other. -/
def arcEquiv : Fin Q.graph.arcs ≃ Fin Q'.graph.arcs :=
  (Equiv.ofBijective _ K.bijective_arc).symm.trans (.ofBijective _ K'.bijective_arc)

/-- The coupons of two composites correspond to each other. -/
def couponEquiv : Fin Q.graph.coupons ≃ Fin Q'.graph.coupons :=
  (Equiv.ofBijective _ K.bijective_coupon).symm.trans (.ofBijective _ K'.bijective_coupon)

theorem arcEquiv_part₀ (r : Fin P.graph.arcs) :
    arcEquiv K K' (K.part₀.arc r) = K'.part₀.arc r :=
  congrArg (Sum.elim K'.part₀.arc K'.part₁.arc)
    ((Equiv.ofBijective _ K.bijective_arc).symm_apply_apply (.inl r))

theorem arcEquiv_part₁ (r : Fin R.graph.arcs) :
    arcEquiv K K' (K.part₁.arc r) = K'.part₁.arc r :=
  congrArg (Sum.elim K'.part₀.arc K'.part₁.arc)
    ((Equiv.ofBijective _ K.bijective_arc).symm_apply_apply (.inr r))

theorem couponEquiv_junction (a : M.marks) :
    couponEquiv K K' (K.junction a).coupon = (K'.junction a).coupon :=
  congrArg (Equiv.ofBijective _ K'.bijective_coupon)
    ((Equiv.ofBijective _ K.bijective_coupon).symm_apply_apply (.inl a))

theorem couponEquiv_part₀ (c : Fin P.graph.coupons) :
    couponEquiv K K' (K.part₀.coupon c) = K'.part₀.coupon c :=
  congrArg (Equiv.ofBijective _ K'.bijective_coupon)
    ((Equiv.ofBijective _ K.bijective_coupon).symm_apply_apply (.inr (.inl c)))

theorem couponEquiv_part₁ (c : Fin R.graph.coupons) :
    couponEquiv K K' (K.part₁.coupon c) = K'.part₁.coupon c :=
  congrArg (Equiv.ofBijective _ K'.bijective_coupon)
    ((Equiv.ofBijective _ K.bijective_coupon).symm_apply_apply (.inr (.inr c)))

theorem image_inserted : couponEquiv K K' '' inserted K = inserted K' :=
  (range_comp _ _).symm.trans (congrArg range (funext (couponEquiv_junction K K')))

/-- Every inserted coupon has one arc on each base. -/
theorem length_legs_inserted {c : Fin Q.graph.coupons} (hc : c ∈ inserted K) (top : Bool) :
    (Q.graph.legs c top).length = 1 := by
  obtain ⟨a, rfl⟩ := hc
  cases top
  exacts [congrArg List.length (K.junction a).legs_bottom,
    congrArg List.length (K.junction a).legs_top]

/-- The arcs on the bases of the coupons correspond to each other. -/
theorem legs_couponEquiv (c : Fin Q.graph.coupons) (top : Bool) :
    Q'.graph.legs (couponEquiv K K' c) top =
      (Q.graph.legs c top).map (Prod.map (arcEquiv K K') id) := by
  obtain ⟨a | c | c, rfl⟩ := K.bijective_coupon.2 c
  · refine (congrArg (Q'.graph.legs · top) (couponEquiv_junction K K' a)).trans ?_
    cases top
    · exact (K'.junction a).legs_bottom.trans (Eq.trans (by simp [arcEquiv_part₀])
        (congrArg _ (K.junction a).legs_bottom.symm))
    · exact (K'.junction a).legs_top.trans (Eq.trans (by simp [arcEquiv_part₁])
        (congrArg _ (K.junction a).legs_top.symm))
  · refine (congrArg (Q'.graph.legs · top) (couponEquiv_part₀ K K' c)).trans
      ((K'.part₀.isPart.legs_eq c top).trans (Eq.trans ?_
        (congrArg _ (K.part₀.isPart.legs_eq c top).symm)))
    simp [Function.comp_def, Prod.map, arcEquiv_part₀]
  · refine (congrArg (Q'.graph.legs · top) (couponEquiv_part₁ K K' c)).trans
      ((K'.part₁.isPart.legs_eq c top).trans (Eq.trans ?_
        (congrArg _ (K.part₁.isPart.legs_eq c top).symm)))
    simp [Function.comp_def, Prod.map, arcEquiv_part₁]

end Supplements.GraphHQFT
