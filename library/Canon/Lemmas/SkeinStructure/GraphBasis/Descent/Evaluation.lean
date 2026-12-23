/-
Functors out of the skein category with coupons from values that satisfy its relations.
-/
import Canon.Lemmas.Homfly.SUNSkein.EvaluationFunctor
import Canon.Lemmas.Homfly.SUNSkein.TangleInclusion

/-!
# Values that satisfy the coupon relations

A braided functor `F` on framed tangles, with values of the two coupons, that satisfies the
relations of the skein category with coupons gives a braided linear functor on that category
which is `F` on tangles.

## Main definitions

* `SkeinStructure.GraphBasis.SatisfiesRelations`: the relations.
* `SkeinStructure.GraphBasis.evaluation`: the functor.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal Functor.OplaxMonoidal
open TangleB (FT)

universe w v u

noncomputable section

namespace SkeinStructure.GraphBasis

variable {k : Type w} [Field k] {N : ℕ} {x s : kˣ} {D : Type u} [Category.{v} D] [Preadditive D]
  [Linear k D] [MonoidalCategory D] [BraidedCategory D]

/-- The values `F` of the tangles and `a`, `b` of the coupons satisfy the relations of the skein
category with coupons and carry the twist of tangles to `θ`. -/
structure SatisfiesRelations (F : FT ⥤ D) (θ : 𝟭 D ≅ 𝟭 D) (x s : kˣ)
    (a : F.obj (couponPoints k N) ⟶ 𝟙_ D) (b : 𝟙_ D ⟶ F.obj (couponPoints k N)) : Prop where
  /-- The twist goes to `θ`. -/
  twist : ∀ X, F.map (FT.twist.hom.app X) = θ.hom.app (F.obj X)
  /-- The crossing relation. -/
  crossing : (↑x⁻¹ : k) • F.map (β_ (FT.of [false]) (FT.of [false])).hom -
      (x : k) • F.map (β_ (FT.of [false]) (FT.of [false])).inv =
        ((s : k) - (↑s⁻¹ : k)) • 𝟙 (F.obj (FT.of [false] ⊗ FT.of [false]))
  /-- The value of a positive kink. -/
  kink : F.map (FT.twist.hom.app (FT.of [false])) =
      ((x : k) * (↑((s ^ N)⁻¹)⁻¹ : k)) • 𝟙 (F.obj (FT.of [false]))
  /-- The value of a trivial circle. -/
  circle : F.map Homfly.circle = QuantumGroup.qInt s N • 𝟙 (F.obj (FT.of []))
  /-- A pair of coupons is the antisymmetriser. -/
  pair : a ≫ b = (FreeLinear.lift k F).map (antisymmetriser x s (wordObj k [false]) N)

variable [MonoidalPreadditive D] [MonoidalLinear k D] {F : FT ⥤ D} [F.Braided] {θ : 𝟭 D ≅ 𝟭 D}
  {a : F.obj (couponPoints k N) ⟶ 𝟙_ D} {b : 𝟙_ D ⟶ F.obj (couponPoints k N)}
  (h : SatisfiesRelations F θ x s a b)

variable (F) in
/-- The values of the two coupons between the images of their ends. -/
def couponValue (a : F.obj (couponPoints k N) ⟶ 𝟙_ D) (b : 𝟙_ D ⟶ F.obj (couponPoints k N)) :
    ∀ c, F.obj (couponSource k N c) ⟶ F.obj (couponTarget k N c)
  | true => a ≫ ε F
  | false => η F ≫ b

/-- The linear extension to combinations of tangles with coupons. -/
abbrev combinationValue : FreeLinear k (CouponTangle k N) ⥤ D :=
  FreeLinear.lift k (TensorCat.WithCoupons.lift F (couponValue F a b) h.twist)

/-- The relations hold in the values. -/
theorem combinationValue_map_eq_zero {A B : FreeLinear k (CouponTangle k N)} (f : A ⟶ B)
    (hf : f ∈ (couponSkeinIdeal k N x s).hom A B) : (combinationValue h).map f = 0 := by
  refine (TensorIdeal.mem_kernel_iff k (combinationValue h) f).1 (couponSkeinIdeal_le
    (I := TensorIdeal.kernel k (combinationValue h)) (fun {X Y g} hs => ?_) ?_ A B hf)
  · refine (lift_map_ofTangles F h.twist (couponValue F a b) g).trans ?_
    have hid : ∀ Z : FreeLinear k FT, (FreeLinear.lift k F).map (𝟙 Z) = 𝟙 (F.obj Z.obj) :=
      fun Z => (FreeLinear.lift k F).map_id Z
    cases hs with
    | crossing =>
      rw [Functor.map_sub, Functor.map_sub, Functor.map_smul, Functor.map_smul, Functor.map_smul,
        FreeLinear.lift_map_single, FreeLinear.lift_map_single, hid]
      exact sub_eq_zero.2 h.crossing
    | kink =>
      refine (Functor.map_sub _).trans (sub_eq_zero.2 ((FreeLinear.lift_map_single F _).trans
        (h.kink.trans ((Functor.map_smul _ _ _).trans (congrArg (_ • ·) (hid _))).symm)))
    | circle =>
      refine (Functor.map_sub _).trans (sub_eq_zero.2 ((FreeLinear.lift_map_single F _).trans
        (h.circle.trans ((Functor.map_smul _ _ _).trans (congrArg (_ • ·) (hid _))).symm)))
  · refine (combinationValue h).map_sub.trans (sub_eq_zero.2 ?_)
    refine (FreeLinear.lift_map_single _ _).trans ?_
    refine Eq.trans ?_ (lift_map_ofTangles F h.twist (couponValue F a b) _).symm
    refine (Functor.map_comp _ _ _).trans ?_
    change (a ≫ ε F) ≫ η F ≫ b = _
    rw [Category.assoc, Functor.Monoidal.ε_η_assoc]
    exact h.pair

/-- **The functor of values that satisfy the relations.** -/
def evaluation : CouponSkeinCategory k N x s ⥤ D :=
  (couponSkeinIdeal k N x s).lift (combinationValue h) (combinationValue_map_eq_zero h)

/-- The functor of values is additive. -/
instance evaluation_additive : (evaluation h).Additive :=
  (couponSkeinIdeal k N x s).lift_additive (combinationValue h) (combinationValue_map_eq_zero h)

/-- The functor of values is linear. -/
instance evaluation_linear : (evaluation h).Linear k :=
  (couponSkeinIdeal k N x s).lift_linear (combinationValue h) (combinationValue_map_eq_zero h)

/-- The functor of values is braided, with the structure of `F`. -/
instance evaluationBraided : (evaluation h).Braided :=
  (couponSkeinIdeal k N x s).liftBraided (combinationValue h) (combinationValue_map_eq_zero h)

/-- The functor is `F` on tangles. -/
theorem evaluation_map_inclusion {u w : FT} (t : u ⟶ w) :
    (evaluation h).map ((CouponSkeinCategory.inclusion x s).map t) = F.map t :=
  FreeLinear.lift_map_single (X := CouponSkeinCategory.couponWord k N u)
    (Y := CouponSkeinCategory.couponWord k N w) _ (TensorCat.WithCoupons.of t)

/-- The value of the incoming coupon. -/
theorem evaluation_map_couponIn :
    (evaluation h).map (CouponSkeinCategory.couponIn x s) = a ≫ ε F :=
  FreeLinear.lift_map_single (X := CouponSkeinCategory.couponWord k N (couponPoints k N))
    (Y := CouponSkeinCategory.couponWord k N (FT.of [])) _ _

/-- The value of the outgoing coupon. -/
theorem evaluation_map_couponOut :
    (evaluation h).map (CouponSkeinCategory.couponOut x s) = η F ≫ b :=
  FreeLinear.lift_map_single (X := CouponSkeinCategory.couponWord k N (FT.of []))
    (Y := CouponSkeinCategory.couponWord k N (couponPoints k N)) _ _

/-- The functor of values preserves the twists. -/
theorem preservesTwist_evaluation :
    TensorCat.PreservesTwist (evaluation h) (CouponSkeinCategory.twist x s) θ := fun Y =>
  (FreeLinear.lift_map_single _ (X := Y.as) (Y := Y.as) _).trans
    (h.twist (TensorCat.WithCoupons.ends Y.as.obj))

end SkeinStructure.GraphBasis

end
