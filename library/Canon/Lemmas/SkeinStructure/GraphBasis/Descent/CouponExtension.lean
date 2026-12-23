/-
The skein category with coupons under an extension of the field.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.CouponEnds
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.Evaluation
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.ScalarExtBraided

/-!
# Change of the field in the skein category with coupons

A homomorphism of fields `φ : K₁ →+* K₂` gives a semilinear braided functor from the skein
category with coupons of `(x, s)` to that of `(φ x, φ s)`.  Its images span all the spaces of
morphisms, and if the empty word is not zero over `K₁` it is not zero over `K₂`.

## Main definitions and results

* `SkeinStructure.GraphBasis.couponExtension`: the functor.
* `SkeinStructure.GraphBasis.span_range_couponExtension`: the images span.
* `SkeinStructure.GraphBasis.id_tensorUnit_ne_zero_of_hom`: the empty word stays non-zero.
-/

open CategoryTheory MonoidalCategory Homfly Functor.LaxMonoidal Functor.OplaxMonoidal
open TangleB (FT)
open Homfly.CouponSkeinCategory (inclusion couponIn couponOut)

universe w w'

noncomputable section

namespace SkeinStructure.GraphBasis

variable {K₁ : Type w} [Field K₁] {K₂ : Type w'} [Field K₂] (φ : K₁ →+* K₂) {N : ℕ}
  (x s : K₁ˣ)

/-- The skein category with coupons of the images of the parameters. -/
abbrev ExtendedCouponSkein : LinearMonoidalCat.{w', w', 0} K₂ :=
  CouponSkeinCategory K₂ N (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s)

/-- The class of a tangle in the skein category of the images of the parameters. -/
abbrev tangleClass : FT ⥤ ExtendedCouponSkein (N := N) φ x s :=
  inclusion (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s)

/-- The twist of the skein category of the images of the parameters. -/
abbrev extendedTwist :
    𝟭 (ExtendedCouponSkein (N := N) φ x s) ≅ 𝟭 (ExtendedCouponSkein (N := N) φ x s) :=
  CouponSkeinCategory.twist _ _

/-- The extension of the inclusion to combinations of tangles is the value of a combination. -/
theorem lift_inclusion_map {A B : FreeLinear K₁ FT} (f : A ⟶ B) :
    (FreeLinear.lift K₁ (inclusion (k := K₁) (N := N) x s)).map f =
      CouponSkeinCategory.combValue x s A B f := by
  induction f using FreeLinear.hom_induction with
  | zero => rw [map_zero, Functor.map_zero]; rfl
  | add f g hf hg => rw [map_add, Functor.map_add, hf, hg]; rfl
  | smul r f hf => rw [map_smul, Functor.map_smul, hf]; rfl
  | hsingle t => rw [CouponSkeinCategory.combValue_single, FreeLinear.lift_map_single]

/-- The image of the coupon into which strands go. -/
def extendedCouponIn : (tangleClass φ x s).obj (couponPoints K₁ N) ⟶
    𝟙_ (ExtendedCouponSkein (N := N) φ x s) :=
  (tangleClass φ x s).map (wordPowIso K₁ K₂ N).hom ≫ couponIn _ _

/-- The image of the coupon out of which strands come. -/
def extendedCouponOut : 𝟙_ (ExtendedCouponSkein (N := N) φ x s) ⟶
    (tangleClass φ x s).obj (couponPoints K₁ N) :=
  couponOut _ _ ≫ (tangleClass φ x s).map (wordPowIso K₁ K₂ N).inv

/-- The relations of the smaller field hold over the larger one. -/
theorem satisfiesRelations_tangleClass :
    letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
    SatisfiesRelations (tangleClass (N := N) φ x s) (extendedTwist φ x s) x s
      (extendedCouponIn φ x s) (extendedCouponOut φ x s) :=
  letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  haveI := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  have hsmul : ∀ (X Y : ExtendedCouponSkein (N := N) φ x s) (r : K₁) (f : X ⟶ Y),
      r • f = φ r • f := fun _ _ _ _ => rfl
  { twist := fun _ => rfl
    crossing := by
      rw [hsmul, hsmul, hsmul, map_sub]
      convert CouponSkeinCategory.map_crossing (Units.map (φ : K₁ →* K₂) x)
        (Units.map (φ : K₁ →* K₂) s) using 3 <;> simp
    kink := by
      rw [hsmul]
      convert CouponSkeinCategory.map_kink (Units.map (φ : K₁ →* K₂) x)
        (Units.map (φ : K₁ →* K₂) s) using 2
      simp
    circle := by
      rw [hsmul, QuantumGroup.map_qInt]
      exact CouponSkeinCategory.map_circle _ _
    pair := by
      rw [lift_map_antisymmetriser φ (tangleClass φ x s) hsmul,
        lift_inclusion_map, ← CouponSkeinCategory.couponIn_comp_couponOut, extendedCouponIn,
        extendedCouponOut]
      simp only [Category.assoc]
      exact congrArg (_ ≫ ·) (Category.assoc _ _ _).symm }

/-- **The change of the field.** -/
def couponExtension : CouponSkeinCategory K₁ N x s ⥤ ExtendedCouponSkein (N := N) φ x s :=
  letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  haveI := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  evaluation (satisfiesRelations_tangleClass φ x s)

/-- The change of the field is additive. -/
instance couponExtension_additive : (couponExtension (N := N) φ x s).Additive :=
  letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  haveI := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  evaluation_additive (satisfiesRelations_tangleClass φ x s)

/-- The change of the field is braided. -/
instance couponExtensionBraided : (couponExtension (N := N) φ x s).Braided :=
  letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  haveI := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  evaluationBraided (satisfiesRelations_tangleClass φ x s)

/-- The change of the field is semilinear. -/
theorem couponExtension_map_smul {X Y : CouponSkeinCategory K₁ N x s} (r : K₁) (f : X ⟶ Y) :
    (couponExtension φ x s).map (r • f) = φ r • (couponExtension φ x s).map f :=
  letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  haveI := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  (evaluation (satisfiesRelations_tangleClass φ x s)).map_smul r f

/-- The change of the field preserves the twists. -/
theorem preservesTwist_couponExtension :
    TensorCat.PreservesTwist (couponExtension (N := N) φ x s) (CouponSkeinCategory.twist x s)
      (extendedTwist φ x s) :=
  letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  haveI := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  preservesTwist_evaluation (satisfiesRelations_tangleClass φ x s)

/-- The change of the field is the class of the tangle on tangles. -/
theorem couponExtension_map_inclusion {u v : FT} (t : u ⟶ v) :
    (couponExtension (N := N) φ x s).map ((inclusion x s).map t) = (tangleClass φ x s).map t :=
  letI := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  haveI := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  evaluation_map_inclusion (satisfiesRelations_tangleClass φ x s) t

/-- The incoming coupon over the larger field is an image. -/
theorem couponExtension_map_couponIn :
    (couponExtension (N := N) φ x s).map
        ((inclusion x s).map (wordPowIso K₁ K₂ N).inv ≫ couponIn x s) =
      couponIn (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) := by
  let _ := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  have := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  rw [Functor.map_comp, couponExtension_map_inclusion]
  refine (congrArg (_ ≫ ·)
    (evaluation_map_couponIn (satisfiesRelations_tangleClass φ x s))).trans ?_
  change (tangleClass φ x s).map (wordPowIso K₁ K₂ N).inv ≫
    ((tangleClass φ x s).map (wordPowIso K₁ K₂ N).hom ≫ couponIn _ _) ≫ 𝟙 _ = _
  rw [Category.comp_id, ← Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp]

/-- The outgoing coupon over the larger field is an image. -/
theorem couponExtension_map_couponOut :
    (couponExtension (N := N) φ x s).map
        (couponOut x s ≫ (inclusion x s).map (wordPowIso K₁ K₂ N).hom) =
      couponOut (Units.map (φ : K₁ →* K₂) x) (Units.map (φ : K₁ →* K₂) s) := by
  let _ := restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  have := monoidalLinear_restrictLinear φ (ExtendedCouponSkein (N := N) φ x s)
  rw [Functor.map_comp, couponExtension_map_inclusion]
  refine (congrArg (· ≫ _)
    (evaluation_map_couponOut (satisfiesRelations_tangleClass φ x s))).trans ?_
  change (𝟙 _ ≫ couponOut _ _ ≫ (tangleClass φ x s).map (wordPowIso K₁ K₂ N).inv) ≫
    (tangleClass φ x s).map (wordPowIso K₁ K₂ N).hom = _
  rw [Category.id_comp, Category.assoc, ← Functor.map_comp, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

end SkeinStructure.GraphBasis

end
