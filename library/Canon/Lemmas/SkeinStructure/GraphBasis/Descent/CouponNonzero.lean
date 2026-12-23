/-
The empty word of the skein category with coupons under an extension of the field.
-/
import Canon.Lemmas.SkeinStructure.GraphBasis.Descent.CouponExtension

/-!
# The empty word stays non-zero

The skein category with coupons over a larger field has a functor to the extension of scalars of
the one over the smaller field, in which the unit object is not zero.

## Main results

* `SkeinStructure.GraphBasis.id_tensorUnit_ne_zero_of_hom`: the statement.
-/

open CategoryTheory MonoidalCategory Homfly TensorCat
open TangleB (FT)
open Homfly.CouponSkeinCategory (inclusion couponIn couponOut)

universe w w'

noncomputable section

namespace SkeinStructure.GraphBasis

variable {K₁ : Type w} [Field K₁] {K₂ : Type w'} [Field K₂] [Algebra K₁ K₂] {N : ℕ} (x s : K₁ˣ)

/-- The class of a tangle in the extension of scalars. -/
abbrev scalarExtClass : FT ⥤ ScalarExt K₁ K₂ (CouponSkeinCategory K₁ N x s) :=
  inclusion x s ⋙ ScalarExt.embedding K₁ K₂ (CouponSkeinCategory K₁ N x s)

/-- The embedding into the extension of scalars is semilinear. -/
theorem embedding_map_smul {X Y : CouponSkeinCategory K₁ N x s} (r : K₁) (f : X ⟶ Y) :
    (ScalarExt.embedding K₁ K₂ (CouponSkeinCategory K₁ N x s)).map (r • f) =
      algebraMap K₁ K₂ r • (ScalarExt.embedding K₁ K₂ (CouponSkeinCategory K₁ N x s)).map f := by
  rw [ScalarExt.embedding_map, ScalarExt.embedding_map, ScalarExt.smul_homMk, mul_one]
  change (1 : K₂) ⊗ₜ[K₁] (r • f) = algebraMap K₁ K₂ r ⊗ₜ[K₁] f
  rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul', Algebra.smul_def, mul_one]

/-- The combinations of tangles over the smaller field have their values in the embedding. -/
theorem lift_scalarExtClass_map {A B : FreeLinear K₁ FT} (f : A ⟶ B) :
    letI := restrictLinear (algebraMap K₁ K₂) (ScalarExt K₁ K₂ (CouponSkeinCategory K₁ N x s))
    (FreeLinear.lift K₁ (scalarExtClass (K₂ := K₂) (N := N) x s)).map f =
      (ScalarExt.embedding K₁ K₂ (CouponSkeinCategory K₁ N x s)).map
        ((FreeLinear.lift K₁ (inclusion x s)).map f) := by
  let _ := restrictLinear (algebraMap K₁ K₂) (ScalarExt K₁ K₂ (CouponSkeinCategory K₁ N x s))
  induction f using FreeLinear.hom_induction with
  | zero =>
    rw [Functor.map_zero, Functor.map_zero]
    exact ((ScalarExt.embedding K₁ K₂ _).map_zero _ _).symm
  | add f g hf hg =>
    rw [Functor.map_add, Functor.map_add, hf, hg]
    exact (ScalarExt.embedding K₁ K₂ _).map_add.symm
  | smul r f hf =>
    rw [Functor.map_smul, Functor.map_smul, hf, embedding_map_smul]
    rfl
  | hsingle t => rw [FreeLinear.lift_map_single, FreeLinear.lift_map_single]; rfl

/-- Solving a conjugation for its middle factor. -/
theorem eq_inv_comp_comp {C : Type*} [Category C] {A B Z : C} (P : A ≅ B) (a : A ⟶ Z) (b : Z ⟶ A)
    (M : B ⟶ B) (h : a ≫ b = P.hom ≫ M ≫ P.inv) : (P.inv ≫ a) ≫ b ≫ P.hom = M := by
  rw [Category.assoc, reassoc_of% h]
  simp

/-- The relations over the larger field hold in the extension of scalars. -/
theorem satisfiesRelations_scalarExtClass :
    SatisfiesRelations (scalarExtClass (K₂ := K₂) (N := N) x s)
      (scalarExtTwist (CouponSkeinCategory.twist x s))
      (Units.map (algebraMap K₁ K₂ : K₁ →* K₂) x) (Units.map (algebraMap K₁ K₂ : K₁ →* K₂) s)
      ((scalarExtClass x s).map (wordPowIso K₁ K₂ N).inv ≫
        (ScalarExt.embedding K₁ K₂ _).map (couponIn x s))
      ((ScalarExt.embedding K₁ K₂ _).map (couponOut x s) ≫
        (scalarExtClass x s).map (wordPowIso K₁ K₂ N).hom) :=
  { twist := fun _ => rfl
    crossing := by
      have h := congrArg (ScalarExt.embedding K₁ K₂ (CouponSkeinCategory K₁ N x s)).map
        (CouponSkeinCategory.map_crossing (k := K₁) (N := N) x s)
      rw [Functor.map_sub, embedding_map_smul, embedding_map_smul, embedding_map_smul,
        CategoryTheory.Functor.map_id, map_sub] at h
      convert h using 3 <;> simp
    kink := by
      have h := congrArg (ScalarExt.embedding K₁ K₂ (CouponSkeinCategory K₁ N x s)).map
        (CouponSkeinCategory.map_kink (k := K₁) (N := N) x s)
      rw [embedding_map_smul] at h
      erw [CategoryTheory.Functor.map_id] at h
      refine h.trans (congrArg (· • _) ?_)
      simp
    circle := by
      have h := congrArg (ScalarExt.embedding K₁ K₂ (CouponSkeinCategory K₁ N x s)).map
        (CouponSkeinCategory.map_circle (k := K₁) (N := N) x s)
      rw [embedding_map_smul, QuantumGroup.map_qInt] at h
      erw [CategoryTheory.Functor.map_id] at h
      exact h
    pair := by
      let _ := restrictLinear (algebraMap K₁ K₂) (ScalarExt K₁ K₂ (CouponSkeinCategory K₁ N x s))
      have := monoidalLinear_restrictLinear (algebraMap K₁ K₂)
        (ScalarExt K₁ K₂ (CouponSkeinCategory K₁ N x s))
      have h := lift_map_antisymmetriser (algebraMap K₁ K₂)
        (scalarExtClass (K₂ := K₂) (N := N) x s) (fun _ _ _ _ => rfl) x s N
      rw [lift_scalarExtClass_map, lift_inclusion_map,
        ← CouponSkeinCategory.couponIn_comp_couponOut] at h
      exact eq_inv_comp_comp ((scalarExtClass x s).mapIso (wordPowIso K₁ K₂ N)) _ _ _
        (((ScalarExt.embedding K₁ K₂ _).map_comp _ _).symm.trans h) }

/-- **If the empty word is not zero over the smaller field, it is not zero over the larger.** -/
theorem id_tensorUnit_ne_zero_of_hom (h : 𝟙 (𝟙_ (CouponSkeinCategory K₁ N x s)) ≠ 0) :
    𝟙 (𝟙_ (ExtendedCouponSkein (N := N) (algebraMap K₁ K₂) x s)) ≠ 0 := by
  intro h0
  obtain ⟨ρ, hρ⟩ := ScalarExt.exists_linearMap_one_eq_one K₁ K₂
  have h1 :=
    congrArg (evaluation (satisfiesRelations_scalarExtClass (K₂ := K₂) (N := N) x s)).map h0
  erw [CategoryTheory.Functor.map_id, Functor.map_zero] at h1
  have h2 := congrArg (ScalarExt.retract ρ) h1
  rw [map_zero] at h2
  exact h ((ScalarExt.retract_map ρ hρ _).symm.trans h2)

end SkeinStructure.GraphBasis

end
