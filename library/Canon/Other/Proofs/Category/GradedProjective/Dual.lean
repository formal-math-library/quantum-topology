import Canon.Other.Proofs.Category.GradedProjective.DualObject
import Mathlib.LinearAlgebra.Matrix.Transvection

/-!
# Duality of graded projective modules along an antiautomorphism

The duals of `Canon.GradedProjective.dualObj` form a contravariant functor. It respects biproducts
and turns a shift into the opposite shift, so it gives an antilinear map of Grothendieck groups.

## Main definitions

* `Canon.GradedProjective.dual θ hθ`: duality as a contravariant functor.
* `Canon.GradedProjective.K0.dual θ hθ`: duality on the Grothendieck group.
-/

noncomputable section

namespace Canon.GradedProjective

open CategoryTheory MulOpposite

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] {𝒜 : ℤ → Submodule k A}
  [SetLike.GradedMonoid 𝒜] (θ : A →ₐ[k] Aᵐᵒᵖ)
  (hθ : ∀ ⦃n : ℤ⦄ ⦃a : A⦄, a ∈ 𝒜 n → (θ a).unop ∈ 𝒜 n)

variable {X Y Z : GradedProjective 𝒜}

/-- The dual of a map. -/
def dualMap (f : X ⟶ Y) : dualObj θ hθ Y ⟶ dualObj θ hθ X :=
  homMk (dualMatrix θ (matrix (X := X) (Y := Y) f))
    (fun j i => show (θ (matrix f i j)).unop ∈ 𝒜 (-Y.deg j - -X.deg i) by
      rw [neg_sub_neg]; exact hθ (matrix_mem (X := X) (Y := Y) f i j))
    ((dualMatrix_mul θ (matrix f) Y.idem).symm.trans (congrArg (dualMatrix θ) (matrix_mul_idem f)))
    ((dualMatrix_mul θ X.idem (matrix f)).symm.trans (congrArg (dualMatrix θ) (idem_mul_matrix f)))

@[simp] lemma matrix_dualMap (f : X ⟶ Y) :
    matrix (dualMap θ hθ f) = dualMatrix θ (matrix f) := rfl

/-- Duality as a contravariant functor. -/
def dual : (GradedProjective 𝒜)ᵒᵖ ⥤ GradedProjective 𝒜 where
  obj X := dualObj θ hθ X.unop
  map f := dualMap θ hθ f.unop
  map_id _ := rfl
  map_comp f g := hom_ext (dualMatrix_mul θ (matrix g.unop) (matrix f.unop))

lemma dualMap_add (f g : X ⟶ Y) : dualMap θ hθ (f + g) = dualMap θ hθ f + dualMap θ hθ g := by
  refine hom_ext (Matrix.ext fun j i => ?_)
  show (θ (matrix f i j + matrix g i j)).unop = (θ (matrix f i j)).unop + (θ (matrix g i j)).unop
  simp

lemma dualMap_zero : dualMap θ hθ (0 : X ⟶ Y) = 0 :=
  (AddMonoidHom.mk' (dualMap θ hθ (X := X) (Y := Y)) (dualMap_add θ hθ)).map_zero

lemma dualMap_comp (f : X ⟶ Y) (g : Y ⟶ Z) :
    dualMap θ hθ (f ≫ g) = dualMap θ hθ g ≫ dualMap θ hθ f :=
  hom_ext (dualMatrix_mul θ (matrix f) (matrix g))

/-- The dual of a biproduct. -/
@[simps pt]
def dualBicone (b : Limits.BinaryBicone X Y) :
    Limits.BinaryBicone (dualObj θ hθ X) (dualObj θ hθ Y) where
  pt := dualObj θ hθ b.pt
  fst := dualMap θ hθ b.inl
  snd := dualMap θ hθ b.inr
  inl := dualMap θ hθ b.fst
  inr := dualMap θ hθ b.snd
  inl_fst := by rw [← dualMap_comp, b.inl_fst]; rfl
  inl_snd := by rw [← dualMap_comp, b.inr_fst, dualMap_zero]
  inr_fst := by rw [← dualMap_comp, b.inl_snd, dualMap_zero]
  inr_snd := by rw [← dualMap_comp, b.inr_snd]; rfl

/-- The shift goes to the opposite shift. -/
def dualShiftIso (n : ℤ) (X : GradedProjective 𝒜) :
    dualObj θ hθ ((shift n).obj X) ≅ (shift (-n)).obj (dualObj θ hθ X) :=
  isoOfEquiv (X := dualObj θ hθ ((shift n).obj X)) (Y := (shift (-n)).obj (dualObj θ hθ X))
    (Equiv.refl X.index) (fun i => show -X.deg i + -n = -(X.deg i + n) from (neg_add _ _).symm)
    (Matrix.submatrix_id_id (dualMatrix θ X.idem)).symm

lemma bicone_total (b : Limits.BinaryBicone X Y) (hb : b.IsBilimit) :
    b.fst ≫ b.inl + b.snd ≫ b.inr = 𝟙 b.pt :=
  Limits.BinaryFan.IsLimit.hom_ext hb.isLimit (by simp) (by simp)

/-- The duality on the Grothendieck group, `[P] ↦ [P̄]`. -/
def K0.dual : K0 𝒜 →+ K0 𝒜 :=
  SplitK0.lift (fun X => K0.of (dualObj θ hθ X))
    (fun X Y e => (K0.of_eq_of_iso ((GradedProjective.dual θ hθ).mapIso e.op)).symm)
    (fun X Y b hb => SplitK0.of_bicone (dualBicone θ hθ b) <|
      Limits.isBinaryBilimitOfTotal _ <| by
        show dualMap θ hθ b.inl ≫ dualMap θ hθ b.fst + dualMap θ hθ b.inr ≫ dualMap θ hθ b.snd =
          𝟙 _
        rw [← dualMap_comp, ← dualMap_comp, ← dualMap_add, bicone_total b hb]
        rfl)

@[simp] lemma K0.dual_of (X : GradedProjective 𝒜) :
    K0.dual θ hθ (K0.of X) = K0.of (dualObj θ hθ X) :=
  SplitK0.lift_of _ _ _ X

/-- Duality is antilinear: `q` goes to `q⁻¹`. -/
lemma K0.dual_smul (c : LaurentPolynomial ℤ) (x : K0 𝒜) :
    K0.dual θ hθ (c • x) = LaurentPolynomial.invert c • K0.dual θ hθ x := by
  refine K0.map_smul_of_shift'
    ((LaurentPolynomial.invert (R := ℤ)).toRingEquiv.toRingHom) (K0.dual θ hθ) (fun n X => ?_) c x
  show _ = LaurentPolynomial.invert (LaurentPolynomial.T n : LaurentPolynomial ℤ) • _
  rw [K0.dual_of, K0.dual_of, LaurentPolynomial.invert_T]
  exact (K0.of_eq_of_iso (dualShiftIso θ hθ n X)).trans (K0.T_smul_of _ _).symm

end Canon.GradedProjective
