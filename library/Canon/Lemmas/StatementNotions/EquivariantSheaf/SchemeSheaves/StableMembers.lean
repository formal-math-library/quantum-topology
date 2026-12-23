import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.Representation
import Canon.Lemmas.AlgebraicGeometry.PointwiseEquivariance.StableImage
import Canon.Lemmas.FurtherNotions.EquivariantSheaf.ProjectiveMorphism
import Canon.Lemmas.StatementNotions.EquivariantSheaf.SchemeSheaves.GroupPoints

/-!
# The multiplicative group on the members of a stable cover

The members of a stable affine cover are stable opens of the glued scheme, and a number `t` takes a
function `f` of weight `d` on a member to `x ↦ f (t x) = t ^ (-d) f x`.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.isStableOpen_member`
* `FurtherTheory.EquivariantSheaf.translateFunction`: the action on the functions on a member.
* `FurtherTheory.EquivariantSheaf.appLE_memberFunction`: it is the one on the glued scheme.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory
open AlgebraicGeometry AlgebraicGeometry.SpecAction GradedRingDiagram ComplementaryLemmas
open LaurentPolynomial TensorProduct
open scoped MonObj

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P : Type} [Preorder P] (X : GradedRingDiagram P) [IsSmoothVariety X] (U : P)

/-- The action on the spectrum of the functions on a member. -/
def memberAction : multiplicativeGroup ⊗ (Spec (.of (X.ring U))).asOver (Spec (.of ℂ)) ⟶
    (Spec (.of (X.ring U))).asOver (Spec (.of ℂ)) :=
  coactionHom (actHom X U)

/-- The action restricts to the members. -/
theorem memberAction_memberOver : memberAction X U ≫ memberOver X U =
    multiplicativeGroup ◁ memberOver X U ≫ γ[multiplicativeGroup, overScheme X] := by
  let i : ℂ[T;T⁻¹] →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] X.ring U := Algebra.TensorProduct.includeLeft
  let j : X.ring U →ₐ[ℂ] ℂ[T;T⁻¹] ⊗[ℂ] X.ring U := Algebra.TensorProduct.includeRight
  let q : multiplicativeGroup ⊗ (Spec (.of (X.ring U))).asOver (Spec (.of ℂ)) ⟶
      (Spec (.of (ℂ[T;T⁻¹] ⊗[ℂ] X.ring U))).asOver (Spec (.of ℂ)) :=
    (productIso ℂ ℂ[T;T⁻¹] (X.ring U)).hom
  have hi : q ≫ specOver i = fst _ _ := productIso_hom_fst
  have hj : q ≫ specOver j = snd _ _ := productIso_hom_snd
  have ha : memberAction X U = q ≫ specOver (actHom X U) := rfl
  have e : Algebra.TensorProduct.productMap i j = AlgHom.id ℂ _ :=
    Algebra.TensorProduct.lift_includeLeft_includeRight
  have h := lift_specOver_smulHom i j
  rw [e, AlgHom.id_comp] at h
  rw [ha, Category.assoc, ← h, ← Category.assoc, comp_lift, hi, ← Category.assoc, hj]
  refine congrArg (· ≫ smulHom X) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp

/-- **The members are stable.** -/
theorem isStableOpen_member : IsStableOpen multiplicativeGroup (overScheme X) (member X U) :=
  have : IsOpenImmersion (memberOver X U).left := inferInstanceAs (IsOpenImmersion (memberHom X U))
  isStableOpen_opensRange_of_comp_eq (memberOver X U) _ (memberAction_memberOver X U)

/-- The function `x ↦ f (t x)` for a function `f` on a member and a number `t`. -/
def translateFunction (t : ℂˣ) : X.ring U →ₐ[ℂ] X.ring U :=
  (Algebra.TensorProduct.productMap ((Algebra.ofId ℂ (X.ring U)).comp (numberValue t))
    (AlgHom.id ℂ (X.ring U))).comp (actHom X U)

variable {X U}

omit [IsSmoothVariety X] in
/-- On a function of weight `d` it is the multiplication by `t ^ (-d)`. -/
theorem translateFunction_of_mem_piece (t : ℂˣ) {d : ℤ} {f : X.ring U} (hf : f ∈ X.piece U d) :
    translateFunction X U t f = ((t ^ (-d) : ℂˣ) : ℂ) • f := by
  rw [translateFunction, AlgHom.comp_apply, actHom_of_mem_piece hf,
    Algebra.TensorProduct.productMap_apply_tmul, AlgHom.comp_apply, numberValue_T, Algebra.smul_def]
  rfl

variable (X U)

/-- A constant map of algebras gives a constant morphism. -/
theorem specOver_ofId_comp {A B : Type} [CommRing A] [Algebra ℂ A] [CommRing B] [Algebra ℂ B]
    (χ : A →ₐ[ℂ] ℂ) : specOver ((Algebra.ofId ℂ B).comp χ) =
      constantPoint ((Spec (.of B)).asOver (Spec (.of ℂ))) χ :=
  (constantPoint_specOver χ).symm

/-- The action of a number on the points of a member. -/
theorem memberOver_translation (t : ℂˣ) :
    memberOver X U ≫ pointSection (overScheme X) (numberPoint (𝟙_ _) t) ≫
        γ[multiplicativeGroup, overScheme X] =
      specOver (translateFunction X U t) ≫ memberOver X U := by
  have h := lift_specOver_smulHom ((Algebra.ofId ℂ (X.ring U)).comp (numberValue t))
    (AlgHom.id ℂ (X.ring U))
  refine Eq.trans ?_ h
  rw [← Category.assoc]
  refine congrArg (· ≫ smulHom X) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, pointSection_fst, lift_fst, specOver_ofId_comp]
    exact (Category.assoc _ _ _).symm.trans (comp_constantPoint _ _)
  · rw [Category.assoc, pointSection_snd, lift_snd]
    refine (Category.comp_id _).trans ((Category.id_comp _).symm.trans (congrArg (· ≫ _) ?_))
    exact Over.OverMorphism.ext (Spec.map_id _).symm

/-- An endomorphism of the glued scheme that preserves a member, on the functions there. -/
theorem appLE_sectionsHom {f : coverScheme X ⟶ coverScheme X} {τ : X.ring U →+* X.ring U}
    (hf : memberHom X U ≫ f = Spec.map (CommRingCat.ofHom τ) ≫ memberHom X U)
    (h : member X U ≤ f ⁻¹ᵁ member X U) :
    f.appLE (member X U) (member X U) h ≫ sectionsHom X U =
      sectionsHom X U ≫ CommRingCat.ofHom τ := by
  rw [sectionsHom, Category.assoc, ← Scheme.ΓSpecIso_naturality, ← Category.assoc,
    ← Category.assoc, Scheme.Hom.appLE_comp_appLE]
  simp only [hf]
  refine congrArg (· ≫ (Scheme.ΓSpecIso (CommRingCat.of (X.ring U))).hom) ?_
  rw [← Scheme.Hom.appLE_comp_appLE _ _ _ _ _ (top_le_preimage_member X U) le_top]
  exact congrArg (_ ≫ ·) (Scheme.Hom.app_eq_appLE _).symm

variable {X U}

/-- **The action of a number on functions**: the functions on a member are translated as in the
diagram. -/
theorem appLE_memberFunction (t : ℂˣ) (f : X.ring U) :
    (pointSection (overScheme X) (numberPoint (𝟙_ _) t) ≫
        γ[multiplicativeGroup, overScheme X]).left.appLE (member X U) (member X U)
          (Scheme.Modules.le_preimage_pointSection_smul (isStableOpen_member X U) _)
          (FurtherNotions.EquivariantSheaf.memberFunction X U f) =
      FurtherNotions.EquivariantSheaf.memberFunction X U (translateFunction X U t f) := by
  refine (FurtherNotions.EquivariantSheaf.memberFunction X U).symm.injective ?_
  rw [RingEquiv.symm_apply_apply]
  refine (ConcreteCategory.congr_hom (appLE_sectionsHom X U
    (congrArg (fun g => g.left) (memberOver_translation X U t)) _) _).trans ?_
  exact congrArg (translateFunction X U t)
    (FurtherNotions.EquivariantSheaf.sectionsHom_memberFunction f)

end FurtherTheory.EquivariantSheaf
