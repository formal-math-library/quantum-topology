import Canon.Lemmas.CategoryTheory.GradedModuleObject
import Mathlib.CategoryTheory.Monoidal.Mon

/-!
# The monoid ring `ℤ[I]` as a graded ring

For a commutative additive monoid `I`, the monoid ring `ℤ[I]` is graded by `I`: its part of
degree `i` is `ℤ · t^i`, and `t^i · t^j = t^(i + j)`. For `I = ℤ` this is the ring
`ℤ[t, t⁻¹]` of Laurent polynomials with `t` in degree `1`, for `I = ℕ` the polynomial ring
`ℤ[t]`.

Here it is built as a monoid object of the monoidal category `GradedObject I (ModuleCat ℤ)` of
graded abelian groups: the underlying graded group has `ℤ` in every degree, the product
`(X ⊗ X) n ⟶ X n` is, on the summand `X i ⊗ X j` with `i + j = n`, the multiplication
`ℤ ⊗ ℤ ⟶ ℤ`, and the unit is the identity of `ℤ` in degree `0`.

* `GradedModuleObject.monoidRing I`: the monoid object.
* `GradedModuleObject.ι_monoidRingMul`, `GradedModuleObject.monoidRingOne_zero`: its product on
  a summand and its unit in degree `0`.
* `GradedModuleObject.monoidRing_hom_eq`: a map of graded groups from the monoid ring to itself
  that commutes with multiplication on the left is the same map `ℤ ⟶ ℤ` in the degrees `j` and
  `i + j`.
-/

open CategoryTheory MonoidalCategory Limits

namespace CategoryTheory.GradedModuleObject

variable (I : Type) [AddCommMonoid I] [DecidableEq I]

/-- The graded abelian group with `ℤ` in every degree. -/
noncomputable abbrev monoidRingObj : GradedObject I (ModuleCat.{0} ℤ) :=
  fun _ => 𝟙_ (ModuleCat.{0} ℤ)

/-- The product of the monoid ring: on the summand of bidegree `(i, j)` it is the
multiplication `ℤ ⊗ ℤ ⟶ ℤ`, with values in degree `i + j`. -/
noncomputable def monoidRingMul : monoidRingObj I ⊗ monoidRingObj I ⟶ monoidRingObj I :=
  fun _ => GradedObject.Monoidal.tensorObjDesc fun _ _ _ => (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom

/-- The unit of the monoid ring: the identity of `ℤ` in degree `0`; in the other degrees the
unit object of graded abelian groups is zero. -/
noncomputable def monoidRingOne : 𝟙_ (GradedObject I (ModuleCat.{0} ℤ)) ⟶ monoidRingObj I :=
  fun n => if h : n = 0 then (GradedObject.singleObjApplyIsoOfEq 0 (𝟙_ (ModuleCat.{0} ℤ)) n h).hom
    else (GradedObject.Monoidal.isInitialTensorUnitApply n h).to _

/-- In degree `0` the unit of the monoid ring is the canonical isomorphism of the unit object
of graded abelian groups with `ℤ`. -/
lemma monoidRingOne_zero :
    monoidRingOne I 0 =
      (GradedObject.Monoidal.tensorUnit₀ (I := I) (C := ModuleCat.{0} ℤ)).hom := by
  simp [monoidRingOne, GradedObject.Monoidal.tensorUnit₀]
  rfl

/-- On the summand of bidegree `(i, j)` the product of the monoid ring is the multiplication
`ℤ ⊗ ℤ ⟶ ℤ`: `t^i · t^j = t^(i + j)`. -/
@[reassoc]
lemma ι_monoidRingMul (i j n : I) (h : i + j = n) :
    GradedObject.Monoidal.ιTensorObj (monoidRingObj I) (monoidRingObj I) i j n h ≫
      monoidRingMul I n = (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom :=
  GradedObject.Monoidal.ι_tensorObjDesc _ i j h

/-- The monoid ring `ℤ[I]` with its grading by `I`, as a monoid object of graded abelian
groups. -/
noncomputable def monoidRing : Mon (GradedObject I (ModuleCat.{0} ℤ)) :=
  @Mon.mk _ _ _ (monoidRingObj I)
    { one := monoidRingOne I
      mul := monoidRingMul I
      one_mul := by
        rw [← Iso.inv_comp_eq_id]
        funext n
        change (GradedObject.Monoidal.leftUnitor (monoidRingObj I)).inv n ≫
          (monoidRingOne I ▷ monoidRingObj I) n ≫ monoidRingMul I n = 𝟙 _
        rw [GradedObject.Monoidal.leftUnitor_inv_apply]
        simp only [Category.assoc]
        erw [GradedObject.Monoidal.ι_tensorHom_assoc]
        rw [ι_monoidRingMul, monoidRingOne_zero]
        have e : (𝟙 (monoidRingObj I) : monoidRingObj I ⟶ monoidRingObj I) n =
            𝟙 (monoidRingObj I n) := rfl
        rw [e, tensorHom_id, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight,
          Category.id_comp]
        exact (λ_ (𝟙_ (ModuleCat.{0} ℤ))).inv_hom_id
      mul_one := by
        rw [← Iso.inv_comp_eq_id]
        funext n
        change (GradedObject.Monoidal.rightUnitor (monoidRingObj I)).inv n ≫
          (monoidRingObj I ◁ monoidRingOne I) n ≫ monoidRingMul I n = 𝟙 _
        rw [GradedObject.Monoidal.rightUnitor_inv_apply]
        simp only [Category.assoc]
        erw [GradedObject.Monoidal.ι_tensorHom_assoc]
        rw [ι_monoidRingMul, monoidRingOne_zero]
        have e : (𝟙 (monoidRingObj I) : monoidRingObj I ⟶ monoidRingObj I) n =
            𝟙 (monoidRingObj I n) := rfl
        rw [e, id_tensorHom, ← whiskerLeft_comp_assoc, Iso.inv_hom_id, whiskerLeft_id,
          Category.id_comp, unitors_equal]
        exact (ρ_ (𝟙_ (ModuleCat.{0} ℤ))).inv_hom_id
      mul_assoc := by
        funext n
        change (monoidRingMul I ▷ monoidRingObj I) n ≫ monoidRingMul I n =
          (GradedObject.Monoidal.associator _ _ _).hom n ≫
            (monoidRingObj I ◁ monoidRingMul I) n ≫ monoidRingMul I n
        apply GradedObject.Monoidal.tensorObj₃'_ext
        intro i₁ i₂ i₃ h
        rw [GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc,
          GradedObject.Monoidal.ιTensorObj₃'_eq _ _ _ i₁ i₂ i₃ n h _ rfl,
          GradedObject.Monoidal.ιTensorObj₃_eq _ _ _ i₁ i₂ i₃ n h _ rfl]
        simp only [Category.assoc]
        erw [GradedObject.Monoidal.ι_tensorHom_assoc, GradedObject.Monoidal.ι_tensorHom_assoc]
        rw [ι_monoidRingMul, ι_monoidRingMul]
        have e₁ : (𝟙 (monoidRingObj I) : monoidRingObj I ⟶ monoidRingObj I) i₁ =
            𝟙 (monoidRingObj I i₁) := rfl
        have e₃ : (𝟙 (monoidRingObj I) : monoidRingObj I ⟶ monoidRingObj I) i₃ =
            𝟙 (monoidRingObj I i₃) := rfl
        rw [e₁, e₃, tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc, ι_monoidRingMul,
          ← whiskerLeft_comp_assoc, ι_monoidRingMul]
        monoidal_coherence }

/-- A map of the graded group of the monoid ring to itself that commutes with multiplication
on the left is given by the same map `ℤ ⟶ ℤ` in the degrees `j` and `i + j`. -/
lemma monoidRing_hom_eq (φ : monoidRingObj I ⟶ monoidRingObj I)
    (hφ : monoidRingMul I ≫ φ = monoidRingObj I ◁ φ ≫ monoidRingMul I) (i j m : I)
    (h : i + j = m) : φ m = φ j := by
  have h1 := congrArg
    (fun g => GradedObject.Monoidal.ιTensorObj (monoidRingObj I) (monoidRingObj I) i j m h ≫ g)
    (congrFun hφ m)
  have h2 : GradedObject.Monoidal.ιTensorObj (monoidRingObj I) (monoidRingObj I) i j m h ≫
      (monoidRingMul I ≫ φ) m = (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ φ m :=
    ι_monoidRingMul_assoc I i j m h (φ m)
  have h3 : GradedObject.Monoidal.ιTensorObj (monoidRingObj I) (monoidRingObj I) i j m h ≫
      (monoidRingObj I ◁ φ ≫ monoidRingMul I) m =
        (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ φ j := by
    change GradedObject.Monoidal.ιTensorObj (monoidRingObj I) (monoidRingObj I) i j m h ≫
      (monoidRingObj I ◁ φ) m ≫ monoidRingMul I m = _
    erw [GradedObject.Monoidal.ι_tensorHom_assoc]
    rw [ι_monoidRingMul]
    have e : (𝟙 (monoidRingObj I) : monoidRingObj I ⟶ monoidRingObj I) i =
        𝟙 (monoidRingObj I i) := rfl
    rw [e, id_tensorHom]
    exact leftUnitor_naturality (φ j)
  have h4 : (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ φ m = (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom ≫ φ j :=
    h2.symm.trans (h1.trans h3)
  exact (cancel_epi (λ_ (𝟙_ (ModuleCat.{0} ℤ))).hom).1 h4

end CategoryTheory.GradedModuleObject
