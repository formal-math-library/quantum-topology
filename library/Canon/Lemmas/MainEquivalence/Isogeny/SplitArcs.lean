import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.MainEquivalence.Groups.ProductRoots
import Canon.MainEquivalence.IsogenyHom

/-!
# Arcs of a product of two groups

An arc of a product of two affine groups is the product of an arc of the first factor and an arc of
the second one, and these two commute.  So up to arcs that commute with a factor all arcs come from
that factor.

## Main definitions and results

* `MainEquivalence.SplitsArcs`: arcs are products of such arcs.
* `MainEquivalence.splitsArcs_leftFactor`, `MainEquivalence.splitsArcs_rightFactor`: the two factors
  of a product.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra LanglandsStatement
open FDComod (includeLeftBialgHom includeRightBialgHom)
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (isogenyHom)
open scoped MonObj TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [CommRing H₁] [HopfAlgebra k H₁] [CommRing H₂]
  [HopfAlgebra k H₂]

/-- Over algebraically closed fields the arcs of the second group are products of arcs of the first
one and of arcs that commute with its image. -/
def SplitsArcs (φ : H₂ →ₐc[k] H₁) (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom] : Prop :=
  ∀ {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K] {D : PuncturedDiscData X},
    D.punctured = ∅ → D.points.card = 1 → (D.algebra ≅ CommAlgCat.of k K) →
    ∀ a : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H₂,
      ∃ (b : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H₁)
        (z : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H₂),
        (b ≫ isogenyHom φ) * z = a ∧
          ∀ {T : Over (Spec (CommRingCat.of k))} (t : T ⟶ testScheme (functionsFunctor.obj D))
            (c : T ⟶ hopfGroup k H₁), Commute (t ≫ z) (c ≫ isogenyHom φ)

section Points

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {T : Over (Spec (CommRingCat.of k))}

/-- Points of a product of groups are equal when their components are. -/
theorem eq_of_comp_include_eq {x y : T ⟶ hopfGroup k (H₁ ⊗[k] H₂)}
    (h₁ : x ≫ isogenyHom (includeLeftBialgHom k H₁ H₂) =
      y ≫ isogenyHom (includeLeftBialgHom k H₁ H₂))
    (h₂ : x ≫ isogenyHom (includeRightBialgHom k H₁ H₂) =
      y ≫ isogenyHom (includeRightBialgHom k H₁ H₂)) : x = y := by
  refine (cancel_mono (specTensorIso (k := k) H₁ H₂).hom).1
    (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_)
  · rw [Category.assoc, Category.assoc, specTensorIso_hom_fst]
    exact h₁
  · rw [Category.assoc, Category.assoc, specTensorIso_hom_snd]
    exact h₂

/-- The first component of a point of the first factor. -/
theorem comp_leftFactor_comp_includeLeft (x : T ⟶ hopfGroup k H₁) :
    (x ≫ isogenyHom (leftFactor k H₁ H₂)) ≫ isogenyHom (includeLeftBialgHom k H₁ H₂) = x := by
  have h : (leftFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₁).comp
      (includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂) = .id k H₁ :=
    AlgHom.ext fun a => (leftFactor_tmul a 1).trans (by simp)
  rw [Category.assoc, ← algHomEquivSpec_comp, h, algHomEquivSpec_id]
  exact Category.comp_id x

/-- The second component of a point of the first factor. -/
theorem comp_leftFactor_comp_includeRight (x : T ⟶ hopfGroup k H₁) :
    (x ≫ isogenyHom (leftFactor k H₁ H₂)) ≫ isogenyHom (includeRightBialgHom k H₁ H₂) = 1 := by
  have h : (leftFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₁).comp
      (includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂) =
        (1 : WithConv (H₂ →ₐ[k] H₁)).ofConv :=
    AlgHom.ext fun b => (leftFactor_tmul 1 b).trans (Algebra.algebraMap_eq_smul_one _).symm
  rw [Category.assoc, ← algHomEquivSpec_comp, h, algHomEquivSpec_one]
  exact MonObj.comp_one x

/-- The first component of a point of the second factor. -/
theorem comp_rightFactor_comp_includeLeft (x : T ⟶ hopfGroup k H₂) :
    (x ≫ isogenyHom (rightFactor k H₁ H₂)) ≫ isogenyHom (includeLeftBialgHom k H₁ H₂) = 1 := by
  have h : (rightFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₂).comp
      (includeLeftBialgHom k H₁ H₂ : H₁ →ₐ[k] H₁ ⊗[k] H₂) =
        (1 : WithConv (H₁ →ₐ[k] H₂)).ofConv :=
    AlgHom.ext fun a => (rightFactor_tmul a 1).trans (Algebra.algebraMap_eq_smul_one _).symm
  rw [Category.assoc, ← algHomEquivSpec_comp, h, algHomEquivSpec_one]
  exact MonObj.comp_one x

/-- The second component of a point of the second factor. -/
theorem comp_rightFactor_comp_includeRight (x : T ⟶ hopfGroup k H₂) :
    (x ≫ isogenyHom (rightFactor k H₁ H₂)) ≫ isogenyHom (includeRightBialgHom k H₁ H₂) = x := by
  have h : (rightFactor k H₁ H₂ : H₁ ⊗[k] H₂ →ₐ[k] H₂).comp
      (includeRightBialgHom k H₁ H₂ : H₂ →ₐ[k] H₁ ⊗[k] H₂) = .id k H₂ :=
    AlgHom.ext fun b => (rightFactor_tmul 1 b).trans (by simp)
  rw [Category.assoc, ← algHomEquivSpec_comp, h, algHomEquivSpec_id]
  exact Category.comp_id x

/-- The two factors of a product commute. -/
theorem commute_comp_leftFactor_comp_rightFactor (x : T ⟶ hopfGroup k H₁)
    (y : T ⟶ hopfGroup k H₂) :
    Commute (x ≫ isogenyHom (leftFactor k H₁ H₂)) (y ≫ isogenyHom (rightFactor k H₁ H₂)) := by
  refine eq_of_comp_include_eq ?_ ?_
  · rw [MonObj.mul_comp, MonObj.mul_comp, comp_rightFactor_comp_includeLeft, mul_one, one_mul]
  · rw [MonObj.mul_comp, MonObj.mul_comp, comp_leftFactor_comp_includeRight, mul_one, one_mul]

/-- A point of a product is the product of its components. -/
theorem comp_include_comp_factor_mul (a : T ⟶ hopfGroup k (H₁ ⊗[k] H₂)) :
    ((a ≫ isogenyHom (includeLeftBialgHom k H₁ H₂)) ≫ isogenyHom (leftFactor k H₁ H₂)) *
      ((a ≫ isogenyHom (includeRightBialgHom k H₁ H₂)) ≫ isogenyHom (rightFactor k H₁ H₂)) =
        a := by
  refine eq_of_comp_include_eq ?_ ?_
  · rw [MonObj.mul_comp, comp_rightFactor_comp_includeLeft, mul_one,
      comp_leftFactor_comp_includeLeft]
  · rw [MonObj.mul_comp, comp_leftFactor_comp_includeRight, one_mul,
      comp_rightFactor_comp_includeRight]

end Points

variable (X : Over (Spec (CommRingCat.of k))) [IsProper X.hom]

/-- **Arcs of a product split** over the first factor. -/
theorem splitsArcs_leftFactor : SplitsArcs (leftFactor k H₁ H₂) X := fun _ _ _ a =>
  ⟨a ≫ isogenyHom (includeLeftBialgHom k H₁ H₂),
    (a ≫ isogenyHom (includeRightBialgHom k H₁ H₂)) ≫ isogenyHom (rightFactor k H₁ H₂),
    comp_include_comp_factor_mul a, fun t c => by
      rw [← Category.assoc]
      exact (commute_comp_leftFactor_comp_rightFactor c _).symm⟩

/-- **Arcs of a product split** over the second factor. -/
theorem splitsArcs_rightFactor : SplitsArcs (rightFactor k H₁ H₂) X := fun _ _ _ a =>
  ⟨a ≫ isogenyHom (includeRightBialgHom k H₁ H₂),
    (a ≫ isogenyHom (includeLeftBialgHom k H₁ H₂)) ≫ isogenyHom (leftFactor k H₁ H₂),
    (commute_comp_leftFactor_comp_rightFactor _ _).symm.eq.trans (comp_include_comp_factor_mul a),
    fun t c => by
      rw [← Category.assoc]
      exact commute_comp_leftFactor_comp_rightFactor _ c⟩

end MainEquivalence

end
