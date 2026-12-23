/-
Sections of the adjoint bundle of the trivial torsor with prescribed values at the unit.
-/
import Canon.Lemmas.AlgebraicGeometry.Hamiltonian.SpecialLinearLie
import Canon.Lemmas.StatementNotions.TrivialTorsorSection
import Mathlib.Algebra.Lie.BaseChange

/-!
# Sections of the adjoint bundle of the trivial torsor

On the trivial torsor `Y × G` every tangent vector `ξ` at the unit gives the section
`(y, g) ↦ Ad(g⁻¹) ξ` of the adjoint bundle, whose value at the unit is `ξ`.

## Main results

* `StatementNotions.AdjointSectionBracketSanity.exists_section_value_unit`
* `StatementNotions.AdjointSectionBracketSanity.exists_upper_lower`: for `SL₂` on the point.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry TensorProduct
open WithConv HopfAlgebra ClassicalLanglands
open scoped MonObj

namespace StatementNotions.AdjointSectionBracketSanity

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]

/-- A map of coefficient algebras respects the brackets of functions with values in the Lie
algebra. -/
theorem rTensor_lie {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
    (φ : A →ₐ[k] B) (z w : A ⊗[k] PointDerivation k H) :
    φ.toLinearMap.rTensor _ ⁅z, w⁆ = ⁅φ.toLinearMap.rTensor _ z, φ.toLinearMap.rTensor _ w⁆ := by
  induction z with
  | zero =>
    rw [map_zero, show ⁅(0 : A ⊗[k] PointDerivation k H), w⁆ = 0 from zero_lie w, map_zero]
    exact (zero_lie (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ w)).symm
  | add x y hx hy =>
    rw [show ⁅x + y, w⁆ = ⁅x, w⁆ + ⁅y, w⁆ from add_lie x y w, map_add, map_add, hx, hy]
    exact (add_lie (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ x)
      (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ y)
      (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ w)).symm
  | tmul a ξ =>
    induction w with
    | zero =>
      rw [show ⁅a ⊗ₜ[k] ξ, (0 : A ⊗[k] PointDerivation k H)⁆ = 0 from lie_zero (a ⊗ₜ[k] ξ),
        map_zero]
      exact (lie_zero (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ (a ⊗ₜ[k] ξ))).symm
    | add x y hx hy =>
      rw [show ⁅a ⊗ₜ[k] ξ, x + y⁆ = ⁅a ⊗ₜ[k] ξ, x⁆ + ⁅a ⊗ₜ[k] ξ, y⁆ from
        lie_add (a ⊗ₜ[k] ξ) x y, map_add, map_add, hx, hy]
      exact (lie_add (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ (a ⊗ₜ[k] ξ))
        (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ x)
        (show B ⊗[k] PointDerivation k H from φ.toLinearMap.rTensor _ y)).symm
    | tmul b ζ => simp [LieAlgebra.ExtendScalars.bracket_tmul]

variable {Y : Over (Spec (CommRingCat.of k))}
  [Flat ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]
  [LocallyOfFinitePresentation ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))).hom]

variable (H Y) in
/-- The trivial torsor. -/
abbrev trivialTorsor : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y :=
  SchemeTorsor.trivial _ Y

variable (H Y) in
/-- The unit section `y ↦ (y, 1)`. -/
def unitSection : Y ⟶ (trivialTorsor H Y).tot :=
  lift (𝟙 Y) (1 : Y ⟶ (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))

variable [Algebra.FiniteType k H]

/-- **Prescribed values at the unit.**  For every tangent vector `ξ` at the unit some section of
the adjoint bundle of the trivial torsor has the value `ξ` at the unit over every point of `Y`. -/
theorem exists_section_value_unit (ξ : PointDerivation k H) :
    ∃ s : Γ((trivialTorsor H Y).adjointBundle, ⊤),
      (SchemeTorsor.functionsMap (unitSection H Y)).toLinearMap.rTensor (PointDerivation k H)
          (SchemeTorsor.sectionFunction _ s) = 1 ⊗ₜ[k] ξ := by
  let E := trivialTorsor H Y
  let G := (Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))
  let σ : Y ⟶ E.tot := unitSection H Y
  obtain ⟨s, hs⟩ := exists_section_of_trivialisation E (snd Y G) (lift_snd _ _) ξ
  refine ⟨s, sectionForm_injective (k := k) (H := H) (LinearMap.ext fun x => ?_)⟩
  have h1 : toConv ((globalMap σ).comp ((globalPointsEquiv E.tot).symm (snd Y G)⁻¹).ofConv) =
      1 := by
    refine (globalPointsEquiv Y).injective ?_
    rw [map_one, ← comp_globalPointsEquiv, MulEquiv.apply_symm_apply]
    exact (GrpObj.comp_inv σ _).trans ((congrArg (·⁻¹) (lift_snd _ _)).trans inv_one)
  refine (LinearMap.congr_fun (sectionForm_rTensor (SchemeTorsor.functionsMap σ).toLinearMap
    (SchemeTorsor.sectionFunction E s)) x).trans ?_
  refine (globalMap_totalFunctions E σ _).symm.trans ((congrArg (globalMap σ) (hs x)).trans ?_)
  refine (congrArg (fun g : WithConv (H →ₐ[k] globalFunctions Y) =>
    g.ofConv (conjugatedForm ξ x)) h1).trans ?_
  refine (congrArg (algebraMap k (globalFunctions Y)) (counit_conjugatedForm ξ x)).trans ?_
  show _ = evalTensor k H (globalFunctions Y) (ξ ⊗ₜ[k] 1) x
  rw [evalTensor_tmul, Algebra.algebraMap_eq_smul_one]

open HopfAlgebra.SpecialLinearFunctions (tangentMatrix exists_tangent)

/-- `SL₂` is flat over `ℚ`. -/
instance flat_slTwo : Flat ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver
    (Spec (CommRingCat.of ℚ))).hom :=
  (HasRingHomProperty.Spec_iff (P := @Flat)).2 (RingHom.flat_algebraMap_iff.2
    (inferInstanceAs (Module.Flat ℚ (SpecialLinearFunctions ℚ 2))))

/-- `SL₂` is of finite presentation over `ℚ`. -/
instance locallyOfFinitePresentation_slTwo : LocallyOfFinitePresentation
    ((Spec (CommRingCat.of (SpecialLinearFunctions ℚ 2))).asOver (Spec (CommRingCat.of ℚ))).hom :=
  (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).2
    (RingHom.finitePresentation_algebraMap.2
      (Algebra.FinitePresentation.of_finiteType.1 inferInstance))

/-- The point over `ℚ`. -/
abbrev pointSpec : Over (Spec (CommRingCat.of ℚ)) :=
  Over.mk (𝟙 (Spec (CommRingCat.of ℚ)))

/-- The value at the unit of a function on the trivial `SL₂`-torsor on the point. -/
def valueAtUnit :
    totalSections pointSpec.hom (trivialTorsor (SpecialLinearFunctions ℚ 2) pointSpec).proj.left ⊤
        ⊗[ℚ] PointDerivation ℚ (SpecialLinearFunctions ℚ 2) →ₗ[ℚ]
      globalFunctions pointSpec ⊗[ℚ] PointDerivation ℚ (SpecialLinearFunctions ℚ 2) :=
  (SchemeTorsor.functionsMap (unitSection (SpecialLinearFunctions ℚ 2) pointSpec)
    ).toLinearMap.rTensor (PointDerivation ℚ (SpecialLinearFunctions ℚ 2))

/-- The value of a pointwise bracket is the bracket of the values. -/
theorem valueAtUnit_lie (z w : totalSections pointSpec.hom
    (trivialTorsor (SpecialLinearFunctions ℚ 2) pointSpec).proj.left ⊤
      ⊗[ℚ] PointDerivation ℚ (SpecialLinearFunctions ℚ 2)) :
    valueAtUnit ⁅z, w⁆ = ⁅valueAtUnit z, valueAtUnit w⁆ :=
  rTensor_lie _ z w

/-- A constant value determines the tangent vector. -/
theorem one_tmul_injective {a b : PointDerivation ℚ (SpecialLinearFunctions ℚ 2)}
    (e : (1 : globalFunctions pointSpec) ⊗ₜ[ℚ] a = 1 ⊗ₜ[ℚ] b) : a = b := by
  have : Nontrivial (globalFunctions pointSpec) :=
    (Scheme.ΓSpecIso (CommRingCat.of ℚ)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  apply (TensorProduct.lid ℚ (PointDerivation ℚ (SpecialLinearFunctions ℚ 2))).symm.injective
  refine Module.Flat.rTensor_preserves_injective_linearMap
    (Algebra.linearMap ℚ (globalFunctions pointSpec))
    (algebraMap ℚ (globalFunctions pointSpec)).injective ?_
  simpa using e

/-- Two sections have the upper and the lower nilpotent matrix as values at the unit. -/
theorem exists_upper_lower :
    ∃ (s s' : Γ((trivialTorsor (SpecialLinearFunctions ℚ 2) pointSpec).adjointBundle, ⊤))
      (ξ ζ : PointDerivation ℚ (SpecialLinearFunctions ℚ 2)),
      tangentMatrix ξ = !![0, 1; 0, 0] ∧ tangentMatrix ζ = !![0, 0; 1, 0] ∧
        valueAtUnit (SchemeTorsor.sectionFunction _ s) = 1 ⊗ₜ[ℚ] ξ ∧
        valueAtUnit (SchemeTorsor.sectionFunction _ s') = 1 ⊗ₜ[ℚ] ζ := by
  obtain ⟨ξ, hξ⟩ := exists_tangent (k := ℚ) (M := !![0, 1; 0, 0]) (by simp [Matrix.trace_fin_two])
  obtain ⟨ζ, hζ⟩ := exists_tangent (k := ℚ) (M := !![0, 0; 1, 0]) (by simp [Matrix.trace_fin_two])
  obtain ⟨s, hs⟩ := exists_section_value_unit (Y := pointSpec) ξ
  obtain ⟨s', hs'⟩ := exists_section_value_unit (Y := pointSpec) ζ
  exact ⟨s, s', ξ, ζ, hξ, hζ, hs, hs'⟩

end StatementNotions.AdjointSectionBracketSanity
