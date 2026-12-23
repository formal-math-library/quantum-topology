import Canon.Lemmas.ClassicalLanglands.BunUnipotent.BorelPoints
import Canon.Lemmas.LanglandsTheory.Tori.CocharacterPoint
import Canon.Lemmas.LanglandsStatement.RankOne.Rigidified.MultiplicativePoints

/-!
# The values of a character at points of a group over an algebra

A character of an affine group has a value at every point over an algebra, a unit.  It is
multiplicative and natural, and at the value of a cocharacter at a unit it is the power of the unit
by the pairing.

## Main definitions

* `SatakeTheory.Tori.characterAt χ g`: the value.

## Main results

* `SatakeTheory.Tori.characterAt_mul`, `characterAt_testHom`, `characterAt_cocharacterPoint`.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory
open scoped MonObj

namespace SatakeTheory.Tori

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  (χ : AddMonoidAlgebra k ℤ →ₐc[k] H) {R R' : CommAlgCat.{u} k}

variable (R) in
/-- The functions of an algebra as functions on its test scheme. -/
abbrev testFunctions : (R : Type u) ≃+* Γ((testScheme R).left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv

/-- They pull back along maps of algebras. -/
theorem testFunctions_map (ψ : R ⟶ R') (r : R) :
    (testHom ψ).left.appTop (testFunctions R r) = testFunctions R' (ψ.hom r) :=
  (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality
    (CommRingCat.ofHom ψ.hom.toRingHom)) r).symm

/-- The value of a character at a point of the group. -/
def characterAt (g : testScheme R ⟶ hopfGroup k H) : R :=
  algHomEquivSpec.symm g (χ (AddMonoidAlgebra.single 1 1))

/-- It is the function of the image of the point in the multiplicative group. -/
theorem coordinate_comp_character (g : testScheme R ⟶ hopfGroup k H) :
    MultiplicativePoint.coordinate (g ≫ algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)) =
      testFunctions R (characterAt χ g) := by
  obtain ⟨f, rfl⟩ := algHomEquivSpec.surjective g
  rw [← algHomEquivSpec_comp, characterAt, Equiv.symm_apply_apply]
  exact (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom
    (f.comp (χ : AddMonoidAlgebra k ℤ →ₐ[k] H)).toRingHom))
      (AddMonoidAlgebra.single (1 : ℤ) (1 : k))).symm

/-- The value at a product. -/
theorem characterAt_mul (g g' : testScheme R ⟶ hopfGroup k H) :
    characterAt χ (g * g') = characterAt χ g * characterAt χ g' := by
  have := HopfAlgebra.BorelTorus.isMonHom_algHomEquivSpec χ
  refine (testFunctions R).injective ?_
  rw [map_mul, ← coordinate_comp_character, ← coordinate_comp_character,
    ← coordinate_comp_character, ← MultiplicativePoint.coordinate_mul]
  exact congrArg _ (MonObj.mul_comp _ _ _)

/-- The values are units. -/
theorem isUnit_characterAt (g : testScheme R ⟶ hopfGroup k H) : IsUnit (characterAt χ g) := by
  have h := MultiplicativePoint.isUnit_coordinate
    (g ≫ algHomEquivSpec (χ : AddMonoidAlgebra k ℤ →ₐ[k] H))
  rw [coordinate_comp_character] at h
  exact (isUnit_map_iff _ _).1 h

/-- Values are natural in the algebra. -/
theorem characterAt_testHom (ψ : R ⟶ R') (g : testScheme R ⟶ hopfGroup k H) :
    characterAt χ (testHom ψ ≫ g) = ψ.hom (characterAt χ g) := by
  obtain ⟨f, rfl⟩ := algHomEquivSpec.surjective g
  rw [testHom_eq_algHomEquivSpec, ← algHomEquivSpec_comp, characterAt, characterAt,
    Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

variable [IsAlgClosed k] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {l : Λ →+ ℤ} {n : ℤ}

/-- **The value at that of a cocharacter** is the power of their pairing. -/
theorem characterAt_cocharacterPoint
    (hn : P.cocharacterHom l (χ (AddMonoidAlgebra.single 1 1)) = AddMonoidAlgebra.single n 1)
    (v : (R : Type u)ˣ) :
    characterAt χ (GrassmannianPoint.cocharacterPoint P l v) = (v ^ n : (R : Type u)ˣ) := by
  rw [GrassmannianPoint.cocharacterPoint, testHom_eq_algHomEquivSpec]
  refine (congrArg (fun f : H →ₐ[k] R => f (χ (AddMonoidAlgebra.single 1 1)))
    (algHomEquivSpec.symm_apply_apply _)).trans ?_
  refine (congrArg (AddMonoidAlgebra.lift k R ℤ
    ((Units.coeHom R).comp (zpowersHom (R : Type u)ˣ v))) hn).trans ?_
  rw [AddMonoidAlgebra.lift_single, one_smul]
  rfl

end SatakeTheory.Tori

end
