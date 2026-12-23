/-
The unit cells of a monoidal homomorphism are determined by one of them.
-/
import Canon.Lemmas.Supplements.DrinfeldCentre.WhiskerBijections
import Canon.Lemmas.FurtherProofs.EmergentFermions.Morita.HomomorphismUnit

/-!
# The unit cells of a monoidal homomorphism

Let `F` be a homomorphism between monoidal bicategories with a comparison `χ` of tensor products, an
equivalence `ι : 1 ⟶ F 1` and associativity cells.  The axiom (HTA2) determines the left and right
unit cells from the left unit cell at the unit (`rightUnitCell_unique`, `leftUnitCell_unique`), and
every left unit cell at the unit that is natural there extends to unit cells (`exists_unitCells`).
-/

universe w₁ w₂ v₁ v₂ u₁ u₂

open CategoryTheory Bicategory TensorComparison
open FurtherNotions.UnitUnique (isEquivalence_assocApp isEquivalence_lApp isEquivalence_rApp)
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

namespace Supplements

variable {M : Type u₁} [Bicategory.{w₁, v₁} M] {M' : Type u₂} [Bicategory.{w₂, v₂} M'] {F : M ⥤ᵖ M'}

section Unique

variable {S : TensorAssociator M} {S' : TensorAssociator M'} {U : TensorUnit S} {U' : TensorUnit S'}
  {χ : (F.prod F).comp S'.tensor ⟶ S.tensor.comp F} {ι : U'.unit ⟶ F.obj U.unit}
  {ω : ∀ A B C, AssocCell χ A B C} {γ γ' : ∀ A, LeftUnitCell χ ι A}
  {δ δ' : ∀ A, RightUnitCell χ ι A} {ν : TwoUnitors U} {ν' : TwoUnitors U'}
  (hχ : ∀ A B, Bicategory.IsEquivalence (χApp χ A B)) (hι : Bicategory.IsEquivalence ι)

include hχ hι

/-- The left unit cell at the unit determines the right unit cells. -/
theorem rightUnitCell_unique (h : HTA2 χ ι ω γ δ ν ν') (h' : HTA2 χ ι ω γ' δ' ν ν')
    (e : γ U.unit = γ' U.unit) : δ = δ' := by
  funext A
  have e₁ := (h A U.unit).trans (h' A U.unit).symm
  simp only [hta2Left, γFig, e, bicategoricalComp] at e₁
  replace e₁ := (cancel_mono _).1 ((cancel_epi _).1 ((cancel_epi _).1 ((cancel_epi _).1
    ((cancel_epi _).1 e₁))))
  have hr : Bicategory.IsEquivalence (U'.rInvApp (F.obj A)) :=
    ⟨_, ⟨(U'.rCounitIso _).symm⟩, ⟨U'.rUnitIso _⟩⟩
  have hr' : Bicategory.IsEquivalence (F.map (U.rInvApp A)) := isEquivalence_map F
    ⟨_, ⟨(U.rCounitIso _).symm⟩, ⟨U.rUnitIso _⟩⟩
  have e₂ := (bijective_whiskerRightIso ((hχ _ _).comp ((isEquivalence_map F
    (isEquivalence_assocApp _ _ _)).comp (isEquivalence_map F
      (SymBicatGeneral.isEquivalence_tensorHom S (.id A) (isEquivalence_lApp _ _))))) _ _).1
    (Iso.ext e₁)
  have e₃ : δFig χ ι δ A = δFig χ ι δ' A :=
    (bijective_tensorHomIso_right U' hι (Iso.refl _) _ _ _).1
      (Iso.ext ((cancel_mono _).1 (congrArg Iso.hom e₂)))
  have e₄ := (cancel_epi _).1 ((cancel_epi _).1 ((cancel_epi _).1 (congrArg Iso.hom e₃)))
  have e₅ := (bijective_whiskerLeftIso hr _ _).1 (Iso.ext e₄)
  have e₆ := (bijective_whiskerRightIso hr' _ _).1
    (Iso.ext ((cancel_mono _).1 (congrArg Iso.hom e₅)))
  exact Iso.symm_eq_iff.1 e₆

/-- The right unit cell at the unit determines the left unit cells. -/
theorem leftUnitCell_unique (h : HTA2 χ ι ω γ δ ν ν') (h' : HTA2 χ ι ω γ' δ' ν ν')
    (e : δ U.unit = δ' U.unit) : γ = γ' := by
  funext B
  have e₁ := (h U.unit B).trans (h' U.unit B).symm
  simp only [hta2Left, δFig, e, bicategoricalComp] at e₁
  repeat replace e₁ := (cancel_epi _).1 e₁
  replace e₁ := (cancel_mono _).1 e₁
  have hr : Bicategory.IsEquivalence (U'.rInvApp (F.obj U.unit)) :=
    ⟨_, ⟨(U'.rCounitIso _).symm⟩, ⟨U'.rUnitIso _⟩⟩
  let T (g : ∀ B, LeftUnitCell χ ι B) := S'.tensorIso13
    (λ_ (𝟙 (F.obj U.unit) ≫ 𝟙 (F.obj U.unit)) ≪≫ λ_ (𝟙 (F.obj U.unit))).symm (g B)
  have e₂ : whiskerRightIso (T γ).symm (χApp χ U.unit B) =
      whiskerRightIso (T γ').symm (χApp χ U.unit B) :=
    (bijective_whiskerLeftIso ((SymBicatGeneral.isEquivalence_tensorHom S' hr (.id _)).comp
      (isEquivalence_assocApp _ _ _)) _ _).1 (Iso.ext e₁)
  have e₃ : T γ = T γ' := Iso.symm_eq_iff.1 ((bijective_whiskerRightIso (hχ _ _) _ _).1 e₂)
  exact (bijective_tensorHomIso_left U' hι (Iso.refl _) _ _ _).1
    (Iso.ext ((cancel_mono _).1 (congrArg Iso.hom e₃)))

/-- The left unit cells are determined by the right unit cell at the unit. -/
theorem middleTriangle_unique_left {B : M} {g g' : U'.lApp (F.obj B) ≅ leftEdge χ ι B}
    {d : rightEdge χ ι U.unit ≅ U'.rApp (F.obj U.unit)} (h : MiddleTriangle ω hχ ν ν' g d)
    (h' : MiddleTriangle ω hχ ν ν' g' d) : g = g' :=
  (bijective_tensorHomIso_left U' hι (Iso.refl _) (Iso.refl _) _ _).1
    ((bijective_whiskerLeftIso (isEquivalence_assocApp _ _ _) _ _).1
      (Iso.ext ((cancel_mono _).1 (congrArg Iso.hom (h.trans h'.symm)))))

end Unique

section Exists

variable {MB : MonoidalBicategory M} {MB' : MonoidalBicategory M'}
  {χ : Bicategory.Equivalence ((F.prod F).comp MB'.tensor) (MB.tensor.comp F)}
  {ι : MB'.tensorUnit.unit ⟶ F.obj MB.tensorUnit.unit} (hι : Bicategory.IsEquivalence ι)
  {ω : ∀ x y z, AssocCell (S := MB.toTensorAssociator) (S' := MB'.toTensorAssociator) χ.hom x y z}
  (hω : AssocCellNatural χ.hom ω)
  (hχ : ∀ A B, Bicategory.IsEquivalence (χApp χ.hom A B))

include hι hω

/-- The unit cells of a monoidal homomorphism from one of them. -/
theorem exists_unitCells (γ₀ : LeftUnitCell χ.hom ι MB.tensorUnit.unit)
    (hγ₀ : SquareComm (MB'.tensorUnit.lNat (F.map (𝟙 MB.tensorUnit.unit)))
      (leftEdgeNat χ.hom ι (𝟙 MB.tensorUnit.unit)) γ₀.hom γ₀.hom) :
    ∃ (γ : ∀ x, LeftUnitCell χ.hom ι x) (δ : ∀ x, RightUnitCell χ.hom ι x),
      γ MB.tensorUnit.unit = γ₀ ∧ LeftUnitCellNatural χ.hom ι γ ∧ RightUnitCellNatural χ.hom ι δ ∧
      (∀ B, MiddleTriangle ω hχ MB.twoUnitors MB'.twoUnitors (γ B) (δ MB.tensorUnit.unit)) ∧
      ∀ A, MiddleTriangle ω hχ MB.twoUnitors MB'.twoUnitors (γ MB.tensorUnit.unit) (δ A) := by
  obtain ⟨δ, hδ, tδ⟩ := exists_rightUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω γ₀ hγ₀
  obtain ⟨γ, hγ, tγ⟩ := exists_leftUnitCell hχ MB.twoUnitors MB'.twoUnitors hι hω
    (δ MB.tensorUnit.unit)
  obtain rfl : γ MB.tensorUnit.unit = γ₀ := middleTriangle_unique_left hχ hι (tγ _) (tδ _)
  exact ⟨γ, δ, rfl, hγ, hδ, tγ, tδ⟩

/-- The axiom (HTA2) follows from the triangles at the unit. -/
theorem hta2_of_middleTriangle (h : HTA1 χ.hom ω MB.pentagonator MB'.pentagonator)
    {γ : ∀ x, LeftUnitCell χ.hom ι x} {δ : ∀ x, RightUnitCell χ.hom ι x}
    (hγ : LeftUnitCellNatural χ.hom ι γ) (hδ : RightUnitCellNatural χ.hom ι δ)
    (tγ : ∀ B, MiddleTriangle ω hχ MB.twoUnitors MB'.twoUnitors (γ B) (δ MB.tensorUnit.unit))
    (tδ : ∀ A, MiddleTriangle ω hχ MB.twoUnitors MB'.twoUnitors (γ MB.tensorUnit.unit) (δ A)) :
    HTA2 χ.hom ι ω γ δ MB.twoUnitors MB'.twoUnitors := by
  obtain ⟨ι', ⟨η⟩, ⟨ε⟩⟩ := hι
  let H : MonoidalHomomorphismData MB.tensorUnit MB'.tensorUnit :=
    { toPseudofunctor := F
      χ := χ
      ι := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
      ω := ω
      ω_naturality := hω
      γ := γ
      γ_naturality := hγ
      δ := δ
      δ_naturality := hδ }
  exact H.hta2_of_middleOver (MonoidalHomomorphismData.middleOver_id h
    (fun B => MonoidalHomomorphismData.middleOver_of_triangle (H := H) hχ (tγ B))
    fun A => MonoidalHomomorphismData.middleOver_of_triangle (H := H) hχ (tδ A))

end Exists

end Supplements
