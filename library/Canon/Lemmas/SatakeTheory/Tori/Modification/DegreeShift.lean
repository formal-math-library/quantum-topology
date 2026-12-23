import Canon.Lemmas.SatakeTheory.Tori.Modification.CharacterLines
import Canon.Lemmas.SatakeTheory.Tori.Modification.DiagonalTorsor

/-!
# Twists at points shift degrees

The twist of a torsor at a point `x` of a curve by the torsor of `O(x)` shifts the degree along a
character by the power by which the multiplicative group acts through this character.

## Main definitions

* `SatakeTheory.Tori.translation`: translations of a commutative group through a homomorphism.

## Main results

* `SatakeTheory.Tori.hasFibreDegree_twist`: the degrees of a twist at a point.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor AlgebraicGeometry.TrivialisedTorsor
open AlgebraicGeometry.Autoduality LanglandsTheory.BunPicard
open ClassicalLanglands.ClassifyingStack (multiplicativeGroup)
open scoped MonObj

namespace SatakeTheory.Tori

section Translation

variable {C : Type*} [Category* C] [CartesianMonoidalCategory C] {G G' O : C} [MonObj G]
  (l : G' ⟶ G)

/-- The translations of a group through a homomorphism, as a map from the product. -/
def translation : G ⊗ G' ⟶ G :=
  fst G G' * (snd G G' ≫ l)

instance [BraidedCategory C] [IsCommMonObj G] [MonObj G'] [IsMonHom l] :
    IsMonHom (translation l) :=
  inferInstanceAs (IsMonHom (lift (fst G G') (snd G G' ≫ l) ≫ μ))

theorem lift_id_one_translation [MonObj G'] [IsMonHom l] :
    lift (𝟙 G) 1 ≫ translation l = 𝟙 G := by
  simp [translation, MonObj.comp_mul]

@[reassoc]
theorem lift_one_id_translation : lift 1 (𝟙 G') ≫ translation l = l := by
  simp [translation, MonObj.comp_mul]

end Translation

attribute [local instance] flat_hopfGroup locallyOfFinitePresentation_hopfGroup

variable {k : Type u} [Field k] [IsAlgClosed k] {X S : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {D : OffDiagonal X (multiplicativeGroup k)}
  (hD : Scheme.LineClass.mk _ D.torsor.isInvertible_characterLine = (graphIdealClass (𝟙 X))⁻¹)
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffineHom G.hom] [Flat G.hom]
  [LocallyOfFinitePresentation G.hom] {ρ : G ⊗ multiplicativeGroup k ⟶ G} [IsMonHom ρ]
  (hρ : lift (𝟙 G) 1 ≫ ρ = 𝟙 G)

include hD hρ

/-- **The twist at a point shifts the degree along a character.** -/
theorem hasFibreDegree_twist {χ : G ⟶ multiplicativeGroup k} [IsMonHom χ] {n : ℤ}
    (h : lift 1 (𝟙 _) ≫ ρ ≫ χ = power k n) {P : SchemeTorsor G (X ⊗ S)} {d : ℤ}
    (hd : HasFibreDegree (inducedAlong χ P).characterLine d) (x : S ⟶ X) :
    HasFibreDegree (inducedAlong χ (twist ρ P (D.atPoint x))).characterLine (d + n) := by
  have h₁ : IsDegreeClass (lineClassAlong χ P) d := ⟨_, _, rfl, hd⟩
  have h₂ := h₁.mul ((isDegreeClass_atPoint hD x).zpow n)
  rw [mul_one, ← lineClassAlong_power, ← lineClassAlong_twist hρ χ h] at h₂
  exact h₂.hasFibreDegree rfl

end SatakeTheory.Tori

end
