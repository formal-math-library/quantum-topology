import Canon.Lemmas.ClassicalLanglands.Coherent.Quasicoherent.Scale
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.LineClass
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DetPushforward.SectionIdealBaseChange
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.DetPushforward.Twist
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp

/-!
# Translates of the determinant of cohomology of a universal class

The determinant of cohomology of a class of line bundles on `X × S`, `X` a smooth projective
curve, commutes with base change and changes by the value along a section when twisted down along
it. So for a class `U` on `X × J` additive in `J`, rigid along `x`, whose value at `g y` is the
class of `𝒪(y - x)`, the translate of `det U` by `g y` is `det U` times the value of `U` at `y`.

## Main results

* `AlgebraicGeometry.Autoduality.detClass`, `detClass_pullback`, `detClass_mul_sectionIdeal`.
* `AlgebraicGeometry.Autoduality.along_mul_detClass`: the translate by a value of `g`.
-/

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open scoped MonObj

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Autoduality

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.Scheme Scheme.LineClass _root_.AlgebraicGeometry.DetCohomology
  SatakeTheory.RankOne.AlgebraicGeometry.DetCohomology

variable {k : Type u} [Field k] [IsAlgClosed k]

section Family

variable {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsSmoothProjectiveCurve f]
  (S : Over (Spec (.of k)))

/-- The determinant of cohomology on classes of line bundles. -/
def detClass : (DetCohomology.Total f S).LineClass → S.left.LineClass :=
  Quotient.map (fun L ↦ ⟨detCohomology f S L.1,
    isInvertible_detCohomology_curve L.2.isVectorBundle⟩)
    fun _ _ ⟨e⟩ ↦ ⟨detCohomologyIso e⟩

variable {f S}

/-- The determinant of cohomology of a class commutes with base change. -/
theorem detClass_pullback {S' : Over (Spec (.of k))} (φ : S' ⟶ S)
    (c : (DetCohomology.Total f S).LineClass) :
    LineClass.pullback φ.left (detClass f S c) =
      detClass f S' (LineClass.pullback (totalMap f φ) c) := by
  obtain ⟨L, hL, rfl⟩ := mk_surjective c
  obtain ⟨β, -, -⟩ := existsUnique_isDetBaseChange_curve hL.isVectorBundle φ
  exact mk_eq_mk_iff.2 ⟨β⟩

/-- Twisting down along a section divides the determinant by the value along it. -/
theorem detClass_mul_sectionIdeal {i : S.left ⟶ DetCohomology.Total f S}
    (hi : i ≫ Limits.pullback.snd f S.hom = 𝟙 _) (c : (DetCohomology.Total f S).LineClass) :
    detClass f S (c * LineClass.mk _ (isInvertible_idealModule_section hi)) *
      LineClass.pullback i c = detClass f S c := by
  obtain ⟨L, hL, rfl⟩ := mk_surjective c
  obtain ⟨e⟩ := nonempty_detCohomology_twist_iso hi hL
  exact mk_eq_mk_iff.2 ⟨e⟩

end Family

variable {X S S' : Over (Spec (CommRingCat.of k))}

omit [IsAlgClosed k] in
/-- The map of products given by a map of bases, in the two notations. -/
theorem totalMap_eq_whiskerLeft (φ : S' ⟶ S) : totalMap X.hom φ = (X ◁ φ).left := by
  apply Limits.pullback.hom_ext
  · exact (Limits.pullback.lift_fst ..).trans
      (congrArg CommaMorphism.left (whiskerLeft_fst X φ)).symm
  · exact (Limits.pullback.lift_snd ..).trans
      (congrArg CommaMorphism.left (whiskerLeft_snd X φ)).symm

omit [IsAlgClosed k] in
/-- The graph of a point with values in the base is a section. -/
theorem lift_left_snd (y : S ⟶ X) :
    (lift y (𝟙 S)).left ≫ Limits.pullback.snd X.hom S.hom = 𝟙 _ :=
  congrArg CommaMorphism.left (lift_snd y (𝟙 S))

variable [IsSmoothProjectiveCurve X.hom]

/-- The class of the ideal of the graph of a point. -/
def graphIdealClass (y : S ⟶ X) : (X ⊗ S).left.LineClass :=
  LineClass.mk _ (isInvertible_idealModule_section (lift_left_snd y))

/-- The class of the ideal of a graph pulls back to that of the pulled back graph. -/
theorem along_graphIdealClass (φ : S' ⟶ S) (y : S ⟶ X) :
    along (X ◁ φ) (graphIdealClass y) = graphIdealClass (φ ≫ y) := by
  have h : lift (φ ≫ y) (𝟙 S') ≫ (X ◁ φ) = φ ≫ lift y (𝟙 S) := by
    apply CartesianMonoidalCategory.hom_ext <;> simp
  obtain ⟨e⟩ := nonempty_pullback_idealModule_section_iso (φ := φ) (lift_left_snd y)
    (lift_left_snd (φ ≫ y)) (by
      rw [totalMap_eq_whiskerLeft, ← Over.comp_left, h, Over.comp_left])
  rw [totalMap_eq_whiskerLeft] at e
  exact mk_eq_mk_iff.2 ⟨e⟩

/-- Twisting down along a graph divides the determinant by the value at the graph. -/
theorem detClass_mul_graphIdealClass (y : S ⟶ X) (c : (X ⊗ S).left.LineClass) :
    detClass X.hom S (c * graphIdealClass y) * along (lift y (𝟙 S)) c = detClass X.hom S c :=
  detClass_mul_sectionIdeal (lift_left_snd y) c

variable {J : Over (Spec (CommRingCat.of k))} [GrpObj J] {x : 𝟙_ _ ⟶ X}
  {U : (X ⊗ J).left.LineClass}
  (hadd : ∀ {S : Over (Spec (CommRingCat.of k))} (a b : S ⟶ J),
    along (X ◁ (a * b)) U = along (X ◁ a) U * along (X ◁ b) U)
  (hrig : along (lift (toUnit J ≫ x) (𝟙 J)) U = 1)

include hadd hrig in
/-- The translate of the determinant of a universal class by the class of `𝒪(y - x)` is the
determinant times the value of the class at `y`. -/
theorem along_mul_detClass {g : X ⟶ J} (y : 𝟙_ _ ⟶ X)
    (hg : along (X ◁ (y ≫ g)) U * graphIdealClass y = graphIdealClass x) (a : S ⟶ J) :
    along (a * (toUnit S ≫ y ≫ g)) (detClass X.hom J U) =
      along a (detClass X.hom J U) * along (lift (toUnit S ≫ y) a) U := by
  have hdet : ∀ b : S ⟶ J,
      along b (detClass X.hom J U) = detClass X.hom S (along (X ◁ b) U) := fun b ↦ by
    refine (detClass_pullback b U).trans ?_
    rw [totalMap_eq_whiskerLeft]
  have hB : along (X ◁ (toUnit S ≫ y ≫ g)) U * graphIdealClass (toUnit S ≫ y) =
      graphIdealClass (toUnit S ≫ x) := by
    rw [← along_graphIdealClass, ← along_graphIdealClass, whiskerLeft_comp, ← along_along,
      ← along_mul, hg]
  have hval : ∀ (z : S ⟶ X) (b : S ⟶ J),
      along (lift z (𝟙 S)) (along (X ◁ b) U) = along (lift z b) U := fun z b ↦ by
    rw [along_along]
    congr 1
    apply CartesianMonoidalCategory.hom_ext <;> simp
  have hx : along (lift (toUnit S ≫ x) a) U = 1 := by
    rw [show lift (toUnit S ≫ x) a = a ≫ lift (toUnit J ≫ x) (𝟙 J) by
      apply CartesianMonoidalCategory.hom_ext <;> simp, ← along_along, hrig, along_one]
  have hy : along (lift (toUnit S ≫ y) (toUnit S ≫ y ≫ g)) U = 1 := by
    rw [show lift (toUnit S ≫ y) (toUnit S ≫ y ≫ g) = toUnit S ≫ lift y (y ≫ g) by
      apply CartesianMonoidalCategory.hom_ext <;> simp, ← along_along]
    have : Subsingleton (𝟙_ (Over (Spec (CommRingCat.of k)))).left :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    rw [eq_one_of_subsingleton (along (lift y (y ≫ g)) U), along_one]
  have h₁ := detClass_mul_graphIdealClass (toUnit S ≫ y)
    (along (X ◁ a) U * along (X ◁ (toUnit S ≫ y ≫ g)) U)
  have h₂ := detClass_mul_graphIdealClass (toUnit S ≫ x) (along (X ◁ a) U)
  rw [_root_.mul_assoc, hB, along_mul, hval, hval, hy, _root_.mul_one] at h₁
  rw [hval, hx, _root_.mul_one] at h₂
  rw [hdet, hadd, ← h₁, h₂, hdet]

end SatakeTheory.RankOne.AlgebraicGeometry.Autoduality
