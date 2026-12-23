/-
The dimension is an obstruction to Witt equivalence over super vector spaces.
-/
import Canon.Lemmas.TensorCat.WittGroup.SuperHalfDim
import Canon.TensorCat.SuperWittGroup

/-!
# Dimensions and the super Witt group

* `TensorCat.exists_hom_superWittGroup_halfDim`: the class of half the dimension modulo squares
  of totally positive numbers is a homomorphism on the super Witt group.
* `TensorCat.exists_FPdimCat_mul_sq_eq_of_isSuperWittEquivalent`: the dimensions of two
  non-degenerate categories with super Witt equivalent superizations differ by the square of a
  quotient of totally positive numbers.
-/

universe v u u₁

namespace TensorCat

open CategoryTheory MonoidalCategory

variable (k : Type v) [Field k] [IsAlgClosed k]

section Invariant

variable [CharZero k]
  {C : Type (v + 1)} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [IsFusion k C]
  {D : Type (v + 1)} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [IsFusion k D]
  {P : Type (v + 1)} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalCategory P]
  [BraidedCategory P] [IsFusion k P]
  {Q : Type (v + 1)} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalCategory Q]
  [BraidedCategory Q] [IsFusion k Q]
  (e : (SuperVec k).1 ⥤ P) [e.Braided] [e.Additive] [e.Linear k] [e.Full] [e.Faithful]
  (e' : (SuperVec k).1 ⥤ Q) [e'.Braided] [e'.Additive] [e'.Linear k] [e'.Full] [e'.Faithful]

/-- If the superizations of non-degenerate `C` and `D` are Witt equivalent over `sVec`, then
`FPdim C · a² = FPdim D · b²` for totally positive `a` and `b`. -/
theorem exists_FPdimCat_mul_sq_eq_of_isSuperWittEquivalent (hC : HasTrivialMugerCenter C)
    (hD : HasTrivialMugerCenter D) (hs : IsSuperization k C e) (hs' : IsSuperization k D e')
    (h : IsSuperWittEquivalent k e e') :
    ∃ a b : ℝ, IsTotallyPositiveB a ∧ IsTotallyPositiveB b ∧
      FPdimCat k C * a ^ 2 = FPdimCat k D * b ^ 2 := by
  obtain ⟨-, -, Z₁, _, _, _, _, _, _, f₁, _, _, _, _, _, Z₂, _, _, _, _, _, _, f₂, _, _, _, _, _,
    P₁, _, _, _, _, _, P₂, _, _, _, _, _, hr₁, hr₂, hP₁, hP₂, hPP⟩ := h
  obtain ⟨T, _, hT, hb, he⟩ := hs
  obtain ⟨T', _, hT', hb', he'⟩ := hs'
  obtain ⟨S₁, _, hS₁, -⟩ :=
    exists_isDeligneProduct_of_isSuperTensorProduct k e f₁ hC hT hb he hP₁
  obtain ⟨S₂, _, hS₂, -⟩ :=
    exists_isDeligneProduct_of_isSuperTensorProduct k e' f₂ hD hT' hb' he' hP₂
  have := hS₁.isFusion
  have := hS₂.isFusion
  obtain ⟨a, ha, ea⟩ := hr₁.exists_two_mul_FPdimCat_eq_sq k
  obtain ⟨b, hb₂, eb⟩ := hr₂.exists_two_mul_FPdimCat_eq_sq k
  refine ⟨a, b, ha, hb₂, ?_⟩
  rw [← ea, ← eb, mul_left_comm, ← hS₁.FPdimCat_eq_mul, mul_left_comm, ← hS₂.FPdimCat_eq_mul,
    FPdimCat_eq_of_isTensorEquivalent k hPP.isTensorEquivalent]

end Invariant

section Hom

attribute [local instance] SuperBraidedFusionCat.category SuperBraidedFusionCat.preadditive
  SuperBraidedFusionCat.linear SuperBraidedFusionCat.monoidalCategory
  SuperBraidedFusionCat.braidedCategory SuperBraidedFusionCat.embBraided
  SuperBraidedFusionCat.isFusion SuperBraidedFusionCat.embAdditive SuperBraidedFusionCat.embLinear
  SuperBraidedFusionCat.embFull SuperBraidedFusionCat.embFaithful

/-- The class of half the dimension modulo squares of quotients of totally positive numbers is a
homomorphism on the super Witt group. -/
theorem exists_hom_superWittGroup_halfDim [CharZero k] :
    ∃ φ : SuperWittGroup.{v, v} k →* ℝˣ ⧸ totallyPositiveSquareUnits ℝ,
      ∀ D : SuperBraidedFusionCat.{v, v} k,
        φ (PresentedGroup.of D) = QuotientGroup.mk (halfDimUnit k D.Obj) := by
  have hr : ∀ r ∈ superWittRelators.{v, v} k, FreeGroup.lift
      (fun D : SuperBraidedFusionCat.{v, v} k =>
        (QuotientGroup.mk (halfDimUnit k D.Obj) : ℝˣ ⧸ totallyPositiveSquareUnits ℝ)) r = 1 := by
    rintro r (⟨D, D', hD, rfl⟩ | ⟨D, D', P, hD, rfl⟩)
    · simp [mk_halfDimUnit_eq_of_isSuperWittEquivalent k D.emb D'.emb hD]
    · have h := (hD.two_mul_FPdimCat k).symm
      have hu : halfDimUnit k P.Obj = halfDimUnit k D.Obj * halfDimUnit k D'.Obj := by
        ext
        rw [Units.val_mul, halfDimUnit, halfDimUnit, halfDimUnit, Units.val_mk0, Units.val_mk0,
          Units.val_mk0]
        linear_combination (-1 / 4 : ℝ) * h
      simp [hu]
  exact ⟨PresentedGroup.toGroup hr, fun D => PresentedGroup.toGroup.of hr⟩

end Hom

end TensorCat
