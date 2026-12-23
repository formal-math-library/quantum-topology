import Canon.Lemmas.MainEquivalence.FiniteAction.Proofs.ConnectiveAffine
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Convolution.Proofs.FramedStructure
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Strata.Proofs.StrataExtensions

/-!
# Cones of maps of connective sheaves

The cone of a map of connective sheaves is connective.

## Main results

* `SatakeTheory.MainEquivalence.isConnective_of_distTriang`
-/

universe u

open CategoryTheory Pretriangulated InfinityCat DerivedGeometry DerivedGeometry.Prestack
  LanglandsSpectral LanglandsSpectral.RankOne SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence

/-- The third object of the image of a triangle, in a property with extensions. -/
theorem prop_map_obj₃ {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    [Limits.HasZeroObject C] [Limits.HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (P : ObjectProperty D) [P.IsTriangulatedClosed₂] [P.IsClosedUnderIsomorphisms] {M M' N : C}
    {φ : M ⟶ M'} {p : M' ⟶ N} {d : N ⟶ M⟦(1 : ℤ)⟧} (h : Triangle.mk φ p d ∈ distTriang _)
    (h₁ : P ((F.obj M)⟦(1 : ℤ)⟧)) (h₂ : P (F.obj M')) : P (F.obj N) :=
  P.ext_of_isTriangulatedClosed₂ _ (rot_of_distTriang _ (F.map_distinguished _ h)) h₂ h₁

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftToColours isTriangulated_toColours

variable (hm Y) in
/-- The inverse of the comparison with the monoidal homotopy category is triangulated. -/
theorem exists_isTriangulated_inv_toColours :
    ∃ _ : (toColours hm Y).inv.CommShift ℤ, (toColours hm Y).inv.IsTriangulated := by
  let a : toColours hm Y ⊣ (toColours hm Y).inv := (toColours hm Y).asEquivalence.toAdjunction
  let := a.rightAdjointCommShift ℤ
  have := a.commShift_of_leftAdjoint ℤ
  exact ⟨_, a.isTriangulated_rightAdjoint⟩

/-- **Cones of maps of connective sheaves** are connective. -/
theorem isConnective_of_distTriang {M M' N : ColoursQCoh hm Y} {φ : M ⟶ M'} {p : M' ⟶ N}
    {d : N ⟶ M⟦(1 : ℤ)⟧} (h : Triangle.mk φ p d ∈ distTriang _) (hM : isConnective hm Y M)
    (hM' : isConnective hm Y M') : isConnective hm Y N := by
  obtain ⟨_, _⟩ := exists_isTriangulated_inv_toColours hm Y
  exact prop_map_obj₃ (toColours hm Y).inv
    (connectiveHo Y : ObjectProperty (StableHomotopy (isStableCategory_qcoh Y))) h
    (connectiveHo_shift hM) hM'

end SatakeTheory.MainEquivalence
