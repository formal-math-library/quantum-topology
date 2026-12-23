import Canon.Lemmas.CategoryTheory.Monoidal.ActedArrow
import Canon.Lemmas.CategoryTheory.Triangulated.GluedPairLineAdjoint
import Canon.Lemmas.InfinityCat.Proofs.RightAdjointCompactGenerator
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.ArrowLocus
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.ConservativeSquares

/-!
# Couniversal arrows out of tensor products with a fixed object

Let `F : C ⥤ D` be a strong monoidal functor and `K` an object of `D`.  An arrow `F V ⊗ K ⟶ A` is
couniversal if every arrow `F Z ⊗ K ⟶ A` factors through it by a unique arrow `Z ⟶ V`.  In a
triangulated setting tensoring with the image of an object of `C` keeps such arrows, if `C` has
compact generators with duals whose products with `K` are compact: this is the projection formula
for the right adjoint of `V ↦ F V ⊗ K`, which then preserves coproducts.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*, 3.10.

## Main results

* `SatakeTheory.CoarseFunctor.preservesCoproducts_of_compact`: the right adjoint preserves coproducts.
* `SatakeTheory.CoarseFunctor.bijective_tensorArrow`: tensoring keeps couniversal arrows.
-/

universe w

open CategoryTheory Category Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal
open CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D]

/-- **A right adjoint preserves coproducts** if the left adjoint keeps compact a family of compact
objects that is closed under shifts and detects zero objects. -/
theorem preservesCoproducts_of_compact [HasCoproducts.{w} C] [HasCoproducts.{w} D] {Φ : C ⥤ D}
    {R : D ⥤ C} [R.Additive] (adj : Φ ⊣ R) {ι : Type*} (S : ι → C)
    (hshift : ∀ (i : ι) (n : ℤ), ∃ j, Nonempty (S j ≅ (S i)⟦n⟧))
    (hdet : ∀ Z : C, (∀ (i : ι) (f : S i ⟶ Z), f = 0) → IsZero Z)
    (hS : ∀ i, factorsFiniteSums.{w} C (S i)) (hΦ : ∀ i, factorsFiniteSums.{w} D (Φ.obj (S i)))
    (J : Type w) : PreservesColimitsOfShape (Discrete J) R := by
  refine ⟨fun {K} => ?_⟩
  let Y : J → D := fun j => K.obj ⟨j⟩
  have : IsIso (sigmaComparison R Y) := isIso_of_bijective_of_detects S hshift hdet _ fun i =>
    adj.bijective_comp_sigmaComparison_of_factorsFiniteSums Y (hS i) (hΦ i)
  have : PreservesColimit (Discrete.functor Y) R := PreservesCoproduct.of_iso_comparison R Y
  exact preservesColimit_of_iso_diagram R (K₁ := Discrete.functor Y) Discrete.natIsoFunctor.symm

variable [MonoidalCategory C] [MonoidalCategory D] [HasZeroObject D] [HasShift D ℤ]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [CategoryTheory.IsTriangulated C]
  [HasCoproducts.{w} C] [LocallySmall.{w} C] [HasCoproducts.{w} D] {F : C ⥤ D} [F.Monoidal]
  [F.CommShift ℤ] [F.IsTriangulated] {K : D}
  [∀ M : C, (tensorRight M).CommShift ℤ] [∀ M : C, (tensorRight M).IsTriangulated]
  [∀ M : D, (tensorRight M).CommShift ℤ] [∀ M : D, (tensorRight M).IsTriangulated]
  [∀ J : Type w, PreservesColimitsOfShape (Discrete J) F]
  [∀ (M : C) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight M)]
  [∀ (M : D) (J : Type w), PreservesColimitsOfShape (Discrete J) (tensorRight M)]

/-- **Tensoring keeps couniversal arrows** out of products with `K` if compact objects with duals
whose products with `K` are compact detect zero objects. -/
theorem bijective_tensorArrow {ι : Type w} (S : ι → C)
    (hdual : ∀ (i : ι) (n : ℤ), ∃ S' : C, Nonempty (ExactPairing ((S i)⟦n⟧) S'))
    (hc : ∀ i, factorsFiniteSums.{w} C (S i)) (hK : ∀ i, factorsFiniteSums.{w} D (F.obj (S i) ⊗ K))
    (hgen : ∀ X : C, (∀ (i : ι) (n : ℤ) (f : (S i)⟦n⟧ ⟶ X), f = 0) → IsZero X)
    {V : C} {A : D} {θ : F.obj V ⊗ K ⟶ A}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ▷ K ≫ θ) (N Z : C) :
    Function.Bijective fun φ : Z ⟶ N ⊗ V => F.map φ ▷ K ≫ tensorArrow F N θ := by
  let Φ := F ⋙ tensorRight K
  let t (N Z) : (Z ⟶ N ⊗ V) →+ (Φ.obj Z ⟶ F.obj N ⊗ A) :=
    (Preadditive.rightComp _ (tensorArrow F N θ)).comp Φ.mapAddHom
  have hS (i) (n : ℤ) : factorsFiniteSums.{w} C ((S i)⟦n⟧) := ObjectProperty.le_shift _ n _ (hc i)
  have hfin (i) (n : ℤ) := CompactLocalizing.finitelySupported_of_factorsFiniteSums (hS i n)
  have hΦ (i) (n : ℤ) : factorsFiniteSums.{w} D (Φ.obj ((S i)⟦n⟧)) :=
    (factorsFiniteSums.{w} D).prop_of_iso ((Φ.commShiftIso n).app (S i)).symm
      (ObjectProperty.le_shift _ n _ (hK i))
  have h (i) (n : ℤ) : Function.Bijective (t N ((S i)⟦n⟧)) := by
    refine bijective_of_compact_generators.{w} (G := tensorRight V) (H := F ⋙ tensorRight A)
      (t := fun N => t N ((S i)⟦n⟧)) (fun {N N'} f x => ?_) (hS i n) (hΦ i n) S hfin hgen
      (fun j m => ?_) N
    · change F.map (x ≫ f ▷ V) ▷ K ≫ _ = (F.map x ▷ K ≫ _) ≫ F.map f ▷ A
      rw [F.map_comp, comp_whiskerRight, assoc, map_comp_tensorArrow, assoc]
    · obtain ⟨S', ⟨_⟩⟩ := hdual j m
      exact bijective_tensorArrow_of_exactPairing hθ _ S' _
  have (J : Type w) : PreservesColimitsOfShape (Discrete J) Φ := comp_preservesColimitsOfShape _ _
  let P := shiftBijectiveFrom (Ψ := Φ) (tensorArrow F N θ)
  have (J : Type w) : P.IsClosedUnderColimitsOfShape (Discrete J) :=
    inferInstanceAs ((shiftBijectiveFrom _).IsClosedUnderColimitsOfShape (Discrete J))
  exact (bijectiveFrom Φ (tensorArrow F N θ)).prop_of_iso ((shiftFunctorZero C ℤ).app Z)
    (CompactLocalizing.prop_of_compact_generators P S hfin h hgen Z 0)

end SatakeTheory.CoarseFunctor
