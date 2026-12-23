import Canon.Lemmas.CategoryTheory.Triangulated.LocalizingSubcategoryCompact
import Canon.Lemmas.CategoryTheory.Triangulated.PerfectCorepresentation

/-!
# Universal arrows to a localizing subcategory

Let a functor that keeps coproducts be bijective on maps out of the objects of a localizing
subcategory.  Objects of the subcategory with compact generators as images generate it.  So an arrow
from a compact object to one of the subcategory is universal there if it is at these generators.

## Main results

* `SatakeTheory.bijective_comp_of_localizing`
-/

noncomputable section

universe w

open CategoryTheory Limits CategoryTheory.Triangulated
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory

variable {A B : Type*} [Category* A] [Category* B] [Preadditive A] [Preadditive B]
  {Φ : B ⥤ A} [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Φ]

/-- A functor that keeps coproducts is additive. -/
theorem additive_of_preservesCoproducts [HasZeroObject A] [HasZeroObject B]
    [HasBinaryBiproducts B] : Φ.Additive := by
  have : PreservesColimitsOfShape (Discrete WalkingPair) Φ := preservesColimitsOfShape_of_equiv
    (Discrete.equivalence (Equiv.ulift.{w} : ULift.{w} WalkingPair ≃ WalkingPair)) _
  have : PreservesColimitsOfShape (Discrete.{0} PEmpty) Φ := preservesColimitsOfShape_of_equiv
    (Discrete.equivalence (Equiv.ulift.{w} : ULift.{w} PEmpty.{1} ≃ PEmpty.{1})) _
  have : Φ.PreservesZeroMorphisms := Functor.preservesZeroMorphisms_of_preserves_initial_object
  have := preservesBinaryBiproducts_of_preservesBinaryCoproducts Φ
  exact Functor.additive_of_preservesBinaryBiproducts _

variable [HasCoproducts.{w} A]

/-- Compactness is reflected by functors that keep coproducts and are injective on the maps out of
the object. -/
theorem factorsFiniteSums_of_injective_map [Φ.Additive] {X : B}
    (hΦ : ∀ N, Function.Injective (Φ.map : (X ⟶ N) → _))
    (hX : factorsFiniteSums.{w} A (Φ.obj X)) : factorsFiniteSums.{w} B X := by
  intro J Y _ f
  obtain ⟨s, hs⟩ := hX (fun j => Φ.obj (Y j)) (Φ.map f ≫ inv (sigmaComparison Φ Y))
  refine ⟨s, hΦ _ ?_⟩
  rw [← cancel_mono (inv (sigmaComparison Φ Y)), Φ.map_comp]
  refine Eq.trans ?_ hs
  have h := map_sigmaRestrict Φ Y s
  rw [← IsIso.eq_comp_inv] at h
  simp [h]

variable [HasZeroObject A] [HasShift A ℤ] [∀ n : ℤ, (shiftFunctor A n).Additive] [HasZeroObject B]
  [HasShift B ℤ] [∀ n : ℤ, (shiftFunctor B n).Additive] [Pretriangulated B] [IsTriangulated B]
  [HasCoproducts.{w} B] [LocallySmall.{w} B]
  {Z : ObjectProperty B} [Z.IsTriangulated] [Z.IsClosedUnderIsomorphisms]
  [∀ J : Type w, Z.IsClosedUnderColimitsOfShape (Discrete J)]
  (hΦ : ∀ {M : B}, Z M → ∀ N, Function.Bijective (Φ.map : (M ⟶ N) → _))
  {ι : Type w} {F : ι → A} (hF : ∀ i, factorsFiniteSums.{w} A (F i))
  (hgen : ∀ K : A, (∀ (i : ι) (n : ℤ) (f : (F i)⟦n⟧ ⟶ K), f = 0) → IsZero K)
  {S : ι → B} (hS : ∀ i, Z (S i))
  (e : ∀ (i : ι) (n : ℤ), ∃ m : ℤ, Nonempty (Φ.obj ((S i)⟦m⟧) ≅ (F i)⟦n⟧))

include hΦ hF hgen hS e

/-- **An arrow is universal in a localizing subcategory** if it is at generators. -/
theorem bijective_comp_of_localizing {O T : B} (hO : factorsFiniteSums.{w} B O) (hT : Z T)
    (hT' : factorsFiniteSums.{w} A (Φ.obj T)) (τ : O ⟶ T)
    (hτ : ∀ (i : ι) (n : ℤ), Function.Bijective fun φ : T ⟶ (S i)⟦n⟧ => τ ≫ φ) {N : B} (hN : Z N) :
    Function.Bijective fun φ : T ⟶ N => τ ≫ φ := by
  have : Φ.Additive := additive_of_preservesCoproducts.{w}
  have hS' (i : ι) : factorsFiniteSums.{w} B (S i) := by
    obtain ⟨m, ⟨a⟩⟩ := e i 0
    refine ((factorsFiniteSums.{w} B).prop_shift_iff_of_isStableUnderShift (S i) m).1 ?_
    exact factorsFiniteSums_of_injective_map (fun N => (hΦ (Z.le_shift m _ (hS i)) N).1)
      ((factorsFiniteSums.{w} A).prop_of_iso a.symm ((factorsFiniteSums.{w} A).le_shift 0 _ (hF i)))
  have h : Z ≤ localizing S := le_localizing S hS' Z hS fun K hK hz => by
    have hz' : IsZero (Φ.obj K) := hgen _ fun i n f => by
      obtain ⟨m, ⟨a⟩⟩ := e i n
      obtain ⟨g, hg⟩ := (hΦ (Z.le_shift m _ (hS i)) K).2 (a.hom ≫ f)
      rw [← cancel_epi a.hom, ← hg, hz i m g, Φ.map_zero, comp_zero]
    exact (IsZero.iff_id_eq_zero K).2 ((hΦ hK K).1 (hz'.eq_of_src _ _))
  have hT₀ := factorsFiniteSums_of_injective_map (fun N => (hΦ hT N).1) hT'
  have (J : Type w) := (𝟭 B).prop_universalAt_sigma τ hO hT₀ J
  exact (𝟭 B).bijective_comp_map_of_universalAt τ
    (localizing_le S ((𝟭 B).universalAt τ) hτ _ (h _ hN))

end SatakeTheory

end
