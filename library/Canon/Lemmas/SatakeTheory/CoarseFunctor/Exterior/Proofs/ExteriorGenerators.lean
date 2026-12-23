import Canon.Lemmas.CategoryTheory.Triangulated.Colocalization
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CompactExterior
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SpreadAdjoint
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Exterior.Proofs.Detection

/-!
# Exterior products of compact generators

Let the sheaves on two prestacks with perfect covers have compact generators.  The exterior products
of these are compact generators of the sheaves on the product.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.localizing_exterior`: all exterior products are generated.
* `SatakeTheory.CoarseFunctor.exists_exteriorGenerators`: the compact generators.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  CategoryTheory.Triangulated CategoryTheory.Triangulated.CompactThick

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y₁ Y₂ T T₁ T₂ : Prestack k}

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours monoidalPreadditiveColours commShiftLeftColours
  commShiftRightColours isTriangulatedLeftColours isTriangulatedRightColours commShiftPullback
  isTriangulated_pullbackColourMap isTriangulatedColours hasCoproductsColours
  Tori.preservesCoproducts_tensorLeft preservesCoproducts_tensorRight
  Tori.preservesCoproducts_pullbackColourMap

/-- Compact objects that detect zero generate. -/
private theorem localizing_of_detects {C : Type*} [Category* C] [Preadditive C] [HasShift C ℤ]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    [HasCoproducts.{u} C] [LocallySmall.{u} C] {ι : Type u} {G : ι → C}
    (hG : ∀ i, factorsFiniteSums.{u} C (G i))
    (hdet : ∀ Z : C, (∀ i (n : ℤ) (f : (G i)⟦n⟧ ⟶ Z), f = 0) → IsZero Z) (X : C) :
    localizing.{u} G X := by
  obtain ⟨A, Z, f, g, h, hT, hA, hZ⟩ := exists_colocalization G hG X
  have : IsIso f := (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).1
    (hdet Z ((rightOrthogonal_localizing_iff G Z).1 hZ))
  exact (localizing G).prop_of_iso (asIso f) hA

/-- **Exterior products** lie in the localizing subcategory that those of generators span. -/
theorem localizing_exterior {ι₁ ι₂ : Type u} {G₁ : ι₁ → ColoursQCoh hm T₁}
    {G₂ : ι₂ → ColoursQCoh hm T₂} {A : ColoursQCoh hm T₁} (hA : localizing.{u} G₁ A)
    {B : ColoursQCoh hm T₂} (hB : localizing.{u} G₂ B) (t₁ : T ⟶ T₁) (t₂ : T ⟶ T₂) :
    localizing.{u} (fun i : ι₁ × ι₂ => (pullbackColourMap hm t₂).obj (G₂ i.2) ⊗
      (pullbackColourMap hm t₁).obj (G₁ i.1))
        ((pullbackColourMap hm t₂).obj B ⊗ (pullbackColourMap hm t₁).obj A) := by
  let P := localizing.{u} fun i : ι₁ × ι₂ => (pullbackColourMap hm t₂).obj (G₂ i.2) ⊗
    (pullbackColourMap hm t₁).obj (G₁ i.1)
  exact localizing_le G₂ (P.inverseImage
    (pullbackColourMap hm t₂ ⋙ tensorRight ((pullbackColourMap hm t₁).obj A))) (fun j =>
      localizing_le G₁ (P.inverseImage (pullbackColourMap hm t₁ ⋙
        tensorLeft ((pullbackColourMap hm t₂).obj (G₂ j))))
          (fun i => localizing_mem _ (i, j)) A hA) B hB

/-- **Exterior products of compact generators** are compact generators. -/
theorem exists_exteriorGenerators {q₁ : Y₁ ⟶ T₁} (hq₁ : IsPerfectCover q₁) {q₂ : Y₂ ⟶ T₂}
    (hq₂ : IsPerfectCover q₂) (h₁ : HasCompactGenerators.{u} (ColoursQCoh hm T₁))
    (h₂ : HasCompactGenerators.{u} (ColoursQCoh hm T₂)) {t₁ : T ⟶ T₁} {t₂ : T ⟶ T₂}
    (hT : IsIso (prod.lift t₁ t₂)) :
    ∃ (L : Type u) (A : L → (QCoh T₁ : SSet.{u + 1}) _⦋0⦌) (B : L → (QCoh T₂ : SSet.{u + 1}) _⦋0⦌)
      (N : L → (QCoh T : SSet.{u + 1}) _⦋0⦌),
      (∀ l, SSet.IsCardinalCompact.{u} Cardinal.aleph0 (A l) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0 (B l) ∧
        SSet.IsCardinalCompact.{u} Cardinal.aleph0 (N l) ∧ sheafClass (N l) =
          pullbackClass t₁ (sheafClass (A l)) * pullbackClass t₂ (sheafClass (B l))) ∧
      ∀ M : qcohHo.obj (op T), (∀ l, Subsingleton (hoObj (N l) ⟶ M)) → IsZero M := by
  obtain ⟨_, ι₁, G₁, hG₁, hdet₁⟩ := h₁
  obtain ⟨_, ι₂, G₂, hG₂, hdet₂⟩ := h₂
  obtain ⟨I, K, hK⟩ := hq₁.exists_detecting
  choose A hA using fun i : ι₁ × ℤ => exists_hoToColours_eq ((G₁ i.1)⟦i.2⟧)
  choose B hB using fun j => exists_hoToColours_eq (G₂ j)
  choose N hN using fun l : (ι₁ × ℤ) × ι₂ => exists_sheafClass_eq
    (pullbackClass t₁ (sheafClass (A l.1)) * pullbackClass t₂ (sheafClass (B l.2)))
  let E := hoToColours hm T
  have : E.IsEquivalence := Operators.isEquivalence_underlyingToColours _
  have hG₁' (i : ι₁ × ℤ) : factorsFiniteSums.{u} _ ((G₁ i.1)⟦i.2⟧) :=
    (factorsFiniteSums.{u} _).le_shift i.2 _ (hG₁ i.1)
  have hE {C₁ : (QCoh T₁ : SSet.{u + 1}) _⦋0⦌} {C₂ : (QCoh T₂ : SSet.{u + 1}) _⦋0⦌}
      {M : (QCoh T : SSet.{u + 1}) _⦋0⦌} (hM : sheafClass M =
        pullbackClass t₁ (sheafClass C₁) * pullbackClass t₂ (sheafClass C₂)) :
      Nonempty ((pullbackColourMap hm t₂).obj ((hoToColours hm T₂).obj (hoObj C₂)) ⊗
        (pullbackColourMap hm t₁).obj ((hoToColours hm T₁).obj (hoObj C₁)) ≅ E.obj (hoObj M)) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, RK1.toSkeleton_pullbackColourMap,
        RK1.toSkeleton_pullbackColourMap, mul_comm]
      exact hM.symm)
  refine ⟨(ι₁ × ℤ) × ι₂, fun l => A l.1, fun l => B l.2, N, fun l => ⟨?_, ?_, ?_, hN l⟩,
    fun M hM => ?_⟩
  · exact isCardinalCompact_of_factorsFiniteSums (hm := hm) ((hA l.1).symm ▸ hG₁' l.1)
  · exact isCardinalCompact_of_factorsFiniteSums (hm := hm) ((hB l.2).symm ▸ hG₂ l.2)
  · exact isCardinalCompact_of_factorsFiniteSums (hm := hm) ((factorsFiniteSums.{u} _).prop_of_iso
      (hE (hN l)).some (hq₂.factorsFiniteSums_exterior hT ((hA l.1).symm ▸ hG₁' l.1)
        ((hB l.2).symm ▸ hG₂ l.2)))
  obtain ⟨W, rfl⟩ : ∃ W, hoObj W = M := ⟨M.as.as, rfl⟩
  have h₀ := (rightOrthogonal_localizing_iff (fun i : ι₁ × ι₂ => (pullbackColourMap hm t₂).obj
    (G₂ i.2) ⊗ (pullbackColourMap hm t₁).obj (G₁ i.1)) (E.obj (hoObj W))).2 fun i n f => by
      let l := ((i.1, n), i.2)
      obtain ⟨e⟩ := hE (hN l)
      rw [hA, hB] at e
      have h₃ : Subsingleton (E.obj (hoObj (N l)) ⟶ E.obj (hoObj W)) :=
        have := hM l
        (Functor.FullyFaithful.ofFullyFaithful E).homEquiv.symm.subsingleton
      let a := ((pullbackColourMap hm t₁ ⋙ tensorLeft ((pullbackColourMap hm t₂).obj
        (G₂ i.2))).commShiftIso n).app (G₁ i.1)
      exact (cancel_epi (e.inv ≫ a.hom)).1 (Subsingleton.elim _ _)
  refine hK hT W fun l N' M' hM' => ⟨fun f g => E.map_injective ?_⟩
  obtain ⟨e⟩ := hE (hM'.trans (mul_comm _ _))
  have h := (localizing.{u} _).prop_of_iso e (localizing_exterior
    (localizing_of_detects hG₁ hdet₁ _) (localizing_of_detects hG₂ hdet₂ _) t₁ t₂)
  exact (h₀ _ h).trans (h₀ _ h).symm

end SatakeTheory.CoarseFunctor
