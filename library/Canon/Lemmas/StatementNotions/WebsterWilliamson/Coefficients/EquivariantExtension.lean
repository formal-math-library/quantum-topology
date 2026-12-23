import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.Constructible
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarSums
import Canon.Lemmas.StatementNotions.WebsterWilliamson.DerivedSingle

/-!
# Extension of scalars on the bounded equivariant derived category

Let `O` be an algebra over `A` that is finite and free as a module, with a Frobenius form. The maps
between complexes over `A` after an extension of scalars to `O` are unique combinations of maps
before, with coefficients in a basis of `O`. Every complex over `O` is a direct summand of an
extension of scalars, up to a scalar.

## Main results

* `WebsterWilliamson.extendComplex`: the extension of scalars.
* `WebsterWilliamson.existsUnique_extendComplex`: maps after the extension.
* `WebsterWilliamson.exists_comp_eq_smul_extendComplex`: direct summands up to a scalar.
-/

open CategoryTheory Limits DerivedCategory StatementNotions.WebsterWilliamson Opposite

noncomputable section

namespace WebsterWilliamson

open Charts QuotientStack

variable {k : Type} [Field k] [Fintype k] {S : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {A O : Type} [CommRing A] [CommRing O] {ℓ : ℕ}

/-- An exact functor that preserves constructible sheaves preserves the bounded equivariant derived
category. -/
theorem constructibleComplex_mapDerivedPlus {T : WeilSheaf S F A ⥤ WeilSheaf S F O} [T.Additive]
    [PreservesFiniteLimits T] [PreservesFiniteColimits T]
    (h : ∀ M, IsConstructible ℓ M → IsConstructible ℓ (T.obj M))
    {X : Plus (WeilSheaf S F A)} (hX : constructibleComplex S F A ℓ X) :
    constructibleComplex S F O ℓ (T.mapDerivedPlus.obj X) := by
  have : ((constructibleComplex S F O ℓ).inverseImage T.mapDerivedPlus).IsStableUnderRetracts :=
    ⟨fun r h ↦ (ObjectProperty.triangEnvelope _).prop_of_retract (r.map _) h⟩
  suffices h : constructibleComplex S F A ℓ ≤ (constructibleComplex S F O ℓ).inverseImage
      T.mapDerivedPlus from h _ hX
  refine (ObjectProperty.triangEnvelope_le_iff _).2 ?_
  rintro _ ⟨M, hM, ⟨e⟩⟩
  exact (constructibleComplex S F O ℓ).prop_of_iso ((singlePlusIso T).symm.app M ≪≫
    T.mapDerivedPlus.mapIso e) (h M hM).constructibleComplex

variable (S F A O ℓ) [Algebra A O] [Module.Free A O] [Module.Finite A O] [HasFrobeniusForm A O]

/-- The extension of scalars for the complexes in the bounded equivariant derived category. -/
def extendComplex : (constructibleComplex S F A ℓ).FullSubcategory ⥤
    (constructibleComplex S F O ℓ).FullSubcategory :=
  (constructibleComplex S F O ℓ).lift ((constructibleComplex S F A ℓ).ι ⋙
    (scalarExtension S F A O).mapDerivedPlus) fun X ↦
      constructibleComplex_mapDerivedPlus (fun _ ↦ IsConstructible.scalarExtension A O) X.property

variable {S F A O ℓ}

/-- A map between extensions of scalars is a unique combination of maps before, with coefficients in
a basis. -/
theorem existsUnique_extendComplex {X Y : (constructibleComplex S F A ℓ).FullSubcategory}
    (g : (extendComplex S F A O ℓ).obj X ⟶ (extendComplex S F A O ℓ).obj Y) :
    ∃! f : Module.Free.ChooseBasisIndex A O → (X ⟶ Y),
      ∑ i, Module.Free.chooseBasis A O i • (extendComplex S F A O ℓ).map (f i) = g := by
  classical
  let G := (constructibleComplex S F O ℓ).ι ⋙ Plus.ι
  let H := (constructibleComplex S F A ℓ).ι ⋙ Plus.ι
  obtain ⟨f, hf, hf'⟩ := (isSum_scalarExtension X.obj.obj).existsUnique _ (Y := Y.obj.obj) (G.map g)
  have key (f : Module.Free.ChooseBasisIndex A O → (X ⟶ Y)) :
      G.map (∑ i, Module.Free.chooseBasis A O i • (extendComplex S F A O ℓ).map (f i)) =
        ∑ i, Module.Free.chooseBasis A O i •
          (scalarExtension S F A O).mapDerivedCategory.map (H.map (f i)) := by
    rw [Functor.map_sum]
    rfl
  refine ⟨fun i ↦ H.preimage (f i), G.map_injective ((key _).trans ?_), fun f' h ↦ ?_⟩
  · simp only [H.map_preimage]
    exact hf
  · have h' := hf' (fun i ↦ H.map (f' i)) ((key f').symm.trans congr(G.map $h))
    exact funext fun i ↦ H.map_injective (by simp [← h'])

variable (S F A O ℓ) in
/-- Every complex is a summand of an extension of scalars, up to a scalar. -/
theorem exists_comp_eq_smul_extendComplex [CharZero A] [Nontrivial O] :
    ∃ d : O, d ≠ 0 ∧ ∀ Y : (constructibleComplex S F O ℓ).FullSubcategory,
      ∃ (X : (constructibleComplex S F A ℓ).FullSubcategory)
        (i : Y ⟶ (extendComplex S F A O ℓ).obj X) (r : (extendComplex S F A O ℓ).obj X ⟶ Y),
          i ≫ r = d • 𝟙 Y := by
  obtain ⟨d, hd, h⟩ := exists_comp_eq_smul_scalarExtension S F A O
  refine ⟨d, hd, fun Y ↦ ?_⟩
  obtain ⟨i, r, hir⟩ := h Y.obj.obj
  let G := (constructibleComplex S F O ℓ).ι ⋙ Plus.ι
  let X : (constructibleComplex S F A ℓ).FullSubcategory :=
    ⟨(scalarRestriction S F A O).mapDerivedPlus.obj Y.obj,
      constructibleComplex_mapDerivedPlus (fun _ ↦ IsConstructible.scalarRestriction A O)
        Y.property⟩
  obtain ⟨i, rfl⟩ := G.map_surjective (X := Y) (Y := (extendComplex S F A O ℓ).obj X) i
  obtain ⟨r, rfl⟩ := G.map_surjective (X := (extendComplex S F A O ℓ).obj X) (Y := Y) r
  exact ⟨X, i, r, G.map_injective ((G.map_comp _ _).trans hir)⟩

end WebsterWilliamson
