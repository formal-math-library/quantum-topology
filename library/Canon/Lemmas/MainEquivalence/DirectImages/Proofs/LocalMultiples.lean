import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ActionMultiples
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ClosedCharts

/-!
# Local points of multiples

Let a multiple of a crystal `E` on `T × Z` have the same inverse image on `Γ × Z` as a crystal on
`Q × Z`, where `Γ` is a closed subscheme of a smooth scheme `Q` with a map to `T`.  The points of
`Q × Z` at which a covector `(0, θ)` belongs to the second crystal are local points of `E`.

## Main results

* `SatakeTheory.MainEquivalence.isMultipleOn_of_square`
* `SatakeTheory.MainEquivalence.mem_localPoints`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry MonoidalCategory CartesianMonoidalCategory
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack (FunctorCovector ofFunctor)
open DerivedGeometry.Prestack (schemeDeRham)
open SatakeTheory.CoarseFunctor.Joint

namespace CategoryTheory

/-- Values of functors around squares are isomorphic, compatibly with endomorphisms. -/
theorem exists_iso_of_square {B C C' D D' : Type*} [Category* B] [Category* C] [Category* C']
    [Category* D] [Category* D'] {P : D ⥤ C} {P' : C ⥤ B} {Q : D ⥤ C'} {Q' : C' ⥤ B}
    {R : D' ⥤ C'} {R' : D' ⥤ B} (h : P ⋙ P' = Q ⋙ Q') (h' : R ⋙ Q' = R') {F : D'} {G : D}
    (e : R.obj F ≅ Q.obj G) : ∃ i : P'.obj (P.obj G) ≅ R'.obj F, ∀ (φ : F ⟶ F) (δ : G ⟶ G),
      R.map φ ≫ e.hom = e.hom ≫ Q.map δ → P'.map (P.map δ) ≫ i.hom = i.hom ≫ R'.map φ := by
  subst h'
  refine ⟨(eqToIso h).app G ≪≫ Q'.mapIso e.symm, fun φ δ hφ => ?_⟩
  have h₁ := (eqToIso h).hom.naturality δ
  have h₂ : Q.map δ ≫ e.inv = e.inv ≫ R.map φ := by
    rw [Iso.eq_inv_comp, ← reassoc_of% hφ, e.hom_inv_id, Category.comp_id]
  have h₃ := Q'.congr_map h₂
  dsimp at h₁ h₃ ⊢
  rw [Q'.map_comp, Q'.map_comp] at h₃
  rw [reassoc_of% h₁, h₃, Category.assoc]

end CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  {T Z V C Q Γ : Over (Spec (CommRingCat.of k))} {E : SchemeCrystals (T ⊗ Z)} {γ : A →ₐ[k] End E}

/-- Multiples by crystals on one factor. -/
theorem IsMultiple.isMultipleOn {i : V ⟶ C} {a : V ⟶ T} {G : SchemeCrystals (C ⊗ Z)}
    {δ : A →ₐ[k] End G} {N : SchemeCrystals V}
    (h : IsMultiple ((schemeInverse (fst V Z)).obj N)
      (((schemeInverse (a ▷ Z)).mapEndAlgHom E).comp γ)
      (((schemeInverse (i ▷ Z)).mapEndAlgHom G).comp δ)) : IsMultipleOn i a γ δ :=
  IsMultiple.isMultipleBy h

variable {j : Γ ⟶ Q} {π : Γ ⟶ T} {N : SchemeCrystals T} {F : SchemeCrystals (T ⊗ Z)}
  {φ : A →ₐ[k] End F} {G : SchemeCrystals (Q ⊗ Z)} {δ : A →ₐ[k] End G}
  (e : (schemeInverse (π ▷ Z)).obj F ≅ (schemeInverse (j ▷ Z)).obj G)
  (he : ∀ r, (schemeInverse (π ▷ Z)).map (φ r) ≫ e.hom = e.hom ≫ (schemeInverse (j ▷ Z)).map (δ r))

section Square

variable {a : V ⟶ Γ} {i : V ⟶ C} {b : C ⟶ Q} (sq : a ≫ j = i ≫ b)

include sq he

/-- Crystals on a chart of `Q` are on its closed part crystals on `T`. -/
theorem exists_iso_of_chart :
    ∃ e : (schemeInverse (i ▷ Z)).obj ((schemeInverse (b ▷ Z)).obj G) ≅
        (schemeInverse ((a ≫ π) ▷ Z)).obj F, ∀ r,
      (schemeInverse (i ▷ Z)).map ((schemeInverse (b ▷ Z)).map (δ r)) ≫ e.hom =
        e.hom ≫ (schemeInverse ((a ≫ π) ▷ Z)).map (φ r) := by
  have h₁ : schemeInverse (b ▷ Z) ⋙ schemeInverse (i ▷ Z) =
      schemeInverse (j ▷ Z) ⋙ schemeInverse (a ▷ Z) := by
    rw [← schemeInverse_comp, ← schemeInverse_comp, ← comp_whiskerRight, ← comp_whiskerRight, sq]
  have h₂ : schemeInverse (π ▷ Z) ⋙ schemeInverse (a ▷ Z) = schemeInverse ((a ≫ π) ▷ Z) := by
    rw [← schemeInverse_comp, ← comp_whiskerRight]
  obtain ⟨i₀, hi₀⟩ := exists_iso_of_square h₁ h₂ e
  exact ⟨i₀, fun r => hi₀ _ _ (he r)⟩

/-- **Crystals on a chart are multiples on its closed part.** -/
theorem isMultipleOn_of_square (hφ : IsMultiple ((schemeInverse (fst T Z)).obj N) γ φ) :
    IsMultipleOn i (a ≫ π) γ (((schemeInverse (b ▷ Z)).mapEndAlgHom G).comp δ) := by
  have h : schemeInverse (fst T Z) ⋙ schemeInverse ((a ≫ π) ▷ Z) =
      schemeInverse (a ≫ π) ⋙ schemeInverse (fst V Z) := by
    rw [← schemeInverse_comp, ← schemeInverse_comp, whiskerRight_fst]
  obtain ⟨i₀, hi₀⟩ := exists_iso_of_chart e he sq
  exact IsMultiple.isMultipleOn (((hφ.inverseImage ((a ≫ π) ▷ Z)).of_iso_left
    ((eqToIso h).app N)).of_iso_right i₀ hi₀)

end Square

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsNoetherianRing A]
  [Smooth Q.hom] [IsSeparated Q.hom] [Smooth Z.hom] [IsSeparated Z.hom] [IsClosedImmersion j.left]
  (hφ : IsMultiple ((schemeInverse (fst T Z)).obj N) γ φ)
  (hG : vanishesOff (Q ⊗ Z) (Set.range (j ▷ Z).left) G) {K : CommAlgCat.{u} k} [IsDomain K]
  (hK : IsField K) {χ : A →ₐ[k] K} {z : ((Scheme.schemePoints (.of k)).obj Z).obj K}
  {θ : FunctorCovector z} {y : (algSpec (CommRingCat.of k)).obj (.op K) ⟶ Γ ⊗ Z}

include hφ he hG hK in
/-- **Covectors of crystals on a smooth scheme that are multiples on a closed part come from local
points.** -/
theorem mem_localPoints
    (hy : (y ≫ j ▷ Z : (algSpec (CommRingCat.of k)).obj (.op K) ⟶ Q ⊗ Z) ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd Q Z)) δ χ θ) :
    (y ≫ π ▷ Z : (algSpec (CommRingCat.of k)).obj (.op K) ⟶ T ⊗ Z) ∈ localPoints γ χ θ := by
  obtain ⟨C, V, i, a, b, v, hC, hC', hi, hb, -, sq, rfl⟩ :=
    exists_closed_chart (O := ⊤) j hK y (Set.subset_univ _)
  refine ⟨C, V, i, a ≫ π, (schemeInverse (b ▷ Z)).obj G,
    ((schemeInverse (b ▷ Z)).mapEndAlgHom G).comp δ, v, hC, hC', hi, ?_,
    vanishesOff_of_isPullback sq hG, isMultipleOn_of_square e he sq.w hφ,
    (mem_characteristicPoints_iff hK ?_).2 hy⟩
  · rw [comp_whiskerRight]
    exact (Category.assoc _ _ _).symm
  · rw [Category.assoc, Category.assoc, ← comp_whiskerRight, ← comp_whiskerRight, sq.w]

end SatakeTheory.MainEquivalence

end
