import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ChartRestriction
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ClosedExtension

/-!
# Points over a covector and smooth maps

The points where the pullback of a covector belongs to a crystal may be found after a smooth map. So
two extensions by zero of the same crystal, in two smooth schemes, have the same such points, if a
third scheme is smooth over both.

## Main results

* `SatakeTheory.MainEquivalence.mem_characteristicPoints_comp_of_smooth`: smooth maps.
* `SatakeTheory.MainEquivalence.mem_characteristicPoints_transport`: extensions by zero.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] {K : CommAlgCat.{u} k} [IsDomain K]
  (hK : IsField K) {χ : A →ₐ[k] K}

include hK

/-- **Points over a covector and smooth maps.** -/
theorem mem_characteristicPoints_comp_of_smooth {X Y T : Over (Spec (CommRingCat.of k))} (f : X ⟶ Y)
    (g : Y ⟶ T) [Smooth f.left] [Smooth Y.hom] [IsSeparated Y.hom] [IsSeparated X.hom]
    {N : SchemeCrystals Y} {β : A →ₐ[k] End N}
    {t : ((Scheme.schemePoints (.of k)).obj T).obj K} {θ : FunctorCovector t}
    {x : ((Scheme.schemePoints (.of k)).obj X).obj K} :
    x ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (f ≫ g))
        (((schemeInverse f).mapEndAlgHom N).comp β) χ θ ↔
      ((Scheme.schemePoints (.of k)).map f).app K x ∈
        characteristicPoints ((Scheme.schemePoints (.of k)).map g) β χ θ := by
  rw [Functor.map_comp]
  refine (mem_characteristicPoints_comp_iff _ _).trans ⟨fun ⟨y, hy, hxy, h⟩ => ?_, fun ⟨hy, h⟩ =>
    ⟨_, hy, rfl, (isCharacteristic_comap_iff_of_smooth hK χ f β rfl _).2 h⟩⟩
  subst hxy
  exact ⟨hy, (isCharacteristic_comap_iff_of_smooth hK χ f β rfl _).1 h⟩

omit [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsDomain K]
  [IsNoetherianRing A] hK in
/-- The support of an inverse image. -/
theorem vanishesOff_schemeInverse {C D D' V Z : Over (Spec (CommRingCat.of k))} {i : V ⟶ C}
    {a : D ⟶ C} {j : D' ⟶ D} (ha : a.left ⁻¹' Set.range i.left ⊆ Set.range j.left)
    {G : SchemeCrystals (C ⊗ Z)} (hG : vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) G) :
    vanishesOff (D ⊗ Z) (Set.range (j ▷ Z).left) ((schemeInverse (a ▷ Z)).obj G) := by
  refine vanishesOff_restrict a j (M := Set.range i.left) ?_ ha
  have h : Set.range (i ▷ Z).left = (fst C Z).left ⁻¹' Set.range i.left :=
    GLCoherent.range_of_isPullback
      ((IntegralTransform.PushPull.isPullback_fst_whiskerRight i Z).map (Over.forget _)).flip
  exact h ▸ hG

variable {C E D D' V Z : Over (Spec (CommRingCat.of k))} {i : V ⟶ C} {s : V ⟶ E} {a : D ⟶ C}
  {b : D ⟶ E} {j : D' ⟶ D} {m : D' ⟶ V} [IsClosedImmersion j.left] [Smooth a.left] [Smooth b.left]
  (ha : j ≫ a = m ≫ i) (hb : m ≫ s = j ≫ b) (ha' : a.left ⁻¹' Set.range i.left ⊆ Set.range j.left)
  (hb' : b.left ⁻¹' Set.range s.left ⊆ Set.range j.left) {G : SchemeCrystals (C ⊗ Z)}
  {δ : A →ₐ[k] End G} {N : SchemeCrystals (E ⊗ Z)} {β : A →ₐ[k] End N}
  (hG : vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) G)
  (hN : vanishesOff (E ⊗ Z) (Set.range (s ▷ Z).left) N)
  (e : (schemeInverse (i ▷ Z)).obj G ≅ (schemeInverse (s ▷ Z)).obj N)
  (he : ∀ r, (schemeInverse (i ▷ Z)).map (δ r) ≫ e.hom = e.hom ≫ (schemeInverse (s ▷ Z)).map (β r))
  {z : ((Scheme.schemePoints (.of k)).obj Z).obj K} {θ : FunctorCovector z}
  {x : ((Scheme.schemePoints (.of k)).obj (D ⊗ Z)).obj K} (hDZ : IsSeparatedFiniteType (D ⊗ Z))
  [Smooth (C ⊗ Z).hom] [IsSeparated (C ⊗ Z).hom] [Smooth (E ⊗ Z).hom] [IsSeparated (E ⊗ Z).hom]

include hDZ ha hb ha' hb' hG hN he

/-- **Extensions by zero of one crystal** in two smooth schemes have the same covectors, if a third
scheme is smooth over both. -/
theorem mem_characteristicPoints_transport
    (h : ((Scheme.schemePoints (.of k)).map (b ▷ Z)).app K x ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd E Z)) β χ θ) :
    ((Scheme.schemePoints (.of k)).map (a ▷ Z)).app K x ∈
      characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z)) δ χ θ := by
  have h₁ : schemeInverse ((m ≫ i) ▷ Z) = schemeInverse (a ▷ Z) ⋙ schemeInverse (j ▷ Z) := by
    rw [← schemeInverse_comp, ← comp_whiskerRight, ha]
  have h₂ := exists_iso_of_chart e he hb
  rw [h₁] at h₂
  obtain ⟨e₁, he₁⟩ := h₂
  have : IsClosedImmersion (j ▷ Z).left := prop_whiskerRight @IsClosedImmersion Z ‹_›
  obtain ⟨e₂, he₂⟩ := exists_iso_of_schemeInverse (j ▷ Z) hDZ
    (α := ((schemeInverse (b ▷ Z)).mapEndAlgHom N).comp β)
    (β := ((schemeInverse (a ▷ Z)).mapEndAlgHom G).comp δ) (vanishesOff_schemeInverse hb' hN)
    (vanishesOff_schemeInverse ha' hG) e₁ he₁
  have haZ : Smooth (a ▷ Z).left := prop_whiskerRight @Smooth Z ‹_›
  have hbZ : Smooth (b ▷ Z).left := prop_whiskerRight @Smooth Z ‹_›
  have := hDZ.1
  rw [← mem_characteristicPoints_comp_of_smooth hK, whiskerRight_snd] at h ⊢
  exact ⟨h.1, (isCharacteristic_iff_of_iso e₂ he₂).1 h.2⟩

end SatakeTheory.MainEquivalence

end
