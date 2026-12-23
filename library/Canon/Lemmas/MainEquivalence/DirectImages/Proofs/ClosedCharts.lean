import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.DirectImageCovectors
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.LocalPoints
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.Modifications

/-!
# Charts of closed subschemes

A closed subscheme of a smooth scheme is near each point a closed subscheme of a smooth affine open
part.  Crystals on the product with another scheme, their supports and their covectors restrict to
this part.

## Main results

* `SatakeTheory.MainEquivalence.exists_closed_chart`
* `SatakeTheory.MainEquivalence.mem_characteristicPoints_iff`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry MonoidalCategory CartesianMonoidalCategory
  LanglandsTheory
open DerivedGeometry.ClassicalPrestack
  (FunctorCovector exists_factor_of_isOpenImmersion exists_scheme_chart)
open SatakeTheory.CoarseFunctor.Joint

namespace CategoryTheory

/-- Products with an object keep cartesian squares. -/
theorem isPullback_whiskerRight {C : Type*} [Category* C] [CartesianMonoidalCategory C]
    {P X Y S : C} {a : P ⟶ X} {b : P ⟶ Y} {f : X ⟶ S} {g : Y ⟶ S} (h : IsPullback a b f g) (Z : C) :
    IsPullback (a ▷ Z) (b ▷ Z) (f ▷ Z) (g ▷ Z) := by
  have h₁ := (IntegralTransform.PushPull.isPullback_fst_whiskerRight b Z).paste_horiz h
  refine .of_right (h₁₂ := fst X Z) (v₁₃ := f) (h₂₂ := fst S Z) ?_ ?_
    (IntegralTransform.PushPull.isPullback_fst_whiskerRight f Z)
  · simpa using h₁
  · simp [← comp_whiskerRight, h.w]

end CategoryTheory

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {Z V C Q Γ : Over (Spec (CommRingCat.of k))}

/-- Properties of maps of schemes pass to products with a scheme. -/
theorem prop_whiskerRight (P : MorphismProperty Scheme.{u}) [P.IsStableUnderBaseChange]
    (Z : Over (Spec (CommRingCat.of k))) {a : C ⟶ Q} (ha : P a.left) : P (a ▷ Z).left :=
  P.of_isPullback ((IntegralTransform.PushPull.isPullback_fst_whiskerRight a Z).map
    (Over.forget _)) ha

/-- **Charts of closed subschemes**: a closed subscheme of a smooth scheme is near a point a closed
subscheme of a smooth affine open part, which may be small. -/
theorem exists_closed_chart [Smooth Q.hom] (j : Γ ⟶ Q) [IsClosedImmersion j.left]
    {K : CommAlgCat.{u} k} (hK : IsField K) (y : (algSpec (CommRingCat.of k)).obj (.op K) ⟶ Γ ⊗ Z)
    {O : Q.left.Opens} (hO : Set.range (y ≫ fst Γ Z ≫ j).left ⊆ O) :
    ∃ (C V : Over (Spec (CommRingCat.of k))) (i : V ⟶ C) (a : V ⟶ Γ) (b : C ⟶ Q)
      (v : (algSpec (CommRingCat.of k)).obj (.op K) ⟶ V ⊗ Z), IsAffine C.left ∧ Smooth C.hom ∧
        IsClosedImmersion i.left ∧ IsOpenImmersion b.left ∧ Set.range b.left ⊆ O ∧
          IsPullback a i j b ∧ v ≫ a ▷ Z = y := by
  let Q' : Over (Spec (CommRingCat.of k)) := Over.mk (O.ι ≫ Q.hom)
  let o : Q' ⟶ Q := Over.homMk O.ι rfl
  have : IsOpenImmersion o.left := inferInstanceAs (IsOpenImmersion O.ι)
  have : Smooth Q'.hom := inferInstanceAs (Smooth (O.ι ≫ Q.hom))
  obtain ⟨x, hx⟩ := exists_factor_of_isOpenImmersion o (y ≫ fst Γ Z ≫ j)
    (hO.trans O.range_ι.symm.le)
  obtain ⟨A, b, n, c, hb, g, hg⟩ := exists_scheme_chart hK x
  have sq : IsPullback (Limits.pullback.fst j (b ≫ o)) (Limits.pullback.snd j (b ≫ o)) j (b ≫ o) :=
    .of_hasPullback _ _
  refine ⟨(algSpec (CommRingCat.of k)).obj (.op A), _, Limits.pullback.snd j (b ≫ o),
    Limits.pullback.fst j (b ≫ o), b ≫ o, lift (sq.lift (y ≫ fst Γ Z)
      ((algSpec (CommRingCat.of k)).map g.op) ?_) (y ≫ snd Γ Z),
    inferInstanceAs (IsAffine (Spec _)), ?_,
    MorphismProperty.of_isPullback (sq.map (Over.forget _)) ‹IsClosedImmersion j.left›,
    inferInstanceAs (IsOpenImmersion (b.left ≫ o.left)), ?_, sq, ?_⟩
  · rw [reassoc_of% hg, hx, Category.assoc]
  · rw [← Over.w b]
    infer_instance
  · rintro _ ⟨w, rfl⟩
    exact (b.left w).2
  · ext : 1 <;> simp

variable [CharZero k] {A : Type u} [CommRing A] [Algebra k A] {G : SchemeCrystals (Q ⊗ Z)}
  {δ : A →ₐ[k] End G} {a : V ⟶ Γ} {i : V ⟶ C} {j : Γ ⟶ Q} {b : C ⟶ Q}

/-- Crystals that live on a closed subscheme do so on a chart. -/
theorem vanishesOff_of_isPullback (sq : IsPullback a i j b)
    (hG : vanishesOff (Q ⊗ Z) (Set.range (j ▷ Z).left) G) :
    vanishesOff (C ⊗ Z) (Set.range (i ▷ Z).left) ((schemeInverse (b ▷ Z)).obj G) := by
  have hr : Set.range (i ▷ Z).left = (b ▷ Z).left ⁻¹' Set.range (j ▷ Z).left :=
    GLCoherent.range_of_isPullback ((isPullback_whiskerRight sq Z).map (Over.forget _)).flip
  exact hr ▸ vanishesOff_sheafPullback (b ▷ Z) hG

/-- **Points over a covector on a chart** of the other factor. -/
theorem mem_characteristicPoints_iff [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsNoetherianRing A]
    [Smooth Q.hom] [IsSeparated Q.hom] [IsSeparated C.hom] [IsSeparated Z.hom] [Smooth Z.hom]
    [hb : IsOpenImmersion b.left] {K : CommAlgCat.{u} k} [IsDomain K] (hK : IsField K)
    {χ : A →ₐ[k] K} {z : ((Scheme.schemePoints (.of k)).obj Z).obj K} {θ : FunctorCovector z}
    {x : (algSpec (CommRingCat.of k)).obj (.op K) ⟶ C ⊗ Z}
    {y : (algSpec (CommRingCat.of k)).obj (.op K) ⟶ Q ⊗ Z} (hxy : x ≫ b ▷ Z = y) :
    x ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z))
        (((schemeInverse (b ▷ Z)).mapEndAlgHom G).comp δ) χ θ ↔
      y ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd Q Z)) δ χ θ := by
  have : IsOpenImmersion (b ▷ Z).left := prop_whiskerRight @IsOpenImmersion Z hb
  have : Smooth (Q ⊗ Z).hom := inferInstanceAs (Smooth (Limits.pullback.fst Q.hom Z.hom ≫ Q.hom))
  have : IsSeparated (Q ⊗ Z).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.fst Q.hom Z.hom ≫ Q.hom))
  have : IsSeparated (C ⊗ Z).hom :=
    inferInstanceAs (IsSeparated (Limits.pullback.fst C.hom Z.hom ≫ C.hom))
  have hw : (Scheme.schemePoints (.of k)).map (snd C Z) =
      (Scheme.schemePoints (.of k)).map (b ▷ Z) ≫ (Scheme.schemePoints (.of k)).map (snd Q Z) := by
    rw [← Functor.map_comp, whiskerRight_snd]
  rw [hw]
  refine (mem_characteristicPoints_comp_iff _ _).trans ⟨fun ⟨y', hy', hxy', h⟩ => ?_,
    fun ⟨hy, h⟩ => ⟨y, hy, hxy,
      (isCharacteristic_comap_iff_of_smooth hK χ (b ▷ Z) δ (x := x) hxy _).2 h⟩⟩
  obtain rfl : y' = y := hxy'.symm.trans hxy
  exact ⟨hy', (isCharacteristic_comap_iff_of_smooth hK χ (b ▷ Z) δ (x := x) hxy _).1 h⟩

end SatakeTheory.MainEquivalence

end
