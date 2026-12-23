import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.MultipleCrystals
import Canon.Lemmas.MainEquivalence.DirectImages.Proofs.ValuesAlong

/-!
# Restriction to open charts

A crystal on `C × Z` restricts to open parts `C' × Z`, with its support and with its covectors that
vanish along `C`.  If it is there a multiple of a crystal that is given by `F`, then it is given by
`F`, too.

## Main results

* `SatakeTheory.MainEquivalence.vanishesOff_restrict`: the support.
* `SatakeTheory.MainEquivalence.mem_characteristicPoints_restrict_iff`: the covectors.
* `SatakeTheory.MainEquivalence.IsMultipleOn.isValueAlong`,
  `SatakeTheory.MainEquivalence.IsTwistAlong.restrict`: values of a crystal on a prestack.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.ClassicalPrestack
  MonoidalCategory CartesianMonoidalCategory LanglandsTheory LanglandsSpectral Opposite
open DerivedGeometry.Prestack (isStableCategory_qcoh schemeDeRham)
open LanglandsStatement (testScheme testHom)
open SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

section Values

/-- Multiples and inverse images along a composite. -/
theorem isMultipleBy_comp_iff {𝒱 ι : Type*} [Category* 𝒱]
    {S S' S'' : Over (Spec (CommRingCat.of k))} {Φ : 𝒱 ⥤ sheafColours ((schemeDeRham k).obj S)}
    {g : S ⟶ S'} {f : S' ⟶ S''} {h : S ⟶ S''} (w : g ≫ f = h) {M : SchemeCrystals S''}
    {μ : ι → (M ⟶ M)} {Y : sheafColours ((schemeDeRham k).obj S)} {y : ι → (Y ⟶ Y)} :
    IsMultipleBy Φ (fun r => (toSheafColours _).map ((schemeInverse h).map (μ r))) y ↔
      IsMultipleBy Φ (fun r => (toSheafColours _).map
        ((schemeInverse g).map ((schemeInverse f).map (μ r)))) y := by
  subst w
  rw [schemeInverse_comp]
  rfl

variable {W : ClassicalPrestack k} {R P B : CommAlgCat.{u} k}
  {T C V : Over (Spec (CommRingCat.of k))} {A : Type u} [CommRing A] [Algebra k A]
  {F : StableHomotopy (isStableCategory_qcoh W.deRham)} {α : A →ₐ[k] End F}
  {E : SchemeCrystals (T ⊗ testScheme R)} {γ : A →ₐ[k] End E}
  {G : SchemeCrystals (C ⊗ testScheme R)} {δ : A →ₐ[k] End G} {i : V ⟶ C} {a : V ⟶ T} {q : P ⟶ B}
  {j : testScheme P ⟶ C} {m : testScheme B ⟶ V} (h : testHom q ≫ j = m ≫ i) {w : W.obj}
  {ρ : B ⟶ W.p.obj w} {σ : R ⟶ W.p.obj w}

include h

/-- **Restrictions of multiples** to charts where the crystal is given by `F`. -/
theorem IsMultipleOn.isValueAlong (hm : IsMultipleOn i a γ δ)
    (hv : IsValueAlong γ α (m ≫ a) ρ σ) :
    IsValueAlong (((schemeInverse (j ▷ testScheme R)).mapEndAlgHom G).comp δ) α (testHom q) ρ
      σ := by
  have h₁ : lift (testHom ρ ≫ m) (testHom σ) ≫ i ▷ testScheme R =
      lift (testHom ρ ≫ testHom q) (testHom σ) ≫ j ▷ testScheme R := by
    rw [lift_whiskerRight, lift_whiskerRight, Category.assoc, Category.assoc, h]
  have h₂ := (hm.isMultipleBy (p := testHom ρ) (b := m) (lift_fst _ (testHom σ)) h₁
    (f' := lift (testHom ρ ≫ m ≫ a) (testHom σ)) (by simp)).trans hv.isMultipleBy
  refine ⟨hv.smooth, hv.hasRelativeLifting, ?_⟩
  have h₃ := (isMultipleBy_comp_iff (μ := fun r => δ r) rfl).1 h₂
  exact h₃

/-- **Restrictions of extensions** to charts where the crystal is a twist of `F`. -/
theorem IsTwistAlong.restrict (hv : IsTwistAlong γ α (m ≫ a) ρ σ)
    (e : (schemeInverse (i ▷ testScheme R)).obj G ≅ (schemeInverse (a ▷ testScheme R)).obj E)
    (he : ∀ r, (schemeInverse (i ▷ testScheme R)).map (δ r) ≫ e.hom =
      e.hom ≫ (schemeInverse (a ▷ testScheme R)).map (γ r)) :
    IsTwistAlong (((schemeInverse (j ▷ testScheme R)).mapEndAlgHom G).comp δ) α (testHom q) ρ
      σ := by
  have h₁ : lift (testHom ρ ≫ m) (testHom σ) ≫ i ▷ testScheme R =
      lift (testHom ρ ≫ testHom q) (testHom σ) ≫ j ▷ testScheme R := by
    rw [lift_whiskerRight, lift_whiskerRight, Category.assoc, Category.assoc, h]
  have h₂ : lift (testHom ρ ≫ m) (testHom σ) ≫ a ▷ testScheme R =
    lift (testHom ρ ≫ m ≫ a) (testHom σ) := by simp
  let g := lift (testHom ρ ≫ m) (testHom σ)
  have h₃ := ((isMultipleBy_comp_iff h₂).1 hv.isMultipleBy).of_map_iso ((schemeInverse g).mapIso e)
    (a := fun r => (schemeInverse g).map ((schemeInverse (i ▷ testScheme R)).map (δ r))) fun r =>
      ((schemeInverse g).map_comp _ _).symm.trans
        ((congrArg (schemeInverse g).map (he r)).trans ((schemeInverse g).map_comp _ _))
  refine ⟨hv.smooth, hv.hasRelativeLifting, ?_⟩
  have h₄ := (isMultipleBy_comp_iff (μ := fun r => δ r) rfl).1 ((isMultipleBy_comp_iff h₁).2 h₃)
  exact h₄

end Values

variable {C C' Z : Over (Spec (CommRingCat.of k))} {G : SchemeCrystals (C ⊗ Z)} (j : C' ⟶ C)

/-- The support of a restriction. -/
theorem vanishesOff_restrict {V : Over (Spec (CommRingCat.of k))} (i : V ⟶ C') {M : Set C.left}
    (hG : vanishesOff (C ⊗ Z) ((fst C Z).left ⁻¹' M) G) (hM : j.left ⁻¹' M ⊆ Set.range i.left) :
    vanishesOff (C' ⊗ Z) (Set.range (i ▷ Z).left) ((schemeInverse (j ▷ Z)).obj G) := by
  have h := vanishesOff_sheafPullback (j ▷ Z) hG
  refine fun _ p hp hR hT => h _ p hp hR (hT.trans (Set.compl_subset_compl.2 fun t ht => ?_))
  have h₁ : (fst C Z).left ((j ▷ Z).left t) = j.left ((fst C' Z).left t) :=
    congrArg (fun f : C' ⊗ Z ⟶ C => f.left t) (whiskerRight_fst j Z)
  obtain ⟨v, hv⟩ := hM ((congrArg (· ∈ M) h₁).mp ht)
  obtain ⟨t', -, ht'⟩ :=
    Scheme.exists_preimage_of_isPullback (isPullback_fst_whiskerRight i Z) _ _ hv
  exact ⟨t', ht'⟩

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A] (δ : A →ₐ[k] End G)
  {K : CommAlgCat.{u} k} [IsDomain K] {χ : A →ₐ[k] K}
  {z : ((Scheme.schemePoints (.of k)).obj Z).obj K} {θ : FunctorCovector z}

/-- **Covectors of a restriction** to an open chart. -/
theorem mem_characteristicPoints_restrict_iff [IsOpenImmersion j.left] [Smooth (C ⊗ Z).hom]
    [IsSeparated (C ⊗ Z).hom] [IsSeparated (C' ⊗ Z).hom] (hK : IsField K)
    {y : ((Scheme.schemePoints (.of k)).obj (C' ⊗ Z)).obj K}
    {t : ((Scheme.schemePoints (.of k)).obj (C ⊗ Z)).obj K}
    (h : ((Scheme.schemePoints (.of k)).map (j ▷ Z)).app K y = t) :
    y ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C' Z))
        (((schemeInverse (j ▷ Z)).mapEndAlgHom G).comp δ) χ θ ↔
      t ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z)) δ χ θ := by
  have h₁ : IsOpenImmersion (j ▷ Z).left :=
    MorphismProperty.of_isPullback (isPullback_fst_whiskerRight j Z) ‹_›
  have h₂ {l} (e : (Scheme.schemePoints (.of k)).map (j ▷ Z) ≫
      (Scheme.schemePoints (.of k)).map (snd C Z) = l) : y ∈ characteristicPoints l
        (((schemeInverse (j ▷ Z)).mapEndAlgHom G).comp δ) χ θ ↔
      t ∈ characteristicPoints ((Scheme.schemePoints (.of k)).map (snd C Z)) δ χ θ := by
    subst e h
    constructor
    · rintro ⟨hz, hy⟩
      exact ⟨hz, (isCharacteristic_comap_iff_of_smooth hK χ (j ▷ Z) δ rfl (θ.comap _ hz)).1 hy⟩
    · rintro ⟨hz, hy⟩
      exact ⟨hz, (isCharacteristic_comap_iff_of_smooth hK χ (j ▷ Z) δ rfl (θ.comap _ hz)).2 hy⟩
  exact h₂ (by rw [← Functor.map_comp, whiskerRight_snd])

end SatakeTheory.MainEquivalence

end
