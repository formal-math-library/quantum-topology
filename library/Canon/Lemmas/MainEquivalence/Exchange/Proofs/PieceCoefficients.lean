import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.BaseChange
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.CoveringMaps
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.ExteriorCoefficients
import Canon.Lemmas.MainEquivalence.Exchange.Proofs.SmoothProper
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.SmoothCoproducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.ProductSystems

/-!
# Coefficients of direct images along smooth proper schemes

Let `T` be a smooth proper scheme and let `G` be a crystal on `T × Spec A` that has no coefficient
along maps from smooth affine schemes to `T` which reach all points of `T`.  Then the direct image
of `G` on `Spec A` has no coefficient.

## Main results

* `SatakeTheory.MainEquivalence.subsingleton_hom_shift_of_exterior`: compact crystals see direct
  images along smooth proper schemes by exterior products.
* `SatakeTheory.MainEquivalence.hasNoCoefficientAlong_id`: coefficients over affine opens of `T`.
* `SatakeTheory.MainEquivalence.isZero_coefficient_of_pieces`: coefficients of the direct image.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry MonoidalCategory
  CartesianMonoidalCategory LanglandsSpectral LanglandsSpectral.RankOne InfinityCat
  InfinityCat.Operators
open CategoryTheory.Limits (IsZero)
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open DerivedGeometry.Prestack (schemeDeRham isStableCategory_qcoh pullbackColourMap)
open LanglandsStatement (testScheme testHom)
open SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint SatakeTheory.CoarseFunctor.Frame
open Algebra.TensorProduct (productMap)
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k]

section Charts

variable {T : Over (Spec (CommRingCat.of k))} {R B : CommAlgCat.{u} k}

/-- Near a point over an affine open subscheme, maps from smooth affine schemes factor through
it. -/
theorem exists_smooth_open_factor [Algebra.Smooth k B] (b : testScheme R ⟶ T)
    [IsOpenImmersion b.left] (b' : testScheme B ⟶ T) {y : PrimeSpectrum B}
    (hy : b'.left y ∈ Set.range b.left) :
    ∃ (B' : CommAlgCat.{u} k) (_ : Algebra.Smooth k B') (r : R ⟶ B') (r' : B ⟶ B')
      (y' : PrimeSpectrum B'), testHom r ≫ b = testHom r' ≫ b' ∧
        y'.comap r'.hom.toRingHom = y := by
  have hU : IsOpen (b'.left ⁻¹' Set.range b.left) :=
    b.left.isOpenEmbedding.isOpen_range.preimage b'.left.continuous
  obtain ⟨f, hf, hU⟩ : ∃ f : B, y ∈ PrimeSpectrum.basicOpen f ∧
      (PrimeSpectrum.basicOpen f : Set (PrimeSpectrum B)) ⊆ b'.left ⁻¹' Set.range b.left := by
    obtain ⟨_, ⟨f, rfl⟩, h⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hy hU
    exact ⟨f, h⟩
  have : Algebra.Smooth B (Localization.Away f) := .of_isLocalization_Away f
  let B' := CommAlgCat.of k (Localization.Away f)
  let r' : B ⟶ B' := CommAlgCat.ofHom (IsScalarTower.toAlgHom k B (Localization.Away f))
  have hr' : Set.range (PrimeSpectrum.comap r'.hom.toRingHom) = PrimeSpectrum.basicOpen f :=
    PrimeSpectrum.localization_away_comap_range (Localization.Away f) f
  obtain ⟨y', hy'⟩ : y ∈ Set.range (PrimeSpectrum.comap r'.hom.toRingHom) := hr' ▸ hf
  have h : Set.range ((testHom r').left ≫ b'.left) ⊆ Set.range b.left := by
    rintro _ ⟨z, rfl⟩
    exact hU (hr' ▸ ⟨z, rfl⟩ : (testHom r').left z ∈ _)
  let l : testScheme B' ⟶ testScheme R := Over.homMk (IsOpenImmersion.lift b.left _ h) (by
    rw [← Over.w b, IsOpenImmersion.lift_fac_assoc, Category.assoc, Over.w, Over.w])
  have : (algSpec (CommRingCat.of k)).Full := algSpec.instFull
  obtain ⟨r, hr⟩ := (algSpec (CommRingCat.of k)).map_surjective l
  refine ⟨B', .comp k B _, r.unop, r', y', Over.OverMorphism.ext ?_, hy'⟩
  exact (congrArg (fun m => (m ≫ b).left) hr).trans (IsOpenImmersion.lift_fac _ _ h)

end Charts

variable [CharZero k]

section Proper

attribute [local instance] preadditiveColours hasShiftColours hasZeroObjectColours
  additiveShiftColours pretriangulatedColours commShiftLeftColours commShiftRightColours
  commShiftPullback hasCoproductsColours

variable {T Z : Over (Spec (CommRingCat.of k))}

/-- **Compact crystals see direct images along smooth proper schemes** by exterior products. -/
theorem subsingleton_hom_shift_of_exterior [Smooth T.hom] [IsProper T.hom]
    {G : SchemeCrystals (T ⊗ Z)} {M : SchemeCrystals Z} {ζ : G ⟶ (schemeInverse (snd T Z)).obj M}
    (hζ : (schemeInverse (snd T Z)).IsUniversalArrowTo ζ) {C : SchemeCrystals Z}
    (hC : factorsFiniteSums.{u} _ C)
    (h : ∀ N, Subsingleton (exteriorColours N ((toSheafColours _).obj C) ⟶
      (toSheafColours ((schemeDeRham k).obj (T ⊗ Z))).obj G)) (n : ℤ) :
    Subsingleton (C ⟶ M⟦n⟧) := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let w := (schemeDeRham k).map (snd T Z)
  let p := (schemeDeRham k).map (fst T Z)
  have hZ : IsIso (Prestack.prod.lift w p) := isIso_prodLift_schemeDeRham
    (Limits.BinaryFan.isLimitFlip (CartesianMonoidalCategory.tensorProductIsBinaryProduct T Z))
  let F : SchemeCrystals Z ⥤ ColoursQCoh hm ((schemeDeRham k).obj Z) := toSheafColours _
  have : Limits.HasCoproducts.{u} (SchemeCrystals Z) :=
    let Y := (ofFunctor ((Scheme.schemePoints (.of k)).obj Z)).deRham
    have := (isStableCategory_qcoh Y).quasicategory
    DiscreteDiagram.hasCoproducts.{u, u + 1} (Prestack.isCocomplete_qcoh Y)
  have : F.IsEquivalence := isEquivalence_underlyingToColours (sheafTensor _)
  have : F.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
  let c := (chosenColours hm ((schemeDeRham k).obj Z)).commShift
  have : Subsingleton (C⟦-n⟧ ⟶ M) := by
    refine (Functor.FullyFaithful.ofFullyFaithful F).homEquiv.subsingleton_congr.2
      (Vanishing.subsingleton_hom_of_exterior (hm := hm) T hZ
        ((isUniversalArrowTo_colourPullback_iff w ζ).2 hζ) (C := F.obj (C⟦-n⟧))
        (Triangulated.factorsFiniteSums_obj F.asEquivalence.toAdjunction
          (ObjectProperty.le_shift _ (-n) _ hC)) fun N => ?_)
    let w' := pullbackColourMap hm w
    let p' := pullbackColourMap hm p
    let i : w'.obj (F.obj (C⟦-n⟧)) ≅ (w'.obj (F.obj C))⟦-n⟧ :=
      w'.mapIso ((c.commShiftIso (-n)).app C) ≪≫ (w'.commShiftIso (-n)).app (F.obj C)
    let j : w'.obj (F.obj (C⟦-n⟧)) ⊗ p'.obj N ≅ w'.obj (F.obj C) ⊗ p'.obj (N⟦-n⟧) :=
      whiskerRightIso i _ ≪≫ ((tensorRight (p'.obj N)).commShiftIso (-n)).app (w'.obj (F.obj C)) ≪≫
        ((p' ⋙ tensorLeft (w'.obj (F.obj C))).commShiftIso (-n)).symm.app N
    exact j.homFromEquiv.subsingleton_congr.2 (h _)
  exact ⟨fun f g => (shiftFunctor _ (-n)).map_injective
    ((cancel_mono (shiftShiftNeg M n).hom).1 (Subsingleton.elim _ _))⟩

end Proper

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

section Points

variable {W V : Over (Spec (CommRingCat.of k))} {S A S' A' : CommAlgCat.{u} k} [Algebra.Smooth k S]
  [Algebra.Smooth k A] [Algebra.Smooth k S'] [Algebra.Smooth k A']

/-- Coefficients of crystals on a scheme commute with changes of the base. -/
theorem nonempty_derivedPullback_coefficient {f : S ⟶ A} (hf : f.hom.toRingHom.Smooth) {q : S ⟶ S'}
    {t : A ⟶ A'} {g : S' ⟶ A'} (h : IsPushout f q t g) {v : testScheme A ⟶ W}
    {v' : testScheme A' ⟶ W} (hv : testHom t ≫ v = v') {ψ : A} {φ : A'} (hψ : t.hom ψ = φ)
    (G : SchemeCrystals W) :
    Nonempty ((derivedPullback q.hom).obj ((coefficient (schemePoint v) f.hom ψ).obj G) ≅
      (coefficient (schemePoint v') g.hom φ).obj G) := by
  subst hψ
  let m : schemePoint v ⟶ schemePoint v' := CategoryOfElements.homMk _ _ t hv
  obtain ⟨i⟩ := Joint.nonempty_coefficient_comp_derivedPullback m hf (g := q.hom) (f' := g.hom) h ψ
  exact ⟨i.app G⟩

/-- Coefficients of inverse images. -/
theorem nonempty_coefficient_schemeInverse (f : S ⟶ A) (ψ : A) (v : testScheme A ⟶ V) (c : V ⟶ W)
    (G : SchemeCrystals W) :
    Nonempty ((coefficient (schemePoint v) f.hom ψ).obj ((schemeInverse c).obj G) ≅
      (coefficient (schemePoint (v ≫ c)) f.hom ψ).obj G) := by
  obtain ⟨i⟩ := nonempty_chartComplex_colour_iso v ((schemeInverse c).obj G)
  obtain ⟨j⟩ := nonempty_chartComplex_colour_iso (v ≫ c) G
  let a : (toSheafColours ((schemeDeRham k).obj V)).obj ((schemeInverse c).obj G) ≅
      (colourPullback ((schemeDeRham k).map c)).obj
        ((toSheafColours ((schemeDeRham k).obj W)).obj G) :=
    (toSheafColoursIso ((schemeDeRham k).map c)).app G
  let b := (colourPullback ((schemeDeRham k).map v)).mapIso a
  let d := (colourPullbackIso (f := (schemeDeRham k).map v) (g := (schemeDeRham k).map c)
    (h := (schemeDeRham k).map (v ≫ c)) (by rw [← Functor.map_comp])).app
      ((toSheafColours ((schemeDeRham k).obj W)).obj G)
  let e := i ≪≫ b ≪≫ d
  exact ⟨(exponentialTwist ψ ⋙ directImage f.hom).mapIso
    ((moduleCrystalColour k A).preimageIso (e ≪≫ j.symm))⟩

end Points

variable {T : Over (Spec (CommRingCat.of k))} {S A : CommAlgCat.{u} k}

/-- Crystals without coefficient along a map have none along the maps that factor through it. -/
theorem HasNoCoefficientAlong.isZero_coefficient {f : S ⟶ A} {ψ : A}
    {G : SchemeCrystals (T ⊗ testScheme A)} {B B' : CommAlgCat.{u} k} {b : testScheme B ⟶ T}
    (h : HasNoCoefficientAlong f ψ G b) (hf : f.hom.toRingHom.Smooth) (r : B ⟶ B')
    {S' A' : CommAlgCat.{u} k} [Algebra.Smooth k S'] [Algebra.Smooth k A'] {i : B' ⟶ S'}
    {j : S ⟶ S'} {g : S' ⟶ A'} {s : A ⟶ A'} (w : j ≫ g = f ≫ s)
    (h₁ : Function.Bijective (productMap i.hom j.hom))
    (h₂ : Function.Bijective (productMap (i ≫ g).hom s.hom)) {v : testScheme A' ⟶ T ⊗ testScheme A}
    (hv₁ : v ≫ fst _ _ = testHom (i ≫ g) ≫ testHom r ≫ b) (hv₂ : v ≫ snd _ _ = testHom s) :
    IsZero ((coefficient (schemePoint v) g.hom (s.hom ψ)).obj G) := by
  obtain ⟨S₁, A₁, i₁, j₁, g₁, s₁, _, _, w₁, a₁, a₂, h₀⟩ := h
  obtain ⟨q, t, -, sq, h₃, h₄⟩ := CommAlgCat.exists_isPushout_of_productMap w₁ a₁ a₂ w h₁ h₂ r
  obtain ⟨e⟩ := nonempty_derivedPullback_coefficient
    (smooth_of_isPushout (CommAlgCat.isPushout_of_productMap w₁ a₁ a₂).flip hf) sq (v' := v)
    (v := lift (testHom (i₁ ≫ g₁) ≫ b) (testHom s₁)) (ψ := s₁.hom ψ) (φ := s.hom ψ) (by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · rw [hv₁, Category.assoc, lift_fst, ← Functor.map_comp_assoc, ← op_comp, h₃, op_comp,
          Functor.map_comp_assoc]
      · rw [hv₂, Category.assoc, lift_snd, ← Functor.map_comp, ← op_comp, h₄])
    (by rw [← h₄]; rfl) G
  exact ((derivedPullback q.hom).map_isZero h₀).of_iso e.symm

variable [Algebra.Smooth k S] [hA : Algebra.Smooth k A] (f : S ⟶ A) (hf : f.hom.toRingHom.Smooth)
  (ψ : A) {G : SchemeCrystals (T ⊗ testScheme A)}

include hf

/-- **Crystals without coefficient along maps that reach all points** have none over affine
opens. -/
theorem hasNoCoefficientAlong_id
    (h : ∀ x : T.left, ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (b : testScheme B ⟶ T),
      x ∈ Set.range b.left ∧ HasNoCoefficientAlong f ψ G b)
    {R : CommAlgCat.{u} k} [Algebra.Smooth k R] (b : testScheme R ⟶ T) [IsOpenImmersion b.left] :
    HasNoCoefficientAlong f ψ ((schemeInverse (b ▷ testScheme A)).obj G) (𝟙 (testScheme R)) := by
  obtain ⟨S', A', i, j, g, s, _, hA', w, h₁, h₂⟩ := CommAlgCat.exists_smooth_productMap f R
  refine ⟨S', A', i, j, g, s, ‹_›, hA', w, h₁, h₂, isZero_of_derivedPullback fun p => ?_⟩
  obtain ⟨B, _, b', ⟨y, hy⟩, hB⟩ := h (b.left (p.comap i.hom.toRingHom))
  obtain ⟨B', _, r, r', y', hr, hy'⟩ := exists_smooth_open_factor b b' (y := y) ⟨_, hy.symm⟩
  obtain ⟨S₁, A₁, i₁, j₁, g₁, s₁, _, _, w₁, a₁, a₂⟩ := CommAlgCat.exists_smooth_productMap f B'
  obtain ⟨q, t, sq, sq', h₃, h₄⟩ := CommAlgCat.exists_isPushout_of_productMap w h₁ h₂ w₁ a₁ a₂ r
  refine ⟨S₁, _, _, ‹_›, q.hom, CommAlgCat.exists_comap_eq_of_isPushout sq (y := y')
    (b.left.isOpenEmbedding.injective ((congrArg (fun m => m.left y') hr).trans
      ((congrArg b'.left hy').trans hy))), ?_⟩
  let v := lift (testHom (i ≫ g) ≫ 𝟙 (testScheme R)) (testHom s)
  obtain ⟨e₁⟩ := nonempty_derivedPullback_coefficient
    (smooth_of_isPushout (CommAlgCat.isPushout_of_productMap w h₁ h₂).flip hf) sq' (v := v) rfl
    (ψ := s.hom ψ) (φ := s₁.hom ψ) (by rw [← h₄]; rfl) ((schemeInverse (b ▷ testScheme A)).obj G)
  obtain ⟨e₂⟩ := nonempty_coefficient_schemeInverse g₁ (s₁.hom ψ) (testHom t ≫ v)
    (b ▷ testScheme A) G
  refine (hB.isZero_coefficient hf r' w₁ a₁ a₂ ?_ ?_).of_iso (e₁ ≪≫ e₂)
  · rw [Category.assoc, whiskerRight_fst, Category.assoc, lift_fst_assoc, Category.comp_id, ← hr,
      ← Functor.map_comp_assoc, ← Functor.map_comp_assoc, ← op_comp, ← op_comp, h₃]
  · rw [Category.assoc, whiskerRight_snd, Category.assoc, lift_snd, ← Functor.map_comp, ← op_comp,
      h₄]

/-- **Direct images along smooth proper schemes have no coefficient** if the crystal has none along
maps that reach all points of the scheme. -/
theorem isZero_coefficient_of_pieces [Smooth T.hom] [IsProper T.hom]
    {M : SchemeCrystals (testScheme A)} {ζ : G ⟶ (schemeInverse (snd T (testScheme A))).obj M}
    (hζ : (schemeInverse (snd T (testScheme A))).IsUniversalArrowTo ζ)
    (h : ∀ x : T.left, ∃ (B : CommAlgCat.{u} k) (_ : Algebra.Smooth k B) (b : testScheme B ⟶ T),
      x ∈ Set.range b.left ∧ HasNoCoefficientAlong f ψ G b) :
    haveI : Algebra.Smooth k ((ofFunctor ((Scheme.schemePoints (.of k)).obj
      (testScheme A))).p.obj ⟨A, 𝟙 _⟩) := hA
    IsZero ((coefficient (X := ofFunctor ((Scheme.schemePoints (.of k)).obj (testScheme A)))
      ⟨A, 𝟙 _⟩ f.hom ψ).obj M) := by
  obtain ⟨C, hC, h₁, h₂⟩ := exists_exterior_coefficient f hf ψ
  refine h₁ M fun n => subsingleton_hom_shift_of_exterior hζ hC
    (fun N => subsingleton_hom_of_affineOpens (fun R b _ N => ?_) N) n
  have hR : Smooth (testScheme R).hom := Over.w b ▸ inferInstance
  have : Algebra.Smooth k R :=
    RingHom.smooth_algebraMap.1 ((HasRingHomProperty.Spec_iff (P := @Smooth.{u})).1 hR)
  let c := b ▷ testScheme A
  let i : (toSheafColours ((schemeDeRham k).obj (testScheme R ⊗ testScheme A))).obj
      ((schemeInverse c).obj G) ≅ (colourPullback ((schemeDeRham k).map c)).obj
        ((toSheafColours ((schemeDeRham k).obj (T ⊗ testScheme A))).obj G) :=
    (toSheafColoursIso ((schemeDeRham k).map c)).app G
  exact i.homToEquiv.subsingleton_congr.1 (h₂ R _ (hasNoCoefficientAlong_id f hf ψ h b) N)

end SatakeTheory.MainEquivalence

end
