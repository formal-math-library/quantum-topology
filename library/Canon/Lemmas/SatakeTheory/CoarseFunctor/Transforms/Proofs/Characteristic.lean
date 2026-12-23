/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.CategoryTheory.Triangulated.TwoTriangles
import Canon.Lemmas.CategoryTheory.Triangulated.UniversalTriangle
import Canon.Lemmas.DerivedGeometry.Covectors.Pullback
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicImages
import Canon.Lemmas.PrTensor.CompactProjective
import Canon.Lemmas.RingTheory.SmoothReduced
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CovectorExistence
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coconnective.Affine.Proofs.CoverCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ActionIsomorphisms
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Characteristic covectors of crystals with action

The characteristic covectors of crystals in the monoidal category: triangles, coproducts,
extensions of fields, supports and direct images.

## Main definitions

* `SatakeTheory.Transforms.Crystals.IsCharacteristic`: the characteristic covectors.

## Main results

* `SatakeTheory.Transforms.Crystals.isCharacteristic_of_distinguished`: triangles.
* `SatakeTheory.Transforms.Crystals.exists_isCharacteristic_of_coproduct`: coproducts.
* `SatakeTheory.Transforms.Crystals.isCharacteristic_of_isExtension`: extensions of fields.
* `SatakeTheory.Transforms.Crystals.exists_triangle_cutOut`: the triangle of a locus.
* `SatakeTheory.Transforms.IsPushed.isCharacteristic_of_distinguished`: direct images.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Pretriangulated SSet InfinityCat DerivedGeometry
  DerivedGeometry.ClassicalPrestack SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.Prestack (dgPointsIn isCocomplete_qcoh isStableCategory_qcoh
  preservesSmallColimits_underlyingPullback_field underlyingPullback underlyingPullback_trans
  valueTuple valueTuple_pullback)
open InfinityCat.Operators (underlyingToColoursIso)
open LanglandsTheory.Kashiwara (CutOut deRhamSet)
open LanglandsSpectral (isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]
  {X Y : ClassicalPrestack k}

/-- Inverse images in the stable homotopy categories. -/
theorem nonempty_pull_toStable (f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory) :
    Nonempty (Crystals.toStable Y ⋙ StableHomotopy.map (isStableCategory_qcoh _)
      (isStableCategory_qcoh _) (underlyingPullback (deRhamMap f)) ≅
        Crystals.pull f ⋙ Crystals.toStable X) := by
  let ν : Crystals.ofStable Y ⋙ Crystals.pull f ≅ StableHomotopy.map (isStableCategory_qcoh _)
      (isStableCategory_qcoh _) (underlyingPullback (deRhamMap f)) ⋙ Crystals.ofStable X :=
    underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap f))
  exact nonempty_inv_square (r := 𝟭 _) (Functor.leftUnitor _) ν.symm

/-- Maps between direct images commute with the actions if the maps of crystals do. -/
theorem IsPushed.comp_map_eq {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} {M M' : Crystals X}
    {α : A →ₐ[k] End M} {α' : A →ₐ[k] End M'} {V V' : Crystals Y} {β : A →ₐ[k] End V}
    {β' : A →ₐ[k] End V'} {η : M ⟶ (Crystals.pull f).obj V}
    {η' : M' ⟶ (Crystals.pull f).obj V'} (hη : ∀ a, α a ≫ η = η ≫ (Crystals.pull f).map (β a))
    (hη' : ∀ a, α' a ≫ η' = η' ≫ (Crystals.pull f).map (β' a)) {φ : M ⟶ M'} {ψ : V ⟶ V'}
    (hφ : ∀ a, α a ≫ φ = φ ≫ α' a) (h : η ≫ (Crystals.pull f).map ψ = φ ≫ η') (a : A) :
    η ≫ (Crystals.pull f).map (β a ≫ ψ) = η ≫ (Crystals.pull f).map (ψ ≫ β' a) := by
  rw [Functor.map_comp, Functor.map_comp, ← Category.assoc, ← hη, Category.assoc, h,
    ← Category.assoc, hφ, Category.assoc, hη', ← Category.assoc, ← h, Category.assoc]

namespace Crystals

/-- A crystal without homology over a locus vanishes there. -/
theorem isZero_pull_restrictPointsι {O : Set X.obj}
    (hO : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    {N : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (hN : ∀ y ∈ dgPointsIn (deRhamSet X O), ∀ n a,
      ((valueTuple X.deRham N.as.as y).obj a).toDGModule.HomologyVanishes n) :
    IsZero ((pull (restrictPointsι X (· ∈ O) hO)).obj ((ofStable X).obj N)) := by
  let ι := restrictPointsι X (· ∈ O) hO
  have h : IsZero ((StableHomotopy.map _ (isStableCategory_qcoh _)
      (underlyingPullback (deRhamMap ι))).obj N) := by
    refine (Tori.isZero_iff_forall_homologyVanishes _).2 fun y n => ?_
    refine (valueTuple_pullback (deRhamMap ι) N.as.as y).symm ▸ hN _ ?_ n
    exact (nerveEquiv ((ClassicalPrestack.deRhamPoints _).app _ y.1.1)).property
  exact ((ofStable _).map_isZero h).of_iso
    ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap ι))).app N)

/-- **The triangle of a locus.** -/
theorem exists_triangle_cutOut {S O : Set X.obj} (h : CutOut X S O)
    (hS : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ S → b ∈ S) (hO : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (M : Crystals X) : ∃ T : Triangle (Crystals X), T ∈ distTriang _ ∧ T.obj₂ = M ∧
      IsZero ((pull (restrictPointsι X (· ∈ O) hO)).obj T.obj₁) ∧
      IsZero ((pull (restrictPointsι X (· ∈ S) hS)).obj T.obj₃) := by
  have hC := isStableCategory_qcoh X.deRham
  obtain ⟨T, hT, hM, hT₁, hT₃⟩ : ∃ T : Triangle (StableHomotopy hC), T ∈ distTriang _ ∧
      T.obj₂ = (toStable X).obj M ∧
      (∀ y ∈ dgPointsIn (deRhamSet X O), ∀ n a,
        ((valueTuple X.deRham T.obj₁.as.as y).obj a).toDGModule.HomologyVanishes n) ∧
      ∀ y ∈ dgPointsIn (deRhamSet X S), ∀ n a,
        ((valueTuple X.deRham T.obj₃.as.as y).obj a).toDGModule.HomologyVanishes n := by
    have := hC.quasicategory
    let := hoPreadditive hC
    let := suspensionHasShift hC
    have := hasZeroObject_hoFunctor hC.exists_zero
    have := additive_shiftFunctor_hoFunctor hC
    let := cofiberPretriangulated hC (suspensionShiftIso hC)
    obtain ⟨T, hT, hM, hT₁, hT₃, -⟩ := h.exists_triangle (𝟙 X.deRham) (suspensionShiftIso hC)
      (fun _ => Iff.rfl) ((toStable X).obj M)
    exact ⟨T, hT, hM, hT₁, hT₃⟩
  let e : (ofStable X).obj T.obj₂ ≅ M :=
    (ofStable X).mapIso (eqToIso hM) ≪≫ (ofStable X).asEquivalence.counitIso.app M
  exact ⟨_, distinguished_replace₂₃ ((ofStable X).map_distinguished T hT) e (Iso.refl _), rfl,
    isZero_pull_restrictPointsι hO hT₁, isZero_pull_restrictPointsι hS hT₃⟩

end Crystals

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

namespace Crystals

/-- **The characteristic covectors of a crystal with action.** -/
def IsCharacteristic {M : Crystals X} (α : A →ₐ[k] End M) {x : X.obj} [IsDomain (X.p.obj x)]
    (χ : A →ₐ[k] X.p.obj x) (ξ : Covector x) : Prop :=
  Joint.IsCharacteristic (mapAction (toStable X) α) χ ξ

variable [IsNoetherianRing A] {M : Crystals X} {α : A →ₐ[k] End M} {x : X.obj}
  [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x}

/-- Isomorphic crystals with action have the same covectors. -/
theorem isCharacteristic_congr {M' : Crystals X} {α' : A →ₐ[k] End M'} (e : M ≅ M')
    (he : ∀ a, α a ≫ e.hom = e.hom ≫ α' a) :
    IsCharacteristic α χ ξ ↔ IsCharacteristic α' χ ξ := by
  let F := toStable X
  exact Joint.isCharacteristic_congr (α := mapAction F α) (β := mapAction F α') (F.mapIso e)
    fun a => (F.map_comp _ _).symm.trans ((congrArg F.map (he a)).trans (F.map_comp _ _))

/-- A covector of a crystal whose cohomology on all charts is generated by images is one of a
crystal whose image is not zero. -/
theorem IsCharacteristic.exists_of_iSup_range_eq_top {J : Type*} {M' : J → Crystals X}
    {α' : ∀ j, A →ₐ[k] End (M' j)} {f : ∀ j, M' j ⟶ M}
    (hf : ∀ (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (i : ℤ),
      ⨆ j, LinearMap.range ((toStable X ⋙ chartCohomology w i).map (f j)).hom = ⊤)
    (h : ∀ j a, α' j a ≫ f j = f j ≫ α a) (hM : IsCharacteristic α χ ξ) :
    ∃ j, IsCharacteristic (α' j) χ ξ := by
  obtain ⟨w, hw, n, c, g, _, i, hM⟩ := hM
  let G := toStable X ⋙ chartCohomology w i
  obtain ⟨j, hj⟩ := c.exists_isCharacteristic_of_iSup_range_eq_top (hf w i)
    (β := fun j => chartAction (mapAction (toStable X) (α' j)) c i)
    (fun j a => (G.map_comp _ _).symm.trans ((congrArg G.map (h j a)).trans (G.map_comp _ _))) hM
  exact ⟨j, w, hw, n, c, g, ‹_›, i, hj⟩

/-- A covector of a retract is one of the crystal. -/
theorem IsCharacteristic.of_retract {M' : Crystals X} {α' : A →ₐ[k] End M'} (i : M ⟶ M')
    (r : M' ⟶ M) (h : i ≫ r = 𝟙 M)
    (hr : ∀ a, α' a ≫ r = r ≫ α a) (hM : IsCharacteristic α χ ξ) : IsCharacteristic α' χ ξ := by
  have hf (w : X.obj) [Algebra.Smooth k (X.p.obj w)] (j : ℤ) :
      ⨆ _ : Unit, LinearMap.range ((toStable X ⋙ chartCohomology w j).map r).hom = ⊤ := by
    have h' := congrArg (toStable X ⋙ chartCohomology w j).map h
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at h'
    rw [iSup_unique, LinearMap.range_eq_top]
    exact fun x => ⟨_, ConcreteCategory.congr_hom h' x⟩
  exact (hM.exists_of_iSup_range_eq_top hf fun _ => hr).choose_spec

/-- **Triangles**: a covector of the middle term is one of another term. -/
theorem isCharacteristic_of_distinguished {T : Triangle (Crystals X)} (hT : T ∈ distTriang _)
    {α₁ : A →ₐ[k] End T.obj₁} {α₂ : A →ₐ[k] End T.obj₂} {α₃ : A →ₐ[k] End T.obj₃}
    (h₁ : ∀ a, α₁ a ≫ T.mor₁ = T.mor₁ ≫ α₂ a) (h₂ : ∀ a, α₂ a ≫ T.mor₂ = T.mor₂ ≫ α₃ a)
    (h : IsCharacteristic α₂ χ ξ) : IsCharacteristic α₁ χ ξ ∨ IsCharacteristic α₃ χ ξ := by
  let F := toStable X
  exact Joint.isCharacteristic_of_distinguished (F.map_distinguished T hT)
    (α₁ := mapAction F α₁) (α₂ := mapAction F α₂) (α₃ := mapAction F α₃)
    (fun a => (F.map_comp _ _).symm.trans ((congrArg F.map (h₁ a)).trans (F.map_comp _ _)))
    (fun a => (F.map_comp _ _).symm.trans ((congrArg F.map (h₂ a)).trans (F.map_comp _ _))) h

/-- A covector of a coproduct is one of a summand. -/
theorem exists_isCharacteristic_of_isColimit {J : Type u} {M' : J → Crystals X} {s : Cofan M'}
    (hs : IsColimit s) {α : A →ₐ[k] End s.pt} {α' : ∀ j, A →ₐ[k] End (M' j)}
    (h : ∀ j a, α' j a ≫ s.inj j = s.inj j ≫ α a) (hM : IsCharacteristic α χ ξ) :
    ∃ j, IsCharacteristic (α' j) χ ξ := by
  refine hM.exists_of_iSup_range_eq_top (f := s.inj) (fun w _ i => ?_) h
  have : PreservesColimitsOfShape (Discrete J) (chartRestriction w) :=
    FurtherTheory.StableHomotopy.preservesCoproducts (isCocomplete_qcoh _)
      (preservesSmallColimits_underlyingPullback_field _) J
  have : PreservesColimitsOfShape (Discrete J) (toStable X ⋙ chartCohomology w i) :=
    inferInstanceAs (PreservesColimitsOfShape (Discrete J)
      (toStable X ⋙ chartRestriction w ⋙ toComplex w ⋙ DerivedCategory.homologyFunctor _ i))
  rw [eq_top_iff, ← PrTensorLemmas.iSup_range_ι_eq_top _
    (isColimitOfPreserves (toStable X ⋙ chartCohomology w i) hs)]
  exact iSup_le fun j => le_iSup_of_le j.as le_rfl

/-- A covector of a coproduct is one of a summand. -/
theorem exists_isCharacteristic_of_coproduct {J : Type u} {M : J → Crystals X}
    {α : A →ₐ[k] End (∐ M)} {α' : ∀ j, A →ₐ[k] End (M j)}
    (h : ∀ j a, α' j a ≫ Sigma.ι M j = Sigma.ι M j ≫ α a) (hM : IsCharacteristic α χ ξ) :
    ∃ j, IsCharacteristic (α' j) χ ξ :=
  exists_isCharacteristic_of_isColimit (coproductIsCoproduct M) h hM

omit [IsNoetherianRing A] in
/-- A covector at a point over a larger domain that has the values of a given one is characteristic
on a chart if and only if this is. -/
theorem isChartCharacteristic_comp_iff {F : StableHomotopy (isStableCategory_qcoh X.deRham)}
    (α : A →ₐ[k] End F) (hx : IsField (X.p.obj x)) {y : X.obj} [IsDomain (X.p.obj y)] {m : x ⟶ y}
    {ζ : Covector y} (h : ξ.IsExtension m ζ) {w : X.obj} {n : ℕ}
    (c : CoordinateSystem k (X.p.obj w) (Fin n)) (g : w ⟶ x) :
    IsChartCharacteristic α ((X.p.map m).hom.comp χ) c (g ≫ m) (ζ.coordinates c (g ≫ m)) ↔
      IsChartCharacteristic α χ c g (ξ.coordinates c g) := by
  let := hx.toField
  let τ := (X.p.map m).hom.toRingHom
  have hq : (Algebra.TensorProduct.productMap ((X.p.map m).hom.comp χ)
      (X.p.map (g ≫ m)).hom).toRingHom =
        τ.comp (Algebra.TensorProduct.productMap χ (X.p.map g).hom).toRingHom := by
    refine congrArg AlgHom.toRingHom (a₂ := (X.p.map m).hom.comp
      (Algebra.TensorProduct.productMap χ (X.p.map g).hom)) ?_
    refine Algebra.TensorProduct.ext' fun a r => ?_
    rw [Functor.map_comp]
    exact ((X.p.map m).hom.map_mul _ _).symm
  have hη : ζ.coordinates c (g ≫ m) = τ ∘ ξ.coordinates c g := funext fun l => h g _ _ fun a => by
    rw [Functor.map_comp]
    rfl
  refine exists_congr fun _ => exists_congr fun i => ?_
  rw [hq, hη]
  exact c.isCharacteristic_comp_iff _ τ.injective _ _

omit [IsNoetherianRing A] in
/-- Characteristic covectors stay characteristic over larger fields. -/
theorem IsCharacteristic.of_isExtension {y : X.obj} (hx : IsField (X.p.obj x))
    [IsDomain (X.p.obj y)] {m : x ⟶ y} {ζ : Covector y} (h : ξ.IsExtension m ζ)
    (hξ : IsCharacteristic α χ ξ) : IsCharacteristic α ((X.p.map m).hom.comp χ) ζ := by
  obtain ⟨w, hw, n, c, g, h'⟩ := hξ
  exact ⟨w, hw, n, c, g ≫ m, (isChartCharacteristic_comp_iff _ hx h c g).2 h'⟩

/-- A prestack has a smooth chart through a point. -/
def HasChartAt (x : X.obj) : Prop :=
  ∃ w : X.obj, X.HasInfinitesimalLifting w ∧ Algebra.Smooth k (X.p.obj w) ∧ Nonempty (w ⟶ x)

/-- A covector that is characteristic over a larger field is so at points with a smooth chart. -/
theorem isCharacteristic_of_isExtension (hX : X.HasFibreProducts) {y : X.obj}
    (hx : IsField (X.p.obj x)) (hc : HasChartAt x) (hy : IsField (X.p.obj y))
    [IsDomain (X.p.obj y)] {m : x ⟶ y} {ζ : Covector y} (h : ξ.IsExtension m ζ)
    (hζ : IsCharacteristic α ((X.p.map m).hom.comp χ) ζ) : IsCharacteristic α χ ξ := by
  obtain ⟨w, hw, _, ⟨g⟩⟩ := hc
  obtain ⟨w', m', g', n, c, -, hm', -⟩ := exists_coordinates_near hx g
  have := smooth_of_smooth_map hm'
  have hw' := hasInfinitesimalLifting_of_smooth hw m' hm'
  exact ⟨w', hw', n, c, g', (isChartCharacteristic_comp_iff _ hx h c g').1
    ((Joint.isCharacteristic_iff hX hy hw' c (g' ≫ m)).1 hζ)⟩

/-- A crystal that vanishes on an open locus has no cohomology on its charts. -/
theorem isZero_chartCohomology {O : Set X.obj} (hO : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hM : IsZero ((pull (restrictPointsι X (· ∈ O) hO)).obj M)) {w : X.obj}
    [Algebra.Smooth k (X.p.obj w)] (hw : w ∈ O) (i : ℤ) :
    IsZero ((toStable X ⋙ chartCohomology w i).obj M) := by
  let ι := restrictPointsι X (· ∈ O) hO
  let G := restrictPointsLift (P := (· ∈ O)) (hP := hO) (pointFunctor X (𝟙 (pointSpec w))) fun z =>
    hO ((sliceSection X (𝟙 (pointSpec w))).obj z).2.down hw
  have hG : deRhamMap (pointFunctor X (𝟙 (pointSpec w))) = deRhamMap G ≫ deRhamMap ι :=
    (LanglandsTheory.deRhamMap_comp_eq G ι).symm
  obtain ⟨e⟩ := nonempty_pull_toStable ι
  have h := ((toStable _).map_isZero hM).of_iso (e.app M)
  have hr : chartRestriction w = StableHomotopy.map _ (isStableCategory_qcoh _)
      (underlyingPullback (deRhamMap ι)) ⋙ hoPull (deRhamMap G) :=
    (congrArg (StableHomotopy.map _ _) ((congrArg underlyingPullback hG).trans
      (underlyingPullback_trans _ _).symm)).trans (StableHomotopy.map_comp _ _)
  have h' : IsZero ((chartRestriction w).obj ((toStable X).obj M)) := by
    rw [hr]
    exact (hoPull (deRhamMap G)).map_isZero h
  exact (toComplex w ⋙ DerivedCategory.homologyFunctor _ i).map_isZero h'

omit [CharZero k] [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] [IsDomain (X.p.obj x)] in
/-- A map to a point with values in a field factors through a localisation. -/
theorem exists_factor_away {w : X.obj} (g : w ⟶ x) (hx : IsField (X.p.obj x)) {f : X.p.obj w}
    (hf : (X.p.map g).hom f ≠ 0) : ∃ (w' : X.obj) (m : w ⟶ w') (g' : w' ⟶ x), m ≫ g' = g ∧
      (X.p.map m).hom.toRingHom.Smooth ∧ IsUnit ((X.p.map m).hom f) := by
  have := hx.isDomain
  obtain ⟨w', m, e, hm, hs, -⟩ := exists_away w
    (q := ⟨RingHom.ker (X.p.map g).hom.toRingHom, RingHom.ker_isPrime _⟩) (g := f) hf
  obtain ⟨b, hb⟩ := hx.mul_inv_cancel hf
  let l : CommAlgCat.of k (Localization.Away f) ⟶ X.p.obj x :=
    CommAlgCat.ofHom (IsLocalization.liftAlgHom (M := Submonoid.powers f) (f := (X.p.map g).hom)
      (fun ⟨_, n, hn⟩ => by subst hn; rw [map_pow]; exact (IsUnit.of_mul_eq_one b hb).pow n))
  obtain ⟨g', -, hg⟩ := X.exists_factor m g (e.inv ≫ l) (by
    rw [hm, Category.assoc, Iso.hom_inv_id_assoc]
    ext r
    exact (IsLocalization.lift_eq _ r).symm)
  refine ⟨w', m, g', hg, hs, ?_⟩
  rw [hm]
  exact (IsLocalization.Away.algebraMap_isUnit f).map e.hom.hom

/-- A crystal that vanishes on an open locus has no covectors there. -/
theorem not_isCharacteristic_of_isZero {S O : Set X.obj} (h : CutOut X S O)
    (hO : ∀ {a b : X.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hM : IsZero ((pull (restrictPointsι X (· ∈ O) hO)).obj M)) (hx : x ∈ O)
    (hx' : IsField (X.p.obj x)) : ¬ IsCharacteristic α χ ξ := by
  rintro ⟨w, hw, n, c, g, h'⟩
  obtain ⟨_, -⟩ := id h'
  -- a function near the point that keeps the chart in the locus
  obtain ⟨t, ht⟩ := h w (Algebra.Smooth.isReduced_of_field k)
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ t, (X.p.map g).hom f ≠ 0 := by
    by_contra! h₀
    refine one_ne_zero ((Ideal.mem_bot (R := X.p.obj x)).1 (Ideal.span_le.2 ?_
      (((ht x g inferInstance).2.1 hx).ge trivial)))
    rintro _ ⟨f, hf, rfl⟩
    exact h₀ f hf
  obtain ⟨w', m, g', rfl, hm, hu⟩ := exists_factor_away g hx' hf0
  have hw' : w' ∈ O := by
    have := smooth_of_smooth_map hm
    exact (ht w' m (Algebra.Smooth.isReduced_of_field k)).2.2
      (Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span ⟨f, hf, rfl⟩) hu)
  have := smooth_of_smooth_map hm
  obtain ⟨w₂, m₂, g₂, n₂, c₂, rfl, hm₂, -⟩ := exists_coordinates_near hx' g'
  have := smooth_of_smooth_map hm₂
  have hm' : (X.p.map (m ≫ m₂)).hom.toRingHom.Smooth := by
    rw [Functor.map_comp]
    exact hm.comp hm₂
  rw [← Category.assoc] at h'
  obtain ⟨_, i, hi⟩ := ((isSmoothLocal_isChartCharacteristic (mapAction (toStable X) α)
    χ).coordinates_comp_iff c c₂ ξ (m ≫ m₂) g₂ hm').2 h'
  have hz := isZero_chartCohomology hO hM (hO m₂ hw') i
  exact not_nontrivial_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero hz)
    (c₂.nontrivial_of_isCharacteristic hi)

end Crystals

/-- Isomorphic crystals with action have the same covectors. -/
theorem ActionIso.isCharacteristic_iff [IsNoetherianRing A] {M M' : Crystals X}
    {α : A →ₐ[k] End M} {α' : A →ₐ[k] End M'} (h : ActionIso α α') {x : X.obj}
    [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x} {ξ : Covector x} :
    Crystals.IsCharacteristic α χ ξ ↔ Crystals.IsCharacteristic α' χ ξ :=
  let ⟨e, he⟩ := h
  Crystals.isCharacteristic_congr e he

section DirectImages

variable {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory} [IsNoetherianRing A] {y : Y.obj}
  [IsDomain (Y.p.obj y)] {χ : A →ₐ[k] Y.p.obj y} {ξ : Covector y}

open Crystals

/-- **Direct images of triangles.** -/
theorem IsPushed.isCharacteristic_of_distinguished (hf : HasDirectImages f)
    {T : Triangle (Crystals X)} (hT : T ∈ distTriang _)
    {α₁ : A →ₐ[k] End T.obj₁} {α₂ : A →ₐ[k] End T.obj₂} {α₃ : A →ₐ[k] End T.obj₃}
    (h₁ : ∀ a, α₁ a ≫ T.mor₁ = T.mor₁ ≫ α₂ a) (h₂ : ∀ a, α₂ a ≫ T.mor₂ = T.mor₂ ≫ α₃ a)
    {V₁ V₂ V₃ : Crystals Y} {β₁ : A →ₐ[k] End V₁} {β₂ : A →ₐ[k] End V₂} {β₃ : A →ₐ[k] End V₃}
    (hV₁ : IsPushed f α₁ β₁) (hV₂ : IsPushed f α₂ β₂) (hV₃ : IsPushed f α₃ β₃)
    (h : IsCharacteristic β₂ χ ξ) : IsCharacteristic β₁ χ ξ ∨ IsCharacteristic β₃ χ ξ := by
  obtain ⟨η₁, u₁, e₁⟩ := hV₁
  obtain ⟨η₂, u₂, e₂⟩ := hV₂
  obtain ⟨η₃, u₃, e₃⟩ := hV₃
  have : (pull f).IsRightAdjoint := Functor.IsUniversalArrowTo.isRightAdjoint fun M => by
    obtain ⟨V, -, η, hη, -⟩ := hf.exists_isPushed (Algebra.ofId k (End M))
    exact ⟨V, η, hη⟩
  obtain ⟨g₁, g₂, g₃, hg, h₁', h₂'⟩ := u₁.exists_distTriang hT u₂ u₃
  refine Crystals.isCharacteristic_of_distinguished hg (α₁ := β₁) (α₂ := β₂) (α₃ := β₃)
    (fun a => (u₁ _).1 ?_) (fun a => (u₂ _).1 ?_) h
  · exact IsPushed.comp_map_eq e₁ e₂ h₁ h₁' a
  · exact IsPushed.comp_map_eq e₂ e₃ h₂ h₂' a

/-- **Direct images of coproducts.** -/
theorem IsPushed.exists_isCharacteristic_of_coproduct {J : Type u}
    {M : J → Crystals X} {α : A →ₐ[k] End (∐ M)} {α' : ∀ j, A →ₐ[k] End (M j)}
    (h : ∀ j a, α' j a ≫ Sigma.ι M j = Sigma.ι M j ≫ α a) {V : Crystals Y} {β : A →ₐ[k] End V}
    (hV : IsPushed f α β) {V' : J → Crystals Y} {β' : ∀ j, A →ₐ[k] End (V' j)}
    (hV' : ∀ j, IsPushed f (α' j) (β' j)) (hβ : IsCharacteristic β χ ξ) :
    ∃ j, IsCharacteristic (β' j) χ ξ := by
  obtain ⟨η, u, e⟩ := hV
  choose η' u' e' using hV'
  choose ι hι using fun j => (u' j V).2 (Sigma.ι M j ≫ η)
  choose d hd using fun t : Cofan V' =>
    (u t.pt).2 (Sigma.desc fun j => η' j ≫ (pull f).map (t.inj j))
  simp only at hι hd
  refine exists_isCharacteristic_of_isColimit (s := Cofan.mk V ι) (Cofan.IsColimit.mk _ d
    (fun t j => (u' j _).1 ?_) fun t m hm => (u _).1 (Sigma.hom_ext _ _ fun j => ?_))
    (fun j a => (u' j _).1 (IsPushed.comp_map_eq (e' j) e (h j) (hι j) a)) hβ
  · simp only [Cofan.inj, Cofan.mk_ι_app, Functor.map_comp]
    rw [← Category.assoc, hι, Category.assoc, hd, Sigma.ι_desc]
    rfl
  · simp only
    rw [hd, Sigma.ι_desc, ← Category.assoc, ← hι, Category.assoc, ← Functor.map_comp]
    exact congrArg (η' j ≫ (pull f).map ·) (hm j)

end DirectImages

end SatakeTheory.Transforms

end
