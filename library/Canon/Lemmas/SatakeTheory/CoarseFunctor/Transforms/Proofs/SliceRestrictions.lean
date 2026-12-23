import Canon.Lemmas.RingTheory.FiniteTypeSource
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.ChartSupport
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.CrystalDegrees
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.PointVanishing
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SmoothImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UniversalImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Slices

/-!
# Restriction of crystals to slices

Let `q : P ⟶ X` be a smooth affine map of prestacks in groupoids.  The pullbacks to `P` of crystals
on `X`, and of maps of crystals, vanish at a point if they vanish on charts of `X` that reach it.
Direct images vanish at a point if the crystal vanishes over it.

## Main results

* `SatakeTheory.Transforms.HasUniversalPoints.hasInfinitesimalLifting_obj`: lifting.
* `SatakeTheory.Transforms.HasUniversalPoints.isZero_pull_directImage`: direct images.
* `SatakeTheory.Transforms.isZero_pull_of_isLocallyReached`: crystals that vanish on charts.
* `SatakeTheory.Transforms.homologyFunctor_map_eq_zero_of_isLocallyReached`: maps.
-/

noncomputable section

universe u v w

open CategoryTheory Limits Opposite DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open SatakeTheory.CoarseFunctor.Joint

/-- A linear map is zero if it is after flat base changes that reach all primes. -/
theorem LinearMap.eq_zero_of_forall_flat {R : Type u} {M N : Type v} [CommRing R] [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] {f : M →ₗ[R] N}
    (h : ∀ p : PrimeSpectrum R, ∃ (S : Type w) (_ : CommRing S) (_ : Algebra R S),
      Module.Flat R S ∧ p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
        f.lTensor S = 0) : f = 0 := by
  rw [← LinearMap.range_eq_bot, ← Submodule.subsingleton_iff_eq_bot]
  refine Module.subsingleton_of_forall_flat (R := R) fun p => ?_
  obtain ⟨S, _, _, hS, hp, hf⟩ := h p
  refine ⟨S, _, _, hS, hp, subsingleton_of_forall_eq 0 fun x => ?_⟩
  obtain ⟨y, rfl⟩ := LinearMap.lTensor_surjective S f.surjective_rangeRestrict x
  refine Module.Flat.lTensor_preserves_injective_linearMap (M := S) f.range.subtype
    f.range.injective_subtype ?_
  rw [map_zero, ← LinearMap.lTensor_comp_apply]
  exact DFunLike.congr_fun hf y

namespace SatakeTheory.Transforms

section Points

variable {k : Type u} [CommRing k]

/-- Sections of smooth maps of affine schemes extend from closed subschemes of square zero. -/
theorem exists_retraction_of_smooth {A B C : CommAlgCat.{u} k} {i : A ⟶ B}
    (hi : i.hom.toRingHom.Smooth) {p : A ⟶ C} (hp : IsThickening p) {s : B ⟶ C}
    (h : i ≫ s = p) : ∃ r : B ⟶ A, i ≫ r = 𝟙 A ∧ r ≫ p = s := by
  let := i.hom.toRingHom.toAlgebra
  let := p.hom.toRingHom.toAlgebra
  have : Algebra.Smooth A B := hi
  have : IsScalarTower k A B := .of_algebraMap_eq fun c => (i.hom.commutes c).symm
  have hk : IsNilpotent (RingHom.ker (Algebra.ofId A C : A →+* C)) := by
    refine ⟨2, ?_⟩
    rw [pow_two, Ideal.zero_eq_bot, eq_bot_iff, Ideal.mul_le]
    exact fun a ha b hb => hp.2 a b ha hb
  let σ : B →ₐ[A] C := { s.hom with commutes' := fun a => congrArg (fun f => f.hom a) h }
  let r := Algebra.FormallySmooth.liftOfSurjective σ (Algebra.ofId A C) hp.1 hk
  refine ⟨CommAlgCat.ofHom (r.restrictScalars k), CommAlgCat.hom_ext (AlgHom.ext r.commutes),
    CommAlgCat.hom_ext (AlgHom.ext fun b => ?_)⟩
  exact Algebra.FormallySmooth.liftOfSurjective_apply σ (Algebra.ofId A C) hp.1 hk b

variable {P X : ClassicalPrestack k} {q : P.toBasedCategory ⥤ᵇ X.toBasedCategory}

/-- **Smooth affine maps lift along thickenings.** -/
theorem HasUniversalPoints.isFormallySmooth (hq : HasUniversalPoints (smoothMaps k) q) :
    IsFormallySmooth q := by
  intro w₀ x p hp
  obtain ⟨c, m, hm, hu⟩ := hq.exists_universal x
  obtain ⟨s, hs⟩ := (hu w₀).2 p
  have hp' : IsThickening (imageMap q p) :=
    (isThickening_comp_iso_iff _ (eqToIso (q.w_obj w₀))).2 hp
  obtain ⟨r, hr, hr'⟩ := exists_retraction_of_smooth hm hp' (s := P.p.map s) (by
    rw [← hs, imageMap_map])
  obtain ⟨w, φ, e, hφ⟩ := P.exists_lift_iso c r
  obtain ⟨f, hf, hf'⟩ := P.exists_factor φ s (e.inv ≫ imageMap q p) (by
    rw [hφ, Category.assoc, e.hom_inv_id_assoc, hr'])
  have : IsIso (X.p.map (m ≫ q.map φ)) := by
    have h : X.p.map (m ≫ q.map φ) ≫ eqToHom (q.w_obj w) = e.hom :=
      (imageMap_map q m φ).trans (by rw [hφ, ← Category.assoc, hr, Category.id_comp])
    exact (isIso_comp_right_iff _ (eqToHom (q.w_obj w))).1 (h ▸ inferInstance)
  have := isIso_of_isIso_map (m ≫ q.map φ)
  refine ⟨w, f, (asIso (m ≫ q.map φ)).symm, (IsIso.inv_comp_eq _).2 ?_⟩
  rw [Category.assoc, ← q.map_comp, hf']
  exact hs.symm

/-- **Lifting along smooth affine maps.** -/
theorem HasUniversalPoints.hasInfinitesimalLifting_obj (hq : HasUniversalPoints (smoothMaps k) q)
    {w : P.obj} (hw : P.HasInfinitesimalLifting w) : X.HasInfinitesimalLifting (q.obj w) :=
  hq.isFormallySmooth.hasInfinitesimalLifting hw

/-- Points that are reached smooth locally map to such points. -/
theorem isLocallyReached_of_hom {ι : Type*} {a : ι → X.obj} {x y : X.obj} (s : x ⟶ y)
    (h : X.IsLocallyReached RingHom.Smooth a x) : X.IsLocallyReached RingHom.Smooth a y := by
  intro p
  obtain ⟨c, m, hm, hp, i, ⟨g⟩⟩ := h (PrimeSpectrum.comap (X.p.map s).hom.toRingHom p)
  let := (X.p.map s).hom.toRingHom.toAlgebra
  let := (X.p.map m).hom.toRingHom.toAlgebra
  have : Algebra.Smooth (X.p.obj x) (X.p.obj c) := hm
  have : IsScalarTower k (X.p.obj x) (X.p.obj y) :=
    .of_algebraMap_eq fun r => ((X.p.map s).hom.commutes r).symm
  have : IsScalarTower k (X.p.obj x) (X.p.obj c) :=
    .of_algebraMap_eq fun r => ((X.p.map m).hom.commutes r).symm
  obtain ⟨r, rfl⟩ := Algebra.FiniteType.mem_range_comap_baseChange (B := X.p.obj c) p hp
  obtain ⟨z, l, e, hl, hls, hlr⟩ := SatakeTheory.OneLabel.exists_smooth_map y
    (S := CommAlgCat.of k (X.p.obj y ⊗[X.p.obj x] X.p.obj c))
    (CommAlgCat.ofHom (IsScalarTower.toAlgHom k _ _))
    (RingHom.smooth_algebraMap.2 inferInstance) r
  obtain ⟨t, -, -⟩ := X.exists_factor m (s ≫ l) (CommAlgCat.ofHom
    ((Algebra.TensorProduct.includeRight (R := X.p.obj x) (A := X.p.obj y)).restrictScalars k) ≫
      eqToHom e) (by
    rw [Functor.map_comp, hl, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ eqToHom e) (CommAlgCat.hom_ext (AlgHom.ext fun b =>
      ((Algebra.TensorProduct.includeRight (R := X.p.obj x) (A := X.p.obj y)
        (B := X.p.obj c)).commutes b).symm)))
  exact ⟨z, l, hls, hlr, i, ⟨g ≫ t⟩⟩

end Points

variable {k : Type u} [Field k] [CharZero k] {P X : ClassicalPrestack k}
  {q : P.toBasedCategory ⥤ᵇ X.toBasedCategory}

/-- Restrictions to the scheme of a point in the stable homotopy category. -/
theorem isZero_chartRestriction_iff {x : X.obj} {M : Crystals X} :
    IsZero ((chartRestriction x).obj ((Crystals.toStable X).obj M)) ↔
      IsZero ((atPoint (BasedFunctor.id _) x).obj M) := by
  obtain ⟨i⟩ := nonempty_pull_toStable (pointPrestack x)
  exact ⟨fun h => IsZero.of_full_of_faithful_of_isZero (Crystals.toStable _) _
    (h.of_iso (i.app M).symm), fun h => ((Crystals.toStable _).map_isZero h).of_iso (i.app M)⟩

/-- **Crystals that vanish on charts** vanish at the points which these reach. -/
theorem isZero_atPoint_of_isLocallyReached {ι : Type*} {a : ι → X.obj} {x : X.obj}
    (h : X.IsLocallyReached RingHom.Smooth a x) {F : Crystals X}
    (hF : ∀ i, IsZero ((atPoint (BasedFunctor.id _) (a i)).obj F)) :
    IsZero ((atPoint (BasedFunctor.id _) x).obj F) := by
  have key : SatakeTheory.OneLabel.ZeroOver {y | Nonempty (x ⟶ y)} ((Crystals.toStable X).obj F) :=
    zeroOver_of_reached (O := {y | Nonempty (x ⟶ y)}) (fun f hg => hg.map (· ≫ f))
        fun y hy _ p => by
      obtain ⟨c, m, hm, hp, i, ⟨t⟩⟩ := isLocallyReached_of_hom hy.some h p
      exact ⟨c, m, hm, hp, isZero_atPoint_of_hom (F := BasedFunctor.id _)
        (G := BasedFunctor.id _) t (hF i)⟩
  refine IsZero.of_iso ((isZero_atPoint_iff (BasedFunctor.id _) x _).2 fun y hy n a => ?_)
    ((atPoint _ _).mapIso ((Crystals.ofStable X).asEquivalence.counitIso.app F).symm)
  exact key y hy n a

/-- Crystals vanish on the chart of a point if they do on its scheme. -/
theorem isZero_pull_elementsProj_iff {x : X.obj} {M : Crystals X} :
    IsZero ((Crystals.pull (elementsProj X (coyoneda.obj (op x)))).obj M) ↔
      IsZero ((atPoint (BasedFunctor.id _) x).obj M) := by
  obtain ⟨i⟩ := nonempty_pull_toStable (elementsProj X (coyoneda.obj (op x)))
  rw [← isZero_chartRestriction_iff, ← isZero_toChart_iff]
  exact ⟨fun h => ((Crystals.toStable _).map_isZero h).of_iso (i.app M),
    fun h => IsZero.of_full_of_faithful_of_isZero (Crystals.toStable _) _
      (h.of_iso (i.app M).symm)⟩

/-- Crystals that vanish at all points are zero. -/
theorem isZero_of_forall_atPoint {M : Crystals X}
    (h : ∀ x, IsZero ((atPoint (BasedFunctor.id _) x).obj M)) : IsZero M := by
  refine IsZero.of_full_of_faithful_of_isZero (Crystals.toStable X) _
    ((SatakeTheory.Tori.isZero_iff_forall_homologyVanishes _).2 fun y => ?_)
  exact (isZero_atPoint_iff (BasedFunctor.id _) (classicalPointAt y) _).1 ((h _).of_iso
    ((atPoint _ _).mapIso ((Crystals.ofStable X).asEquivalence.counitIso.app M))) y ⟨𝟙 _⟩

/-- Inverse images vanish at the points over those where the crystal does. -/
theorem isZero_atPoint_pull (q : P.toBasedCategory ⥤ᵇ X.toBasedCategory) {w : P.obj} {x : X.obj}
    (m : x ⟶ q.obj w) {F : Crystals X} (h : IsZero ((atPoint (BasedFunctor.id _) x).obj F)) :
    IsZero ((atPoint (BasedFunctor.id _) w).obj ((Crystals.pull q).obj F)) := by
  have h' : IsZero ((atPoint q w).obj F) := isZero_atPoint_of_hom (F := BasedFunctor.id _) m h
  rw [atPoint, Crystals.pull_comp] at h'
  exact h'

/-- **Direct images vanish at a point** if the crystal does at the points over it. -/
theorem HasUniversalPoints.isZero_pull_directImage (hq : HasUniversalPoints (smoothMaps k) q)
    {Γ : Crystals P ⥤ Crystals X} (adj : Crystals.pull q ⊣ Γ) {x : X.obj} {G : Crystals P}
    (hG : ∀ z : P.obj, Nonempty (x ⟶ q.obj z) →
      IsZero ((Crystals.pull (elementsProj P (coyoneda.obj (op z)))).obj G)) :
    IsZero ((chartRestriction x).obj ((Crystals.toStable X).obj (Γ.obj G))) := by
  have sq : IsCartesian (elementsProj P (q.toFunctor ⋙ coyoneda.obj (op x)))
      (LanglandsSpectral.sliceMap q x) q (elementsProj X (coyoneda.obj (op x))) :=
    (LanglandsSpectral.isPullback_pointsMap_sliceMap q x).flip
  have := (hq.of_isCartesian sq).isLeftAdjoint_pull
  obtain ⟨e, -, -⟩ := hq.exists_baseChange adj sq
    (Adjunction.ofIsLeftAdjoint (Crystals.pull (LanglandsSpectral.sliceMap q x)))
  have hG' : IsZero ((Crystals.pull (elementsProj P (q.toFunctor ⋙ coyoneda.obj (op x)))).obj G) :=
    isZero_of_forall_atPoint fun z => isZero_atPoint_pull (elementsProj P _) (𝟙 z.1)
      (isZero_pull_elementsProj_iff.1 (hG z.1 ⟨z.2⟩))
  rw [isZero_chartRestriction_iff, ← isZero_pull_elementsProj_iff]
  exact ((Functor.rightAdjoint _).map_isZero hG').of_iso (e.app G)

/-- Maps of crystals that vanish on charts vanish on cohomology at the points which these reach. -/
theorem chartCohomology_map_eq_zero [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))] {ι : Type*} {a : ι → X.obj}
    {x : X.obj} [Algebra.Smooth k (X.p.obj x)] (h : X.IsLocallyReached RingHom.Smooth a x)
    {F G : StableHomotopy (Prestack.isStableCategory_qcoh X.deRham)} {f : F ⟶ G}
    (hf : ∀ i, (chartRestriction (a i)).map f = 0) (n : ℤ) : (chartCohomology x n).map f = 0 := by
  let (M : ModuleCat.{u} (differentialOperators k (X.p.obj x))) : Module (X.p.obj x) M :=
    SmoothCrystals.functionsModule (k := k) (R := X.p.obj x) M
  have key : SmoothCrystals.functionsMap ((chartCohomology x n).map f) = 0 := by
    refine LinearMap.eq_zero_of_forall_flat fun p => ?_
    obtain ⟨c, m, hm, hp, i, ⟨t⟩⟩ := h p
    have := smooth_of_smooth_map hm
    have h' := StableHomotopy.nonempty_iso (hC := Prestack.isStableCategory_qcoh X.deRham)
      (hD := Prestack.isStableCategory_qcoh (LanglandsStatement.schemeDeRham (pointSpec c)))
      (SatakeTheory.CoarseFunctor.Frame.areNaturallyEquivalent_pointRestriction t)
    rw [StableHomotopy.map_comp (hD := Prestack.isStableCategory_qcoh _)] at h'
    obtain ⟨e'⟩ := h'
    have hc : (chartRestriction c).map f = 0 := Functor.map_eq_zero_of_iso e'.symm
      ((congrArg (pointPullback t).map (hf i)).trans (Functor.map_zero _ _ _))
    obtain ⟨e⟩ := nonempty_chartCohomology_iso n m hm
    let := (X.p.map m).hom.toRingHom.toAlgebra
    have : IsScalarTower k (X.p.obj x) (X.p.obj c) :=
      IsScalarTower.of_algebraMap_eq fun c => ((X.p.map m).hom.commutes c).symm
    have : Algebra.Smooth (X.p.obj x) (X.p.obj c) := hm
    have h₁ := Functor.map_eq_zero_of_iso e (f := f) ((congrArg
      (toComplex c ⋙ DerivedCategory.homologyFunctor _ n).map hc).trans (Functor.map_zero _ _ _))
    exact ⟨X.p.obj c, inferInstance, inferInstance, inferInstance, hp,
      LinearMap.ext fun z => congrArg (fun u => u.hom z) h₁⟩
  exact ModuleCat.hom_ext (LinearMap.ext fun z => DFunLike.congr_fun key z)

section Reached

variable {ι : Type*} {a : ι → X.obj} {w : P.obj}
  (h : X.IsLocallyReached RingHom.Smooth a (q.obj w))

include h

/-- **Crystals that vanish on charts** vanish at the points which these reach. -/
theorem isZero_pull_of_isLocallyReached {F : Crystals X}
    (hF : ∀ i, IsZero ((chartRestriction (a i)).obj ((Crystals.toStable X).obj F))) :
    IsZero ((Crystals.pull (elementsProj P (coyoneda.obj (op w)))).obj
      ((Crystals.pull q).obj F)) :=
  isZero_pull_elementsProj_iff.2 (isZero_atPoint_pull q (𝟙 _)
    (isZero_atPoint_of_isLocallyReached h fun i => isZero_chartRestriction_iff.1 (hF i)))

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  [Algebra.Smooth k (P.p.obj w)]

/-- **Maps that vanish on charts** vanish on cohomology at the points which these reach. -/
theorem homologyFunctor_map_eq_zero_of_isLocallyReached {F G : Crystals X} {f : F ⟶ G}
    (hf : ∀ i, (chartRestriction (a i)).map ((Crystals.toStable X).map f) = 0) (n : ℤ) :
    (DerivedCategory.homologyFunctor _ n).map
      ((pointComplex w).map ((Crystals.pull q).map f)) = 0 := by
  have := Crystals.smooth_obj q w
  obtain ⟨e⟩ := nonempty_chartCohomology_pull q (𝟙 (q.obj w)) (RingHom.Smooth.of_bijective
    (CommAlgCat.algEquivOfIso (asIso (imageMap q (𝟙 (q.obj w))))).bijective) n
  let := (imageMap q (𝟙 (q.obj w))).hom.toRingHom.toAlgebra
  have : IsScalarTower k (X.p.obj (q.obj w)) (P.p.obj w) :=
    IsScalarTower.of_algebraMap_eq fun c => ((imageMap q (𝟙 (q.obj w))).hom.commutes c).symm
  exact Functor.map_eq_zero_of_iso e.symm (f := f)
    ((congrArg (SmoothCrystals.inverseImage k _ _).map
      (chartCohomology_map_eq_zero h hf n)).trans (Functor.map_zero _ _ _))

end Reached

end SatakeTheory.Transforms

end
