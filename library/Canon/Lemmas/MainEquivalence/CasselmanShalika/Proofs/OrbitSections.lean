import Canon.Lemmas.MainEquivalence.Atlas.Proofs.AtlasCohomology
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitIntegrals
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointDegrees
import Canon.Lemmas.MainEquivalence.Contraction.Proofs.MissedTypes
import Canon.Lemmas.MainEquivalence.Crystals.Proofs.LinearCrystals
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerCharts
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.UnitImage

/-!
# Sections over an orbit of loops and pairings

The pairing of a crystal with the exponential of a character on the orbit of `1`, extended by zero,
is the cohomology of a product on this orbit, an affine space.  If it is zero, then the exponential
of the inverse character has no maps to the restriction of the crystal to the orbit.

## Main results

* `SatakeTheory.MainEquivalence.IsDirectImageAt.subsingleton_hom`: sections on a free atlas.
* `SatakeTheory.MainEquivalence.subsingleton_hom_of_isZero_towerImage`: sections on an affine space.
* `SatakeTheory.MainEquivalence.subsingleton_hom_of_isZero_pairing`: maps on the orbit of `1`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite DerivedGeometry HopfAlgebra LanglandsTheory
  LanglandsSpectral LanglandsStatement SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (affineLine base deRhamMap ofFunctor toFinal)
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor (unitObject)
open SatakeTheory.CoarseFunctor.Joint (chartComplex directImage isZero_directImage_chartComplex_iff)

namespace SatakeTheory.MainEquivalence

attribute [local instance] smooth_base

variable {k : Type u} [Field k] [CharZero k]

section Charts

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Sections on a free atlas.** A crystal whose direct image to a point is zero has no sections if
the direct image is computed on a free atlas. -/
theorem IsDirectImageAt.subsingleton_hom {X : ClassicalPrestack k}
    {T : sheafColours X.deRham ⥤ sheafColours (base k).deRham} {a : X.obj}
    [Algebra.Smooth k (X.p.obj a)] {d : ℤ}
    (h : IsDirectImageAt T (CommAlgCat.of k k : (base k).obj) a (Algebra.ofId k _) d)
    (ha : _root_.MainEquivalence.IsFreeAtlas X.p a) {N : sheafColours X.deRham}
    (hN : IsZero (T.obj N)) : Subsingleton (𝟙_ _ ⟶ N) := by
  obtain ⟨G, ⟨i⟩, ⟨j⟩⟩ := h
  let c := toSheafColours X.deRham
  let c' : StableHomotopy (isStableCategory_qcoh (base k).deRham) ⥤ sheafColours (base k).deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  have : c'.IsEquivalence := isEquivalence_toSheafColours _
  let M : StableHomotopy (isStableCategory_qcoh X.deRham) := c.objPreimage N
  let e : c.obj M ≅ N := c.objObjPreimageIso N
  have h₁ : IsZero (G.obj M) :=
    IsZero.of_full_of_faithful_of_isZero c' _ (hN.of_iso ((i.app M).symm ≪≫ T.mapIso e))
  have h₂ : IsZero (((directImage (Algebra.ofId k (X.p.obj a))).obj ((chartComplex a).obj M))⟦d⟧) :=
    ((chartComplex _).map_isZero h₁).of_iso (j.app M).symm
  have h₃ := (isZero_directImage_chartComplex_iff ha M).1
    (IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ d) _ h₂) 0
  obtain ⟨l⟩ := nonempty_toSheafColours_unitObject_iso X.deRham
  have h₄ : Subsingleton (unitObject X.deRham ⟶ M) :=
    ((Iso.refl _).homCongr ((shiftFunctorZero _ ℤ).app M)).symm.subsingleton
  have : Subsingleton (c.obj (unitObject X.deRham) ⟶ c.obj M) :=
    @Equiv.subsingleton _ _ (Functor.FullyFaithful.ofFullyFaithful c).homEquiv.symm h₄
  exact (l.homCongr e).symm.subsingleton

/-- **Sections on an affine space.** A crystal on an affine space whose direct image to a point is
zero has no sections. -/
theorem subsingleton_hom_of_isZero_towerImage {I : Type u} {d : ℕ} (e : I ≃ Fin d)
    {N : sheafColours (ofFunctor (coyoneda.obj (op (CommAlgCat.of k (MvPolynomial I k))))).deRham}
    (hN : IsZero ((towerImage (base k) d).obj ((colourPullback (deRhamMap
      (affineTowerSpread (base k) e))).obj ((colourPullback (deRhamMap (prodFst _ (base k)))).obj
        N)))) : Subsingleton (𝟙_ _ ⟶ N) := by
  let A : CommAlgCat.{u} k := .of k (MvPolynomial I k)
  let V := ofFunctor (coyoneda.obj (op A))
  let a : V.obj := ⟨A, 𝟙 A⟩
  let v : (V.prod (base k)).obj :=
    { fst := a
      snd := A
      iso := Iso.refl _
      isHomLift := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) (𝟙 A) }
  have : Finite I := .of_equiv _ e.symm
  have hA : Algebra.Smooth k (MvPolynomial I k) := ⟨inferInstance, inferInstance⟩
  have : Algebra.Smooth k (V.p.obj a) := hA
  have : Algebra.Smooth k ((V.prod (base k)).p.obj v) := hA
  have h₁ := isDirectImageAt_affineTowerSpread (Z := base k) e (z := CommAlgCat.of k k) (v := v)
    (CommAlgCat.ofHom (Algebra.ofId k _)) (φ := CommAlgCat.ofHom (Algebra.ofId k _))
    (hφ := IsHomLift.map (𝟭 (CommAlgCat.{u} k)) _) (by
      have h : (MvPolynomial.aevalTower (Algebra.ofId k A) fun i => MvPolynomial.X i).toRingHom =
          RingHom.id (MvPolynomial I k) :=
        MvPolynomial.ringHom_ext (fun a => MvPolynomial.aevalTower_C _ _ _)
          fun i => MvPolynomial.aevalTower_X _ _ _
      exact (congrArg (fun t : _ →+* _ => Function.Bijective t) h).mpr Function.bijective_id)
  have h₂ := isDirectImageAt_colourPullback (prodFst V (base k)) (x := v) (y := a) (𝟙 a) (σ := 𝟙 A)
    (φ := AlgHom.id k A) (hg := IsHomLift.map V.p (𝟙 a)) Function.bijective_id rfl
  exact (h₂.comp h₁).subsingleton_hom (_root_.MainEquivalence.isFreeAtlas_of_isInitial _
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda (op A)))) hN

end Charts

variable [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H) {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hH hroot hev htor hlpos in
/-- **Maps on the orbit of `1`.** If the pairing of a crystal with the exponential of a character on
the orbit of `1` is zero, then the exponential of the inverse character has no maps to the
restriction of the crystal to this orbit. -/
theorem subsingleton_hom_of_isZero_pairing {e e' : sheafColours (affineLine k).deRham}
    (hee' : Nonempty (e ⊗ e' ≅ 𝟙_ _)) {W' : sheafColours (framedChains k H 1).deRham}
    (hW' : IsWhittakerCrystal D b b.height e' 0 W')
    {F : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (base k).deRham}
    (hF : HasKernel (𝟙 _) (deRhamMap (toFinal _)) W' F)
    {M : sheafColours (framedChains k H 1).deRham} (hM : IsZero (F.obj M)) :
    Subsingleton ((colourPullback (deRhamMap (functionMap
        (D.orbitCharacter b b.height (0 : X →+ ℤ) k)))).obj e ⟶
      (colourPullback (deRhamMap (orbitPoint D b b.height (0 : X →+ ℤ)))).obj M) := by
  let _ (R : Type u) [CommRing R] [Algebra k R] :
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R)) :=
    (DerivedCategory.nonempty_hasDerivedCategory _).some
  obtain ⟨η, hη⟩ := hF
  obtain ⟨⟨w⟩, hW⟩ := hW'
  obtain ⟨i⟩ := hee'
  let p := colourPullback (deRhamMap (orbitPoint D b b.height (0 : X →+ ℤ)))
  let f := colourPullback (deRhamMap (functionMap
    (A := .of k _) (D.orbitCharacter b b.height (0 : X →+ ℤ) k)))
  let C := (colourPullback (𝟙 _)).obj M ⊗ W'
  obtain ⟨l⟩ := nonempty_iso_towerImage hH R hroot hev htor hlpos
    (fun _ _ _ h => (b.height_add h).ge) (zeroColours_tensor_right mem_avoiding_of_hom hW _) (hη M)
  let S := colourPullback (deRhamMap (affineTowerSpread (base k)
    (Finite.equivFin (D.OrbitIndex b b.height (0 : X →+ ℤ)))))
  let G := colourPullback (deRhamMap (prodFst (orbitSpace D b b.height (0 : X →+ ℤ)) (base k)))
  let q := eqToIso (colourPullback_obj_eq (deRhamMap_timesMap
    (orbitPoint D b b.height (0 : X →+ ℤ)) (base k)) C)
  have hN : IsZero ((towerImage (base k) _).obj (S.obj (G.obj (p.obj C)))) :=
    hM.of_iso (l ≪≫ (towerImage (base k) _).mapIso (S.mapIso q)).symm
  have h := subsingleton_hom_of_isZero_towerImage _ hN
  have j : f.obj e ⊗ f.obj e' ≅ 𝟙_ _ :=
    Functor.Monoidal.μIso f _ _ ≪≫ f.mapIso i ≪≫ (Functor.Monoidal.εIso f).symm
  have t : p.obj C ≅ p.obj M ⊗ f.obj e' :=
    (Functor.Monoidal.μIso p _ _).symm ≪≫ (p.mapIso (eqToIso (colourPullback_id_obj M)) ⊗ᵢ w)
  have := Functor.RepresentableBy.isEquivalence_tensorRight_of_iso (β_ _ _ ≪≫ j) j
  exact ⟨fun a a' => (tensorRight (f.obj e')).map_injective
    ((@Equiv.subsingleton _ _ (j.homCongr t.symm) h).elim _ _)⟩

end SatakeTheory.MainEquivalence

end
