import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.LanglandsTheory.RanTuples.Spread.Sections
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EqualValues
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.BundleCrystals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopRoots
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ProperProducts
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.WhittakerPairings
import Canon.Lemmas.MainEquivalence.LocallyClosed.Proofs.ImmersedPoints
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.TranslatedOrbits
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.UniversalLifts

/-!
# What is killed at a point pairs to zero with averages of Whittaker crystals

Let `T` be a half-twisted crystal on the moduli of bundles that is killed at a point of the curve:
the coefficients of `T` along the orbits of the unipotent group at this point vanish.  Then the
crystals of values of `T` at the loops pair to zero with the average of the Whittaker crystal over
the translates by an immersed family of constant loops in a proper scheme.

## Main results

* `SatakeTheory.MainEquivalence.isZero_chartComplex_of_killedAt`: values at smooth points of the
  pairings with one translate.
* `SatakeTheory.MainEquivalence.isZero_pairing_of_killedAt`: pairings with the translates.
* `SatakeTheory.MainEquivalence.isZero_average_of_killedAt`: pairings with the average.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands HopfAlgebra
  LanglandsStatement LanglandsSpectral DerivedGeometry SSet LanglandsTheory LanglandsTheory.Hecke
open LanglandsTheory.RanTuples (Labels)
open Opposite (op)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap dmodPullback ofFunctor ofFunctorMap
  prodLift)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre SatakeTheory.OneLabel SatakeTheory.OpenWindow
open SatakeTheory.CoarseFunctor.Joint (chartComplex coefficient derivedPullback)
open SatakeTheory.PointFibre (ratPoint)
open LaurentSeries (mapCoeffAlgHom)
open scoped Simplicial TensorProduct

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [Algebra.FinitePresentation k H] [ConnectedSpace (PrimeSpectrum H)]
  (hH : HopfAlgebra.IsReductive k H)
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (𝒜 : HalfFormAtlas X)
  (F : AdjointForm k H) {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  {x : Labels.{u} 0 → (testScheme (CommAlgCat.of k k) ⟶ X)}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint (x ⟨0⟩)))}
  {ht : IsUniformizerAt (ratPoint (x ⟨0⟩)) t}
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

variable {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {I : Type u} [Finite I] {D : CellDatum k H I Λ (Λ →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {β : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ β.IsPos i)
  {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
  {m : I → ℤ} (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
  {W : sheafColours (framedChains k H 1).deRham}
  (hW : IsWhittakerCrystal D β m ((toSheafColours _).obj (hoObj e₀)) 0 W)
  {b : (squareRootGerbe L).obj} (σ : DiscSection (x ⟨0⟩) ((squareRootGerbeProj L).obj b))
  {Θ : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase b)).deRham)}
  (hΘ : IsLoopValue hH 𝒜 F hG ht σ hL Θ)

include R hroot hev htor hlpos he₀ hm hW hΘ

/-- **What is killed at a point has no pairing with a translate** of the Whittaker crystal, at the
smooth points of the parameters. -/
theorem isZero_chartComplex_of_killedAt {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : killedAt L ht D β m T) {A S : CommAlgCat.{u} k} [hS : Algebra.Smooth k S] (f : A ⟶ S)
    (g : (squareRootGerbe L).p.obj b ⟶ S) (u : LoopFamily H (ofFunctor (coyoneda.obj (op A))))
    {Ψ : sheafColours ((framedChains k H 1).prod
        ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b))).deRham ⥤
      sheafColours ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ _))
      ((colourPullback (deRhamMap (prodFst _ _))).obj W) Ψ)
    {Φ : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod
        ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b))).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh
        ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).deRham)}
    (hΦ : Nonempty (Φ ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ)) :
    haveI : Algebra.Smooth k (((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).p.obj
      (slicePair b f g)) := hS
    IsZero ((chartComplex (slicePair b f g)).obj (Φ.obj ((hoPull (deRhamMap
      (((u.times (sliceBase b)).act 1).comp (lastFactor _ _ (sliceBase b))))).obj (Θ.obj T)))) := by
  let Y := (ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)
  let B : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) S)
  have hSB : Algebra.Smooth S (MvPolynomial (D.OrbitIndex β m 0) S) :=
    ⟨inferInstance, inferInstance⟩
  have hB : Algebra.Smooth k B := .comp k S (MvPolynomial (D.OrbitIndex β m 0) S)
  have hS' : Algebra.Smooth k (Y.p.obj (slicePair b f g)) := hS
  let v := orbitPair D β m b f g
  let v' := (timesMap (orbitPoint D β m 0) Y).obj v
  let α := ((u.times (sliceBase b)).act 1).comp (lastFactor (framedChains k H 1) _ (sliceBase b))
  let w := α.obj v'
  have hv' : Algebra.Smooth k (((framedChains k H 1).prod Y).p.obj v') := hB
  have hw : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase b)).p.obj w) := hB
  obtain ⟨h, hh⟩ := exists_hom_orbitPair D β m b f g
  let φ : Y.p.obj (slicePair b f g) ⟶ ((orbitSpace D β m 0).prod Y).p.obj v := toOrbit D β m 0 S
  have hφ : Y.p.IsHomLift φ h := hh
  obtain ⟨i⟩ := nonempty_pairing_chartComplex_iso hH R hroot hev htor hlpos he₀ hΨ hm hW hΦ v h
    (φ := φ) (by
      have : MvPolynomial.eval₂Hom φ.hom.toRingHom (fun i => v.fst.2.hom (MvPolynomial.X i)) =
          RingHom.id (MvPolynomial (D.OrbitIndex β m 0) S) :=
        MvPolynomial.ringHom_ext (fun s => MvPolynomial.eval₂Hom_C _ _ s) fun i =>
          (MvPolynomial.eval₂Hom_X' _ _ i).trans (MvPolynomial.map_X _ i)
      rw [this]
      exact Function.bijective_id)
  let ψ : ((framedChains k H 1).prod (sliceBase b)).p.obj w ⟶
    ((framedChains k H 1).prod Y).p.obj v' := 𝟙 B
  have hψ : ((framedChains k H 1).prod (sliceBase b)).p.IsHomLift ψ (𝟙 w) := IsHomLift.id rfl
  let f₁ : S →ₐ[k] ((framedChains k H 1).prod (sliceBase b)).p.obj w := (toOrbit D β m 0 S).hom
  let f₂ : S →ₐ[k] ((framedChains k H 1).prod Y).p.obj v' := (toOrbit D β m 0 S).hom
  let a₁ : ((framedChains k H 1).prod (sliceBase b)).p.obj w := D.orbitCharacter β m 0 S
  let a₂ : ((framedChains k H 1).prod Y).p.obj v' := v.fst.2.hom (D.orbitCharacter β m 0 k)
  have e₂ : ψ.hom a₁ = a₂ :=
    (D.map_orbitCharacter_eq β m 0 (f := v.fst.2.hom) fun i => MvPolynomial.map_X _ i).symm
  obtain ⟨j⟩ := Joint.nonempty_hoPull_coefficient_iso α (x := v') (𝟙 w) (φ := ψ)
    Function.bijective_id (f := f₁) (f' := f₂) rfl e₂
  rw [← σ.discSection_discFrame ht] at hΘ
  obtain ⟨l⟩ := hΘ
  obtain ⟨c, hc, ⟨l⟩⟩ := exists_regluedRoot_of_frame hH 𝒜 F hG hL (σ.discFrame ht) l w
  let e : ((framedChains k H 1).prod (sliceBase b)).p.obj w →ₐ[k]
    (squareRootGerbe L).p.obj c.point := c.hom.map.hom
  have hb : Function.Bijective e := by
    have := c.isIso
    exact ConcreteCategory.bijective_of_isIso c.hom.map
  obtain ⟨n⟩ := Joint.nonempty_coefficient_iso_of_values (Y := squareRootGerbe L) (w := c.point) hb
    (Ξ := ofHalfTwisted L) l f₁ a₁
  have hz := isZero_coefficient_of_killedAt hT (S := S) g (u.loop ⟨S, f⟩)
    (map_slicePair b (f ≫ toOrbit D β m 0 S) (g ≫ toOrbit D β m 0 S))
    (congrArg (loopSection k H B) (loop_act_orbitPair D β m b f g u)) c
  have hz₁ : IsZero ((coefficient w f₁ a₁).obj (Θ.obj T)) := hz.of_iso (n.app T)
  have hz₂ : IsZero ((coefficient v' f₂ a₂).obj ((hoPull (deRhamMap α)).obj (Θ.obj T))) :=
    hz₁.of_iso (j.app (Θ.obj T))
  have key {C : Type (u + 1)} [Category.{u} C] [HasShift C ℤ] {X : C} (n : ℤ) (h : IsZero X) :
      IsZero ((shiftFunctor C n).obj X) :=
    InfinityCat.Operators.isZero_obj_of_isEquivalence (shiftFunctor C n) h
  exact (key _ hz₂).of_iso (i.app _)

/-- **What is killed at a point pairs to zero with the translates** of the Whittaker crystal. -/
theorem isZero_pairing_of_killedAt {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : killedAt L ht D β m T) {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj b)]
    (u : LoopFamily H (ofFunctor (coyoneda.obj (op A))))
    {Ψ : sheafColours ((framedChains k H 1).prod
        ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b))).deRham ⥤
      sheafColours ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ _))
      ((colourPullback (deRhamMap (prodFst _ _))).obj W) Ψ) :
    IsZero (Ψ.obj ((colourPullback (deRhamMap ((u.times (sliceBase b)).act 1))).obj
      ((colourPullback (deRhamMap (lastFactor _ _ (sliceBase b)))).obj
        ((toSheafColours _).obj (Θ.obj T))))) := by
  let Y := (ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)
  let c : StableHomotopy (isStableCategory_qcoh Y.deRham) ⥤ sheafColours Y.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  let Φ : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod Y).deRham) ⥤
        StableHomotopy (isStableCategory_qcoh Y.deRham) := toSheafColours _ ⋙ Ψ ⋙ c.inv
  let i : Φ ⋙ c ≅ toSheafColours _ ⋙ Ψ :=
    Functor.isoWhiskerLeft (toSheafColours _ ⋙ Ψ) c.asEquivalence.counitIso
  let α := ((u.times (sliceBase b)).act 1).comp (lastFactor (framedChains k H 1) _ (sliceBase b))
  let M := (hoPull (deRhamMap α)).obj (Θ.obj T)
  let S : CommAlgCat.{u} k := CommAlgCat.of k (A ⊗[k] (squareRootGerbe L).p.obj b)
  have hS : Algebra.Smooth k S := .comp k A (A ⊗[k] (squareRootGerbe L).p.obj b)
  let f : A ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeLeft
  let g : (squareRootGerbe L).p.obj b ⟶ S := CommAlgCat.ofHom Algebra.TensorProduct.includeRight
  let y : Y.obj := slicePair b f g
  have hy : Algebra.Smooth k (Y.p.obj y) := hS
  have hz : IsZero ((chartComplex y).obj (Φ.obj M)) :=
    isZero_chartComplex_of_killedAt hH 𝒜 F hG hL R hroot hev htor hlpos he₀ hm hW σ hΘ hT f g u hΨ
      ⟨i⟩
  have h₀ : IsZero (Φ.obj M) := by
    refine Joint.isZero_of_chartModule (ι := PUnit) (fun _ => y) (fun x hx p => ⟨⟨⟩, x, 𝟙 x,
      nonempty_slicePair_hom b x, ?_, p, ?_⟩) fun _ n => ?_
    · exact (Y.p.map_id x).symm ▸ RingHom.Smooth.id _
    · rw [Y.p.map_id]
      exact PrimeSpectrum.ext rfl
    · obtain ⟨e⟩ := Joint.nonempty_chartModule_shift_iso y (Φ.obj M) n
      exact ((DerivedCategory.homologyFunctor _ n).map_isZero hz).of_iso e
  have e : (toSheafColours _).obj M ≅
      (colourPullback (deRhamMap ((u.times (sliceBase b)).act 1))).obj
        ((colourPullback (deRhamMap (lastFactor _ _ (sliceBase b)))).obj
          ((toSheafColours _).obj (Θ.obj T))) :=
    (toSheafColoursIso (deRhamMap α)).app (Θ.obj T) ≪≫
      eqToIso (colourPullback_obj_comp (LanglandsTheory.deRhamMap_comp_eq _ _) _).symm
  exact (InfinityCat.Operators.isZero_obj_of_isEquivalence c h₀).of_iso (i.app M ≪≫ Ψ.mapIso e).symm

/-- **What is killed at a point pairs to zero with the average** of the Whittaker crystal over an
immersed family of translates. -/
theorem isZero_average_of_killedAt {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : killedAt L ht D β m T) {A : CommAlgCat.{u} k} [Algebra.Smooth k A]
    [Algebra.Smooth k ((squareRootGerbe L).p.obj b)] (a : ArcGroup k H A)
    {Q : Over (Spec (CommRingCat.of k))} [IsProper Q.hom]
    (v : ((Scheme.schemePoints (CommRingCat.of k)).obj Q).obj A) [IsImmersion v.left]
    {W₁ N : StableHomotopy (isStableCategory_qcoh (framedChains k H 1).deRham)}
    (i : (toSheafColours _).obj W₁ ≅ W)
    {K : StableHomotopy (isStableCategory_qcoh ((ofFunctor
      ((Scheme.schemePoints (CommRingCat.of k)).obj Q)).prod (framedChains k H 1)).deRham)}
    (hK : Nonempty ((crystalPullback (timesMap (ofFunctorMap (coyonedaEquiv.symm v))
        (framedChains k H 1))).obj K ≅
      (crystalPullback ((LoopFamily.ofLoop (ArcGroup.toLoopGroup k H A a)).translate 1)).obj W₁))
    (hK' : ZeroOver (Kashiwara.avoiding _ {x | ∃ z, Nonempty
      ((timesMap (ofFunctorMap (coyonedaEquiv.symm v)) (framedChains k H 1)).obj z ⟶ x)}) K)
    (hN : ∃ η : K ⟶ (crystalPullback (prodSnd _ _)).obj N,
      (crystalPullback (prodSnd _ _)).IsUniversalArrowTo η)
    {Ψ : sheafColours ((framedChains k H 1).prod (sliceBase b)).deRham ⥤
      sheafColours (sliceBase b).deRham}
    (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ (sliceBase b)))
      ((colourPullback (deRhamMap (prodFst _ _))).obj ((toSheafColours _).obj N)) Ψ) :
    IsZero (Ψ.obj ((toSheafColours _).obj (Θ.obj T))) := by
  have hB (Z : ClassicalPrestack k) := isUniversallyLeftAdjointable_framedSnd hH Z
  obtain ⟨S, O, S', O', h, h', hb⟩ := exists_cutOut_immersedPoint v
  obtain ⟨Ψ', hΨ'⟩ := exists_hasKernel (𝟙 _)
    (hB ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)))
    ((colourPullback (deRhamMap (prodFst _ _))).obj W)
  let u := LoopFamily.ofLoop (ArcGroup.toLoopGroup k H A a)
  have hz := isZero_pairing_of_killedAt hH 𝒜 F hG hL R hroot hev htor hlpos he₀ hm hW σ hΘ hT u.inv
    hΨ'
  obtain ⟨j⟩ := hK
  obtain ⟨η, hη⟩ := hN
  let G := framedChains k H 1
  let q := ofFunctorMap (coyonedaEquiv.symm v)
  have hcut {S O : Set (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Q)).obj}
      (h : Kashiwara.CutOut _ S O) :
      Kashiwara.CutOut _ ((prodFst _ G).obj ⁻¹' S) ((prodFst _ G).obj ⁻¹' O) :=
    h.preimage (prodFst _ G)
  obtain ⟨hO, hS'⟩ := (zeroOver_avoiding_iff
    (V := {x | ∃ z, Nonempty ((timesMap q G).obj z ⟶ x)}) (hcut h) (hcut h')
    (fun f ⟨z, ⟨g⟩⟩ => ⟨z, ⟨g ≫ f⟩⟩)
    fun P hP => (nonempty_hom_timesMap_iff (F := q)).trans (hb P.fst hP).symm).1 hK'
  let Q' := ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj Q)
  let c₁ : Crystals (Q'.prod G) ⥤ sheafColours (Q'.prod G).deRham := toSheafColours _
  let c₂ : Crystals G ⥤ sheafColours G.deRham := toSheafColours _
  have : c₁.IsEquivalence := isEquivalence_toSheafColours _
  have : c₂.IsEquivalence := isEquivalence_toSheafColours _
  let e : crystalPullback (prodSnd Q' G) ⋙ c₁ ≅ c₂ ⋙ colourPullback (deRhamMap (prodSnd Q' G)) :=
    toSheafColoursIso _
  have hκ := isUniversalArrowTo_map_square e
    (fun _ => ⟨c₁.map_injective, c₁.map_surjective⟩)
    (fun _ => ⟨c₂.map_injective, c₂.map_surjective⟩) hη
  exact HasKernel.isZero_average hB (fun Z => isUniversallyLeftAdjointable_prodSnd_of_isProper Z)
    h h' ⟨K, hO, ⟨Iso.refl _⟩⟩ ⟨K, hS', ⟨Iso.refl _⟩⟩ (coversLocus_of_forall hb) u
    ((toSheafColoursIso (deRhamMap (timesMap q G))).symm.app K ≪≫ (toSheafColours _).mapIso j ≪≫
      (toSheafColoursIso (deRhamMap (u.translate 1))).app W₁ ≪≫ (colourPullback _).mapIso i)
    hκ hΨ' hΨ hz

end SatakeTheory.MainEquivalence

end
