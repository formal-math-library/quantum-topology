import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.TwistedPullback
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPointMaps
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.InitialPairs
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitSlices
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.UniversalPairings
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.WhittakerPairings
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepFamilies

/-!
# Clean Whittaker crystals and coefficients with compact support

Let the exponential on a Whittaker orbit, times a crystal on the affine Grassmannian with
parameters, map universally to the restriction of the product of this crystal with the Whittaker
crystal.  Then the coefficients of the crystal along the orbit are direct images with compact
support, up to the shift by twice the dimension of the orbit.

## Main definitions

* `SatakeTheory.MainEquivalence.HasCleanProduct`: the products with the Whittaker crystal.

## Main results

* `SatakeTheory.MainEquivalence.HasCleanProduct.hasCompactImage`: universal points.
* `SatakeTheory.MainEquivalence.HasCleanProduct.hasCompactImage_orbitLoopPoint`: the universal point
  of the orbit over a slice.
* `SatakeTheory.MainEquivalence.HasCleanProduct.hasCompactImage_orbitRoot`: the bundles that the orbit
  makes of a bundle.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry ClassicalLanglands DerivedGeometry
  HopfAlgebra LanglandsTheory LanglandsSpectral LanglandsStatement SatakeTheory.OneLabel
  SatakeTheory.CoarseFunctor SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SSet (hoObj)
open SatakeTheory.PointFibre (ratPoint)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

/-- `W` is *clean on the product* with a crystal `N` with parameters: the exponential of the
character on the orbit of `t ^ ν`, times `N`, maps universally to the restriction of `W` times
`N`. -/
def HasCleanProduct {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
    {ι : Type u} {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y)
    (b : D.P.Base) (m : ι → ℤ) (ν : Y) (e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌)
    (W : sheafColours (framedChains k H 1).deRham) {Z : ClassicalPrestack k}
    (N : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham)) : Prop :=
  ∃ ζ : lineColour ((prodFst (orbitSpace D b m ν) Z).comp
        (functionMap (D.orbitCharacter b m ν k))) e ⊗
      (colourPullback (deRhamMap (timesMap (orbitPoint D b m ν) Z))).obj
        ((toSheafColours _).obj N) ⟶
    (colourPullback (deRhamMap (timesMap (orbitPoint D b m ν) Z))).obj
      ((colourPullback (deRhamMap (prodFst _ Z))).obj W ⊗ (toSheafColours _).obj N),
    (colourPullback (deRhamMap (timesMap (orbitPoint D b m ν) Z))).IsUniversalArrowTo ζ

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {ν : Λ →+ ℤ} {W : sheafColours (framedChains k H 1).deRham}

section Pairs

variable {Z : ClassicalPrestack k} {m : ι → ℤ}
  (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
  (hW : IsWhittakerCrystal D b m ((toSheafColours _).obj (hoObj e)) ν W)

include hH hroot hev htor hlpos he hm hW

/-- **Coefficients with compact support** at universal points. -/
theorem HasCleanProduct.hasCompactImage
    {N : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham)}
    (hN : HasCleanProduct D b m ν e W N) {v : ((orbitSpace D b m ν).prod Z).obj}
    (hv : Limits.IsInitial v) {z : Z.obj} (hz : Limits.IsInitial z) (f : z ⟶ (prodSnd _ Z).obj v)
    {φ : Z.p.obj z ⟶ ((orbitSpace D b m ν).prod Z).p.obj v} [Functor.IsHomLift Z.p φ f]
    (hφ : Function.Bijective (MvPolynomial.eval₂Hom φ.hom.toRingHom fun i =>
      v.fst.2.hom (MvPolynomial.X i)))
    [Algebra.Smooth k (Z.p.obj z)] [Algebra.Smooth k (((orbitSpace D b m ν).prod Z).p.obj v)]
    [Algebra.Smooth k (((framedChains k H 1).prod Z).p.obj
      ((timesMap (orbitPoint D b m ν) Z).obj v))] :
    HasCompactImage φ.hom ((exponentialTwist (v.fst.2.hom (D.orbitCharacter b m ν k))).obj
      ((chartComplex ((timesMap (orbitPoint D b m ν) Z).obj v)).obj N))
        (2 * Nat.card (D.OrbitIndex b m ν)) := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  refine (exists_hasKernel (𝟙 _) (isUniversallyLeftAdjointable_framedSnd hH Z)
    ((colourPullback (deRhamMap (prodFst _ Z))).obj W)).elim fun Ψ hΨ => ?_
  refine (exists_iso_comp_toSheafColours Ψ).elim fun Φ i => i.elim fun i => ?_
  refine (nonempty_pairing_chartComplex_iso hH R hroot hev htor hlpos he hΨ hm hW ⟨i.symm⟩ v f
    (φ := φ) hφ).elim fun a => ?_
  have : ((framedChains k H 1).prod Z).p.IsHomLift (𝟙 (((orbitSpace D b m ν).prod Z).p.obj v))
    (𝟙 ((timesMap (orbitPoint D b m ν) Z).obj v)) := IsHomLift.id rfl
  refine (nonempty_hoPull_chartComplex_iso (timesMap (orbitPoint D b m ν) Z) (𝟙 _)
    (φ := 𝟙 (((orbitSpace D b m ν).prod Z).p.obj v)) (hφ := this)).elim fun j => ?_
  refine (isInverseImageAlong_derivedPullback
    (AlgHom.id k (((orbitSpace D b m ν).prod Z).p.obj v))).nonempty_id_iso.elim fun d => ?_
  have h := exists_isUniversalArrowTo_pairing hΨ he _ i.symm hv hz f (φ := φ) N hN
  rw [lineValue_prodFst_functionMap] at h
  exact Functor.IsUniversalArrowTo.exists_of_iso_of_iso ((exponentialTwist _).mapIso
    (d.symm.app _ ≪≫ j.symm.app N)) (a.app N) h

/-- **Coefficients with compact support**, with parameters in the slice of a point. -/
theorem HasCleanProduct.hasCompactImage_slicePair {z : Z.obj} [hz : Algebra.Smooth k (Z.p.obj z)]
    {N : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase z)).deRham)}
    (hN : HasCleanProduct D b m ν e W N) {S : CommAlgCat.{u} k} [hS : Algebra.Smooth k S]
    {φ : CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) k) ⟶ S} {f : Z.p.obj z ⟶ S}
    (hb : Function.Bijective (Algebra.TensorProduct.productMap φ.hom f.hom))
    (hf : Function.Bijective (MvPolynomial.eval₂Hom f.hom.toRingHom fun i =>
      φ.hom (MvPolynomial.X i)))
    {g : LoopGroup k H S} (hg : (DiscChange.ofUnit φ 1).loops H (D.orbitPoint b m ν k) = g) {ψ : S}
    (hψ : φ.hom (D.orbitCharacter b m ν k) = ψ) :
    haveI : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase z)).p.obj (loopPoint z f g)) :=
      hS
    HasCompactImage f.hom ((exponentialTwist ψ).obj ((chartComplex (loopPoint z f g)).obj N))
      (2 * Nat.card (D.OrbitIndex b m ν)) := by
  refine (nonempty_isInitial_slicePair hb).elim fun hv => ?_
  let v := slicePair z φ f
  let n : chartPoint z ⟶ (prodSnd _ (sliceBase z)).obj v := ⟨v.snd.2, Category.id_comp _⟩
  let f' : (sliceBase z).p.obj (chartPoint z) ⟶
    ((orbitSpace D b m ν).prod (sliceBase z)).p.obj v := f
  have hn : (sliceBase z).p.IsHomLift f' n := isHomLift_chartPoint v.base_eq (map_slicePair z φ f)
  have : Algebra.Smooth k ((sliceBase z).p.obj (chartPoint z)) := hz
  have : Algebra.Smooth k (((orbitSpace D b m ν).prod (sliceBase z)).p.obj v) := hS
  have : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase z)).p.obj
    ((timesMap (orbitPoint D b m ν) (sliceBase z)).obj v)) := hS
  subst hψ
  subst hg
  exact hN.hasCompactImage hH R hroot hev htor hlpos he hm hW hv
    (z := chartPoint z) (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda _)) n (φ := f') hf

/-- **Coefficients with compact support** at the universal point of the orbit over a slice. -/
theorem HasCleanProduct.hasCompactImage_orbitLoopPoint {z : Z.obj}
    [Algebra.Smooth k (Z.p.obj z)]
    {N : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase z)).deRham)}
    (hN : HasCleanProduct D b m ν e W N) {S : CommAlgCat.{u} k} [Algebra.Smooth k S]
    (j : Z.p.obj z ⟶ S) [IsIso j] :
    HasCompactImage (j ≫ toOrbit D b m ν S).hom
      ((exponentialTwist (k := k) (D.orbitCharacter b m ν S)).obj
        ((chartComplex (orbitLoopPoint D b m ν z j)).obj N))
      (2 * Nat.card (D.OrbitIndex b m ν)) := by
  let I := D.OrbitIndex b m ν
  let φ : CommAlgCat.of k (MvPolynomial I k) ⟶ CommAlgCat.of k (MvPolynomial I S) :=
    CommAlgCat.ofHom (MvPolynomial.mapAlgHom (Algebra.ofId k S))
  let f : Z.p.obj z ⟶ CommAlgCat.of k (MvPolynomial I S) := j ≫ toOrbit D b m ν S
  have hb : Function.Bijective (Algebra.TensorProduct.productMap φ.hom f.hom) :=
    CommAlgCat.bijective_productMap_mvPolynomial I j
  have hf : Function.Bijective (MvPolynomial.eval₂Hom f.hom.toRingHom fun i =>
      φ.hom (MvPolynomial.X i)) := by
    let e' := MvPolynomial.mapEquiv I (CommAlgCat.algEquivOfIso (asIso j)).toRingEquiv
    have h : e'.toRingHom = MvPolynomial.eval₂Hom f.hom.toRingHom fun i =>
        φ.hom (MvPolynomial.X i) := MvPolynomial.ringHom_ext (fun r => by
      rw [MvPolynomial.eval₂Hom_C]
      exact MvPolynomial.map_C _ r) fun i => by
      rw [MvPolynomial.eval₂Hom_X']
      exact (MvPolynomial.map_X _ i).trans (MvPolynomial.map_X _ i).symm
    exact h ▸ e'.bijective
  have hg : (DiscChange.ofUnit φ 1).loops H (D.orbitPoint b m ν k) = D.orbitPoint b m ν S :=
    (DiscChange.loops_ofUnit_one _ _).trans (D.map_orbitPoint b m ν (Algebra.ofId k S))
  have hψ : φ.hom (D.orbitCharacter b m ν k) = D.orbitCharacter b m ν S :=
    D.map_orbitCharacter_eq b m ν fun i => MvPolynomial.map_X _ i
  exact hN.hasCompactImage_slicePair hH R hroot hev htor hlpos he hm hW hb hf hg hψ

end Pairs

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} {ht : IsUniformizerAt (ratPoint x) t}
  {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
  {c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)}
  {Θ : StableHomotopy (isStableCategory_halfTwisted L) ⥤
    StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase c₀.point)).deRham)}

include hH hroot hev htor hlpos he

/-- **Coefficients with compact support** at the bundles that the orbit makes of a bundle. -/
theorem HasCleanProduct.hasCompactImage_orbitRoot
    {T : StableHomotopy (isStableCategory_halfTwisted L)}
    (hT : HasCleanProduct D b b.height ν e W (Θ.obj T))
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) ν W)
    {c : OrbitRoot L ht D b E ν} [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    (hc : c₀.HasValues Θ (ofHalfTwisted L) c) :
    HasCompactImage (toOrbit D b b.height ν E.algebra ≫ c.hom.map).hom
      ((exponentialTwist (k := k) (c.hom.map.hom (D.orbitCharacter b b.height ν E.algebra))).obj
        ((chartComplex c.point).obj ((ofHalfTwisted L).obj T)))
      (2 * Nat.card (D.OrbitIndex b b.height ν)) := by
  let A := E.algebra
  have h₀ := c₀.isIso
  have : IsIso c₀.inv := inferInstanceAs (IsIso (inv c₀.hom.map))
  have hz : Algebra.Smooth k ((squareRootGerbe L).p.obj c₀.point) :=
    .of_equiv (CommAlgCat.algEquivOfIso (asIso c₀.inv)).symm
  have h := hT.hasCompactImage_orbitLoopPoint hH R hroot hev htor hlpos he
    (fun i j l h => (b.height_add h).ge) hW c₀.inv
  let τ : A ⟶ (squareRootGerbe L).p.obj c₀.point := c₀.hom.map
  let σ : CommAlgCat.of k (MvPolynomial _ A) ⟶ (squareRootGerbe L).p.obj c.point := c.hom.map
  have hτ' : IsIso τ := c₀.isIso
  have hσ' : IsIso σ := c.isIso
  have hcomp : τ ≫ (c₀.inv ≫ toOrbit D b b.height ν A) ≫ σ = toOrbit D b b.height ν A ≫ σ := by
    change τ ≫ (inv τ ≫ toOrbit D b b.height ν A) ≫ σ = _
    rw [Category.assoc, IsIso.hom_inv_id_assoc]
  have h₂ := h.of_bijective (τ := τ.hom) (CommAlgCat.algEquivOfIso (asIso τ)).bijective
    (σ := σ.hom) (CommAlgCat.algEquivOfIso (asIso σ)).bijective (congrArg CommAlgCat.Hom.hom hcomp)
  refine (nonempty_exponentialTwist_comp_derivedPullback σ.hom
    (D.orbitCharacter b b.height ν A)).elim fun a => hc.elim fun e => ?_
  exact h₂.of_iso (a.app _ ≪≫ (exponentialTwist (k := k)
    (σ.hom (D.orbitCharacter b b.height ν A))).mapIso (e.app T))

end SatakeTheory.MainEquivalence

end
