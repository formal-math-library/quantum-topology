import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitFibres
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointDegrees
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointPairings
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.WhittakerPairings

/-!
# Convolutions of Whittaker crystals at the trivial loop

Let `W` be the exponential of the character on the orbit of `1`.  The value at `1` of its
convolution with a crystal on pairs of loops is the coefficient of this crystal along the orbit.

## Main definitions and results

* `SatakeTheory.MainEquivalence.HasKernel.nonempty_pairing_iso`: values of convolutions as pairings.
* `SatakeTheory.MainEquivalence.groundOrbitPoint`: the universal point of the orbit of `1`.
* `SatakeTheory.MainEquivalence.exists_loopValue_one_iso`: values at `1` as coefficients.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement
open DerivedGeometry.ClassicalPrestack (affineLine base deRhamMap prodLift toFinal)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open Multiplicative (ofAdd)
open SatakeTheory.CoarseFunctor (hoPull)
open SatakeTheory.CoarseFunctor.Joint (chartComplex coefficient directImage exponentialTwist
  nonempty_hoPull_coefficient_iso)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

/-- **Values of convolutions as pairings** with the inverse image of a crystal. -/
theorem HasKernel.nonempty_pairing_iso {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
    {V Y : ClassicalPrestack k} (v : LoopFamily H Y)
    {q : (framedChains k H 2).toBasedCategory ⥤ᵇ V.toBasedCategory}
    {K : StableHomotopy (isStableCategory_qcoh V.deRham)}
    {W : sheafColours (framedChains k H 1).deRham}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    {F : sheafColours ((framedChains k H 1).prod Y).deRham ⥤ sheafColours Y.deRham}
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
        ((colourPullback (deRhamMap q)).obj ((toSheafColours _).obj K)) Φ)
    (hF : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Y))
      ((colourPullback (deRhamMap (prodFst _ Y))).obj W) F) :
    Nonempty (F.obj ((toSheafColours _).obj ((hoPull (deRhamMap (v.withPoint.comp q))).obj K)) ≅
      (colourPullback (deRhamMap v.point)).obj (Φ.obj W)) := by
  obtain ⟨p⟩ := hΦ.nonempty_withPoint_iso hH v hF (𝟙_ _)
  exact ⟨F.mapIso ((toSheafColoursIso (deRhamMap (v.withPoint.comp q))).app K ≪≫
    eqToIso (colourPullback_deRhamMap_comp_obj v.withPoint q _) ≪≫
      (λ_ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.εIso _) _) ≪≫ p ≪≫ λ_ _⟩

attribute [local instance] smooth_base smooth_orbitFunctions smooth_unitPair

section Point

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ)

/-- The universal point of the orbit of `1` over the ground field. -/
def groundOrbitPoint : ((orbitSpace D b m 0).prod (base k)).obj :=
  (prodLift (BasedFunctor.id _) (toFinal _)).obj ⟨_, 𝟙 _⟩

/-- Its pair with the trivial loop is that of the universal loop. -/
theorem withPoint_groundOrbitPoint :
    ((LoopFamily.ofGround (1 : LoopGroup k H (CommAlgCat.of k k))).withPoint.comp
      (lastPair k H)).obj ((timesMap (orbitPoint D b m 0) _).obj (groundOrbitPoint D b m)) =
        unitPair (R := .of k (MvPolynomial (D.OrbitIndex b m 0) k)) (D.orbitLoop b m 0 k) := by
  let A : CommAlgCat.{u} k := .of k (MvPolynomial (D.OrbitIndex b m 0) k)
  refine congrArg (LoopChain.mk A) (funext fun j => ?_)
  fin_cases j
  · exact (congrArg _ (map_one _)).trans (map_one ((DiscChange.ofUnit (𝟙 A) 1).loops H))
  · change (DiscChange.ofUnit (𝟙 A) 1).loops H (D.orbitLoop b m 0 k *
      constantLoop k H (.of k _) (D.tpow (ofAdd 0))) = D.orbitLoop b m 0 k
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, ofAdd_zero, map_one]
    exact (congrArg (D.orbitLoop b m 0 k * ·) (map_one _)).trans (mul_one _)

variable [CharZero k] [Finite ι] [∀ (R : Type u) [CommRing R] [Algebra k R],
  HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- The coefficients there of crystals on pairs of loops are those along the orbit of `1`. -/
theorem nonempty_coefficient_groundOrbitPoint_iso [Algebra.Smooth k (((framedChains k H 1).prod
      (base k)).p.obj ((timesMap (orbitPoint D b m 0) _).obj (groundOrbitPoint D b m)))] :
    Nonempty (hoPull (deRhamMap ((LoopFamily.ofGround (1 : LoopGroup k H
        (CommAlgCat.of k k))).withPoint.comp (lastPair k H))) ⋙
      coefficient ((timesMap (orbitPoint D b m 0) (base k)).obj (groundOrbitPoint D b m))
        (Algebra.ofId k (MvPolynomial (D.OrbitIndex b m 0) k)) (D.orbitCharacter b m 0 k) ≅
      unitPairComplex (D.orbitLoop b m 0 k) ⋙ exponentialTwist (D.orbitCharacter b m 0 k) ⋙
        directImage (Algebra.ofId k _)) := by
  let A : CommAlgCat.{u} k := .of k (MvPolynomial (D.OrbitIndex b m 0) k)
  let y : (loopPrestack k H (Fin 2)).obj := unitPair (R := A) (D.orbitLoop b m 0 k)
  have e := (withPoint_groundOrbitPoint D b m).symm
  exact nonempty_hoPull_coefficient_iso _ (y := y) (eqToHom e) (φ := 𝟙 A)
    (hφ := IsHomLift.eqToHom_domain_lift_id e rfl) Function.bijective_id (f := Algebra.ofId k _)
      rfl (ψ := D.orbitCharacter b m 0 k) rfl

end Point

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X] [Module.Free ℤ X]
  [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X} {ι : Type u} [Finite ι]
  {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced] (R : RootDecomposition P.torus D.P)
  (hroot : D.root = R.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (htor : D.torus = P.torus) {b : D.P.Base} (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
  {W : sheafColours (framedChains k H 1).deRham}
  {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}

include hH hroot hev htor hlpos he in
/-- **The value at `1` of a convolution** of a Whittaker crystal of `1` is the coefficient of the
kernel along the orbit of `1`, in other degrees. -/
theorem exists_loopValue_one_iso {m : ι → ℤ}
    (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    (hW : IsWhittakerCrystal D b m ((toSheafColours _).obj (hoObj e)) 0 W)
    {K : StableHomotopy (isStableCategory_qcoh (loopPrestack k H (Fin 2)).deRham)}
    (hΦ : HasKernel (deRhamMap (framedRestrict k H ![(1 : Fin 2)]))
      (deRhamMap (framedRestrict k H ![(0 : Fin 2)]))
        ((colourPullback (deRhamMap (lastPair k H))).obj ((toSheafColours _).obj K)) Φ) :
    ∃ M : StableHomotopy (isStableCategory_qcoh (base k).deRham),
      Nonempty ((toSheafColours _).obj M ≅ loopValue (Φ.obj W) 1) ∧
        Nonempty ((chartComplex (X := base k) (CommAlgCat.of k k)).obj M ≅
          ((directImage (Algebra.ofId k _)).obj ((exponentialTwist (D.orbitCharacter b m 0 k)).obj
            ((unitPairComplex (D.orbitLoop b m 0 k)).obj K)))⟦
              (2 * Nat.card (D.OrbitIndex b m (0 : X →+ ℤ)) : ℤ)⟧) := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  let Z : ClassicalPrestack k := base k
  let c : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤ sheafColours Z.deRham :=
    toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  obtain ⟨F, hF⟩ := exists_hasKernel (𝟙 _) (isUniversallyLeftAdjointable_framedSnd hH Z)
    ((colourPullback (deRhamMap (prodFst _ Z))).obj W)
  obtain ⟨p⟩ := hΦ.nonempty_pairing_iso hH (.ofGround 1) hF
  let G : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham) ⥤
    StableHomotopy (isStableCategory_qcoh Z.deRham) := toSheafColours _ ⋙ F ⋙ c.inv
  let v := groundOrbitPoint D b m
  let z : Z.obj := CommAlgCat.of k k
  let f : CommAlgCat.of k k ⟶ .of k (MvPolynomial (D.OrbitIndex b m (0 : X →+ ℤ)) k) :=
    CommAlgCat.ofHom (Algebra.ofId k _)
  let φ : Z.p.obj z ⟶ ((orbitSpace D b m (0 : X →+ ℤ)).prod Z).p.obj v := f
  let g : z ⟶ (prodSnd (orbitSpace D b m (0 : X →+ ℤ)) Z).obj v := f
  have : Z.p.IsHomLift φ g := IsHomLift.map Z.p g
  have hv : ⇑(MvPolynomial.eval₂Hom φ.hom.toRingHom fun i => v.fst.2.hom (MvPolynomial.X i)) = id :=
    funext MvPolynomial.eval₂_eta
  have : Algebra.Smooth k (Z.p.obj z) := smooth_base
  have : Algebra.Smooth k (((framedChains k H 1).prod (base k)).p.obj
    ((timesMap (orbitPoint D b m 0) _).obj (groundOrbitPoint D b m))) := smooth_orbitFunctions
  obtain ⟨l⟩ := nonempty_pairing_chartComplex_iso hH R hroot hev htor hlpos he hF hm hW (Φ := G)
    ⟨Functor.isoWhiskerLeft (toSheafColours _ ⋙ F) c.asEquivalence.counitIso⟩ v g (φ := φ)
      (hv ▸ Function.bijective_id)
  obtain ⟨q⟩ := nonempty_coefficient_groundOrbitPoint_iso D b m
  exact ⟨G.obj _, ⟨c.asEquivalence.counitIso.app _ ≪≫ p⟩,
    ⟨l.app _ ≪≫ (shiftFunctor _ _).mapIso (q.app K)⟩⟩

end SatakeTheory.MainEquivalence

