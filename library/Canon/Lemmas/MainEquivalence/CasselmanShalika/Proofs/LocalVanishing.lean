import Canon.LanglandsStatement.ExponentialCrystal
import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.InitialPoint
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.PointPairings
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.WhittakerPairings
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.KilledAt
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.Proofs.ExternalComparison
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.AdditiveSheaves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.GraphMaps

/-!
# Vanishing of Whittaker coefficients of the crystals of the Satake category

Let `Φ W` be the convolution of an object `V` of the Satake category with the exponential `W` of the
character on the orbit of `1`.  Where it vanishes, the crystal of `V` has no Whittaker coefficient:
at a loop `g` over a smooth affine scheme with `Φ W` zero at `g`, the integral over the loops `n` of
the orbit of the crystal of `V` at `g⁻¹ n`, twisted by the exponential, is zero.

## Main results

* `SatakeTheory.MainEquivalence.isZero_coefficient_satakeKernel`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory Opposite AlgebraicGeometry DerivedGeometry
  LanglandsSpectral HopfAlgebra LanglandsTheory SatakeTheory.OneLabel LanglandsStatement LanglandsSatake
open ClassicalLanglands (pushforwardDModule)
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap prodLift)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open Multiplicative (ofAdd)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.CoarseFunctor.Joint

open ClassicalPrestack

/-- Zero crystals have zero complexes. -/
theorem isZero_chartComplex {k : Type u} [Field k] [CharZero k]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {X : ClassicalPrestack k} (w : X.obj) [Algebra.Smooth k (X.p.obj w)]
    {M : StableHomotopy (isStableCategory_qcoh X.deRham)} (hM : IsZero M) :
    IsZero ((chartComplex w).obj M) := by
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map.{u}
    (hC := isStableCategory_qcoh X.deRham)
    (hD := isStableCategory_qcoh (schemeDeRham (pointSpec w))) (F := Frame.pointRestriction X w)
    (Prestack.preservesSmallColimits_underlyingPullback_field _)
  exact InfinityCat.Operators.isZero_obj_of_isEquivalence (toComplex w)
    ((chartRestriction w).map_isZero hM)

end SatakeTheory.CoarseFunctor.Joint

namespace SatakeTheory.MainEquivalence

/-- **Maps from the spectrum of an algebra** that take the universal point to `z`. -/
theorem nonempty_hom_pointsTo {k : Type u} [CommRing k] {Z : ClassicalPrestack k} {z : Z.obj}
    {F : (ofFunctor (coyoneda.obj (op (Z.p.obj z)))).toBasedCategory ⥤ᵇ Z.toBasedCategory}
    (h : F.obj ⟨_, 𝟙 _⟩ = z) : Nonempty (F ⟶ pointsTo z) := by
  let a : (ofFunctor (coyoneda.obj (op (Z.p.obj z)))).obj := ⟨_, 𝟙 _⟩
  have h' : Z.p.IsHomLift (𝟙 (Z.p.obj z)) (pointLiftHom z a) :=
    (Z.exists_lift z (𝟙 _)).choose_spec.choose_spec
  exact @ClassicalPrestack.nonempty_natTrans_of_isInitial _ _ _ _ a
    (Functor.Elements.isInitialOfCorepresentableBy (.coyoneda _)) F (pointsTo z)
      (eqToHom h ≫ pointLiftHom z a) ((IsHomLift.comp_eqToHom_lift_iff _ _ _ _).2 h')

attribute [local instance] isEquivalence_toSheafColours

open CoarseFunctor (hoPull)
open CoarseFunctor.Joint (chartComplex coefficient)

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] {ρ : MatrixRealisation k H} {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (hH : IsReductive k H) {P : BorelTorus k H X}
  {hP : ∀ N M, ρ.IsSatakeModule P N M →
      ρ.IsSatakeModule P (N + 1) ((pushforwardDModule (ρ.ambientInclusion N k)).obj M)}
  {L : LatticeCrystals ρ (P := ρ.IsSatakeModule P)
    (F := fun N => pushforwardDModule (ρ.ambientInclusion N k)) hP}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hH hroot hev htor hlpos in
/-- **Local vanishing.**  The convolution `Φ W` of `V` with the Whittaker crystal `W` of `1` is zero
at a loop `g` over `B`, and `n` is the universal loop of the orbit of `1`.  Then the crystal of `V`
at `g⁻¹ n`, times any crystal on `Spec B`, has no Whittaker coefficient over `B`. -/
theorem isZero_coefficient_satakeKernel
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b b.height ((toSheafColours _).obj (hoObj e)) 0 W)
    {V : ρ.SatakeCategory P}
    {Φ : sheafColours (framedChains k H 1).deRham ⥤ sheafColours (framedChains k H 1).deRham}
    (hΦ : IsConvolution L V 1 Φ) {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {g : LoopGroup k H B}
    (hg : IsZero ((colourPullback (deRhamMap (LoopFamily.ofLoop g).point)).obj (Φ.obj W)))
    [Algebra.Smooth k ((ofFunctor (coyoneda.obj (op (.of k (MvPolynomial
      (D.OrbitIndex b b.height (0 : X →+ ℤ)) B))))).p.obj ⟨_, 𝟙 _⟩)]
    {T : StableHomotopy (Prestack.isStableCategory_qcoh (ofFunctor (coyoneda.obj
      (op (.of k (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) B))))).deRham)}
    {N : sheafColours (ofFunctor (coyoneda.obj (op B))).deRham}
    (i : (toSheafColours _).obj T ≅ (colourPullback (deRhamMap (pointsTo (Z := framedChains k H 2)
        ⟨_, ![(DiscChange.ofUnit (toOrbit D b b.height 0 B) 1).loops H g,
          D.orbitLoop b b.height 0 B]⟩))).obj (satakeKernel L V) ⊗
      (colourPullback (deRhamMap (ofFunctorMap
        (coyoneda.map (toOrbit D b b.height 0 B).op)))).obj N) :
    IsZero ((coefficient (⟨_, 𝟙 _⟩ : (ofFunctor (coyoneda.obj
      (op (.of k (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) B))))).obj)
        (toOrbit D b b.height 0 B).hom (D.orbitCharacter b b.height 0 B)).obj T) := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  let Z : ClassicalPrestack k := ofFunctor (coyoneda.obj (op B))
  let A : CommAlgCat.{u} k := .of k (MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) B)
  let v := LoopFamily.ofLoop g
  let c : StableHomotopy (isStableCategory_qcoh Z.deRham) ⥤ sheafColours Z.deRham :=
    toSheafColours _
  let d : StableHomotopy (isStableCategory_qcoh (ofFunctor (coyoneda.obj (op A))).deRham) ⥤
    sheafColours (ofFunctor (coyoneda.obj (op A))).deRham := toSheafColours _
  have : c.IsEquivalence := isEquivalence_toSheafColours _
  have : d.IsEquivalence := isEquivalence_toSheafColours _
  have hB : Algebra.Smooth k (Z.p.obj ⟨B, 𝟙 B⟩) := ‹Algebra.Smooth k B›
  have hA : Algebra.Smooth k (((framedChains k H 1).prod Z).p.obj (orbitOver D b b.height 0 B)) :=
    ‹Algebra.Smooth k ((ofFunctor (coyoneda.obj (op A))).p.obj ⟨_, 𝟙 _⟩)›
  -- the pairing of `W` with the kernel at `g` is zero
  obtain ⟨F, hF⟩ := exists_hasKernel (𝟙 _) (isUniversallyLeftAdjointable_framedSnd hH Z)
    ((colourPullback (deRhamMap (prodFst _ Z))).obj W)
  obtain ⟨p⟩ := hΦ.nonempty_withPoint_iso hH v hF N
  let K := (colourPullback (deRhamMap (prodSnd _ Z))).obj N ⊗
    (colourPullback (deRhamMap v.withPoint)).obj (satakeKernel L V)
  let M := (toSheafColours ((framedChains k H 1).prod Z).deRham).objPreimage K
  let G : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham) ⥤
    StableHomotopy (isStableCategory_qcoh Z.deRham) := toSheafColours _ ⋙ F ⋙ c.inv
  have hG : IsZero (G.obj M) := by
    let _ : Preadditive (sheafColours Z.deRham) := additiveColours _
    have : MonoidalPreadditive (sheafColours Z.deRham) := monoidalPreadditive_colours _
    exact InfinityCat.Operators.isZero_obj_of_isEquivalence c.inv
      ((((tensorLeft N).map_isZero hg).of_iso p).of_iso
        (F.mapIso ((toSheafColours _).objObjPreimageIso K)))
  -- so its coefficient along the orbit is zero
  obtain ⟨l⟩ := nonempty_iso_coefficient hH R hroot hev htor hlpos
    (fun _ _ _ h => (b.height_add h).ge) he hW hF (G := G)
    (Functor.isoWhiskerLeft (toSheafColours _ ⋙ F) c.asEquivalence.counitIso.symm)
  have hM : IsZero ((coefficient (orbitOver D b b.height 0 B) (toOrbit D b b.height 0 B).hom
      (D.orbitCharacter b b.height 0 B)).obj M) :=
    IsZero.of_full_of_faithful_of_isZero (shiftFunctor _ _) _
      ((CoarseFunctor.Joint.isZero_chartComplex (⟨B, 𝟙 B⟩ : Z.obj) hG).of_iso (l.app M).symm)
  -- `T` is the restriction of the kernel to the orbit
  let o : (ofFunctor (coyoneda.obj (op A))).toBasedCategory ⥤ᵇ
      ((framedChains k H 1).prod Z).toBasedCategory :=
    prodLift (LoopFamily.ofLoop (D.orbitLoop b b.height 0 B *
      constantLoop k H (.of k _) (D.tpow (ofAdd 0)))).point
        (ofFunctorMap (coyoneda.map (toOrbit D b b.height 0 B).op))
  let z : (framedChains k H 2).obj := (⟨A, ![(DiscChange.ofUnit (toOrbit D b b.height 0 B) 1).loops
    H g, D.orbitLoop b b.height 0 B]⟩ : FramedChain k H 2)
  have hz : (o.comp v.withPoint).obj ⟨A, 𝟙 A⟩ = z := by
    refine congrArg (FramedChain.mk A) (funext fun j => ?_)
    fin_cases j
    · change (DiscChange.ofUnit (eqToHom (rfl : A = A)) 1).loops H
        ((DiscChange.ofUnit (toOrbit D b b.height 0 B ≫ 𝟙 A) 1).loops H g) =
          (DiscChange.ofUnit (toOrbit D b b.height 0 B) 1).loops H g
      rw [Category.comp_id, eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id]
    · change (DiscChange.ofUnit (𝟙 A) 1).loops H (D.orbitLoop b b.height 0 B *
        constantLoop k H (.of k _) (D.tpow (ofAdd 0))) = D.orbitLoop b b.height 0 B
      rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, ofAdd_zero, map_one]
      exact (congrArg (D.orbitLoop b b.height 0 B * ·) (map_one _)).trans (mul_one _)
  obtain ⟨α⟩ := nonempty_hom_pointsTo (z := z) (F := o.comp v.withPoint) hz
  obtain ⟨a⟩ := nonempty_colourPullback_iso α
  let j : d.obj ((hoPull (deRhamMap o)).obj M) ≅ d.obj T :=
    (toSheafColoursIso (deRhamMap o)).app M ≪≫
      (colourPullback (deRhamMap o)).mapIso ((toSheafColours _).objObjPreimageIso K) ≪≫
      (Functor.Monoidal.μIso (colourPullback (deRhamMap o)) _ _).symm ≪≫ β_ _ _ ≪≫
      ((eqToIso (colourPullback_deRhamMap_comp_obj o v.withPoint _).symm ≪≫ a.app _) ⊗ᵢ
        eqToIso (colourPullback_deRhamMap_comp_obj o (prodSnd _ _) N).symm) ≪≫ i.symm
  obtain ⟨q⟩ := CoarseFunctor.Joint.nonempty_hoPull_coefficient_iso o (x := ⟨A, 𝟙 A⟩)
    (𝟙 (orbitOver D b b.height 0 B)) (φ := 𝟙 A) (hφ := IsHomLift.id rfl) Function.bijective_id
      (f := (toOrbit D b b.height 0 B).hom) rfl (ψ := D.orbitCharacter b b.height 0 B) rfl
  exact hM.of_iso ((coefficient _ _ _).mapIso (d.preimageIso j.symm) ≪≫ q.app M)

end SatakeTheory.MainEquivalence

end
