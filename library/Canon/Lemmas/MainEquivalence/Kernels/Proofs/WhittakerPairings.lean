import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitImages
import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.InverseCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.FramedIntegrals
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairingCoefficients
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ParameterPairings
import Canon.Lemmas.MainEquivalence.LineImages.Proofs.TowerCharts

/-!
# Pairings with Whittaker crystals

The pairing of crystals on the affine Grassmannian, with parameters, with the exponential of the
character on an orbit is the coefficient along the universal point of the orbit, shifted by twice
the dimension of the orbit.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_iso_coefficient`: parameters in a smooth affine scheme.
* `SatakeTheory.MainEquivalence.nonempty_pairing_chartComplex_iso`: parameters in any prestack.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry LanglandsSpectral HopfAlgebra
  LanglandsTheory LanglandsStatement SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
  SatakeTheory.CoarseFunctor.Joint
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap ofFunctor ofFunctorMap prodLift)
open DerivedGeometry.Prestack (QCoh)
open SSet (hoObj)
open Multiplicative (ofAdd)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)
  (m : ι → ℤ) (ν : Y) (S : CommAlgCat.{u} k)

/-- The universal point of the affine space of an orbit over an algebra. -/
def orbitSpaceOver : ((orbitSpace D b m ν).prod (ofFunctor (coyoneda.obj (op S)))).obj :=
  (prodLift (ofFunctorMap (coyoneda.map (CommAlgCat.ofHom (MvPolynomial.mapAlgHom
    (σ := D.OrbitIndex b m ν) (Algebra.ofId k S))).op)) (ofFunctorMap (coyoneda.map
      (CommAlgCat.ofHom (IsScalarTower.toAlgHom k S (MvPolynomial _ S))).op))).obj ⟨_, 𝟙 _⟩

/-- It lies under the universal point of the orbit. -/
theorem exists_hom_orbitSpaceOver :
    ∃ g : orbitOver D b m ν S ⟶ (timesMap (orbitPoint D b m ν) _).obj (orbitSpaceOver D b m ν S),
      ((framedChains k H 1).prod (ofFunctor (coyoneda.obj (op S)))).p.map g =
        𝟙 (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S)) := by
  let B := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S)
  let q := MvPolynomial.mapAlgHom (σ := D.OrbitIndex b m ν) (Algebra.ofId k S)
  let g (R : Type u) [CommRing R] [Algebra k R] :
      LoopGroup k H (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) R)) :=
    D.orbitLoop b m ν R * constantLoop k H (.of k _) (D.tpow (ofAdd ν))
  have hg : (LoopFamily.ofLoop (g k)).loop (orbitSpaceOver D b m ν S).fst =
      (DiscChange.ofUnit (𝟙 B) 1).loops H ((LoopFamily.ofLoop (g S)).loop ⟨B, 𝟙 B⟩) := by
    change (DiscChange.ofUnit (CommAlgCat.ofHom q ≫ 𝟙 B) 1).loops H (g k) =
      (DiscChange.ofUnit (𝟙 B) 1).loops H ((DiscChange.ofUnit (𝟙 B) 1).loops H (g S))
    rw [Category.comp_id, DiscChange.ofUnit_id_one, DiscChange.loops_id, DiscChange.loops_id,
      DiscChange.loops_ofUnit_one, map_mul]
    exact congrArg₂ (· * ·) (D.map_orbitLoop_eq b m ν fun i => MvPolynomial.map_X _ i)
      (map_constantLoop k H _ _)
  refine ⟨⟨⟨𝟙 B, fun _ => ?_⟩, 𝟙 _, ?_⟩, rfl⟩
  · refine (congrArg (_⁻¹ * ·) hg.symm).trans (inv_mul_cancel _) ▸ one_mem _
  · exact (Category.comp_id _).trans (Category.id_comp _).symm

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [ConnectedSpace (PrimeSpectrum H)] (hH : IsReductive k H)
  {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X}
  {ι : Type u} [Finite ι] {D : CellDatum k H ι X (X →+ ℤ)} [D.P.IsReduced]
  (R : RootDecomposition P.torus D.P) (hroot : D.root = R.rootCurve)
  (hev : ∀ x l, D.P.toLinearMap x l = l x) (htor : D.torus = P.torus) {b : D.P.Base}
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

include hH hroot hev htor hlpos in
/-- **The pairing with a Whittaker crystal**, with parameters in a smooth affine scheme, is the
coefficient along the orbit. -/
theorem nonempty_iso_coefficient {m : ι → ℤ} {ν : X →+ ℤ} {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    [hw : Algebra.Smooth k (((framedChains k H 1).prod (ofFunctor (coyoneda.obj (op S)))).p.obj
      (orbitOver D b m ν S))]
    [Algebra.Smooth k ((ofFunctor (coyoneda.obj (op S))).p.obj ⟨S, 𝟙 S⟩)]
    {e : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he : IsExponentialCrystal e)
    {W : sheafColours (framedChains k H 1).deRham}
    (hW : IsWhittakerCrystal D b m ((toSheafColours _).obj (hoObj e)) ν W)
    {F : sheafColours ((framedChains k H 1).prod (ofFunctor (coyoneda.obj (op S)))).deRham ⥤
      sheafColours (ofFunctor (coyoneda.obj (op S))).deRham}
    (hF : HasKernel (𝟙 _) (deRhamMap (prodSnd _ _))
      ((colourPullback (deRhamMap (prodFst _ _))).obj W) F)
    {G : StableHomotopy (Prestack.isStableCategory_qcoh
        ((framedChains k H 1).prod (ofFunctor (coyoneda.obj (op S)))).deRham) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh (ofFunctor (coyoneda.obj (op S))).deRham)}
    (i : toSheafColours _ ⋙ F ≅ G ⋙ toSheafColours _) :
    Nonempty (G ⋙ chartComplex (⟨S, 𝟙 S⟩ : (ofFunctor (coyoneda.obj (op S))).obj) ≅
      coefficient (orbitOver D b m ν S) (IsScalarTower.toAlgHom k S (MvPolynomial _ S))
        (D.orbitCharacter b m ν S) ⋙
          shiftFunctor _ (2 * Nat.card (D.OrbitIndex b m ν) : ℤ)) := by
  let Z := ofFunctor (coyoneda.obj (op S))
  have : Z.p.Faithful := inferInstanceAs (CategoryOfElements.π (coyoneda.obj (op S))).Faithful
  let v := orbitSpaceOver D b m ν S
  let z : Z.obj := ⟨S, 𝟙 S⟩
  let c : S ⟶ CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S) :=
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k S _)
  let f : z ⟶ v.snd := ⟨c, (Category.id_comp c).trans (Category.comp_id c).symm⟩
  have hX (i) : v.fst.2.hom (MvPolynomial.X i) = MvPolynomial.X i := MvPolynomial.map_X _ i
  have hb : Function.Bijective (MvPolynomial.aevalTower c.hom fun i => v.fst.2.hom (.X i)) := by
    have h : (MvPolynomial.aevalTower c.hom fun i => v.fst.2.hom (.X i)).toRingHom = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun a => MvPolynomial.aevalTower_C _ _ _)
        fun i => (MvPolynomial.aevalTower_X _ _ _).trans (hX i)
    exact (congrArg (fun t : _ →+* _ => Function.Bijective t) h).mpr Function.bijective_id
  have hv' : Algebra.Smooth k (((orbitSpace D b m ν).prod Z).p.obj v) := hw
  obtain ⟨i⟩ := hF.nonempty_comp_chartComplex_iso hW.nonempty_iso hW.zeroColours
    (hasDirectImage_orbitPoint hH R hroot hev htor hlpos hm ν Z) he
    (isDirectImageAt_affineTowerSpread (Finite.equivFin (D.OrbitIndex b m ν)) f
      (φ := c) (hφ := IsHomLift.map Z.p f) hb) ⟨i.symm⟩
  obtain ⟨g, hg⟩ := exists_hom_orbitSpaceOver D b m ν S
  obtain ⟨j⟩ := nonempty_hoPull_coefficient_iso (timesMap (orbitPoint D b m ν) Z) g (x := v)
    (φ := 𝟙 (CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S))) (hφ := hg ▸ IsHomLift.map _ g)
    Function.bijective_id (f := c.hom) (f' := c.hom) rfl (ψ := D.orbitCharacter b m ν S)
    (ψ' := lineValue ((prodFst _ Z).comp
      (functionMap (A := CommAlgCat.of k (MvPolynomial _ k)) (D.orbitCharacter b m ν k))) v)
    (D.map_orbitCharacter_eq b m ν (f := v.fst.2.hom) hX).symm
  exact ⟨i ≪≫ Functor.isoWhiskerRight j _⟩

variable {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
  {κ : X →+ ℤ} {W : sheafColours (framedChains k H 1).deRham} {Z : ClassicalPrestack k}
  {Ψ : sheafColours ((framedChains k H 1).prod Z).deRham ⥤ sheafColours Z.deRham}
  (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ Z))
    ((colourPullback (deRhamMap (prodFst _ Z))).obj W) Ψ)

include hH hroot hev htor hlpos he₀ hΨ

/-- **The pairing with a Whittaker crystal**, with parameters in a prestack, is the coefficient
along the orbit at the smooth points of the prestack. -/
theorem nonempty_pairing_chartComplex_iso {m : ι → ℤ}
    (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    (hW : IsWhittakerCrystal D b m ((toSheafColours _).obj (hoObj e₀)) κ W)
    {Φ : StableHomotopy (Prestack.isStableCategory_qcoh ((framedChains k H 1).prod Z).deRham) ⥤
      StableHomotopy (Prestack.isStableCategory_qcoh Z.deRham)}
    (hΦ : Nonempty (Φ ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ))
    (v : ((orbitSpace D b m κ).prod Z).obj) {z : Z.obj} (f : z ⟶ (prodSnd _ Z).obj v)
    {φ : Z.p.obj z ⟶ ((orbitSpace D b m κ).prod Z).p.obj v} [Functor.IsHomLift Z.p φ f]
    (hv : Function.Bijective (MvPolynomial.eval₂Hom φ.hom.toRingHom fun i =>
      v.fst.2.hom (MvPolynomial.X i)))
    [Algebra.Smooth k (Z.p.obj z)]
    [Algebra.Smooth k (((framedChains k H 1).prod Z).p.obj
      ((timesMap (orbitPoint D b m κ) Z).obj v))] :
    Nonempty (Φ ⋙ chartComplex z ≅
      coefficient ((timesMap (orbitPoint D b m κ) Z).obj v) φ.hom
        (v.fst.2.hom (D.orbitCharacter b m κ k)) ⋙
          shiftFunctor _ (2 * Nat.card (D.OrbitIndex b m κ) : ℤ)) := by
  have : Algebra.Smooth k H := hH.1
  have : Algebra.FiniteType k H := inferInstance
  let S := Z.p.obj z
  let s : (ofFunctor (coyoneda.obj (op S))).obj := ⟨S, 𝟙 S⟩
  obtain ⟨Ψ', Φ', hΨ', ⟨i⟩, ⟨j⟩⟩ :=
    hΨ.exists_pairing (isUniversallyLeftAdjointable_framedSnd hH) hΦ (pointsTo z)
  obtain ⟨σ, g, hσ, hgσ, hφσ, hx⟩ := exists_hom_orbitOver D b m κ v f hv
  have hA : Algebra.Smooth k (((orbitSpace D b m κ).prod Z).p.obj v) :=
    ‹Algebra.Smooth k (((framedChains k H 1).prod Z).p.obj
      ((timesMap (orbitPoint D b m κ) Z).obj v))›
  have hs : Algebra.Smooth k ((ofFunctor (coyoneda.obj (op S))).p.obj s) :=
    inferInstanceAs (Algebra.Smooth k S)
  have ho : Algebra.Smooth k (((framedChains k H 1).prod (ofFunctor (coyoneda.obj (op S)))).p.obj
      (orbitOver D b m κ S)) :=
    Algebra.Smooth.of_equiv (AlgEquiv.ofBijective σ.hom hσ)
  obtain ⟨l⟩ := nonempty_iso_coefficient hH R hroot hev htor hlpos (S := S) hm he₀ hW hΨ' i
  obtain ⟨c⟩ := Joint.nonempty_hoPull_chartComplex_iso (pointsTo z) (pointLiftHom z s) (φ := 𝟙 S)
    (hφ := (Z.exists_lift z s.2).choose_spec.choose_spec)
  obtain ⟨d⟩ := (Joint.isInverseImageAlong_derivedPullback (AlgHom.id k S)).nonempty_id_iso
  have hg : ((framedChains k H 1).prod Z).p.IsHomLift σ g := hgσ ▸ IsHomLift.map _ g
  obtain ⟨q⟩ := Joint.nonempty_hoPull_coefficient_iso _ g (φ := σ) (hφ := hg) hσ
    (congrArg CommAlgCat.Hom.hom hφσ)
    (D.map_orbitCharacter_eq b m κ (f := σ.hom.comp v.fst.2.hom) hx)
  exact ⟨Functor.isoWhiskerLeft (Φ ⋙ chartComplex z) d.symm ≪≫ Functor.isoWhiskerLeft Φ c.symm ≪≫
    Functor.isoWhiskerRight j (chartComplex s) ≪≫ Functor.isoWhiskerLeft (hoPull _) l ≪≫
    Functor.isoWhiskerRight q _⟩

end SatakeTheory.MainEquivalence

end
