import Canon.Lemmas.MainEquivalence.Kernels.Proofs.OrbitSlices
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.WhittakerPairings

/-!
# Pairings at a bundle and coefficients along an orbit

The pairing of crystals on the affine Grassmannian, with parameters in the slice of a bundle, with a
Whittaker crystal is the coefficient along the orbit of this crystal.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_pairing_orbitLoopPoint_iso`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry LanglandsSpectral HopfAlgebra LanglandsTheory
  LanglandsStatement SatakeTheory.OneLabel SatakeTheory.CoarseFunctor
open DerivedGeometry.ClassicalPrestack (affineLine deRhamMap)
open DerivedGeometry.Prestack (QCoh isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint (chartComplex coefficient)
open SSet (hoObj)
open scoped Simplicial

namespace SatakeTheory.MainEquivalence

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y)
  {Z : ClassicalPrestack k} (z : Z.obj) {S : CommAlgCat.{u} k} (e : Z.p.obj z ⟶ S)

/-- The universal point of the orbit of `t ^ ν` over the slice of `z`, as a point of the orbit. -/
def orbitSlicePoint : ((orbitSpace D b m ν).prod (sliceBase z)).obj where
  fst := ⟨CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S),
    CommAlgCat.ofHom (MvPolynomial.mapAlgHom (Algebra.ofId k S))⟩
  snd := (orbitLoopPoint D b m ν z e).snd
  iso := (orbitLoopPoint D b m ν z e).iso
  isHomLift := (orbitLoopPoint D b m ν z e).isHomLift

/-- The loop of the universal point. -/
theorem loop_orbitSlicePoint :
    (LoopFamily.ofLoop (D.orbitLoop b m ν k * constantLoop k H (.of k _)
      (D.tpow (Multiplicative.ofAdd ν)))).loop (orbitSlicePoint D b m ν z e).fst =
        D.orbitPoint b m ν S := by
  refine (DiscChange.loops_ofUnit_one _ _).trans ?_
  rw [map_mul]
  exact congrArg₂ (· * ·) (D.map_orbitLoop_eq b m ν fun i => MvPolynomial.map_X _ i)
    (map_constantLoop k H _ _)

/-- The image of the point of the orbit is the universal point. -/
theorem exists_hom_orbitLoopPoint :
    ∃ g : (timesMap (orbitPoint D b m ν) (sliceBase z)).obj (orbitSlicePoint D b m ν z e) ⟶
      orbitLoopPoint D b m ν z e, ((framedChains k H 1).prod (sliceBase z)).p.map g = 𝟙 _ := by
  let A := CommAlgCat.of k (MvPolynomial (D.OrbitIndex b m ν) S)
  let g : LoopGroup k H A := D.orbitPoint b m ν S
  let l : LoopGroup k H A := (LoopFamily.ofLoop (D.orbitLoop b m ν k * constantLoop k H (.of k _)
      (D.tpow (Multiplicative.ofAdd ν)))).loop (orbitSlicePoint D b m ν z e).fst
  have hl : l = g := loop_orbitSlicePoint D b m ν z e
  have h : g⁻¹ * (DiscChange.ofUnit (𝟙 A) 1).loops H l = 1 := by
    rw [DiscChange.ofUnit_id_one, DiscChange.loops_id, hl, inv_mul_cancel]
  let f : FramedChain.Hom (n := 1) ⟨A, fun _ => l⟩ ⟨A, fun _ => g⟩ := ⟨𝟙 A, fun _ => by
    change g⁻¹ * (DiscChange.ofUnit (𝟙 A) 1).loops H l ∈ (ArcGroup.toLoopGroup k H A).range
    exact h ▸ one_mem _⟩
  exact ⟨⟨f, 𝟙 _, (Category.id_comp _).trans ((congrArg (_ ≫ ·)
    ((sliceBase z).toFinal.map_id _)).trans (Category.comp_id _)).symm⟩, rfl⟩

/-- The origin of the slice. -/
abbrev sliceOrigin : (sliceBase z).obj :=
  ⟨z, 𝟙 z⟩

instance smooth_sliceOrigin [h : Algebra.Smooth k (Z.p.obj z)] :
    Algebra.Smooth k ((sliceBase z).p.obj (sliceOrigin z)) :=
  h

/-- The universal point lies over the origin. -/
def toOrbitSlicePoint : sliceOrigin z ⟶
    (prodSnd _ (sliceBase z)).obj (orbitSlicePoint D b m ν z e) :=
  CategoryOfElements.homMk (sliceOrigin z) (orbitLoopPoint D b m ν z e).snd
    (orbitLoopPoint D b m ν z e).snd.2 (Category.id_comp _)

theorem isHomLift_toOrbitSlicePoint :
    (sliceBase z).p.IsHomLift (e ≫ toOrbit D b m ν S) (toOrbitSlicePoint D b m ν z e) := by
  have h := loopBase_loopPoint (b := z) (e ≫ toOrbit D b m ν S) (D.orbitPoint b m ν S)
  refine IsHomLift.of_fac _ _ _ rfl (orbitLoopPoint D b m ν z e).base_eq ?_
  exact h.symm.trans (Category.id_comp _).symm

/-- The parameters of the orbit are coordinates over the slice. -/
theorem bijective_eval₂Hom_orbitSlicePoint [IsIso e] :
    Function.Bijective (MvPolynomial.eval₂Hom (e ≫ toOrbit D b m ν S).hom.toRingHom fun i =>
      (orbitSlicePoint D b m ν z e).fst.2.hom (MvPolynomial.X i)) := by
  have h : MvPolynomial.eval₂Hom (e ≫ toOrbit D b m ν S).hom.toRingHom (fun i =>
      (orbitSlicePoint D b m ν z e).fst.2.hom (MvPolynomial.X i)) =
        MvPolynomial.map e.hom.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r => ?_) fun i => ?_
    · exact (MvPolynomial.eval₂Hom_C _ _ r).trans (MvPolynomial.map_C _ r).symm
    · exact (MvPolynomial.eval₂Hom_X' _ _ i).trans
        ((MvPolynomial.map_X _ i).trans (MvPolynomial.map_X _ i).symm)
  rw [h]
  have he : Function.Bijective e.hom := ConcreteCategory.bijective_of_isIso e
  exact ⟨MvPolynomial.map_injective _ he.1, MvPolynomial.map_surjective _ he.2⟩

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
  {e₀ : (QCoh (affineLine k).deRham : SSet.{u + 1}) _⦋0⦌} (he₀ : IsExponentialCrystal e₀)
  {κ : X →+ ℤ} {W : sheafColours (framedChains k H 1).deRham} {Z : ClassicalPrestack k} {z : Z.obj}
  {Ψ : sheafColours ((framedChains k H 1).prod (sliceBase z)).deRham ⥤
    sheafColours (sliceBase z).deRham}
  (hΨ : HasKernel (𝟙 _) (deRhamMap (prodSnd _ (sliceBase z)))
    ((colourPullback (deRhamMap (prodFst _ (sliceBase z)))).obj W) Ψ)

include hH hroot hev htor hlpos he₀ hΨ

/-- **The pairing with a Whittaker crystal** at a bundle is the coefficient along the orbit. -/
theorem nonempty_pairing_orbitLoopPoint_iso {m : ι → ℤ}
    (hm : ∀ i j l, D.P.root l = D.P.root i + D.P.root j → m i + m j ≤ m l)
    (hW : IsWhittakerCrystal D b m ((toSheafColours _).obj (hoObj e₀)) κ W)
    {Φ : StableHomotopy (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase z)).deRham) ⥤
      StableHomotopy (isStableCategory_qcoh (sliceBase z).deRham)}
    (hΦ : Nonempty (Φ ⋙ toSheafColours _ ≅ toSheafColours _ ⋙ Ψ)) {S : CommAlgCat.{u} k}
    (e : Z.p.obj z ⟶ S) [IsIso e] [Algebra.Smooth k (Z.p.obj z)] [Algebra.Smooth k S] :
    Nonempty (Φ ⋙ chartComplex (sliceOrigin z) ≅
      coefficient (orbitLoopPoint D b m κ z e) (e ≫ toOrbit D b m κ S).hom
        (D.orbitCharacter b m κ S) ⋙ shiftFunctor _ (2 * Nat.card (D.OrbitIndex b m κ) : ℤ)) := by
  have h : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase z)).p.obj
      ((timesMap (orbitPoint D b m κ) (sliceBase z)).obj (orbitSlicePoint D b m κ z e))) :=
    smooth_orbitLoopPoint D b m κ z e
  let f : (sliceBase z).p.obj (sliceOrigin z) ⟶
      ((orbitSpace D b m κ).prod (sliceBase z)).p.obj (orbitSlicePoint D b m κ z e) :=
    e ≫ toOrbit D b m κ S
  have : (sliceBase z).p.IsHomLift f (toOrbitSlicePoint D b m κ z e) :=
    isHomLift_toOrbitSlicePoint D b m κ z e
  obtain ⟨i⟩ := nonempty_pairing_chartComplex_iso hH R hroot hev htor hlpos he₀ hΨ hm hW hΦ
    (orbitSlicePoint D b m κ z e) (toOrbitSlicePoint D b m κ z e) (φ := f)
    (bijective_eval₂Hom_orbitSlicePoint D b m κ z e)
  obtain ⟨g, hg⟩ := exists_hom_orbitLoopPoint D b m κ z e
  obtain ⟨j⟩ := Joint.nonempty_chartComplex_iso g
  have hφ : (((framedChains k H 1).prod (sliceBase z)).p.map g).hom = AlgHom.id k _ :=
    congrArg CommAlgCat.Hom.hom hg
  obtain ⟨q⟩ := Joint.nonempty_coefficient_iso_of_values (Θ := 𝟭 _) (Ξ := 𝟭 _)
    (hφ ▸ Function.bijective_id) j f.hom
      ((orbitSlicePoint D b m κ z e).fst.2.hom (D.orbitCharacter b m κ k))
  have h₂ : (((framedChains k H 1).prod (sliceBase z)).p.map g).hom
      ((orbitSlicePoint D b m κ z e).fst.2.hom (D.orbitCharacter b m κ k)) =
        D.orbitCharacter b m κ S := by
    rw [hφ]
    exact D.map_orbitCharacter_eq b m κ (f := MvPolynomial.mapAlgHom (Algebra.ofId k S))
      fun i => MvPolynomial.map_X _ i
  rw [h₂, hφ] at q
  exact ⟨i ≪≫ Functor.isoWhiskerRight q _⟩

end SatakeTheory.MainEquivalence

end
