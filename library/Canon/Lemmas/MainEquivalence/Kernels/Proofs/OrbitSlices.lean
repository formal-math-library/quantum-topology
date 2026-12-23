import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.EqualValues
import Canon.Lemmas.MainEquivalence.Irregular.Proofs.OrbitIntegral
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.LoopPoints
import Canon.Lemmas.MainEquivalence.Whittaker.Proofs.DeepFamilies

/-!
# Orbits over the slice of a bundle

Let crystals on the affine Grassmannian, with parameters in the slice of a bundle, have the values
of half-twisted crystals at the bundles that loops make of this bundle.  Then the coefficients of
the half-twisted crystals along an orbit are those of the crystals on the affine Grassmannian at the
universal point of this orbit.

## Main definitions

* `SatakeTheory.MainEquivalence.orbitLoopPoint`: the universal point of an orbit over a slice.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.HasValues.nonempty_coefficient_iso`: coefficients at one
  loop.
* `SatakeTheory.MainEquivalence.nonempty_orbitCoefficient_loops_iso`: coefficients along an orbit.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral DerivedGeometry LanglandsTheory SatakeTheory.CoarseFunctor SatakeTheory.OneLabel
open DerivedGeometry.Prestack (isStableCategory_qcoh)
open SatakeTheory.CoarseFunctor.Joint
open SatakeTheory.PointFibre (ratPoint)

namespace SatakeTheory.MainEquivalence

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y)
  {Z : ClassicalPrestack k} (z : Z.obj) {S : CommAlgCat.{u} k} (e : Z.p.obj z ⟶ S)

/-- **The universal point of the orbit** of `t ^ ν` over the slice of a point `z`. -/
def orbitLoopPoint : ((framedChains k H 1).prod (sliceBase z)).obj :=
  loopPoint z (e ≫ toOrbit D b m ν S) (D.orbitPoint b m ν S)

instance smooth_orbitLoopPoint [Finite ι] [Algebra.Smooth k S] :
    Algebra.Smooth k (((framedChains k H 1).prod (sliceBase z)).p.obj
      (orbitLoopPoint D b m ν z e)) :=
  inferInstanceAs (Algebra.Smooth k (MvPolynomial (D.OrbitIndex b m ν) S))

end Points

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {x : testScheme (CommAlgCat.of k k) ⟶ X}
  {t : X.left.presheaf.stalk (ratPointImage (ratPoint x))} {ht : IsUniformizerAt (ratPoint x) t}
  {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
  {c₀ : RegluedRoot L E (𝟙 E.algebra) (loopSection k H E.algebra 1)}
  [Algebra.Smooth k ((squareRootGerbe L).p.obj c₀.point)]
  {Θ : StableHomotopy (isStableCategory_halfTwisted L) ⥤ StableHomotopy
    (isStableCategory_qcoh ((framedChains k H 1).prod (sliceBase c₀.point)).deRham)}

/-- **Coefficients at the bundle that a loop makes** are those of the crystals on loops with the
same values. -/
theorem RegluedRoot.HasValues.nonempty_coefficient_iso {S : CommAlgCat.{u} k}
    [Algebra.Smooth k S] {f : E.algebra ⟶ S} {g : LoopGroup k H S}
    {c : RegluedRoot L E f (loopSection k H S g)}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    [Algebra.Smooth k (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj (c₀.loopPoint f g))]
    (hc : c₀.HasValues Θ (ofHalfTwisted L) c) (ψ : S) :
    Nonempty (c.coefficient ψ ≅ (Θ ⋙ Joint.coefficient (c₀.loopPoint f g)
      (c₀.inv ≫ f).hom ψ) ⋙ directImage c₀.hom.map.hom) := by
  obtain ⟨i⟩ := hc
  let e : S →ₐ[k] (squareRootGerbe L).p.obj c.point := c.hom.map.hom
  have he : Function.Bijective e :=
    @ConcreteCategory.bijective_of_isIso _ _ _ _ _ _ _ _ c.hom.map c.isIso
  obtain ⟨j⟩ := nonempty_coefficient_iso_of_values (v := c₀.loopPoint f g) (w := c.point) he i
    f.hom ψ
  have h : f.hom = (c₀.inv ≫ f).hom.comp c₀.hom.map.hom := congrArg CommAlgCat.Hom.hom
    (@IsIso.hom_inv_id_assoc _ _ _ _ c₀.hom.map c₀.isIso _ f).symm
  exact ⟨j.symm ≪≫ Functor.isoWhiskerLeft (Θ ⋙ chartComplex (c₀.loopPoint f g) ⋙ exponentialTwist ψ)
    (eqToIso (congrArg directImage h) ≪≫ directImageComp _ _)⟩

/-- **Coefficients along the orbit** of `t ^ ν` at a bundle are those of the crystals on loops with
the same values. -/
theorem nonempty_orbitCoefficient_loops_iso {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
    [Module.Finite ℤ Λ] {ι : Type u} [Fintype ι] {D : CellDatum k H ι Λ (Λ →+ ℤ)} {b : D.P.Base}
    {ν : Λ →+ ℤ} {c : OrbitRoot L ht D b E ν}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]
    (hc : c₀.HasValues Θ (ofHalfTwisted L) c) :
    Nonempty (orbitCoefficient L ht D b c ≅
      (Θ ⋙ coefficient (orbitLoopPoint D b b.height ν c₀.point c₀.inv)
          (c₀.inv ≫ toOrbit D b b.height ν E.algebra).hom
            (D.orbitCharacter b b.height ν E.algebra) ⋙
          shiftFunctor _ (Nat.card (D.OrbitIndex b b.height ν) : ℤ)) ⋙
        directImage c₀.hom.map.hom) := by
  have : Algebra.Smooth k (((framedChains k H 1).prod (sliceBase c₀.point)).p.obj
      (c₀.loopPoint (toOrbit D b b.height ν E.algebra) (D.orbitPoint b b.height ν E.algebra))) :=
    smooth_orbitLoopPoint D b b.height ν c₀.point c₀.inv
  let f : E.algebra →ₐ[k] (squareRootGerbe L).p.obj c₀.point := c₀.hom.map.hom
  exact (hc.nonempty_coefficient_iso (D.orbitCharacter b b.height ν E.algebra)).map fun i =>
    Functor.isoWhiskerRight i (shiftFunctor _ _) ≪≫
      Functor.isoWhiskerLeft _ ((directImage f).commShiftIso _).symm

end SatakeTheory.MainEquivalence

end
