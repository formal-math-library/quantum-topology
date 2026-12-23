import Canon.Lemmas.DerivedGeometry.AnimatedDG.MapsToPoints
import Canon.Lemmas.DerivedGeometry.AnimatedDG.ProductValues
import Canon.Lemmas.DerivedGeometry.Cells.ExtensionFibration
import Canon.Lemmas.DerivedGeometry.EtaleLift.CellCriterion
import Canon.Lemmas.DerivedGeometry.EtaleLift.EtaleEdges
import Canon.Lemmas.DerivedGeometry.EtaleLift.SmoothInvariance
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ProductHomotopyCategory
import Canon.Lemmas.DerivedGeometry.HomotopyGroups.ToAnimatedSmooth
import Canon.Lemmas.DerivedGeometry.QuasiSmooth.Charts.Homotopy
import Canon.Lemmas.InfinityCat.InnerFactorisation
import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.SSet.LoopSpacesDiscrete
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.CellModel
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.PointsInvertible
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.EtaleLift.SplitDerivation

/-!
# Étale and smooth maps from their cotangent complexes

A map of animated algebras that is of finite presentation on `π₀` is joined to the animated map of
a cell extension, whose derivation tests vanish in every degree when the cotangent complex is zero;
so the extension is flat and étale on `H₀`, and the map is étale.  When the cotangent complex is
finitely generated projective the tests of positive degree vanish and the map is smooth.

## Main results

* `DerivedGeometry.piZeroMap_algebraEdge_iff`: properties of `π₀` of a model are those of `H₀`.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry
open CommDGAlgCat

variable {k : Type u} [CommRing k]

/-- A property respecting isomorphisms is the same on the two sides of a square of isomorphisms. -/
private theorem iff_of_ringEquiv_square
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R']
    [CommRing S'] {f : R →+* S} {g : R' →+* S'} (a : R ≃+* R') (b : S ≃+* S')
    (h : ∀ r, b (f r) = g (a r)) : P f ↔ P g := by
  refine ⟨fun hf => ?_, fun hg => ?_⟩
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ b (hP.2 _ a.symm hf))
    exact (h _).trans (congrArg g (a.apply_symm_apply x))
  · refine (congrArg P (RingHom.ext fun x => ?_)).mp (hP.1 _ b.symm (hP.2 _ a hg))
    exact (congrArg b.symm (h x)).symm.trans (b.symm_apply_apply _)

variable [Algebra ℚ k]

/-- Along a simplex, a property respecting isomorphisms holds on `π₀` exactly where it holds on
`H₀`. -/
private theorem piZeroChain_map_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {m : SimplexCategoryᵒᵖ} (σ : (DGAlgebra k).obj m)
    {i j : Fin (m.unop.len + 1)} (h : i ≤ j) :
    P ((animatedAlgebras.piZeroChain ((toAnimated k).app m σ)).map (homOfLE h)).hom.toRingHom ↔
      P (R := (simplexAlgebra σ i).1.homologyZero) (S := (simplexAlgebra σ j).1.homologyZero)
        (homologyZeroMap (simplexMap σ h)) := by
  symm
  exact iff_of_ringEquiv_square hP (R := (simplexAlgebra σ i).1.homologyZero)
    (S := (simplexAlgebra σ j).1.homologyZero) (piZeroEquiv σ i) (piZeroEquiv σ j)
    fun r => piZeroEquiv_map σ h r

omit [Algebra ℚ k] in
/-- The two readings of a property on `H₀` agree. -/
private theorem homologyZeroMap_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {A B : CommDGAlgCat.{u} k} (φ : A ⟶ B) :
    P (R := A.homologyZero) (S := B.homologyZero) (homologyZeroMap φ) ↔
      P (R := A.zeroHomology) (S := B.zeroHomology) (mapZeroHomology φ).toRingHom := by
  obtain ⟨eA, heA⟩ := exists_zeroHomologyEquiv A
  obtain ⟨eB, heB⟩ := exists_zeroHomologyEquiv B
  refine (iff_of_ringEquiv_square hP eA eB fun r => ?_).symm
  obtain ⟨c, rfl⟩ := Ideal.Quotient.mk_surjective (I := A.zeroBoundaries) r
  exact (heB _).trans ((homologyZeroMap_zeroCycleClass φ c).symm.trans
    (congrArg (homologyZeroMap φ) (heA c).symm))

-- Unfolding `piZeroMap` at an edge into the map between its two vertices is slow.
set_option maxHeartbeats 1000000 in
/-- A property of ring maps respecting isomorphisms holds on `π₀` of the animated edge of a map of
semifree algebras exactly when it holds on `H₀` of the map. -/
theorem piZeroMap_algebraEdge_iff
    {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
    (hP : RingHom.RespectsIso P) {R S : SemifreeObj k} (φ : R.1 ⟶ S.1) :
    P (animatedAlgebras.piZeroMap ((algebraEdge φ).map (toAnimated k)).edge) ↔
      P (R := R.1.zeroHomology) (S := S.1.zeroHomology) (mapZeroHomology φ).toRingHom := by
  have h := piZeroChain_map_iff hP ((algebraEdge φ).edge : (DGAlgebra k).obj (op ⦋1⦌))
    (i := (0 : Fin 2)) (j := (1 : Fin 2)) (Fin.zero_le 1)
  let H : (R.1 ⟶ S.1) → Prop := fun f =>
    P (R := R.1.homologyZero) (S := S.1.homologyZero) (homologyZeroMap f)
  have e : H (simplexMap ((algebraEdge φ).edge : (DGAlgebra k).obj (op ⦋1⦌))
      (Fin.zero_le (1 : Fin 2))) ↔ H φ := iff_of_eq (congrArg H (simplexMap_algebraEdge φ))
  have he : ((algebraEdge φ).map (toAnimated k)).edge =
      (toAnimated k).app _ (algebraEdge φ).edge := rfl
  have hm : ∀ d : (animatedAlgebras k) _⦋1⦌, P (animatedAlgebras.piZeroMap d) ↔
      P ((animatedAlgebras.piZeroChain d).map
        (homOfLE (Fin.zero_le (1 : Fin 2)))).hom.toRingHom := fun _ => Iff.rfl
  rw [he]
  exact (hm _).trans (h.trans (e.trans (homologyZeroMap_iff hP φ)))

end SatakeTheory.RankOne.DerivedGeometry

end
