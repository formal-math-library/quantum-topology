import Canon.Lemmas.MainEquivalence.CasselmanShalika.Proofs.OrbitPoints
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.AveragedPairings
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.SlicePairs

/-!
# The orbit of `1` over pairs of maps of algebras

Over a point of `Spec A` times the slice of a point `b`, a pair of maps of algebras, the orbit of
`1` on the affine Grassmannian has a universal point.  Loops over `A` act on it by multiplication.

## Main definitions and results

* `SatakeTheory.MainEquivalence.orbitPair`: the universal point.
* `SatakeTheory.MainEquivalence.exists_hom_orbitPair`: the pair under it.
* `SatakeTheory.MainEquivalence.loop_act_orbitPair`: the action of loops.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry HopfAlgebra SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (ofFunctor)
open LanglandsSpectral (sliceBase)
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι : Type u} {X Y : Type*}
  [AddCommGroup X] [AddCommGroup Y] (D : CellDatum k H ι X Y) (β : D.P.Base) (m : ι → ℤ)
  {Z : ClassicalPrestack k} (b : Z.obj) {A S : CommAlgCat.{u} k} (f : A ⟶ S) (g : Z.p.obj b ⟶ S)

/-- The universal point of the orbit of `1` over a pair of maps of algebras. -/
def orbitPair : ((orbitSpace D β m 0).prod
    ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b))).obj where
  fst := ⟨CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) S),
    CommAlgCat.ofHom (MvPolynomial.mapAlgHom (Algebra.ofId k S))⟩
  snd := slicePair b (f ≫ toOrbit D β m 0 S) (g ≫ toOrbit D β m 0 S)
  iso := Iso.refl _
  isHomLift := IsHomLift.of_fac' (𝟭 _) _ _ rfl rfl rfl

/-- The point of the orbit lies over the pair. -/
theorem exists_hom_orbitPair :
    ∃ h : slicePair b f g ⟶ (prodSnd _ _).obj (orbitPair D β m b f g),
      ((ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)).p.IsHomLift (toOrbit D β m 0 S) h := by
  obtain ⟨h, hh⟩ := exists_slicePair_hom b (f := f) (g := g)
    (slicePair b (f ≫ toOrbit D β m 0 S) (g ≫ toOrbit D β m 0 S)) (toOrbit D β m 0 S) rfl
    (map_slicePair b _ _).symm
  let P := (ofFunctor (coyoneda.obj (op A))).prod (sliceBase b)
  exact ⟨h, Eq.subst (motive := fun q => P.p.IsHomLift q h) hh (IsHomLift.map P.p h)⟩

/-- **Loops act on the universal point** by multiplication. -/
theorem loop_act_orbitPair (u : LoopFamily H (ofFunctor (coyoneda.obj (op A)))) :
    (((((u.times (sliceBase b)).act 1).comp (lastFactor _ _ (sliceBase b))).obj
      ((timesMap (orbitPoint D β m 0) _).obj (orbitPair D β m b f g))).fst).loop 0 =
      pointsMap k H (mapCoeffAlgHom (toOrbit D β m 0 S).hom) (u.loop ⟨S, f⟩) *
        D.orbitLoop β m 0 S := by
  let R : CommAlgCat.{u} k := CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) S)
  let c : CommAlgCat.of k (MvPolynomial (D.OrbitIndex β m 0) k) ⟶ R :=
    CommAlgCat.ofHom (MvPolynomial.mapAlgHom (Algebra.ofId k S))
  let v : LoopGroup k H R := u.loop ⟨R, f ≫ toOrbit D β m 0 S⟩
  have h₁ : v = pointsMap k H (mapCoeffAlgHom (toOrbit D β m 0 S).hom) (u.loop ⟨S, f⟩) :=
    (u.loops_loop (CategoryOfElements.homMk (F := coyoneda.obj (op A)) ⟨S, f⟩
      ⟨R, f ≫ toOrbit D β m 0 S⟩ (toOrbit D β m 0 S) rfl)).symm.trans
        (DiscChange.loops_ofUnit_one _ _)
  have h₀ : constantLoop k H (.of k (MvPolynomial (D.OrbitIndex β m 0) k))
      (D.tpow (ofAdd 0)) = 1 := by
    rw [ofAdd_zero, map_one]
    exact map_one _
  have h₂ : (DiscChange.ofUnit c 1).loops H (D.orbitLoop β m 0 k *
      constantLoop k H (.of k _) (D.tpow (ofAdd 0))) = D.orbitLoop β m 0 S := by
    rw [h₀, mul_one, DiscChange.loops_ofUnit_one]
    exact D.map_orbitLoop_eq β m 0 fun i => MvPolynomial.map_X _ i
  show v * (DiscChange.ofUnit (eqToHom (rfl : R = R)) 1).loops H ((DiscChange.ofUnit c 1).loops H
      (D.orbitLoop β m 0 k * constantLoop k H (.of k _) (D.tpow (ofAdd 0)))) = _
  rw [h₂, eqToHom_refl, DiscChange.ofUnit_id_one, DiscChange.loops_id, h₁]

end SatakeTheory.MainEquivalence

end
