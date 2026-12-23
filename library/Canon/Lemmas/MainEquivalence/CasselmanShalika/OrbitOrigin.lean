import Canon.Lemmas.ClassicalLanglands.Convolution.Orbit.Torus
import Canon.Lemmas.ClassicalLanglands.SquareRoot.RhoPositive
import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopCharts
import Canon.Lemmas.MainEquivalence.Chart.RootSubgroups

/-!
# The origin of an orbit

The orbit of `t ^ ν` on the affine Grassmannian is an affine space.  Its universal point is `1` at
the origin, the character vanishes there, and on the orbit of `1` it is an arc at the origin only.

## Main results

* `HopfAlgebra.CellDatum.map_orbitLoop_zero`, `HopfAlgebra.CellDatum.aeval_zero_orbitCharacter`:
  the values at the origin.
* `SatakeTheory.MainEquivalence.map_orbitLoop_apply_eq_zero`: all values are loops of the unipotent
  radical.
* `SatakeTheory.MainEquivalence.eq_aeval_zero_of_map_orbitLoop_mem`: the values that are arcs.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry HopfAlgebra SatakeTheory.OneLabel LanglandsStatement
open LaurentSeries (mapCoeffAlgHom)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H ι : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {X Y : Type*} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base) (m : ι → ℤ) (ν : Y)

/-- The constant loop of `t ^ 0`. -/
theorem constantLoop_tpow_zero (R : CommAlgCat.{u} k) :
    constantLoop k H R (D.tpow (ofAdd 0)) = 1 := by
  rw [ofAdd_zero, map_one]
  exact map_one _

/-- The universal point of an orbit at the origin. -/
theorem map_orbitLoop_zero :
    pointsMap k H (mapCoeffAlgHom (MvPolynomial.aeval (0 : D.OrbitIndex b m ν → k)))
      (D.orbitLoop b m ν k) = 1 := by
  have h (s : ℕ → Prop) [DecidablePred s] :
      mapCoeffAlgHom (MvPolynomial.aeval (0 : D.OrbitIndex b m ν → k)) ∘
        D.orbitParameter b m ν k s = 0 := funext fun i => by
    rw [Function.comp_apply, D.mapCoeff_orbitParameter]
    exact Finset.sum_eq_zero fun j _ => by simp
  rw [D.map_orbitLoop, h, h, D.rootProduct_zero, mul_one]

/-- The character of an orbit at the origin. -/
theorem aeval_zero_orbitCharacter :
    MvPolynomial.aeval (0 : D.OrbitIndex b m ν → k) (D.orbitCharacter b m ν k) = 0 := by
  rw [orbitCharacter, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [orbitParameter, HahnSeries.coeff_sum, map_sum]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [apply_ite HahnSeries.coeff, ite_apply, HahnSeries.coeff_single]
  split_ifs
  · simp
  · exact map_zero _
  · exact map_zero _

end HopfAlgebra.CellDatum

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] (hH : IsReductive k H) {X : Type u}
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {P : BorelTorus k H X} {ι : Type u}
  {D : CellDatum k H ι X (X →+ ℤ)} (htor : D.torus = P.torus) {b : D.P.Base} {m : ι → ℤ}
  {ν : X →+ ℤ}

include hH htor

/-- The values of the universal point of an orbit are loops of the unipotent radical. -/
theorem map_orbitLoop_apply_eq_zero [ConnectedSpace (PrimeSpectrum H)]
    (hpos : P.positiveRoots = D.P.root '' {i | b.IsPos i})
    (f : MvPolynomial (D.OrbitIndex b m ν) k →ₐ[k] k) {a : H} (ha : a ∈ P.radical) :
    (pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b m ν k)).val.ofConv a = 0 := by
  have := hH.1
  have : Algebra.FiniteType k H := inferInstance
  obtain ⟨N, hN⟩ := P.exists_radicalLoops
  have h : D.monomials (D.orbitRoots b m ν) ≤ N := iSup₂_le fun p hp => by
    rintro _ ⟨c, rfl⟩
    exact (hN _).2 fun a ha => (congrArg (Polynomial.aeval _) (D.root_eq_zero_of_mem_radical hH htor
      (hpos.superset ⟨p.1, hp.1, rfl⟩) ha)).trans (map_zero _)
  exact (hN _).1 (h (D.map_orbitLoop_mem_monomials b f)) a ha

variable [Finite ι] [D.P.IsReduced] (F : RootDecomposition P.torus D.P)
  (hroot : D.root = F.rootCurve) (hev : ∀ x l, D.P.toLinearMap x l = l x)
  (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i)

include hroot hev hlpos in
/-- **The orbit of `1` meets the arcs in its origin only.** -/
theorem eq_aeval_zero_of_map_orbitLoop_mem (ρ : MatrixRealisation k H)
    {f : MvPolynomial (D.OrbitIndex b b.height (0 : X →+ ℤ)) k →ₐ[k] k}
    (hf : pointsMap k H (mapCoeffAlgHom f) (D.orbitLoop b b.height 0 k) ∈
      (ArcGroup.toLoopGroup k H k).range) : f = MvPolynomial.aeval 0 := by
  have := hH.1
  obtain ⟨y, hy⟩ : ∃ y : X →+ ℤ, ∀ i, D.P.root' i y = 2 * b.height i :=
    ⟨_, b.toLinearMap_root_sum_posCoroot⟩
  obtain ⟨N, hN⟩ := exists_hasLevel ρ (P.loopPoint (0 + y))
  obtain ⟨h, _⟩ := (exists_orbitLoop D F hroot hev htor b hlpos ρ (m := b.height) 0 y
    (fun i j l h => by
      have h' := congrArg (fun x => D.P.toLinearMap x y) h
      rw [map_add, LinearMap.add_apply] at h'
      have hi : D.P.toLinearMap (D.P.root i) y = 2 * b.height i := hy i
      have hj : D.P.toLinearMap (D.P.root j) y = 2 * b.height j := hy j
      have hl : D.P.toLinearMap (D.P.root l) y = 2 * b.height l := hy l
      lia)
    (fun i hi => by
      have := b.isPos_iff.1 hi
      rw [hy]
      lia)).1 N (hasLevel_iff_isBounded.1 (hN N le_rfl))
  refine (eq_of_inv_mul_mem h ?_).symm
  rw [D.constantLoop_tpow_zero, mul_one, D.map_orbitLoop_zero, inv_one, one_mul]
  exact hf

end SatakeTheory.MainEquivalence

end
