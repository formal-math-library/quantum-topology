import Canon.Lemmas.MainEquivalence.CasselmanShalika.OrbitLoopValues
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.CoordinateChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.DiscJetWindow
import Mathlib.Algebra.Polynomial.Laurent

/-!
# Rotation of the universal point of an orbit

The change of the coordinate `t` of the disc into `T t` moves the universal point of the orbit of
`1` under the loops of the unipotent group.  It becomes its old value when the coordinate of the
power `t ^ e` is multiplied by `T ^ (-e)`.  This multiplies the character by `T`.

## Main results

* `SatakeTheory.MainEquivalence.exists_rotation`
-/

universe u

open AlgebraicGeometry CategoryTheory HopfAlgebra LaurentPolynomial SatakeTheory.OneLabel
open LaurentSeries (mapCoeffAlgHom ofPowerSeriesAlgHom)

/-- Multiplication of the coordinate of a disc by a constant multiplies the terms of Laurent series
by its powers. -/
theorem SatakeTheory.OneLabel.DiscChange.laurent_ofUnit_single {k : Type u} [CommRing k]
    {R S : CommAlgCat.{u} k} (φ : R ⟶ S) (u : (S : Type u)ˣ) (e : ℤ) (x : R) :
    (DiscChange.ofUnit φ (Units.map PowerSeries.C.toMonoidHom u)).laurent (HahnSeries.single e x) =
      HahnSeries.single e (φ.hom x * (u ^ e).val) := by
  have hC (B : CommAlgCat.{u} k) (y : B) : ofPowerSeriesAlgHom k B (PowerSeries.C y) =
      HahnSeries.single 0 y := HahnSeries.ofPowerSeries_C y
  have h : HahnSeries.single e x =
      ofPowerSeriesAlgHom k R (PowerSeries.C x) * HahnSeries.single e 1 := by
    rw [hC, HahnSeries.single_mul_single, zero_add, mul_one]
  have h' : (Units.map PowerSeries.C.toMonoidHom u ^ e).val = PowerSeries.C (u ^ e).val :=
    congrArg Units.val (map_zpow _ u e).symm
  rw [h, map_mul, laurent_ofPowerSeries, disc_C, laurent_single_one, factor_ofUnit, h', hC, hC,
    HahnSeries.single_mul_single, HahnSeries.single_mul_single, one_mul, add_zero, zero_add]
  rfl

namespace SatakeTheory.MainEquivalence

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {ι X Y : Type u} [AddCommGroup X]
  [AddCommGroup Y] (D : CellDatum k H ι X Y) (b : D.P.Base)

/-- **Rotation** of the universal point of the orbit of `1`. -/
theorem exists_rotation : ∃ (α : MvPolynomial (D.OrbitIndex b b.height (0 : Y)) k →ₐ[k]
      (MvPolynomial (D.OrbitIndex b b.height (0 : Y)) k)[T;T⁻¹])
    (ev : (MvPolynomial (D.OrbitIndex b b.height (0 : Y)) k)[T;T⁻¹] →ₐ[k] _)
    (σ : DiscChange (.of k (MvPolynomial (D.OrbitIndex b b.height (0 : Y)) k)) (.of k _)),
    ev.comp α = AlgHom.id k _ ∧ α (D.orbitCharacter b b.height 0 k) =
      T 1 * algebraMap _ _ (D.orbitCharacter b b.height 0 k) ∧ σ.base.hom = α ∧
      σ.loops H (D.orbitLoop b b.height 0 k) = pointsMap k H
        (mapCoeffAlgHom (IsScalarTower.toAlgHom k _ _)) (D.orbitLoop b b.height 0 k) := by
  let A := MvPolynomial (D.OrbitIndex b b.height (0 : Y)) k
  let α : A →ₐ[k] A[T;T⁻¹] := MvPolynomial.aeval fun a =>
    T (b.height a.1 - a.2) * algebraMap A _ (MvPolynomial.X a)
  have hα (a) : α (MvPolynomial.X a) =
      T (b.height a.1 - a.2) * algebraMap A _ (MvPolynomial.X a) := MvPolynomial.aeval_X _ _
  let u : A[T;T⁻¹]ˣ := ⟨T 1, T (-1), by rw [← T_add]; exact T_zero, by rw [← T_add]; exact T_zero⟩
  have hu (n : ℤ) : (u ^ n).val = T n := by
    have h : (Units.coeHom A[T;T⁻¹]).comp (zpowersHom _ u) = AddMonoidAlgebra.of A ℤ :=
      MonoidHom.ext_mint (congrArg Units.val (zpow_one u))
    exact DFunLike.congr_fun h (.ofAdd n)
  refine ⟨α, (AddMonoidAlgebra.lift A A ℤ 1).restrictScalars k,
    .ofUnit (CommAlgCat.ofHom α) (Units.map PowerSeries.C.toMonoidHom u),
    MvPolynomial.algHom_ext fun a => ?_, ?_, rfl, ?_⟩
  · rw [AlgHom.comp_apply, hα, map_mul]
    exact (congrArg₂ _ ((AddMonoidAlgebra.lift_single _ _ _).trans (one_smul _ _))
      ((AddMonoidAlgebra.lift A A ℤ 1).commutes _)).trans (one_mul _)
  · simp only [CellDatum.orbitCharacter, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← LaurentSeries.coeff_mapCoeffAlgHom, D.mapCoeff_orbitParameter,
      ← IsScalarTower.coe_toAlgHom' k, ← LaurentSeries.coeff_mapCoeffAlgHom,
      D.mapCoeff_orbitParameter, HahnSeries.coeff_sum, HahnSeries.coeff_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · have hi := b.height_one_of_mem_support i.2
      rw [show ((j : ℕ) : ℤ) - b.height i = -b.height i by lia, HahnSeries.coeff_single_same,
        HahnSeries.coeff_single_same, hα]
      exact congrArg (T · * _) (by dsimp only; lia)
    · simp
  · have key (s : ℕ → Prop) [DecidablePred s] (i : {i // b.IsPos i}) :
        (DiscChange.ofUnit (CommAlgCat.ofHom α) (Units.map PowerSeries.C.toMonoidHom u)).laurent
          (D.orbitParameter b b.height 0 k s i) = mapCoeffAlgHom (IsScalarTower.toAlgHom k A _)
            (D.orbitParameter b b.height 0 k s i) := by
      rw [D.mapCoeff_orbitParameter, CellDatum.orbitParameter, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      split_ifs
      · have h : α (MvPolynomial.X ⟨i, j⟩) * (u ^ ((j : ℕ) - b.height i)).val =
            algebraMap A _ (MvPolynomial.X ⟨i, j⟩) := by
          rw [hα, hu, mul_right_comm, ← T_add, sub_add_sub_cancel, sub_self, T_zero, one_mul]
        exact (DiscChange.laurent_ofUnit_single (CommAlgCat.ofHom α) u _ _).trans
          (congrArg (HahnSeries.single _) h)
      · exact map_zero _
    rw [D.map_orbitLoop, CellDatum.orbitLoop, map_mul, DiscChange.loops, D.map_rootProduct,
      D.map_rootProduct]
    exact congrArg₂ _ (congrArg _ (funext (key _))) (congrArg _ (funext (key _)))

end SatakeTheory.MainEquivalence
