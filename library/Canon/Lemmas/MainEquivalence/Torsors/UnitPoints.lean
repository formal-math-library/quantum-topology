import Canon.Lemmas.MainEquivalence.CasselmanShalika.CellLoops
import Canon.Lemmas.MainEquivalence.Irregular.OrbitPoint
import Canon.Lemmas.MainEquivalence.Torsors.GluingPoints

/-!
# The universal point of an orbit from functions off a point

The universal point of a Whittaker orbit is a word in root elements and the torus. So it comes from
a point with values in any algebra in which the uniformiser is a unit.

## Main results

* `HopfAlgebra.CellDatum.map_unitPoint`: these points are natural.
* `HopfAlgebra.CellDatum.map_unitPoint_laurent`: their Laurent series are the points of the orbit.
-/

universe u

open LaurentSeries (mapCoeffAlgHom unitT)
open scoped TensorProduct

namespace HopfAlgebra.CellDatum

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {ι : Type u}
  {Λ : Type u} [AddCommGroup Λ] (D : CellDatum k H ι Λ (Λ →+ ℤ)) (b : D.P.Base) {m : ι → ℤ}
  {κ : Λ →+ ℤ} {B : Type u} [CommRing B] [Algebra k B] {T : Type u} [CommRing T] [Algebra k T]
  {T' : Type u} [CommRing T'] [Algebra k T']

/-- **The universal points of an orbit with a unit in place of the uniformiser are natural.** -/
theorem map_unitPoint (φ : T →ₐ[k] T') (α : MvPolynomial (D.OrbitIndex b m κ) B →ₐ[k] T) (s : Tˣ) :
    pointsMap k H φ (D.unitPoint b α s) =
      D.unitPoint b (φ.comp α) (Units.map φ.toMonoidHom s) := by
  have h (p : ℕ → Prop) [DecidablePred p] (i : ι) : φ (D.unitParameter b α s p i) =
      D.unitParameter b (φ.comp α) (Units.map φ.toMonoidHom s) p i := by
    rw [unitParameter, unitParameter]
    split_ifs with hi
    · rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs
      · rw [map_mul, ← map_zpow]
        rfl
      · exact map_zero φ
    · exact map_zero φ
  simp only [unitPoint, map_mul, map_list_prod, List.map_map, Function.comp_def, D.map_x, h,
    D.map_tor]
  refine congrArg _ (congrArg D.tor (MonoidHom.ext fun z ↦ ?_))
  simp only [SatakeTheory.MainEquivalence.movePoint, one_mul]
  exact congrArg Units.val (map_zpow (Units.map φ.toMonoidHom) s (κ z.toAdd))

/-- Products with such points, with the factors of the tensor product exchanged. -/
theorem map_comm_mul_unitPoint {A : Type u} [CommRing A] [Algebra k A] {B₀ : Type u} [CommRing B₀]
    [Algebra k B₀] (g : Points k H (B₀ ⊗[k] A)) (θ : MvPolynomial (D.OrbitIndex b m κ) B₀ →ₐ[k] B)
    {τ : Aˣ} {α : B →ₐ[k] T} {s : Tˣ} {r : T →ₐ[k] A ⊗[k] B} (hα : ∀ a, r (α a) = 1 ⊗ₜ a)
    (hs : r s = τ.1 ⊗ₜ 1) :
    pointsMap k H (Algebra.TensorProduct.map (.id k A) (θ.comp (IsScalarTower.toAlgHom k B₀ _)))
        (pointsMap k H (Algebra.TensorProduct.comm k B₀ A).toAlgHom g) *
          pointsMap k H r (D.unitPoint b (α.comp θ) s) =
      pointsMap k H (Algebra.TensorProduct.comm k B A).toAlgHom (pointsMap k H
        (Algebra.TensorProduct.map (θ.comp (IsScalarTower.toAlgHom k B₀ _)) (.id k A)) g *
          D.unitPoint b (Algebra.TensorProduct.includeLeft.comp θ) (Units.map
            (Algebra.TensorProduct.includeRight : A →ₐ[k] B ⊗[k] A).toMonoidHom τ)) := by
  rw [map_mul, map_unitPoint, map_unitPoint, pointsMap_pointsMap, pointsMap_pointsMap]
  refine congrArg₂ (· * ·) (congrArg (pointsMap k H · g) (Algebra.TensorProduct.ext' fun _ _ ↦ rfl))
    (congrArg₂ (D.unitPoint b) (AlgHom.ext fun a ↦ (hα _).trans rfl) (Units.ext (hs.trans rfl)))

variable (hlpos : ∀ i, i ∈ D.lpos ↔ b.IsPos i) (hev : ∀ x l, D.P.toLinearMap x l = l x)

include hlpos hev

/-- **The Laurent series of the universal point of an orbit with a unit** that is the uniformiser
are the universal point. -/
theorem map_unitPoint_laurent {α : B →ₐ[k] T} {s : Tˣ} {l : T →ₐ[k] LaurentSeries B}
    (hα : ∀ a, l (α a) = HahnSeries.C a) (hs : l s = HahnSeries.single 1 1) {B₀ : Type u}
    [CommRing B₀] [Algebra k B₀] (θ : MvPolynomial (D.OrbitIndex b m κ) B₀ →ₐ[k] B) :
    pointsMap k H l (D.unitPoint b (α.comp θ) s) =
      pointsMap k H (mapCoeffAlgHom θ) (D.orbitPoint b m κ B₀) := by
  let A := MvPolynomial (D.OrbitIndex b m κ) B₀
  let ψ : LaurentSeries k →ₐ[k] LaurentSeries A := mapCoeffAlgHom (Algebra.ofId k A)
  let c : A →ₐ[k] LaurentSeries A :=
    (LaurentSeries.ofPowerSeriesAlgHom k A).comp (IsScalarTower.toAlgHom k A (PowerSeries A))
  have hc (a) : c a = HahnSeries.C a := HahnSeries.ofPowerSeries_C a
  let t : (LaurentSeries A)ˣ := Units.map ψ.toMonoidHom (unitT k)
  have ht : t.1 = HahnSeries.single 1 1 :=
    (mapCoeff_single _ _ _).trans (congrArg _ (map_one _))
  have h₁ := D.map_unitProduct b (α := c) (s := t) (l := AlgHom.id k _) hc ht hlpos
  have h : D.unitPoint b c t = D.orbitPoint b m κ B₀ := by
    refine congrArg₂ (· * ·)
      (h₁.symm.trans (Units.ext (WithConv.ext (AlgHom.ext fun _ ↦ rfl)))).symm ?_
    refine Eq.trans (congrArg D.tor (MonoidHom.ext fun z ↦ (one_mul _).trans ?_))
      (D.map_tor ψ (cocharacterPoint (D.P.toLinearMap.flip κ) (unitT k))).symm
    change (t ^ κ z.toAdd).val =
      (Units.map ψ.toMonoidHom (unitT k ^ D.P.toLinearMap z.toAdd κ)).val
    rw [hev, map_zpow]
  rw [← h, map_unitPoint, map_unitPoint]
  refine congrArg₂ (D.unitPoint b) (AlgHom.ext fun a ↦ ?_) (Units.ext ?_)
  · exact (hα _).trans ((congrArg (mapCoeffAlgHom θ) (hc a)).trans (mapCoeff_single θ 0 a)).symm
  · refine hs.trans ((congrArg (mapCoeffAlgHom θ) ht).trans ((mapCoeff_single θ 1 1).trans ?_)).symm
    rw [map_one]

end HopfAlgebra.CellDatum
