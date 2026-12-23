import Canon.Lemmas.ClassicalLanglands.DifferentialFrame.WeightedCoordinates
import Canon.Lemmas.ClassicalLanglands.Koszul.Coordinates
import Canon.Lemmas.ClassicalLanglands.LocalFrame.Frame
import Canon.Lemmas.DerivedGeometry.Covectors.Vertical
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart
import Mathlib.Algebra.Category.ModuleCat.Algebra
import Mathlib.Algebra.Category.ModuleCat.Biproducts

/-!
# Vertical fields of a chart around an affine space

A smooth chart of a prestack around an affine space has operators whose Koszul complex restricts a
module over the differential operators to the affine space and twists it by a linear form in the
coordinates of weight one. A dual frame consists of vertical fields that move this linear form at
the origin by some of the coordinates.

## Main definitions

* `DerivedGeometry.ClassicalPrestack.SliceChart.IsDualFrame`
* `DerivedGeometry.ClassicalPrestack.SliceChart.weightedCoordinates`
* `DerivedGeometry.ClassicalPrestack.SliceChart.sliceKoszul`
-/

noncomputable section

universe u

open CategoryTheory TensorProduct MvPolynomial LanglandsStatement
open scoped ModuleCat

namespace DerivedGeometry.ClassicalPrestack.SliceChart

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ} (S : SliceChart Y a n)
  (c : Fin n → k)

/-- Vertical fields of a chart around an affine space that are dual to some of its coordinates: they
are homogeneous, vanish at the origin, and move the linear form `c` there by the coordinates. -/
structure IsDualFrame (I : Finset (Fin n))
    (v : Fin n → Derivation k (Y.p.obj S.point) (Y.p.obj S.point)) : Prop where
  isVertical : ∀ i ∈ I, IsVertical (w := S.point) (v i)
  mem_functionWeight : ∀ i ∈ I, ∀ l, v i (S.coordinates.coord l) ∈
    S.scaling.functionWeight (S.scale * (S.weight i + S.weight l - 1))
  mem_span : ∀ i ∈ I, ∀ l, v i (S.coordinates.coord l) ∈ Ideal.span (Set.range S.coordinates.coord)
  sub_mem_span : ∀ i ∈ I, ∀ j ∈ I, S.weight j = S.weight i →
    S.coordinates.deriv j (∑ l, c l • v i (S.coordinates.coord l)) - (if i = j then 1 else 0) ∈
      Ideal.span (Set.range S.coordinates.coord)

variable [CharZero k] {c} (hc : ∀ i, S.weight i ≠ 1 → c i = 0)

/-- The coordinates of the chart with their weights and a linear form in those of weight one. -/
def weightedCoordinates : S.coordinates.differentialFrame.WeightedCoordinates k where
  coord := S.coordinates.coord
  weight := S.weight
  value := c
  coeff_algebraMap := (mulOperator (k := k) (A := Y.p.obj S.point)).commutes
  der_coord i j := S.coordinates.deriv_coord i j
  value_eq_zero := hc
  exists_sub_mem f := by
    obtain ⟨p, hp⟩ := S.bijective_aeval.2 ((Y.p.map S.slice).hom f)
    refine ⟨aeval (fun i : {i // 0 < S.weight i} ↦ S.coordinates.coord i) p, ?_, ?_⟩
    · refine Algebra.adjoin_mono ?_ ((Algebra.adjoin_range_eq_range_aeval k _).ge ⟨p, rfl⟩)
      rintro _ ⟨i, rfl⟩
      exact ⟨i, i.2, rfl⟩
    · rw [← S.ker_slice, RingHom.mem_ker]
      refine (map_sub (Y.p.map S.slice).hom _ _).trans (sub_eq_zero.2 (hp.symm.trans ?_))
      exact (DFunLike.congr_fun (comp_aeval (fun i : {i // 0 < S.weight i} ↦ S.coordinates.coord i)
        (Y.p.map S.slice).hom) p).symm

/-- The restriction of a module over the operators to the affine space, twisted by the linear form,
as a Koszul complex. -/
abbrev sliceKoszul (M : ModuleCat.{u} (differentialOperators k (Y.p.obj S.point))) :
    CochainComplex (ModuleCat.{u} k) ℤ :=
  CochainComplex.koszulComplex n
    (fun l => ModuleCat.ofHom (Algebra.lsmul k k M ((S.weightedCoordinates hc).operator l)))
    fun i j => ModuleCat.hom_ext
      (((S.weightedCoordinates hc).commute_operator j i).map (Algebra.lsmul k k M))

end DerivedGeometry.ClassicalPrestack.SliceChart

end
