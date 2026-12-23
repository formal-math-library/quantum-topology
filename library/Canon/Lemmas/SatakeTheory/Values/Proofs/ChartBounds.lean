import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.CrystalEquivalence
import Canon.Lemmas.SatakeTheory.Values.Proofs.ModuleCrystals

/-!
# The perverse bounds of a crystal on a smooth scheme are seen at its open charts

A crystal on a smooth scheme of dimension `d` whose values at the open charts have no homology above
degree `s - d` has values without homology above degree `s - e` at all smooth varieties of
dimension `e` that map quasi-finitely to the scheme.

## Main results

* `SatakeTheory.valueVanishes_of_chartsVanish`: the bound.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat AlgebraicGeometry DerivedGeometry
  DerivedGeometry.Prestack LanglandsStatement LanglandsTheory LanglandsTheory.CrystalPoint

noncomputable section

namespace SatakeTheory

/-- **Bounds at the open charts of a smooth scheme hold at all quasi-finite smooth charts.** -/
theorem valueVanishes_of_chartsVanish {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
    {X : Over (Spec (CommRingCat.of k))} {d : ℕ} [SmoothOfRelativeDimension d X.hom]
    {F : (QCoh (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌} {s : ℤ}
    (hF : ∀ n : ℤ, s - d < n → ChartsVanish F n) {e : ℕ}
    {y : (dgPoints (schemePrestack X).deRham : SSet.{u + 1}) _⦋0⦌}
    (hy : IsSmoothQuasiFiniteChart (schemePrestack X) e y) {n : ℤ} (hn : s - e < n) :
    ValueVanishes (schemePrestack X) F y n := by
  have := SmoothOfRelativeDimension.smooth d X.hom
  obtain ⟨z, -, hs, hd, hfin, hdim, hv⟩ := exists_point_of_chart hy
  refine hv F n (homologyVanishes_of_openCharts (U := ⊤) (fun _ _ => trivial)
    (fun c a hcs hcd hco _ ha m hm => hF m ?_ c hcs hco) hfin hdim hn)
  have h : (a : WithBot ℕ∞) = d := ha.symm.trans (ringKrullDim_eq_of_isOpenImmersion c)
  obtain rfl : a = d := by exact_mod_cast h
  exact hm

end SatakeTheory

end
