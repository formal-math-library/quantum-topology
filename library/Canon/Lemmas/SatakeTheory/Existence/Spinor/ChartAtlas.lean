import Canon.Lemmas.SatakeTheory.Existence.Spinor.HalfFormAtlas

/-!
# The atlas of half forms of a family of charts

Charts of a square root of the canonical bundle that cover the curve are an atlas of half forms.
Finitely many charts cover it.

## Main definitions

* `SatakeTheory.HalfFormAtlas.ofCharts`: the atlas.

## Main results

* `SatakeTheory.HalfFormChart.exists_cover`: finitely many charts cover the curve.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsTheory

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **Finitely many charts** of a square root of the canonical bundle cover the curve. -/
theorem HalfFormChart.exists_cover (θ : CanonicalSquareRoot X.hom) :
    ∃ (n : ℕ) (E : Fin n → HalfFormChart θ), ∀ x, ∃ i, x ∈ (E i).domain := by
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  choose C hC using HalfFormChart.exists_mem θ
  obtain ⟨s, hs⟩ := CompactSpace.elim_nhds_subcover (fun x => ((C x).domain : Set X.left))
    fun x => (C x).domain.isOpen.mem_nhds (hC x)
  refine ⟨s.card, fun i => C (s.equivFin.symm i), fun x => ?_⟩
  obtain ⟨y, hy, hx⟩ := Set.mem_iUnion₂.1 (hs.ge (Set.mem_univ x))
  exact ⟨s.equivFin ⟨y, hy⟩, by simpa using hx⟩

variable [IsAlgClosed k]

/-- **The atlas of half forms** of charts of a square root of the canonical bundle that cover the
curve. -/
def HalfFormAtlas.ofCharts {θ : CanonicalSquareRoot X.hom} {ι : Type} (E : ι → HalfFormChart θ)
    (hE : ∀ x, ∃ i, x ∈ (E i).domain) : HalfFormAtlas X where
  Chart := ι
  mem i := (E i).Mem
  mem_of_hom f h := h.of_hom f
  exists_mem D _ hone p _ := HalfFormChart.exists_mem_of_isPrime hE hone p
  coordinate i D := (E i).discCoordinate D
  span_coordinate {i D} h hD hone := by
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (hone.symm ▸ Nat.one_pos)
    rw [HalfFormChart.discCoordinate_eq h hone hq]
    exact graphsFunctionsIdeal_eq_span_coordinate hD hone hq (E i).isAffineOpen (h q hq) h.le
      (E i).isCoordinate
  map_coordinate f h := HalfFormChart.map_discCoordinate h f
  density i D := (E i).discDensity D
  map_density f h := HalfFormChart.map_discDensity h f
  change i j D := (E i).discChange (E j) D
  map_change f hi hj := HalfFormChart.map_discChange hi hj f
  change_self h := mul_eq_left.1 (HalfFormChart.discChange_mul h h h)
  change_mul := HalfFormChart.discChange_mul
  density_eq := HalfFormChart.discDensity_eq

end SatakeTheory

end
