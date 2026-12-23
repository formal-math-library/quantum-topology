import Canon.Lemmas.ClassicalLanglands.LocalFrame.PolynomialCoordinates
import Canon.Lemmas.SatakeTheory.VacuumChart.SliceChart

/-!
# Coordinates of the affine space in a chart

The coordinates of positive weight of a chart around an affine space restrict to coordinates of the
affine space.

## Main results

* `DerivedGeometry.ClassicalPrestack.SliceChart.surjective_slice`
* `DerivedGeometry.ClassicalPrestack.SliceChart.exists_sliceCoordinates`
-/

noncomputable section

universe u

namespace DerivedGeometry.ClassicalPrestack.SliceChart

variable {k : Type u} [Field k] {Y : ClassicalPrestack k} {a : Y.obj} {n : ℕ} (S : SliceChart Y a n)

/-- The affine space is closed in the chart. -/
theorem surjective_slice : Function.Surjective (Y.p.map S.slice).hom := fun y => by
  obtain ⟨p, rfl⟩ := S.bijective_aeval.2 y
  exact ⟨_, DFunLike.congr_fun (MvPolynomial.comp_aeval (fun i : {i // 0 < S.weight i} =>
    S.coordinates.coord i) (Y.p.map S.slice).hom) p⟩

/-- **The coordinates of positive weight** restrict to coordinates of the affine space. -/
theorem exists_sliceCoordinates : ∃ (m : ℕ) (σ : Fin m ↪o Fin n)
    (e : MvPolynomial (Fin m) k ≃ₐ[k] Y.p.obj a), (∀ i, i ∈ Set.range σ ↔ 0 < S.weight i) ∧
      ∀ i, e (.X i) = (Y.p.map S.slice).hom (S.coordinates.coord (σ i)) := by
  let s : Finset (Fin n) := {i | 0 < S.weight i}
  have hs (i) : i ∈ s ↔ 0 < S.weight i := Finset.mem_filter_univ i
  let σ := s.orderEmbOfFin rfl
  let τ : Fin s.card ≃ {i // 0 < S.weight i} :=
    (s.orderIsoOfFin rfl).toEquiv.trans (Equiv.subtypeEquivRight hs)
  let e := (MvPolynomial.renameEquiv k τ).trans (AlgEquiv.ofBijective _ S.bijective_aeval)
  refine ⟨_, σ, e, fun i => ?_, fun i => ?_⟩
  · rw [← hs, Finset.range_orderEmbOfFin, Finset.mem_coe]
  · refine (congrArg (MvPolynomial.aeval fun i : {i // 0 < S.weight i} =>
      (Y.p.map S.slice).hom (S.coordinates.coord i)) (MvPolynomial.rename_X τ i)).trans ?_
    exact MvPolynomial.aeval_X _ _

end DerivedGeometry.ClassicalPrestack.SliceChart

end
