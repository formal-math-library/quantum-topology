import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.FamilyReduction
import Canon.MainEquivalence.CohomologyBound

/-!
# Cohomology of bundles and of their reductions

A torsor and a reduction of it to a subgroup have the same associated bundles.

## Main results

* `LanglandsSpectral.FamilyAlong.cohomologyLE_iff`: the bounds for the first cohomology.
* `LanglandsSpectral.FamilyAlong.sections_eq_bot_iff`: the sections.
-/

noncomputable section

universe u

open TensorProduct HopfAlgebra ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)

namespace LanglandsSpectral.FamilyAlong

attribute [local instance] AffineTorsor.rowsModule

variable {k H L R : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [CommRing L] [HopfAlgebra k L]
  [CommRing R] [Algebra k R] {C : TwoChartCurve k} {π : H →ₐc[k] L} {T : TwoChartTorsor H C R}
  {U : TwoChartTorsor L C R} (r : FamilyAlong π T U) {n : ℕ} {c : Fin n → Fin n → H}
  (hc : FDComod.IsComatrix (k := k) c) {m : ℤ}

include r hc

/-- Reductions have the same bounds for the first cohomology. -/
theorem cohomologyLE_iff {q : ℕ} :
    U.CohomologyLE (fun i j ↦ π (c i j)) m q ↔ T.CohomologyLE c m q := by
  have := T.P.isScalarTower_rows (c := c)
  have := U.P.isScalarTower_rows (c := fun i j ↦ π (c i j))
  let e := (LinearEquiv.ofBijective _ (r.hom.bijective_mapRows hc)).restrictScalars R
  have he : (LinearMap.range (T.cechBase c m)).map e.toLinearMap =
      LinearMap.range (U.cechBase (fun i j ↦ π (c i j)) m) := by
    have h (x) : e (T.cechBase c m x) = U.cechBase (fun i j ↦ π (c i j)) m (r.mapPair x) := by
      rw [T.cechBase_apply, U.cechBase_apply]
      exact (r.cech_mapPair m x).symm
    ext y
    constructor
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨_, (h x).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨x, rfl⟩ := (r.bijective_mapPair hc).2 x
      exact ⟨_, ⟨x, rfl⟩, h x⟩
  exact forall_congr' fun p ↦ by
    rw [((Submodule.Quotient.equiv _ _ e he).baseChange R p.asIdeal.ResidueField).rank_eq]

/-- Reductions have the same sections. -/
theorem sections_eq_bot_iff :
    U.sections (fun i j ↦ π (c i j)) m = ⊥ ↔ T.sections c m = ⊥ := by
  have h0 : r.mapPair (c := c) 0 = 0 := Prod.ext (map_zero _) (map_zero _)
  have h (x) : r.mapPair x ∈ U.sections (fun i j ↦ π (c i j)) m ↔ x ∈ T.sections c m := by
    rw [LinearMap.mem_ker, LinearMap.mem_ker, r.cech_mapPair,
      map_eq_zero_iff _ (r.hom.bijective_mapRows hc).1]
  rw [Submodule.eq_bot_iff, Submodule.eq_bot_iff, (r.bijective_mapPair hc).2.forall]
  exact forall_congr' fun x ↦ imp_congr (h x) ⟨fun h ↦ (r.bijective_mapPair hc).1 (h.trans h0.symm),
    fun h ↦ h ▸ h0⟩

end LanglandsSpectral.FamilyAlong

end
