/-
Data up to regularity of every class which does not vanish on the test classes.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.Closed
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.Ends
import Canon.Lemmas.SeibergWitten.TorsionSide.MonopoleValuation

/-!
# Data of a class

On a connected piece with a positive frame a real class which is non-zero on the classes of each
end torus, and somewhere, is that of data up to regularity, with ends and without.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_preData`: the data.
-/

open scoped Manifold ContDiff
open Set Module Manifold AlgebraicTopology SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

variable (P : TorusManifold)

/-- **Data up to regularity** of a class which does not vanish on the test classes. -/
theorem exists_preData [ConnectedSpace P.carrier] {e : Fin 3 → P.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = P.orientation.toFun x)
    {n : ℕ} (b : Basis (Fin n) ℤ P.H) {x : Fin n → ℝ}
    (hx : ∀ i, ∃ g ∈ testClasses P i, b.constr ℤ x g ≠ 0) :
    ∃ d : P.PreData b, d.periods = x := by
  by_cases hP : P.numEnds = 0
  · refine P.exists_preData_of_numEnds_eq_zero hP he ho b fun h0 => ?_
    obtain ⟨g, -, hg⟩ := hx none
    refine hg ?_
    rw [h0, Basis.constr_apply_fintype]
    simp
  · refine P.exists_preData_of_numEnds_ne_zero hP he ho b x fun i => ?_
    obtain ⟨g, ⟨c, rfl⟩, hg⟩ := hx (some i)
    exact ⟨c, hg⟩

end SeibergWitten.TorsionSide.TorusManifold

end
