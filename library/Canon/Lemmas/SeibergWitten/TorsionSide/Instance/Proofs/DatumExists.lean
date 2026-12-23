/-
Data on connected pieces.
-/
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.DatumExists.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Proofs.PositiveFrame
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.RegularForm

/-!
# Data on connected pieces

A connected piece has a positive frame, so every class which does not vanish on the test classes
is that of data up to regularity; a small exact perturbation away from the ends makes them
regular.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.exists_preData_of_connectedSpace`: data up to
  regularity.
* `SeibergWitten.TorsionSide.TorusManifold.exists_data_of_connectedSpace`: regular data.
* `SeibergWitten.TorsionSide.TorusManifold.exists_data_intClass`: data of an admissible class.
-/

open scoped Manifold ContDiff
open Set Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusManifold

/-- **Data up to regularity on connected pieces.** -/
theorem exists_preData_of_connectedSpace (P : TorusManifold) [ConnectedSpace P.carrier] {n : ℕ}
    (b : Basis (Fin n) ℤ P.H) {x : Fin n → ℝ}
    (hx : ∀ i, ∃ g ∈ testClasses P i, b.constr ℤ x g ≠ 0) :
    ∃ d : P.PreData b, d.periods = x := by
  obtain ⟨e, he, ho⟩ := P.exists_positiveFrame
  exact P.exists_preData he ho b hx

/-- **Regular data on connected pieces.** -/
theorem exists_data_of_connectedSpace (P : TorusManifold) [ConnectedSpace P.carrier] {n : ℕ}
    (b : Basis (Fin n) ℤ P.H) {x : Fin n → ℝ}
    (hx : ∀ i, ∃ g ∈ testClasses P i, b.constr ℤ x g ≠ 0) :
    ∃ d : P.Data b, d.periods = x := by
  obtain ⟨d, rfl⟩ := P.exists_preData_of_connectedSpace b hx
  obtain ⟨d', hd', -⟩ := d.exists_data
  exact ⟨d', hd'⟩

/-- **Data of an admissible integral class.** -/
theorem exists_data_intClass (P : TorusManifold) [ConnectedSpace P.carrier] {n : ℕ}
    (b : Basis (Fin n) ℤ P.H) {α : P.H →+ ℤ} (hα : P.IsAdmissible α) :
    ∃ d : P.Data b, d.periods = intClass b α :=
  P.exists_data_of_connectedSpace b fun i => by
    match i with
    | none =>
      obtain ⟨g, hg⟩ := DFunLike.ne_iff.1 hα.1
      exact ⟨g, Set.mem_univ _, by rw [constr_intClass]; exact_mod_cast hg⟩
    | some i =>
      obtain ⟨c, hc⟩ := hα.2 i
      exact ⟨_, ⟨c, rfl⟩, by rw [constr_intClass]; exact_mod_cast hc⟩

end SeibergWitten.TorsionSide.TorusManifold

end
