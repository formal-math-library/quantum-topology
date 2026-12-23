import Canon.AlgebraicTopology.StableHomotopy.ReflectionPositive
import Canon.Lemmas.SymmetryType.LowerConjugation

/-!
# The groups `H_{n+j}` as stabilisers of the auxiliary direction

Conjugation in `H_{n+j+4}` by an element over a matrix that moves the last `n + j` coordinates to
the first ones carries the image of `H_{n+j}` onto that of the stabiliser `lowerGroup (j + 1)` of
the auxiliary direction in the next stage. The elements can be chosen for all `j` together, over
the component of `1`, so that these isomorphisms commute with the stabilisations: two successive
ones differ by a commutator of central lifts of turns of coordinates that the image of `H_{n+j}`
fixes.

## Main statements

* `SymmetryType.Stabilization.ReflectionLift.exists_conjugators`: the compatible choice.
-/

open Matrix StiefelThom

noncomputable section

namespace SymmetryType.Stabilization.ReflectionLift

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

include L in
/-- The elements can be chosen compatibly in all stages. -/
theorem exists_conjugators : ∃ (h : ∀ j, T.group (j + 4)) (hh : ∀ j, T.MovesToFront j (h j)),
    (∀ j, Joined (T.ρ (j + 4) (h j)) 1) ∧
      ∀ j g, (hh (j + 1)).lowerConjugate (T.incl j g) =
        T.lowerIncl (j + 1) ((hh j).lowerConjugate g) := by
  choose next hnext hnextj hnextc using fun (j : ℕ)
    (p : {h : T.group (j + 4) // T.MovesToFront j h ∧ Joined (T.ρ (j + 4) h) 1}) =>
      L.exists_next p.2.1 p.2.2
  obtain ⟨h₀, hh₀, hj₀⟩ := L.exists_first
  let H : ∀ j, {h : T.group (j + 4) // T.MovesToFront j h ∧ Joined (T.ρ (j + 4) h) 1} := fun j =>
    j.rec ⟨h₀, hh₀, hj₀⟩ fun j p => ⟨next j p, hnext j p, hnextj j p⟩
  refine ⟨fun j => (H j).1, fun j => (H j).2.1, fun j => (H j).2.2, fun j g => ?_⟩
  exact Subtype.ext (T.extendedFst_injective (j + 1 + 1) (hnextc j (H j) g))

end SymmetryType.Stabilization.ReflectionLift
