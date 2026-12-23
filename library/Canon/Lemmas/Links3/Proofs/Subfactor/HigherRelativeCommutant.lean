import Canon.Bridge.Proofs.Subfactor.Extremality
import Canon.Subfactor.RelativeCommutant

/-!
# The higher relative commutants of a Jones tower

The proofs form the higher relative commutant `P_m′ ∩ P_n` inside the algebra `P_n` of a Jones
tower, as the commutant of the image of `P_m`. It is the official relative commutant, both inside
`P_n` and inside the union of the tower, where the levels are subalgebras of one algebra.

## Main results

* `Published3.Links.higherRelativeCommutant_eq`
* `Published3.Links.map_higherRelativeCommutant`
-/

universe u

namespace Published3.Links

open Canon Canon.FiniteVonNeumannAlgebra

variable {M : Type u} [CStarAlgebra M] [FiniteVonNeumannAlgebra M] [IIOneFactor M]
  {N : Canon.Subfactor M}

/-- **Higher relative commutants.** The algebra `P_m′ ∩ P_n` of the proofs is the official relative
commutant of the image of `P_m` in `P_n`. -/
theorem higherRelativeCommutant_eq (T : N.JonesTower) {m n : ℕ} (h : m ≤ n) :
    T.higherRelativeCommutant h = _root_.Subfactor.relativeCommutant (T.inclLE h).range ⊤ :=
  (inf_top_eq _).symm

/-- In the union of the tower the algebra `P_m′ ∩ P_n` of the proofs is the official relative
commutant of one level in another. -/
theorem map_higherRelativeCommutant (T : N.JonesTower) {m n : ℕ} (h : m ≤ n) :
    (T.higherRelativeCommutant h).map (T.toUnion n) =
      _root_.Subfactor.relativeCommutant (T.toUnion m).range (T.toUnion n).range := by
  have key (X : T.obj n) := _root_.Subfactor.mem_higherRelativeCommutant_iff_toUnion T
    (U := fun j => (T.toUnion j).range) (fun _ _ => Iff.rfl) h X
  ext x
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact (key X).1 hX
  · intro hx
    obtain ⟨X, rfl⟩ := hx.2
    exact ⟨X, (key X).2 hx, rfl⟩

end Published3.Links
