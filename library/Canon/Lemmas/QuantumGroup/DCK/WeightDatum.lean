/-
The lattice data of the weight lattice are determined by the simple roots and the invariant form.
-/
import Canon.QuantumGroup.DeConciniKacSpecialization.WeightLattice

/-!
# The lattice data of the weight lattice

* `QuantumGroup.CartanDatum.eq_realWeightDatum_iff`: the lattice data of the weight lattice `P` are
  the only ones with the simple roots as distinguished elements and with the values `(λ, α_i)` of
  the invariant form as pairings.
-/

noncomputable section

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] [DecidableEq I] (C : CartanDatum I)

/-- **The lattice data of the weight lattice** are the only ones on it whose distinguished elements
are the simple roots `α_i` and which pair a weight `λ` with `α_i` to `(λ, α_i)`. -/
theorem eq_realWeightDatum_iff (hC : C.IsFiniteType) (R : LatticeDatum C C.realWeightLattice) :
    R = C.realWeightDatum hC ↔ (∀ i, (R.root i : I → ℝ) = Pi.single i 1) ∧
      ∀ i (x : C.realWeightLattice), (R.pairing i x : ℝ) = C.realForm x (Pi.single i 1) := by
  have hP (i) (x : C.realWeightLattice) :
      ((C.realWeightDatum hC).pairing i x : ℝ) = C.realForm x (Pi.single i 1) := by
    obtain ⟨n, hn⟩ := C.exists_realForm_single_eq hC x i
    have h : (C.realWeightDatum hC).pairing i x = ⌊C.realForm x (Pi.single i 1)⌋ := rfl
    rw [h, hn, Int.floor_intCast]
  refine ⟨?_, fun ⟨h₁, h₂⟩ => Subtype.ext (Prod.ext (funext fun i => Subtype.ext (h₁ i))
    (funext fun i => AddMonoidHom.ext fun x => ?_))⟩
  · rintro rfl
    exact ⟨fun _ => rfl, hP⟩
  · exact_mod_cast (h₂ i x).trans (hP i x).symm

end QuantumGroup.CartanDatum

end
