import Canon.Other.Proofs.FiniteType.ChordSpace

/-!
# Weight systems

Functions on chord diagrams that satisfy the four-term relations (framed weight systems), and
those that satisfy the one-term relations as well, with their duality to the spaces of diagrams.
-/

noncomputable section

namespace Canon.FiniteType

variable (R : Type*) [CommRing R] (X : Skeleton) (n : ℕ)

theorem satisfiesFourTerm_zero : SatisfiesFourTerm (0 : ChordDiagram X n → R) := fun T => by simp

variable {R X n}

theorem SatisfiesFourTerm.add {f g : ChordDiagram X n → R} (hf : SatisfiesFourTerm f)
    (hg : SatisfiesFourTerm g) : SatisfiesFourTerm (f + g) := fun T => by
  simp only [Pi.add_apply, add_sub_add_comm, Finset.sum_add_distrib, hf T, hg T, add_zero]

theorem SatisfiesFourTerm.smul {f : ChordDiagram X n → R} (r : R) (hf : SatisfiesFourTerm f) :
    SatisfiesFourTerm (r • f) := fun T => by
  simp only [Pi.smul_apply, ← smul_sub, ← Finset.smul_sum, hf T, smul_zero]

variable (R X n)

/-- The framed weight systems of order `n` with values in `R`: functions on the chord diagrams
that satisfy the four-term relations.


-/
def framedWeightSystems : Submodule R (ChordDiagram X n → R) where
  carrier := {f | SatisfiesFourTerm f}
  zero_mem' := satisfiesFourTerm_zero R X n
  add_mem' := SatisfiesFourTerm.add
  smul_mem' r _ hf := SatisfiesFourTerm.smul r hf

/-- The unframed weight systems of order `n` with values in `R`: the framed ones that also
satisfy the one-term relations.


-/
def weightSystems : Submodule R (ChordDiagram X n → R) where
  carrier := {f | SatisfiesFourTerm f ∧ SatisfiesOneTerm f}
  zero_mem' := ⟨satisfiesFourTerm_zero R X n, fun _ _ => rfl⟩
  add_mem' hf hg := ⟨hf.1.add hg.1, fun D hD => by simp [hf.2 D hD, hg.2 D hD]⟩
  smul_mem' r _ hf := ⟨hf.1.smul r, fun D hD => by simp [hf.2 D hD]⟩

variable {R X n}

theorem mem_framedWeightSystems {f : ChordDiagram X n → R} :
    f ∈ framedWeightSystems R X n ↔ SatisfiesFourTerm f := Iff.rfl

theorem mem_weightSystems {f : ChordDiagram X n → R} :
    f ∈ weightSystems R X n ↔ SatisfiesFourTerm f ∧ SatisfiesOneTerm f := Iff.rfl

theorem weightSystems_le : weightSystems R X n ≤ framedWeightSystems R X n := fun _ h => h.1

/-- Framed weight systems are the linear functionals on framed chord diagrams.

-/
def framedWeightSystemEquiv :
    framedWeightSystems R X n ≃ₗ[R] (FramedChordSpace R X n →ₗ[R] R) where
  toFun f := FramedChordSpace.lift f.1 (mem_framedWeightSystems.1 f.2)
  map_add' f g := FramedChordSpace.linearMap_ext fun D => by simp
  map_smul' r f := FramedChordSpace.linearMap_ext fun D => by simp
  invFun φ := ⟨fun D => φ (FramedChordSpace.ofDiagram R D), fun T => by
    simpa only [map_sum, map_sub, map_zero] using
      congrArg φ (FramedChordSpace.satisfiesFourTerm_ofDiagram R T)⟩
  left_inv f := Subtype.ext (funext fun D => by simp)
  right_inv φ := FramedChordSpace.linearMap_ext fun D => by simp

/-- Unframed weight systems are the linear functionals on unframed chord diagrams.

-/
def weightSystemEquiv :
    weightSystems R X n ≃ₗ[R] (ChordSpace R X n →ₗ[R] R) where
  toFun f := ChordSpace.lift f.1 (mem_weightSystems.1 f.2).1 (mem_weightSystems.1 f.2).2
  map_add' f g := ChordSpace.linearMap_ext fun D => by simp
  map_smul' r f := ChordSpace.linearMap_ext fun D => by simp
  invFun φ := ⟨fun D => φ (ChordSpace.ofDiagram R D),
    fun T => by
      simpa only [map_sum, map_sub, map_zero] using
        congrArg φ (ChordSpace.satisfiesFourTerm_ofDiagram R T),
    fun D hD => by simp [ChordSpace.satisfiesOneTerm_ofDiagram R D hD]⟩
  left_inv f := Subtype.ext (funext fun D => by simp)
  right_inv φ := ChordSpace.linearMap_ext fun D => by simp

end Canon.FiniteType
