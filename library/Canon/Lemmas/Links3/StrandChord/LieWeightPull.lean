/-
The weight system of a Lie algebra on chord diagrams on strands commutes with cabling.
-/
import Canon.Lemmas.Links3.StrandChord.LieWeight
import Canon.Lemmas.StrandChord.LieWeight.Closure
import Canon.Lemmas.StrandChord.LieWeight.Pull

/-!
# The weight system of a Lie algebra on strands and cabling

* `Published3.strandLieWeight_eq_lieWeight`: the weight system is the weight of the invariant family
  of the basis.
* `Published3.strandLieWeight_pull`: it commutes with cabling the strands.
-/

namespace Published3

open StrandChord
open scoped TensorProduct

variable {K : Type*} [CommRing K] {L : Type*} [LieRing L] [LieAlgebra K L]
  {κ : Type*} [Fintype κ] [DecidableEq κ] {B : LinearMap.BilinForm K L} {hB : B.lieInvariant L}
  {b : Module.Basis κ K L} {hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0}
  {ι μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype μ] [DecidableEq μ]

/-- The weight system of a Lie algebra is the weight for the invariant family of the basis. -/
theorem strandLieWeight_eq_lieWeight {n : ℕ} (e : κ ≃ Fin n)
    (hx : Raw.IsInvariantFamily K fun a => UniversalEnvelopingAlgebra.ι K (b (e.symm a))) :
    strandLieWeight B hB b hb ι = ChordAlgebra.lieWeight K hx := by
  refine ChordAlgebra.algHom_ext K fun D => ?_
  rw [strandLieWeight_of, strandLieWeight.value_eq_stateSum, ChordAlgebra.lieWeight_of,
    Diagram.lieValue, Raw.stateSum, strandLieWeight.stateSum]
  refine Fintype.sum_equiv ((Equiv.refl D.chords).arrowCongr e) _ _ fun σ => ?_
  refine strandLieWeight.word_eq (P := Raw.points D.chords) (ρ := id) (n' := fun _ => 2 * D.degree)
    (fun p => rfl) (fun p _ q _ _ h => h) (fun p hp => (D.mem_points_iff p.1 p.2).1 hp)
    (fun p hp => D.snd_lt_two_mul_degree hp)
    (fun p hp => strandLieWeight.label_eq_of_notMem hp) (fun p hp => ?_) fun p hp => ?_
  · refine Raw.stateLabel_of_notMem _ _ _ ?_
    rintro ⟨q, rfl⟩
    exact hp (by simpa using Raw.setEnd_mem_points D.chords q)
  · obtain ⟨c, hc, hpc⟩ := Raw.mem_points.1 hp
    obtain ⟨q, hq⟩ : ∃ q : Bool, Raw.setEnd D.chords (⟨c, hc⟩, q) = p := by
      have h : s(Raw.setEnd D.chords (⟨c, hc⟩, false), Raw.setEnd D.chords (⟨c, hc⟩, true)) = c :=
        Raw.mk_setEnd D.chords ⟨c, hc⟩
      rw [← h, Sym2.mem_iff] at hpc
      rcases hpc with h | h
      exacts [⟨false, h.symm⟩, ⟨true, h.symm⟩]
    rw [strandLieWeight.label_eq D.isValid_chords hc hpc, id, ← hq,
      Raw.stateLabel_apply (Raw.setEnd_injective D.isValid_chords)]
    simp

/-- A basis that is orthonormal for an invariant form, numbered in some way, is an invariant family
in the universal enveloping algebra. -/
theorem isInvariantFamily_equivFin (hB : B.lieInvariant L)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0) :
    Raw.IsInvariantFamily K fun a =>
      UniversalEnvelopingAlgebra.ι K (b ((Fintype.equivFin κ).symm a)) := by
  simpa using Raw.isInvariantFamily_orthonormal B hB (b.reindex (Fintype.equivFin κ))
    (fun i j => by simp [hb]) (UniversalEnvelopingAlgebra.ι K)

/-- The weight system of a Lie algebra commutes with cabling the strands. -/
theorem strandLieWeight_pull (f : μ → Option ι) (X : ChordAlgebra K ι) :
    strandLieWeight B hB b hb μ (ChordAlgebra.pull K f X) =
      UniversalEnvelopingAlgebra.pull K L f (strandLieWeight B hB b hb ι X) := by
  have hx := isInvariantFamily_equivFin hB hb
  rw [strandLieWeight_eq_lieWeight _ hx, strandLieWeight_eq_lieWeight _ hx,
    ChordAlgebra.lieWeight_pull f hx X]

end Published3
