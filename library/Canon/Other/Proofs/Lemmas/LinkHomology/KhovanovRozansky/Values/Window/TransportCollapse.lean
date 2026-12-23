import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Local.Widening
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.Values.Window.FlatTransport

/-!
# Collapses that transport chains to a large disc

Where the inside of a small disc widens to that of a large one, chains are transported from the
small disc to the large.

## Main results

* `InnerTangle.Widening.exists_isTransport`.
-/

noncomputable section

namespace Canon.LinkHomology.KhovanovRozansky.InnerTangle.Widening

variable {D D' : LinkDiagram} {b₁ b : ℕ} {U U' : VirtualTangleDiagram b₁}
  {T T' : VirtualTangleDiagram b} {ρ : Marking U} {ρ' : Marking U'} {μ : Marking T}
  {μ' : Marking T'} {L₁ L₀ : DiagramMatching D D'} {I₁ : InnerTangle L₁ ρ ρ'}
  {I : InnerTangle L₀ μ μ'}

/-- **Chains are transported along a widening.** -/
theorem exists_isTransport (H : Widening I₁ I) (n : ℕ) :
    ∃ a c, IsTransport (L := H.fine) (hσ := H.wider_le.1)
      (hslot := (H.wider.toReplacement H.circleMarks_pos H.circleMarks_pos').slot_eq)
      (harc := (H.wider.toReplacement H.circleMarks_pos H.circleMarks_pos').arc_eq)
      n H.smallTangle H.wideTangle H.keptTangle I a c := by
  obtain ⟨a, c, ha, hc, h, h', hcarry, hcarry'⟩ := H.exists_isCarriage n
  have hsurj := H.collapse.image_range_mark I H.keptTangle H.retract_mem H.retract_boundary
  have hsurj' := H.collapse.symm.image_range_mark I.symm H.keptTangle.symm H.retract_mem'
    H.retract_boundary'
  refine ⟨a, c, H.wider_le.2.1, H.wider_le.2.2, fun j => H.mark_mem _, fun j => H.mark_mem' _, h,
    h', fun x => ?_, fun x => ?_, fun m => ?_, fun m => ?_, hcarry, hcarry',
    fun {p q f φ} hf hD hpure hφ => ?_⟩
  · obtain ⟨m, hm⟩ := H.retract_mem x
    exact ⟨m, ha ▸ hm.symm⟩
  · obtain ⟨m, hm⟩ := H.retract_mem' x
    exact ⟨m, hc ▸ hm.symm⟩
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hsurj.symm.subset ⟨m, rfl⟩
    exact ⟨x, ha ▸ hx⟩
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := hsurj'.symm.subset ⟨m, rfl⟩
    exact ⟨x, hc ▸ hx⟩
  · obtain ⟨f₁, hf₁, hp₁, -, hind, hcar⟩ := H.down.exists_down_of_isPure H.wideTangle
      H.wideTangle_liesOver H.wideTangle_liesOver' hf hpure hD
    exact ⟨f₁, hf₁, hp₁, (hcar.component_eq H.keptTangle H.wideTangle H.wideTangle_liesOver
      H.wideTangle_liesOver' hf₁.1 hf.1 hp₁).symm, (hind φ).1 hφ⟩

end Canon.LinkHomology.KhovanovRozansky.InnerTangle.Widening

end
