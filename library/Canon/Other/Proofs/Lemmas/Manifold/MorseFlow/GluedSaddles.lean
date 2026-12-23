import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.CutSystems.Planar
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.GluedFlow

/-!
# Saddles and feet carried by embeddings of lower parts

An embedding of the lower part of a flow which carries the collar of a middle surface to that of
another carries the feet of the orbits from a saddle to those from its image, and numbers the new
saddles with the old ones.

## Main results

* `HeegaardFlow.MiddleSurface.comingFrom_eq_image`;
* `exists_saddleNumbering`.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

namespace HeegaardFlow.MiddleSurface

variable {M N : ClosedOrientedManifold 3} {H : HeegaardFlow M} {K : HeegaardFlow N}

/-- An embedding of the lower part which carries the orbits through the surface carries the feet
of the orbits from a point to those of the orbits from its image. -/
theorem comingFrom_eq_image (m : H.MiddleSurface) (n : K.MiddleSurface)
    {j : H.lowPart → N.carrier} (hj : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ j) (hji : Injective j)
    {f : m.surface.carrier → n.surface.carrier} (hf : Bijective f)
    (h : ∀ p t, n.collar (f p, t) = j (m.collarLow (p, t))) (a : H.lowPart) :
    n.comingFrom (j a) = f '' m.comingFrom a.1 := by
  have he : IsOpenEmbedding j :=
    IsLocalHomeomorph.isOpenEmbedding_of_injective hj.isLocalHomeomorph hji
  ext z
  obtain ⟨p, rfl⟩ := hf.2 z
  rw [hf.1.mem_set_image]
  show Tendsto (fun t => n.collar (f p, t)) atBot (𝓝 (j a)) ↔
    Tendsto (fun t => m.collar (p, t)) atBot (𝓝 a.1)
  simp only [h]
  exact he.toIsInducing.tendsto_nhds_iff.symm.trans tendsto_subtype_rng

end HeegaardFlow.MiddleSurface

/-- Saddles in the lower part which become saddles of another flow are numbered with them. -/
theorem exists_saddleNumbering {M N : ClosedOrientedManifold 3} {H : HeegaardFlow M} {g : ℕ}
    (σ : Fin g ≃ H.zeros 1) {j : H.lowPart → N.carrier} (hj : Injective j) {Z : Finset N.carrier}
    (hZ : ∀ x, x ∈ Z ↔ ∃ a : H.lowPart, a.1 ∈ H.zeros 1 ∧ j a = x) :
    ∃ e : Fin g ≃ Z, ∀ i, ∃ a : H.lowPart, a.1 = (σ i).1 ∧ j a = (e i).1 := by
  have hmem : ∀ i, (σ i).1 ∈ H.lowPart := fun i => H.mem_lowPart_of_mem_lowGraph
    (.inr ⟨_, (σ i).2, by simpa only [H.flow_zero_eq (σ i).2] using tendsto_const_nhds⟩)
  let f : Fin g → Z := fun i => ⟨j ⟨_, hmem i⟩, (hZ _).2 ⟨_, (σ i).2, rfl⟩⟩
  have hf : Bijective f := by
    refine ⟨fun i i' h => σ.injective (Subtype.ext ?_), fun x => ?_⟩
    · exact congrArg (fun a : H.lowPart => a.1) (hj (congrArg Subtype.val h))
    · obtain ⟨a, ha, hax⟩ := (hZ x.1).1 x.2
      refine ⟨σ.symm ⟨a.1, ha⟩, Subtype.ext ((congrArg j (Subtype.ext ?_)).trans hax)⟩
      simp
  exact ⟨Equiv.ofBijective f hf, fun i => ⟨⟨_, hmem i⟩, rfl, rfl⟩⟩

end Canon
