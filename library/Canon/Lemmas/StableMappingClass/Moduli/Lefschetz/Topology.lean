/-
The topology of the space of stable curves is given by Lefschetz fibrations.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Continuous
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Openness

/-!
# The topology of the Deligne–Mumford space and Lefschetz fibrations

The Deligne–Mumford space classifies the Lefschetz fibrations whose fibres are stable curves.  Its
topology is the finest for which the classifying maps of all of them are continuous.

## Main results

* `StableMappingClass.Moduli.isOpen_iff_forall_isLefschetzFamily`
* `StableMappingClass.Moduli.isOpen_iff_forall_lefschetzFibration`: the same with the definition of
  a Lefschetz fibration written out.
-/

open Set Metric Function Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {g n : ℕ}

/-- A set of classes of stable curves is open exactly when its preimages under the classifying maps
of all Lefschetz families are open. -/
theorem isOpen_iff_forall_isLefschetzFamily {S : Set (StableNodalCurve.Moduli g n)} :
    IsOpen S ↔ ∀ (d : ℕ) (C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n),
      StableNodalCurve.IsLefschetzFamily d C →
        IsOpen {b | StableNodalCurve.Moduli.mk (C b) ∈ S} := by
  refine ⟨fun hS d C hC => hS.preimage (continuous_mk_of_isLefschetzFamily hC), fun h => ?_⟩
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨C, rfl⟩ := Quot.exists_rep x
  obtain ⟨d, D, hD, h0, hU⟩ := exists_isLefschetzFamily_image_mem_nhds C
  refine Filter.mem_of_superset (hU _ ((h d D hD).mem_nhds ?_)) (image_subset_iff.2 fun b hb => hb)
  exact (show StableNodalCurve.Moduli.mk (D _) ∈ S from h0 ▸ hx)

/-- **The Deligne–Mumford space has the topology in which it classifies Lefschetz fibrations.**
Let `E` be a complex manifold with a proper holomorphic map `π` to the unit ball of `ℂ^d` that is a
submersion except at some points, near which it is `(x, y) ↦ t = xy` for a local coordinate `t` on
the base, and let `σ j` be `n` holomorphic sections, so that the fibre at `b` is the stable curve
`C b` with its marked points, normalised by `i b`.  A set `S` of classes of stable curves is open
exactly when, for all such fibrations, the points `b` with the class of `C b` in `S` form an open
set. -/
theorem isOpen_iff_forall_lefschetzFibration (S : Set (StableNodalCurve.Moduli g n)) :
    IsOpen[StableNodalCurve.Moduli.topologicalSpace] S ↔ ∀ (d : ℕ) (E : Type) [TopologicalSpace E]
      [T2Space E] [ChartedSpace (Fin (d + 1) → ℂ) E] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E]
      (π : E → Fin d → ℂ) (σ : Fin n → (Fin d → ℂ) → E)
      (C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n) (i : ∀ b, (C b).carrier → E),
      range π ⊆ ball 0 1 → MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π →
      (∀ K, IsCompact K → K ⊆ ball 0 1 → IsCompact (π ⁻¹' K)) →
      (∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x) ∨
        ∃ e ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin (d + 1) → ℂ) ω E,
          ∃ c ∈ IsManifold.maximalAtlas 𝓘(ℂ, Fin d → ℂ) ω (Fin d → ℂ), ∃ k, x ∈ e.source ∧
            MapsTo π e.source c.source ∧ ∀ y ∈ e.source, ∀ j, c (π y) j =
              if j = k then e y k.castSucc * e y (Fin.last d) else e y j.castSucc) →
      (∀ j, MDifferentiableOn 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (σ j) (ball 0 1) ∧
        ∀ b ∈ ball 0 1, π (σ j b) = b) →
      (∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) ∧
        (∀ x, Injective (mfderiv 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b) x)) ∧
        (∀ x y, i b x = i b y ↔ (C b).toGlued x = (C b).toGlued y) ∧
        range (i b) = π ⁻¹' {(b : Fin d → ℂ)} ∧ ∀ j, i b ((C b).mark j) = σ j b) →
      IsOpen {b | StableNodalCurve.Moduli.mk (C b) ∈ S} := by
  refine isOpen_iff_forall_isLefschetzFamily.trans ⟨fun h d E _ _ _ _ π σ C i h1 h2 h3 h4 h5 h6 =>
    h d C ⟨E, _, ‹_›, ‹_›, ‹_›, π, σ, i, h1, h2, h4, h3, h5, h6⟩, ?_⟩
  rintro h d C ⟨E, _, _, _, _, π, σ, i, h1, h2, h4, h3, h5, h6⟩
  exact h d E π σ C i h1 h2 h3 h4 h5 h6

end StableMappingClass.Moduli
