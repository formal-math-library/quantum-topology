/-
Arcs moved inside a region of the disc relative to the rim.
-/
import Canon.Lemmas.SkeinStructure.Guts.ChordSections

/-!
# Arcs moved inside

Let a closed set of the disc be the closure of its interior and be bounded by disjoint proper
arcs.  Disjoint proper arcs whose two ends lie inside it and in one component of it are moved
inside it by a homeomorphism that fixes the rim: straighten first the frontier and then the arcs,
the components being convex in these coordinates.

## Main results

* `SkeinStructure.Guts.exists_homeomorph_arcs_subset_interior`.
-/

open Set Metric Topology
open scoped unitInterval

noncomputable section

namespace SkeinStructure.Guts

/-- A homeomorphism that fixes the rim carries only the rim to the rim. -/
theorem norm_apply_eq_one_iff {Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1}
    (hΦ : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) (z : closedBall (0 : ℂ) 1) :
    ‖(Φ z : ℂ)‖ = 1 ↔ ‖(z : ℂ)‖ = 1 := by
  refine ⟨fun h => ?_, fun h => by rw [hΦ z h]; exact h⟩
  rwa [Φ.injective (hΦ _ h)] at h

/-- **Arcs with ends inside one component are moved inside, fixing the rim.** -/
theorem exists_homeomorph_arcs_subset_interior {n l : ℕ}
    (α : Fin n → C(I, closedBall (0 : ℂ) 1)) (hα : ∀ j, IsEmbedding (α j))
    (hαr : ∀ j s, ‖(α j s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1)
    (hαd : Pairwise fun i j => Disjoint (range (α i)) (range (α j)))
    (β : Fin l → C(I, closedBall (0 : ℂ) 1)) (hβ : ∀ j, IsEmbedding (β j))
    (hβr : ∀ j s, ‖(β j s : ℂ)‖ = 1 ↔ s = 0 ∨ s = 1)
    (hβd : Pairwise fun i j => Disjoint (range (β i)) (range (β j)))
    {T : Set (closedBall (0 : ℂ) 1)} (hT : IsClosed T) (hcl : T ⊆ closure (interior T))
    (hfr : frontier T = ⋃ j, range (α j)) (hend : ∀ j, β j 0 ∈ interior T ∧ β j 1 ∈ interior T)
    (hcomp : ∀ j, β j 1 ∈ connectedComponentIn T (β j 0)) :
    ∃ Φ : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
      (∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ = 1 → Φ z = z) ∧
        ∀ j s, Φ (β j s) ∈ interior T := by
  obtain ⟨Ψ, hΨ, hΨα⟩ := exists_homeomorph_chords α hα hαr hαd
  have hβ0 : ∀ j s, s = 0 ∨ s = 1 → Ψ (β j s) = β j s := fun j s hs => hΨ _ ((hβr j s).2 hs)
  let β' : Fin l → C(I, closedBall (0 : ℂ) 1) := fun j => (Ψ : C(_, _)).comp (β j)
  obtain ⟨Ω, hΩ, hΩβ⟩ := exists_homeomorph_chords β'
    (fun j => Ψ.isEmbedding.comp (hβ j))
    (fun j s => (norm_apply_eq_one_iff hΨ _).trans (hβr j s)) (fun i j hij => by
      simp only [β', ContinuousMap.coe_comp, ContinuousMap.coe_coe, range_comp]
      exact disjoint_image_of_injective Ψ.injective (hβd hij))
  refine ⟨(Ψ.trans Ω).trans Ψ.symm, fun z hz => ?_, fun j s => ?_⟩
  · simp only [Homeomorph.trans_apply]
    rw [hΨ z hz, hΩ z hz]
    exact Ψ.symm_apply_eq.2 (hΨ z hz).symm
  -- the chords of the frontier
  let p : Fin n → ℂ := fun j => α j 0
  let q : Fin n → ℂ := fun j => α j 1
  have hp : ∀ j, ‖p j‖ = 1 ∧ ‖q j‖ = 1 ∧ p j ≠ q j := fun j =>
    ⟨(hαr j 0).2 (Or.inl rfl), (hαr j 1).2 (Or.inr rfl), fun h =>
      zero_ne_one (α := I) ((hα j).injective (Subtype.ext h))⟩
  have hd : Pairwise fun i j => Disjoint (segment ℝ (p i) (q i)) (segment ℝ (p j) (q j)) := by
    intro i j hij
    rw [← setOf_chordMap_eq_zero (hp i).1 (hp i).2.1 (hp i).2.2,
      ← setOf_chordMap_eq_zero (hp j).1 (hp j).2.1 (hp j).2.2]
    refine disjoint_left.2 fun z hz hz' =>
      disjoint_left.1 (disjoint_image_of_injective Ψ.injective (hαd hij))
        ((hΨα i).symm.subset (show chordMap (α i 0) (α i 1) (⟨z, hz.1⟩ : closedBall (0 : ℂ) 1) = 0
          from hz.2))
        ((hΨα j).symm.subset (show chordMap (α j 0) (α j 1) (⟨z, hz.1⟩ : closedBall (0 : ℂ) 1) = 0
          from hz'.2))
  have hfr' : frontier (Ψ '' T) =
      {z : closedBall (0 : ℂ) 1 | ∃ j, chordMap (p j) (q j) (z : ℂ) = 0} := by
    rw [← Ψ.image_frontier, hfr, image_iUnion]
    simp only [hΨα, ofPred_exists, p, q]
  have hcl' : Ψ '' T ⊆ closure (interior (Ψ '' T)) := by
    rw [← Ψ.image_interior, ← Ψ.image_closure]
    exact image_mono hcl
  have hint : ∀ z, Ψ z ∈ interior (Ψ '' T) ↔ z ∈ interior T := fun z => by
    rw [← Ψ.image_interior, Ψ.injective.mem_set_image]
  have hx : β j 0 ∈ Ψ '' T :=
    ⟨_, interior_subset (hend j).1, hβ0 j 0 (Or.inl rfl)⟩
  have hy : β j 1 ∈ connectedComponentIn (Ψ '' T) (β j 0) := by
    refine (isPreconnected_connectedComponentIn.image Ψ
      Ψ.continuous.continuousOn).subset_connectedComponentIn ?_
      (image_mono (connectedComponentIn_subset _ _)) ⟨_, hcomp j, hβ0 j 1 (Or.inr rfl)⟩
    exact ⟨_, mem_connectedComponentIn (interior_subset (hend j).1), hβ0 j 0 (Or.inl rfl)⟩
  have hoff : ∀ s, s = 0 ∨ s = 1 → β j s ∉ frontier (Ψ '' T) := fun s hs h => by
    refine h.2 ?_
    rw [← hβ0 j s hs, hint]
    rcases hs with rfl | rfl
    exacts [(hend j).1, (hend j).2]
  -- the straight arc
  have hw : chordMap (β' j 0) (β' j 1) (Ω (Ψ (β j s))) = 0 :=
    (hΩβ j).subset ⟨Ψ (β j s), ⟨s, rfl⟩, rfl⟩
  have he : ∀ t, t = 0 ∨ t = 1 → (β' j t : ℂ) = β j t := fun t ht =>
    congrArg Subtype.val (hβ0 j t ht)
  rw [he 0 (Or.inl rfl), he 1 (Or.inr rfl)] at hw
  have hseg : (Ω (Ψ (β j s)) : ℂ) ∈ segment ℝ (β j 0 : ℂ) (β j 1) :=
    (setOf_chordMap_eq_zero ((hβr j 0).2 (Or.inl rfl)) ((hβr j 1).2 (Or.inr rfl))
      fun h => zero_ne_one (α := I) ((hβ j).injective (Subtype.ext h))).subset
      ⟨(Ω _).2, hw⟩
  have := (segment_subset_of_mem_component hp hd (Ψ.isClosedMap T hT) hcl' hfr' hx hy hseg).2
    (hoff 0 (Or.inl rfl)) (hoff 1 (Or.inr rfl))
  rw [← hint]
  simpa using this

end SkeinStructure.Guts

end
