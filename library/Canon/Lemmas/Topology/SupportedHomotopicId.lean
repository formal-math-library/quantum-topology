/-
Homeomorphisms supported in a convex part of a chart.
-/
import Canon.Lemmas.Topology.ChartSupportedHomeomorph

/-!
# Homeomorphisms supported in a convex part of a chart

A homeomorphism which rests outside a compact convex set of the target of a chart is homotopic to
the identity, along the segments of the chart, and the homotopy rests there too.

* `OpenPartialHomeomorph.homotopicRel_id_of_supported`,
  `OpenPartialHomeomorph.homotopic_id_of_supported`.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace OpenPartialHomeomorph

variable {M E : Type*} [TopologicalSpace M] [T2Space M] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A homeomorphism of a space that rests outside the preimage of a compact convex set of the
target of a chart is homotopic to the identity relative to the complement of that preimage. -/
theorem homotopicRel_id_of_supported (ψ : OpenPartialHomeomorph M E) {C : Set E}
    (hC : IsCompact C) (hconv : Convex ℝ C) (hCt : C ⊆ ψ.target) (Φ : M ≃ₜ M)
    (hΦ : ∀ x ∉ ψ.symm '' C, Φ x = x) :
    (Φ : C(M, M)).HomotopicRel (ContinuousMap.id M) (ψ.symm '' C)ᶜ := by
  classical
  have hKs : ψ.symm '' C ⊆ ψ.source := image_subset_iff.2 fun p hp => ψ.map_target (hCt hp)
  have hkeep : ∀ p ∈ C, Φ (ψ.symm p) ∈ ψ.symm '' C := fun p hp => by
    by_contra h
    exact h (by rw [Φ.injective (hΦ _ h)]; exact ⟨p, hp, rfl⟩)
  have hsrc : ∀ p ∈ ψ.target, Φ (ψ.symm p) ∈ ψ.source := fun p hp => by
    by_cases h : p ∈ C
    · exact hKs (hkeep p h)
    · rw [hΦ _ fun ⟨q, hq, e⟩ => h (ψ.symm.injOn (hCt hq) hp e ▸ hq)]
      exact ψ.map_target hp
  -- the displacement in the chart
  let d : E → E := fun p => if p ∈ ψ.target then ψ (Φ (ψ.symm p)) - p else 0
  have hd0 : ∀ p ∉ C, d p = 0 := fun p hp => by
    by_cases ht : p ∈ ψ.target
    · simp [d, ht, hΦ _ fun ⟨q, hq, e⟩ => hp (ψ.symm.injOn (hCt hq) ht e ▸ hq), ψ.right_inv ht]
    · simp [d, ht]
  have hdin : ∀ p ∈ C, p + d p ∈ C := fun p hp => by
    obtain ⟨q, hq, e⟩ := hkeep p hp
    simp [d, hCt hp, ← e, ψ.right_inv (hCt hq), hq]
  have hdc : Continuous d := continuous_iff_continuousAt.2 fun p => by
    by_cases hp : p ∈ C
    · have ht : ψ.target ∈ 𝓝 p := ψ.open_target.mem_nhds (hCt hp)
      refine ContinuousAt.congr (f := fun p => ψ (Φ (ψ.symm p)) - p) ?_
        (Filter.eventually_of_mem ht fun q hq => by simp [d, hq])
      have h1 : ContinuousAt (fun q => Φ (ψ.symm q)) p :=
        ContinuousAt.comp (g := Φ) Φ.continuous.continuousAt (ψ.continuousAt_symm (hCt hp))
      exact (ContinuousAt.comp (g := ψ) (f := fun q => Φ (ψ.symm q))
        (ψ.continuousAt (hsrc p (hCt hp))) h1).sub continuousAt_id
    · exact ContinuousAt.congr (f := fun _ => (0 : E)) continuousAt_const
        (Filter.eventually_of_mem (hC.isClosed.isOpen_compl.mem_nhds hp)
          fun q hq => (hd0 q hq).symm)
  let G : I → E → E := fun s p => p + (s : ℝ) • d p
  refine ContinuousMap.HomotopicRel.symm ⟨?_⟩
  exact
    { toFun := fun z => if z.2 ∈ ψ.source then ψ.symm (G z.1 (ψ z.2)) else z.2
      continuous_toFun := ψ.continuous_extend_id hC hCt (by simp only [G]; fun_prop)
        (fun s p hp => by simp [G, hd0 p hp])
        fun s p hp => hconv.add_smul_mem hp (hdin p hp) s.2
      map_zero_left := fun x => by
        by_cases hx : x ∈ ψ.source <;> simp [G, hx, ψ.left_inv]
      map_one_left := fun x => by
        by_cases hx : x ∈ ψ.source
        · have hs : Φ x ∈ ψ.source := ψ.left_inv hx ▸ hsrc _ (ψ.map_source hx)
          simp [G, d, hx, ψ.map_source hx, ψ.left_inv hx, ψ.left_inv hs]
        · simp [hx, hΦ x fun h => hx (hKs h)]
      prop' := fun s x hx => by
        by_cases hs : x ∈ ψ.source
        · have hp : ψ x ∉ C := fun h => hx ⟨ψ x, h, ψ.left_inv hs⟩
          simp [G, hs, hd0 _ hp, ψ.left_inv hs]
        · simp [hs] }

/-- A homeomorphism of a space that rests outside the preimage of a compact convex set of the
target of a chart is homotopic to the identity. -/
theorem homotopic_id_of_supported (ψ : OpenPartialHomeomorph M E) {C : Set E} (hC : IsCompact C)
    (hconv : Convex ℝ C) (hCt : C ⊆ ψ.target) (Φ : M ≃ₜ M)
    (hΦ : ∀ x ∉ ψ.symm '' C, Φ x = x) :
    (Φ : C(M, M)).Homotopic (ContinuousMap.id M) :=
  (ψ.homotopicRel_id_of_supported hC hconv hCt Φ hΦ).homotopic

end OpenPartialHomeomorph
