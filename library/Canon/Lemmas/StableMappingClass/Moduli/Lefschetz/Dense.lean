/-
Smooth fibres are dense in a Lefschetz family.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Critical
import Mathlib.Topology.Baire.CompleteMetrizable

/-!
# Smooth fibres of Lefschetz families

The critical values of a Lefschetz fibration lie on countably many hypersurfaces of the base, so
that the smooth fibres are dense.

## Main results

* `StableMappingClass.Moduli.dense_setOf_nodes_eq_zero`: the smooth curves are dense in a Lefschetz
  family.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d : ℕ}

/-- The zeros of one coordinate of a chart of `ℂ^d` are nowhere dense. -/
theorem isNowhereDense_coordinate_zero (c : OpenPartialHomeomorph (Fin d → ℂ) (Fin d → ℂ))
    (k : Fin d) : IsNowhereDense {b ∈ c.source | c b k = 0} := by
  refine eq_empty_iff_forall_notMem.2 fun b hb => ?_
  obtain ⟨b', hb', hb's, hb'0⟩ := mem_closure_iff.1 (interior_subset hb) _ isOpen_interior hb
  have hU : ∀ᶠ v in 𝓝 (c b'), v k = 0 := by
    filter_upwards [c.open_target.mem_nhds (c.map_source hb's),
      (c.continuousAt_symm (c.map_source hb's)).preimage_mem_nhds
        ((c.left_inv hb's).symm ▸ isOpen_interior.mem_nhds hb')] with v hv hv'
    by_contra hne
    obtain ⟨a, ⟨_, hav⟩, -, ha0⟩ := mem_closure_iff.1 (interior_subset hv')
      (c.source ∩ c ⁻¹' {u | u k ≠ 0}) (c.isOpen_inter_preimage
        (isOpen_ne_fun (continuous_apply k) continuous_const))
      ⟨c.map_target hv, by simpa [c.right_inv hv]⟩
    exact hav ha0
  have hcont : Tendsto (fun z : ℂ => update (c b') k z) (𝓝 (c b' k)) (𝓝 (c b')) := by
    simpa using (continuous_const.update k continuous_id : Continuous fun z : ℂ =>
      update (c b') k z).tendsto (c b' k)
  rw [hb'0] at hcont
  obtain ⟨z, hz, hz0⟩ := ((hcont.eventually hU).filter_mono nhdsWithin_le_nhds |>.and
    (self_mem_nhdsWithin : ({0}ᶜ : Set ℂ) ∈ 𝓝[≠] 0)).exists
  exact hz0 (by simpa using hz)

variable {E : Type*} [TopologicalSpace E] [ChartedSpace (Fin (d + 1) → ℂ) E] {π : E → Fin d → ℂ}

omit [ChartedSpace (Fin (d + 1) → ℂ) E] in
/-- A space with a proper map to the open ball is a countable union of compact sets. -/
theorem sigmaCompactSpace_of_isCompact_preimage (hball : range π ⊆ Metric.ball 0 1)
    (hproper : ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ Metric.ball 0 1 → IsCompact (π ⁻¹' K)) :
    SigmaCompactSpace E := by
  refine ⟨fun m : ℕ => π ⁻¹' Metric.closedBall 0 (1 - 1 / ((m : ℝ) + 1)), fun m =>
    hproper _ (isCompact_closedBall _ _) (Metric.closedBall_subset_ball (by
      linarith [Nat.one_div_pos_of_nat (α := ℝ) (n := m)])), iUnion_eq_univ_iff.2 fun x => ?_⟩
  have hx : ‖π x‖ < 1 := mem_ball_zero_iff.1 (hball (mem_range_self x))
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
  exact ⟨m, mem_closedBall_zero_iff.2 (by linarith)⟩

/-- The critical values of a Lefschetz fibration form a meagre set. -/
theorem isMeagre_image_critical [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E]
    (hball : range π ⊆ Metric.ball 0 1)
    (hπ : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π)
    (hnode : ∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x) ∨
      StableNodalCurve.IsNodeProjection π x)
    (hproper : ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ Metric.ball 0 1 → IsCompact (π ⁻¹' K)) :
    IsMeagre (π '' {x | ¬ Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x)}) := by
  have := sigmaCompactSpace_of_isCompact_preimage hball hproper
  have : SecondCountableTopology E :=
    ChartedSpace.secondCountable_of_sigmaCompact (Fin (d + 1) → ℂ) E
  have hloc : ∀ x ∈ {x | ¬ Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x)},
      ∃ U ∈ 𝓝 x, IsMeagre (π '' ({x | ¬ Surjective
        (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x)} ∩ U)) := fun x hxZ => by
    obtain ⟨e, he, c, hc, k, hx, hmaps, h⟩ := (hnode x).resolve_left hxZ
    refine ⟨e.source, e.open_source.mem_nhds hx,
      (isNowhereDense_coordinate_zero c k).isMeagre.mono ?_⟩
    rintro _ ⟨y, ⟨hyZ, hye⟩, rfl⟩
    have hcrit := not_not.1 ((surjective_mfderiv_iff_of_nodeChart he hc hmaps h hye
      (hπ y)).not.1 hyZ)
    exact ⟨hmaps hye, by rw [h y hye, if_pos rfl, hcrit.1, zero_mul]⟩
  choose! U hU hUm using hloc
  obtain ⟨t, htZ, ht, hZt⟩ := TopologicalSpace.countable_cover_nhdsWithin fun x hx =>
    mem_nhdsWithin_of_mem_nhds (hU x hx)
  refine (isMeagre_biUnion ht fun x hx => hUm x (htZ hx)).mono ?_
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨x, hxt, hyx⟩ := mem_iUnion₂.1 (hZt hy)
  exact mem_iUnion₂.2 ⟨x, hxt, y, ⟨hy, hyx⟩, rfl⟩

/-- **The smooth curves are dense in a Lefschetz family.** -/
theorem dense_setOf_nodes_eq_zero [T2Space E] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E] {g n : ℕ}
    {C : Metric.ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n} {i : ∀ b, (C b).carrier → E}
    (hball : range π ⊆ Metric.ball 0 1)
    (hπ : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π)
    (hnode : ∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x) ∨
      StableNodalCurve.IsNodeProjection π x)
    (hproper : ∀ K : Set (Fin d → ℂ), IsCompact K → K ⊆ Metric.ball 0 1 → IsCompact (π ⁻¹' K))
    (hi : ∀ b, MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) (i b))
    (hglue : ∀ b x y, i b x = i b y ↔ (C b).toGlued x = (C b).toGlued y)
    (hrange : ∀ b, range (i b) = π ⁻¹' {(b : Fin d → ℂ)}) : Dense {b | (C b).nodes = 0} := by
  refine ((dense_of_mem_residual (isMeagre_image_critical hball hπ hnode hproper)).preimage
    Metric.isOpen_ball.isOpenMap_subtype_val).mono fun b hb => ?_
  by_contra h
  refine hb ⟨i b ((C b).node ⟨0, Nat.pos_of_ne_zero h⟩).1, fun hs => ?_,
    (hrange b).subset (mem_range_self _)⟩
  exact (surjective_mfderiv_iff_notMem_branchSet hπ hnode (hi b) (hglue b) (hrange b) _).1 hs
    (Or.inl (mem_range_self _))

end StableMappingClass.Moduli
