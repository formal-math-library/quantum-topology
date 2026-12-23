/-
The fibres of a Lefschetz family vary continuously in the space of stable curves.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.Compact
import Canon.Lemmas.StableMappingClass.Moduli.Contraction.Step
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Dense
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.NodeCoordinates
import Canon.Lemmas.StableMappingClass.Moduli.Lefschetz.Plumbed
import Canon.Lemmas.StableMappingClass.Moduli.Rigidity.Hausdorff

/-!
# Continuity of Lefschetz families

The class of the fibre of a Lefschetz family in the space of stable curves depends continuously on
the point of the base: smooth fibres are dense, and those near a given fibre are plumbed from it.

## Main results

* `StableMappingClass.Moduli.exists_isCentralFibre`
* `StableMappingClass.Moduli.continuous_mk_of_isLefschetzFamily`
-/

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass.Moduli

variable {d g n : ℕ}

/-- Coordinates at the nodes and marks of a fibre of a Lefschetz family. -/
theorem exists_isCentralFibre {E : Type*} [TopologicalSpace E] [T2Space E]
    [ChartedSpace (Fin (d + 1) → ℂ) E] [IsManifold 𝓘(ℂ, Fin (d + 1) → ℂ) ω E] {π : E → Fin d → ℂ}
    {b₀ : Fin d → ℂ} {C : StableNodalCurve g n} {i : C.carrier → E}
    (hπ : MDifferentiable 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π)
    (hnode : ∀ x, Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π x) ∨
      StableNodalCurve.IsNodeProjection π x)
    (hi : MDifferentiable 𝓘(ℂ) 𝓘(ℂ, Fin (d + 1) → ℂ) i)
    (hglue : ∀ x y, i x = i y ↔ C.toGlued x = C.toGlued y) (hrange : range i = π ⁻¹' {b₀}) :
    ∃ (Γ : Fin C.nodes → PlumbingChart (Fin (d + 1) → ℂ) π b₀)
      (z : (Fin C.nodes × Bool) ⊕ Fin n → OpenPartialHomeomorph C.carrier ℂ),
      IsCentralFibre i (specialPoint C) z Γ ∧ ∀ k, ∀ y ∈ (Γ k).source, (Γ k).val y = 0 →
        ¬ Surjective (mfderiv 𝓘(ℂ, Fin (d + 1) → ℂ) 𝓘(ℂ, Fin d → ℂ) π y) := by
  obtain ⟨z₀, hz₀⟩ := exists_isCoordinateSystem (specialPoint_injective C)
  have hp : ∀ s, (z₀ s).symm 0 = specialPoint C s := fun s => by
    rw [← (hz₀.1 s).2.2.1, (z₀ s).left_inv (hz₀.1 s).2.1]
  have hbranch : ∀ x, x ∉ range (specialPoint C ∘ Sum.inl) ↔ x ∉ C.branchSet := fun x => by
    rw [← toNodalCurve_branchSet]
    rfl
  -- disjoint neighbourhoods of the nodes
  have hinj : Injective fun k => i (specialPoint C (.inl (k, false))) := fun k k' h => by
    rcases toGlued_eq_iff.1 ((hglue _ _).1 h) with h | h
    · simpa using specialPoint_injective C h
    · have h' := Sym2.congr_right.1 (eq_of_mem_nodePairs h (specialPoint_mem_nodePairs C k false)
        (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _))
      simpa using specialPoint_injective C h'
  obtain ⟨O, hO, hOd⟩ := (finite_range fun k => i (specialPoint C (.inl (k, false)))).t2_separation
  have key := fun k => exists_nodeCoordinates hπ hnode hi hglue hrange k
    (N := fun β => (z₀ (.inl (k, β))).symm '' ball 0 1)
    (fun β => (hz₀.isOpen_disc le_rfl _).mem_nhds ⟨0, mem_ball_self one_pos, hp _⟩)
    ((hO (i (specialPoint C (.inl (k, false))))).2.mem_nhds (hO _).1)
  choose Γ z hΓO hΓ hz hz1 hz2 hz3 hz4 using key
  refine ⟨Γ, Sum.elim (fun q => z q.1 q.2) fun m => z₀ (.inr m), ⟨⟨?_, ?_⟩, hi, hrange,
    fun x y he hx => eq_of_toGlued_eq ((hbranch x).1 hx) ((hglue x y).1 he),
    fun x hx => (surjective_mfderiv_iff_notMem_branchSet hπ hnode hi hglue hrange x).2
      ((hbranch x).1 hx), fun k β w hw => (hz4 k β w hw).2.1, fun k β w hw => (hz4 k β w hw).2.2,
    fun k k' hk => ?_⟩, hΓ⟩
  · rintro (⟨k, β⟩ | m)
    exacts [⟨hz k β, hz1 k β, hz2 k β, hz3 k β⟩, hz₀.1 (.inr m)]
  · have hsub : ∀ s, (Sum.elim (fun q => z q.1 q.2) (fun m => z₀ (.inr m)) s).symm ''
        closedBall 0 1 ⊆ (z₀ s).symm '' closedBall 0 1 := by
      rintro (⟨k, β⟩ | m)
      · exact image_subset_iff.2 fun w hw => image_mono ball_subset_closedBall
          (hz4 k β w (mem_closedBall_zero_iff.1 hw)).1
      · exact Subset.rfl
    exact fun s s' hs => (hz₀.2 hs).mono (hsub s) (hsub s')
  · exact (hOd (mem_range_self k) (mem_range_self k') fun h => hk (hinj h)).mono (hΓO k) (hΓO k')

/-- **The fibres of a Lefschetz family vary continuously.** -/
theorem continuous_mk_of_isLefschetzFamily {C : ball (0 : Fin d → ℂ) 1 → StableNodalCurve g n}
    (hC : StableNodalCurve.IsLefschetzFamily d C) :
    Continuous fun b => StableNodalCurve.Moduli.mk (C b) := by
  obtain ⟨E, _, _, _, _, π, σ, i, hball, hπ, hnode, hproper, hσ, hi⟩ := hC
  have := compactSpace_moduli g n
  have := t2Space g n
  refine continuous_of_tendsto_nhdsWithin_dense (dense_setOf_nodes_eq_zero hball hπ hnode hproper
    (fun b => (hi b).1) (fun b => (hi b).2.2.1) fun b => (hi b).2.2.2.1) fun b₀ => ?_
  have := (C b₀).compactSpace
  have := nonempty_carrier (C b₀)
  have := sigmaCompactSpace_of_isCompact_preimage hball hproper
  obtain ⟨Γ, z, H, hΓ⟩ :=
    exists_isCentralFibre hπ hnode (hi b₀).1 (hi b₀).2.2.1 (hi b₀).2.2.2.1
  refine tendsto_map'_iff.1 (tendsto_mk_of_isNearlyWithin (C b₀) z H.isCoordinateSystem _
    (forall_isNearlyWithin_of_small H.isCoordinateSystem ?_))
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 / 4 by norm_num)] with r hr ε hε
  obtain ⟨δ, hδ, hδB⟩ := nhds_basis_closedBall.mem_iff.1 (isOpen_ball.mem_nhds b₀.2)
  have key := H.eventually_isPlumbedBy (g := g) hπ (by simp) (closedBall_mem_nhds _ hδ)
    (hproper _ (isCompact_closedBall _ _) hδB) (σ := σ) isOpen_ball b₀.2 (fun m => (hσ m).1)
    (fun m => (hσ m).2) (fun m => ((hi b₀).2.2.2.2 m).symm) hr.1 hr.2.le hε
  have hrad : ∀ᶠ b in 𝓝 (b₀ : Fin d → ℂ), ∀ k, b ∈ ball (b₀ : Fin d → ℂ) (Γ k).radius :=
    eventually_all.2 fun k => ball_mem_nhds _ (Γ k).radius_pos
  refine eventually_map.2 ?_
  filter_upwards [nhdsWithin_le_nhds ((continuous_subtype_val.tendsto b₀).eventually
    (key.and hrad)), self_mem_nhdsWithin] with b ⟨hb, hbr⟩ (hbn : (C b).nodes = 0)
  obtain ⟨hi1, hi2, hi3, hi4, hi5⟩ := hi b
  have hbranch : ∀ x, x ∉ (C b).branchSet := fun x => by simp [branchSet_eq_empty hbn]
  obtain ⟨h, t, ψ, hP⟩ := hb (C b) (i b) hbn ⟨hi1, fun x y hxy =>
    eq_of_toGlued_eq (hbranch x) ((hi3 x y).1 hxy), hi2, hi4⟩ hi5 fun k hk => by
      obtain ⟨h1, h2, h3⟩ := (Γ k).point_mem 0 b (by simp) (hbr k) (by simp [hk])
      obtain ⟨x, hx⟩ := hi4.symm.subset h3
      refine hΓ k _ h1 (funext h2) ?_
      rw [← hx]
      exact (surjective_mfderiv_iff_notMem_branchSet hπ hnode hi1 hi3 hi4 x).2 (hbranch x)
  exact ⟨h, hP.isNearlyWithinBy H.isCoordinateSystem ⟨hr.1, hr.2.le.trans (by norm_num)⟩⟩

end StableMappingClass.Moduli
