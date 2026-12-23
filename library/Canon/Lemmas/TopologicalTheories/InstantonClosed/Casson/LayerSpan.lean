/-
Words of twist flows spanning the kernel of the differential of the relator.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Casson.HandleSpan

/-!
# Spanning words of twist flows

At every tuple with two entries that do not commute the velocities of identity words of twist
flows fill the kernel of the differential of the relator: the differentials of words carry this
property along twist flows, which lead to a tuple with no trivial commutator.  Concatenating
finitely many words, one word gives all these velocities.

## Main results

* `FarTopology.InstantonClosed.Casson.twistVelocity_span`
* `FarTopology.InstantonClosed.Casson.exists_spanning_word`
-/

open Matrix WittenVolume SU2Rep Filter Topology
open scoped ContDiff

noncomputable section

namespace FarTopology.InstantonClosed.Casson

variable {g : ℕ}

/-- **Span.**  At a tuple with two entries that do not commute the velocities of identity words
fill the kernel of the differential of the relator. -/
theorem twistVelocity_span {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (hx : ∃ p q, ¬ Commute (x p) (x q)) {ξ : (Fin g × Fin 2) × Fin 3 → ℝ}
    (hξ : cocycleAt x (relator FreeGroup.of g) ξ = 0) : ξ ∈ twistVelocities x := by
  obtain ⟨y, hxy, hy⟩ := exists_twistReach_forall_handle_ne_one x hx
  obtain ⟨N, T, s, hs⟩ := exists_layerWord_eq hxy.symm
  have hb : layerWord (T ∘ Fin.rev) (-(s ∘ Fin.rev)) x = y := by
    rw [← hs]
    exact layerWord_rev T s y
  have hη : cocycleAt y (relator FreeGroup.of g)
      (layerPush (T ∘ Fin.rev) (-(s ∘ Fin.rev)) x ξ) = 0 := by
    rw [← hb, cocycleAt_layerPush _ _ x (fun X => by
      rw [lift_relator, lift_relator, relator_layerWord]), hξ]
  have h := layerPush_mem_twistVelocities T s (handle_twistVelocity_span hy hη)
  rwa [layerPush_rev T s hs, hs] at h

/-- The velocity along a line of times is linear in its direction. -/
theorem hasDerivAt_layerWord_line {N : ℕ} (T : Fin N → TwistCurve g) (c : Fin N → ℝ)
    (x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ) (hc : layerWord T c x = x)
    (σ : Fin N → ℝ) :
    HasDerivAt (fun t : ℝ => tupleChart x (layerWord T (c + t • σ) x))
      (fderiv ℝ (fun v => tupleChart x (layerWord T (c + v) x)) 0 σ) 0 := by
  have hF : HasFDerivAt (fun v => tupleChart x (layerWord T (c + v) x))
      (fderiv ℝ (fun v => tupleChart x (layerWord T (c + v) x)) 0) ((0 : ℝ) • σ) := by
    rw [zero_smul]
    exact ((contDiffAt_tupleChart (E := Fin N → ℝ) x
      (fun r p q => contDiffOn_univ.1 (contDiffOn_layerWord T
        (X := fun _ => x) ((contDiff_const (c := c)).add contDiff_id).contDiffOn
        (fun _ _ _ => contDiffOn_const) r p q))
      (fun r => by simp [hc])).differentiableAt (by simp)).hasFDerivAt
  simpa [Function.comp_def] using
    hF.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const σ)

/-- **One spanning word.**  At a tuple with two entries that do not commute one word acting as
the identity with all multiples of its times `c` gives every velocity in the kernel of the
differential of the relator. -/
theorem exists_spanning_word {x : Fin g × Fin 2 → specialUnitaryGroup (Fin 2) ℂ}
    (hx : ∃ p q, ¬ Commute (x p) (x q)) :
    ∃ (N : ℕ) (T : Fin N → TwistCurve g) (c : Fin N → ℝ),
      (∀ (k : ℝ) y, layerWord T (k • c) y = y) ∧
      ∀ ξ : (Fin g × Fin 2) × Fin 3 → ℝ, cocycleAt x (relator FreeGroup.of g) ξ = 0 →
        ∃ σ : Fin N → ℝ,
          HasDerivAt (fun t : ℝ => tupleChart x (layerWord T (c + t • σ) x)) ξ 0 := by
  classical
  have key : ∀ S : Finset ((Fin g × Fin 2) × Fin 3 → ℝ),
      (∀ ξ ∈ S, ξ ∈ twistVelocities x) →
      ∃ (N : ℕ) (T : Fin N → TwistCurve g) (c : Fin N → ℝ),
        (∀ (k : ℝ) y, layerWord T (k • c) y = y) ∧ ∀ ξ ∈ S, ∃ σ : Fin N → ℝ,
          HasDerivAt (fun t : ℝ => tupleChart x (layerWord T (c + t • σ) x)) ξ 0 := by
    intro S hS
    induction S using Finset.induction with
    | empty => exact ⟨0, Fin.elim0, Fin.elim0, fun _ y => layerWord_nil _ _ y, by simp⟩
    | insert η S _ ih =>
      obtain ⟨N, T, c, hid, hT⟩ := ih fun ξ h => hS ξ (Finset.mem_insert_of_mem h)
      obtain ⟨N', T', c', τ, hid', hτ⟩ := hS η (Finset.mem_insert_self η S)
      refine ⟨N + N', Fin.append T T', Fin.append c c',
        fun k y => by rw [smul_append, layerWord_append, hid, hid'], fun ξ hξ => ?_⟩
      rcases Finset.mem_insert.1 hξ with rfl | hξ
      · refine ⟨Fin.append 0 τ, ?_⟩
        simpa [append_add_smul, layerWord_append, show layerWord T c x = x by
          simpa using hid 1 x] using hτ
      · obtain ⟨σ, hσ⟩ := hT ξ hξ
        refine ⟨Fin.append σ 0, ?_⟩
        simpa [append_add_smul, layerWord_append, show ∀ y, layerWord T' c' y = y from
          fun y => by simpa using hid' 1 y] using hσ
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian (cocycleAt x (relator FreeGroup.of g)).ker
  obtain ⟨N, T, c, hid, hT⟩ := key S fun ξ hξ =>
    twistVelocity_span hx (LinearMap.mem_ker.1 (hS ▸ Submodule.subset_span hξ))
  refine ⟨N, T, c, hid, fun ξ hξ => ?_⟩
  set D := (fderiv ℝ (fun v => tupleChart x (layerWord T (c + v) x)) 0).toLinearMap
  have hline := hasDerivAt_layerWord_line T c x (by simpa using hid 1 x)
  have hle : (cocycleAt x (relator FreeGroup.of g)).ker ≤ LinearMap.range D := by
    rw [← hS, Submodule.span_le]
    intro η hη
    obtain ⟨σ, hσ⟩ := hT η hη
    exact ⟨σ, (hline σ).unique hσ⟩
  obtain ⟨σ, hσ⟩ := hle (LinearMap.mem_ker.2 hξ)
  exact ⟨σ, hσ ▸ hline σ⟩

end FarTopology.InstantonClosed.Casson

end
