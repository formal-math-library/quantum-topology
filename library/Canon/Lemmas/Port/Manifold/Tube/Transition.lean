import Canon.Lemmas.Port.Notions.Manifold.Tube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Compactness.Compact

/-!
# Transition maps between two tubular neighbourhoods of one core

Two open embeddings of `S¹ × ℂ` with one core differ, near the core, by a map of `S¹ × ℂ` that
takes the core, and only the core, to the core.
-/

noncomputable section

open Topology

namespace Port

variable {X : Type*} [TopologicalSpace X] {f f' : Circle × ℂ → X}

/-- A continuous map which, for small second coordinate, is `f⁻¹ ∘ f'`. -/
theorem exists_tubeTransition (hf : IsOpenEmbedding f) (hf' : IsOpenEmbedding f')
    (hcore : Set.range (fun z => f' (z, 0)) = Set.range (fun z => f (z, 0))) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ G : C(Circle × ℂ, Circle × ℂ),
      (∀ z w, ‖w‖ ≤ ε → f (G (z, w)) = f' (z, w)) ∧ ∀ z w, (G (z, w)).2 = 0 ↔ w = 0 := by
  have hpre : IsOpen (f' ⁻¹' Set.range f) := hf.isOpen_range.preimage hf'.continuous
  obtain ⟨u, v, -, hv, hu, h0, huv⟩ := generalized_tube_lemma (isCompact_univ (X := Circle))
    (isCompact_singleton (x := (0 : ℂ))) hpre fun p hp => by
      obtain ⟨q, hq⟩ : f' p ∈ Set.range (fun z => f (z, 0)) := hcore ▸ ⟨p.1, by
        simp [← Set.mem_singleton_iff.1 hp.2]⟩
      exact ⟨(q, 0), hq⟩
  obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0 rfl)
  set ε := δ / 2 with hε
  have hεpos : 0 < ε := half_pos hδ
  let ρ : ℂ → ℂ := fun w => (ε / max ε ‖w‖ : ℝ) • w
  have hρc : Continuous ρ := (continuous_const.div (continuous_const.max continuous_norm)
    fun w => (hεpos.trans_le (le_max_left _ _)).ne').smul continuous_id
  have hρn : ∀ w, ‖ρ w‖ ≤ ε := fun w => by
    have hm : 0 < max ε ‖w‖ := hεpos.trans_le (le_max_left _ _)
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hεpos.le hm.le), div_mul_eq_mul_div,
      div_le_iff₀ hm]
    exact mul_le_mul_of_nonneg_left (le_max_right _ _) hεpos.le
  have hρ0 : ∀ w, ρ w = 0 ↔ w = 0 := fun w => by
    simp [ρ, hεpos.ne', (hεpos.trans_le (le_max_left ε ‖w‖)).ne']
  have hρ1 : ∀ w : ℂ, ‖w‖ ≤ ε → ρ w = w := fun w hw => by
    simp [ρ, max_eq_left hw, hεpos.ne']
  have hmem : ∀ p : Circle × ℂ, f' (p.1, ρ p.2) ∈ Set.range f := fun p => huv
    ⟨hu (Set.mem_univ _), hball (mem_ball_zero_iff.2
      ((hρn _).trans_lt (half_lt_self hδ)))⟩
  let e := hf.isEmbedding.toHomeomorph
  let G : C(Circle × ℂ, Circle × ℂ) := ⟨fun p => e.symm ⟨_, hmem p⟩,
    e.symm.continuous.comp ((hf'.continuous.comp
      (continuous_fst.prodMk (hρc.comp continuous_snd))).subtype_mk _)⟩
  have hG : ∀ p, f (G p) = f' (p.1, ρ p.2) := fun p =>
    congrArg Subtype.val (e.apply_symm_apply ⟨_, hmem p⟩)
  refine ⟨ε, hεpos, G, fun z w hw => by rw [hG, hρ1 w hw], fun z w => ?_⟩
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨q, hq⟩ : f (G (z, w)) ∈ Set.range (fun x => f' (x, 0)) :=
      hcore.symm ▸ ⟨(G (z, w)).1, by simp [← h]⟩
    exact (hρ0 w).1 (congrArg Prod.snd (hf'.injective (hq.trans (hG (z, w))))).symm
  · subst h
    obtain ⟨q, hq⟩ : f' (z, 0) ∈ Set.range (fun x => f (x, 0)) := hcore ▸ ⟨z, rfl⟩
    have := hG (z, 0)
    rw [(hρ0 0).2 rfl, ← hq] at this
    exact congrArg Prod.snd (hf.injective this)

end Port
