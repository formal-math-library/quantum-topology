import Canon.Lemmas.SimplyConnectedFour.Proofs.Surgery.Exchange

/-!
# Spheres that cross once

Two sphere tubes cross once if their cores have one common point, near which the second core is
the graph of a continuous map from the fibre of the first tube to its core.  By compactness the
graph is then all of the second core in a thin tube about the first.

## Main definitions

* `TopManifold.SphereSurgery.CrossesOnce`: the predicate.

## Main results

* `TopManifold.SphereSurgery.CrossesOnce.exists_graph`: the thin tube.
-/

open Set Function Filter Topology Metric
open HandleCalculus.Wall (SphereModel)

noncomputable section

namespace TopManifold.SphereSurgery

private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

private abbrev S2 : Type := sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

variable {M : Type*}

/-- The core of `G` meets the core of `F` in one point only, and near it, in the coordinates of
`F`, it is the graph of a continuous map `γ` of the fibre to the sphere. -/
def CrossesOnce (F G : SphereModel → M) : Prop :=
  ∃ (γ : EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (U : Set SphereModel)
    (r : ℝ), 0 < r ∧ ContinuousOn γ (closedBall 0 r) ∧ IsOpen U ∧ (γ 0, 0) ∈ U ∧
      F '' {q | q.2 = 0} ∩ G '' {q | q.2 = 0} = {F (γ 0, 0)} ∧
      ∀ q ∈ U, F q ∈ G '' {q | q.2 = 0} ↔ q.1 = γ q.2

/-- A fibre is a graph: if near the common point of the cores the second core is a fibre of the
first tube, the tubes cross once. -/
theorem crossesOnce_of_fibre [TopologicalSpace M] {F G : SphereModel → M} (hF : IsOpenEmbedding F)
    {p : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hmeet : F '' {q | q.2 = 0} ∩ G '' {q | q.2 = 0} = {F (p, 0)}) {V : Set M} (hV : IsOpen V)
    (hpV : F (p, 0) ∈ V) (hfib : G '' {q | q.2 = 0} ∩ V = F '' ({p} ×ˢ univ) ∩ V) :
    CrossesOnce F G := by
  refine ⟨fun _ => p, F ⁻¹' V, 1, one_pos, continuousOn_const, hV.preimage hF.continuous, hpV,
    hmeet, fun q hq => ?_⟩
  have h := Set.ext_iff.1 hfib (F q)
  simp only [mem_inter_iff, and_iff_left (show F q ∈ V from hq)] at h
  rw [h]
  refine ⟨fun ⟨z, hz, he⟩ => ?_, fun h1 => ⟨q, ⟨h1, mem_univ _⟩, rfl⟩⟩
  rw [← hF.injective he]
  exact hz.1

/-- In a thin tube about the first core the second one is the whole graph. -/
theorem CrossesOnce.exists_graph [TopologicalSpace M] [T2Space M] {F G : SphereModel → M}
    (hF : IsOpenEmbedding F) (hG : IsOpenEmbedding G) (h : CrossesOnce F G) :
    ∃ (γ : EuclideanSpace ℝ (Fin 2) → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (r : ℝ), 0 < r ∧
      ContinuousOn γ (closedBall 0 r) ∧
      (∀ v, ‖v‖ ≤ r → (γ 0 : EuclideanSpace ℝ (Fin 3)) + γ v ≠ 0) ∧
      F '' {q | q.2 = 0} ∩ G '' {q | q.2 = 0} = {F (γ 0, 0)} ∧
      ∀ v s, ‖v‖ ≤ r → (F (s, v) ∈ G '' {q | q.2 = 0} ↔ s = γ v) := by
  obtain ⟨γ, U, r₀, hr₀, hγ, hU, h0U, hmeet, hiff⟩ := h
  have hGc : IsClosed (G '' {q | q.2 = 0}) := by
    have : {q : SphereModel | q.2 = 0} = univ ×ˢ ({0} : Set R2) := by ext q; simp
    rw [this]
    exact ((isCompact_univ.prod isCompact_singleton).image hG.continuous).isClosed
  have hsw : Continuous fun z : R2 × S2 => F (z.2, z.1) :=
    hF.continuous.comp continuous_swap
  -- away from the crossing
  have h1 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ v : R2, ‖v‖ ≤ r → ∀ s : S2,
      F (s, v) ∈ G '' {q | q.2 = 0} → (s, v) ∈ U := by
    have hO : IsOpen {z : R2 × S2 | F (z.2, z.1) ∈ G '' {q | q.2 = 0} → (z.2, z.1) ∈ U} := by
      simp only [imp_iff_not_or]
      exact (hGc.isOpen_compl.preimage hsw).union (hU.preimage continuous_swap)
    exact exists_radius hO fun s hs => by
      have : F (s, 0) ∈ ({F (γ 0, 0)} : Set M) := hmeet ▸ ⟨⟨(s, 0), rfl, rfl⟩, hs⟩
      rwa [show ((s, (0 : R2)) : SphereModel) = (γ 0, 0) from hF.injective this]
  -- along the graph
  have hγ0 : ContinuousAt γ 0 := hγ.continuousAt (closedBall_mem_nhds 0 hr₀)
  have hp0 : (γ 0 : R3) + γ 0 ≠ 0 := by
    rw [← two_smul ℝ]
    exact smul_ne_zero two_ne_zero (ne_zero_of_mem_unit_sphere _)
  have hnear : ∀ᶠ v in 𝓝 (0 : R2), (γ v, v) ∈ U ∧ (γ 0 : R3) + γ v ≠ 0 :=
    (ContinuousAt.prodMk hγ0 continuousAt_id |>.eventually (hU.mem_nhds h0U)).and
      ((continuousAt_const.add ((continuous_subtype_val.continuousAt).comp hγ0)).eventually_ne hp0)
  obtain ⟨e, he, hball⟩ := Metric.eventually_nhds_iff.1 hnear
  obtain ⟨r, ⟨hr1, hre⟩, hr⟩ :=
    ((h1.and (nhdsWithin_le_nhds (gt_mem_nhds (lt_min he hr₀)))).and self_mem_nhdsWithin).exists
  rw [lt_min_iff] at hre
  have hb : ∀ v : R2, ‖v‖ ≤ r → (γ v, v) ∈ U ∧ (γ 0 : R3) + γ v ≠ 0 := fun v hv =>
    hball (by rw [dist_zero_right]; exact hv.trans_lt hre.1)
  refine ⟨γ, r, hr, hγ.mono (closedBall_subset_closedBall hre.2.le), fun v hv => (hb v hv).2, hmeet,
    fun v s hv => ⟨fun hs => (hiff _ (hr1 v hv s hs)).1 hs, ?_⟩⟩
  rintro rfl
  exact (hiff _ (hb v hv).1).2 rfl

end TopManifold.SphereSurgery
