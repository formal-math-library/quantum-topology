/-
Classes of relative cycles at the points of a preconnected set of charted points.
-/
import Canon.Lemmas.SingularHomology.ConsistentFamily
import Canon.Lemmas.SingularHomology.ChainDetection

/-!
# The class of a relative cycle on a preconnected set

Let `z` be a chain in a Hausdorff space whose boundary misses a preconnected set `O` of charted
points and let `μ` be a family of local classes which near each point of `O` is the restriction of
one class along a neighbourhood. If the class of `z` is `μ` at one point of `O`, it is `μ` at all.

## Main results

* `SingularSubdivision.relativeClass_eq_of_isPreconnected`
-/

universe u

noncomputable section

open AlgebraicTopology CategoryTheory Set Topology

namespace SingularSubdivision

variable {Y : Type u} [TopologicalSpace Y] [T2Space Y] {n : ℕ}
  {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- **A class at one point of a preconnected set gives the class at all.** -/
theorem relativeClass_eq_of_isPreconnected {O : Set Y} (hO : IsPreconnected O)
    (hchart : ∀ y ∈ O, ∃ e : OpenPartialHomeomorph Y E, y ∈ e.source)
    (z : SChain Y (n + 1)) (hz : ∀ τ ∈ (sbdry Y n z).support, Disjoint O (range τ))
    {μ : ∀ y : Y, homologyAlong ℤ ({y} : Set Y) (n + 1)}
    (hμ : ∀ y ∈ O, ∃ U : Set Y, IsOpen U ∧ y ∈ U ∧ ∃ w : homologyAlong ℤ U (n + 1),
      ∀ y' (hy : y' ∈ U),
        (homologyAlong.restrict ℤ (singleton_subset_iff.2 hy) (n + 1)).hom w = μ y')
    {x : Y} (hx : x ∈ O) (h : relativeClass ({x}ᶜ : Set Y) z = μ x) {y : Y} (hy : y ∈ O) :
    relativeClass ({y}ᶜ : Set Y) z = μ y := by
  set C : Set Y := ⋃ τ ∈ (sbdry Y n z).support, range τ
  have hCc : IsOpen Cᶜ :=
    ((sbdry Y n z).support.finite_toSet.isCompact_biUnion fun τ _ =>
      isCompact_range τ.continuous).isClosed.isOpen_compl
  have hOC : O ⊆ Cᶜ := fun p hp hpC => by
    obtain ⟨τ, hτ, hpτ⟩ := mem_iUnion₂.1 hpC
    exact disjoint_left.1 (hz τ hτ) hp hpτ
  have hzC : ∀ τ ∈ (sbdry Y n z).support, range τ ⊆ Cᶜᶜ := fun τ hτ p hp =>
    not_not.2 (mem_biUnion hτ hp)
  -- the class of the chain is a restriction near every point outside its boundary
  have hres : ∀ p (hp : p ∈ Cᶜ),
      (homologyAlong.restrict ℤ (singleton_subset_iff.2 hp) (n + 1)).hom (relativeClass Cᶜᶜ z) =
        relativeClass ({p}ᶜ : Set Y) z := fun p hp =>
    map_id_relativeClass (compl_subset_compl.2 (singleton_subset_iff.2 hp)) z hzC
  refine (hO.induction₂' (fun a b => relativeClass ({a}ᶜ : Set Y) z = μ a →
    relativeClass ({b}ᶜ : Set Y) z = μ b) (fun p hp => ?_)
    (fun _ _ _ _ _ _ hab hbc ha => hbc (hab ha)) hx hy) h
  obtain ⟨e, he⟩ := hchart p hp
  obtain ⟨U, hU, hpU, w, hw⟩ := hμ p hp
  refine nhdsWithin_le_nhds ?_
  filter_upwards [homologyAlong.eventually_restrict_eq_iff ℤ e he (hCc.mem_nhds (hOC hp))
    (hU.mem_nhds hpU) (relativeClass Cᶜᶜ z) w, hCc.mem_nhds (hOC hp), hU.mem_nhds hpU]
    with q hq hqC hqU
  have hiff := hq hqC hqU
  rw [hres q hqC, hw q hqU, hres p (hOC hp), hw p hpU] at hiff
  exact ⟨hiff.2, hiff.1⟩

end SingularSubdivision
