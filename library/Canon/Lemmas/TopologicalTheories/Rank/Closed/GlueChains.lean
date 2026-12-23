/-
Gluing chains that generate the local homology on two closed sets.
-/
import Canon.Lemmas.AlgebraicTopology.LocalDetectionCompact
import Canon.Lemmas.AlgebraicTopology.SmallSimplices
import Canon.Lemmas.TopologicalTheories.Rho.Bounding.Generation
import Canon.Lemmas.TopologicalFour.LTwoSignature.LocalDuality

/-!
# Gluing generating chains

On a closed manifold covered by two closed sets let two chains have their boundaries off these
sets and generate the local homology at their points.  If the chains agree, relative to the
complement of each common point, then some cycle generates the local homology everywhere; if they
generate on a preconnected open set, they agree there up to one sign.

Route: detection on the compact intersection and small simplices for the two open complements.

## Main results

* `FarTopology.Rank.homologousRel_zero_of_isPreconnected`: vanishing spreads.
* `FarTopology.Rank.exists_isLocallyGenerating_of_agree`: the glued cycle.
-/

open AlgebraicTopology Set Topology TopologicalFour.LTwo FarTopology.Rho

noncomputable section

namespace FarTopology.Rank

variable {X : Type} [TopologicalSpace X] [T2Space X] {d : ℕ}

/-- On a preconnected open set of points of charts which its boundary misses, a chain that is
locally zero at one point is locally zero at every point. -/
theorem homologousRel_zero_of_isPreconnected {U : Set X} (hU : IsPreconnected U)
    (hchart : ∀ y ∈ U, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))),
      y ∈ e.source)
    {c : singularChain X (d + 1)}
    (hb : singularChainBoundary X (d + 1) c ∈ singularChainsIn X Uᶜ d) {x : X} (hxU : x ∈ U)
    (hx : HomologousRel {x}ᶜ c 0) {y : X} (hyU : y ∈ U) : HomologousRel {y}ᶜ c 0 := by
  have key : ∀ y ∈ U, ∀ᶠ y' in 𝓝 y, HomologousRel {y'}ᶜ c 0 ↔ HomologousRel {y}ᶜ c 0 := by
    intro y hy
    obtain ⟨N, hN, z₀, m, h⟩ := exists_nhds_generator (hchart y hy) c
      (singularChainsIn_mono (compl_subset_compl.2 (singleton_subset_iff.2 hy)) _ hb)
    have hiff : ∀ y' ∈ N, HomologousRel {y'}ᶜ c 0 ↔ m = 0 := fun y' hy' =>
      ⟨fun h0 => (h y' hy').2.1 m ((h y' hy').2.2.2.symm.trans h0), fun h0 => by
        simpa [h0] using (h y' hy').2.2.2⟩
    filter_upwards [hN] with y' hy'
    rw [hiff y' hy', hiff y (mem_of_mem_nhds hN)]
  classical
  have := hU.constant (f := fun y => decide (HomologousRel {y}ᶜ c 0))
    (fun y hy => ContinuousAt.continuousWithinAt (tendsto_nhds_of_eventually_eq (by
      filter_upwards [key y hy] with y' hy'
      simp [hy']))) hxU hyU
  simpa [hx] using this

/-- **The glued cycle**: chains generating on two compact sets which cover, with boundaries off
them and equal at the common points, give a cycle that generates everywhere. -/
theorem exists_isLocallyGenerating_of_agree
    (hchart : ∀ x : X, ∃ e : OpenPartialHomeomorph X (EuclideanSpace ℝ (Fin (d + 1))),
      x ∈ e.source)
    {A B : Set X} (hA : IsCompact A) (hB : IsCompact B) (hAB : A ∪ B = univ)
    {c₁ c₂ : singularChain X (d + 1)}
    (hb₁ : singularChainBoundary X (d + 1) c₁ ∈ singularChainsIn X Aᶜ d)
    (hb₂ : singularChainBoundary X (d + 1) c₂ ∈ singularChainsIn X Bᶜ d)
    (h₁ : ∀ x ∈ A, GeneratesAt c₁ x) (h₂ : ∀ x ∈ B, GeneratesAt c₂ x)
    (hagree : ∀ x ∈ A ∩ B, HomologousRel {x}ᶜ (c₁ - c₂) 0) :
    ∃ z : singularChain X (d + 1), IsLocallyGenerating z := by
  have hdet : IsLocallyDetected (d + 1) (A ∩ B) :=
    isLocallyDetected_of_isCompact (hA.inter_right hB.isClosed) fun x _ => by
      obtain ⟨e, he⟩ := hchart x
      exact exists_homeomorph_euclideanSpace_of_mem_source he
  have hb : singularChainBoundary X (d + 1) (c₁ - c₂) ∈ singularChainsIn X (A ∩ B)ᶜ d := by
    rw [map_sub]
    exact sub_mem (singularChainsIn_mono (compl_subset_compl.2 inter_subset_left) _ hb₁)
      (singularChainsIn_mono (compl_subset_compl.2 inter_subset_right) _ hb₂)
  obtain ⟨w, u, hu, hw⟩ := hdet.2 _ hb hagree
  rw [compl_inter] at hu
  have hdu : singularChainBoundary X (d + 1) u ∈
      singularChainsIn X Aᶜ d ⊔ singularChainsIn X Bᶜ d := by
    have h := congrArg (singularChainBoundary X (d + 1)) hw
    rw [singularChainBoundary_singularChainBoundary, map_sub, map_sub, map_sub, map_zero] at h
    rw [show singularChainBoundary X (d + 1) u =
      -singularChainBoundary X (d + 1) c₁ + singularChainBoundary X (d + 1) c₂ from
      (sub_eq_zero.1 h.symm).symm.trans (by abel)]
    exact Submodule.add_mem_sup (neg_mem hb₁) hb₂
  obtain ⟨g, -, uA, huA, uB, huB, hg⟩ := exists_add_add_boundary_of_mem_singularChainsIn_union
    (n := d + 1) hA.isClosed.isOpen_compl hB.isClosed.isOpen_compl hu hdu
  obtain ⟨b, hbwg⟩ : ∃ b : singularChain X (d + 1),
      b = singularChainBoundary X (d + 1 + 1) (w + g) := ⟨_, rfl⟩
  have hb' : b = (0 - (c₁ - c₂) - u) + (u - uA - uB) :=
    hbwg.trans ((map_add _ w g).trans (congrArg₂ (· + ·) hw hg))
  have e : c₁ + uA = c₂ - uB - b := by
    rw [hb']
    abel
  have hz : singularChainBoundary X (d + 1) (c₁ + uA) = 0 := by
    refine eq_zero_of_mem_singularChainsIn_of_disjoint (S := Aᶜ) (T := Bᶜ) ?_ ?_ ?_
    · rw [disjoint_iff_inter_eq_empty, ← compl_union, hAB, compl_univ]
    · rw [map_add]
      exact add_mem hb₁ (singularChainBoundary_mem_singularChainsIn (n := d + 1) huA)
    · rw [e, map_sub, map_sub, hbwg, singularChainBoundary_singularChainBoundary, sub_zero]
      exact sub_mem hb₂ (singularChainBoundary_mem_singularChainsIn (n := d + 1) huB)
  refine ⟨c₁ + uA, hz, fun x c hc => ?_⟩
  have hgen : GeneratesAt (c₁ + uA) x := by
    have hzx : singularChainBoundary X (d + 1) (c₁ + uA) ∈ singularChainsIn X {x}ᶜ d := by
      rw [hz]
      exact zero_mem _
    rcases hAB.symm.subset (mem_univ x) with hx | hx
    · refine (h₁ x hx).of_homologousRel ⟨0, uA, singularChainsIn_mono
        (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ huA, ?_⟩ hzx
      rw [map_zero]
      abel
    · refine (h₂ x hx).of_homologousRel ⟨-(w + g), -uB, neg_mem (singularChainsIn_mono
        (compl_subset_compl.2 (singleton_subset_iff.2 hx)) _ huB), ?_⟩ hzx
      rw [map_neg, ← hbwg, e]
      abel
  exact hgen.2 c hc

end FarTopology.Rank

end
