/-
The surface of the tubes of a link with tunnels, cut along a complete system of circles.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LinkFrames

/-!
# The surface of a link with tunnels, cut along circles

The surface of the tubes of a link of two components with tunnels stays connected when it is cut
along one curve of each torus and the middle circles of all tunnels but one.

## Main results

* `RefinedNotions.isConnected_frontier_sdiff`: the cut surface is connected.
-/

noncomputable section

open Set Filter Function
open scoped Manifold ContDiff Topology

namespace RefinedNotions

open FloerAnalysis.Link Manifold3 Manifold3.TunnelFilling
open FloerAnalysis.Surgery (abs_endHeight endHeight sidePoint sidePoint_injective
  continuous_sidePoint tunnelSide_eq)

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {M : Canon.ClosedOrientedManifold 3} {t : ℕ} {L : Knot.Link (𝓡 3) M.carrier 2}
  {T : Knot.Tube L} {φ : Fin t → E3 → M.carrier} {c : Fin t × Bool → Fin 2}
  {Γ : Fin 2 → Set M.carrier}

/-- **The surface cut along a complete system**: one curve on each torus that does not separate it,
and the middle circles of all tunnels but one, which joins the tori. -/
theorem isConnected_frontier_sdiff (hφ : IsTunnelCharts T.closedTube φ)
    (hc : ∀ x (q : E3), q 2 = endHeight x.2 → φ x.1 q ∈ T.boundaryTorus (c x))
    (hΓ : ∀ i, Γ i ⊆ T.boundaryTorus i) (hm : ∀ i j, Disjoint (Γ i) (range (φ j)))
    (hi : ∀ i, IsConnected (T.boundaryTorus i \ Γ i)) {j₀ : Fin t}
    (hj₀ : c (j₀, false) ≠ c (j₀, true)) :
    IsConnected (frontier (linkBody T φ) \
      ((⋃ i, Γ i) ∪ ⋃ j : {j // j ≠ j₀}, range fun u : Circle => φ j (sidePoint 0 u))) := by
  let R : Set M.carrier := range fun u : Circle => φ j₀ (sidePoint 0 u)
  have hfr : ∀ j {z : ℝ} (u : Circle), |z| < 1 → φ j (sidePoint z u) ∈ frontier (linkBody T φ) :=
    fun j z u hz => by
      rw [frontier_linkBody hφ, tunnelSide_eq]
      exact Or.inr (mem_iUnion.2 ⟨j, _, ⟨(z, u), ⟨abs_lt.1 hz, mem_univ _⟩, rfl⟩, rfl⟩)
  have hmid : ∀ {j j' : Fin t} {z : ℝ} {u u' : Circle}, |z| < 1 →
      φ j (sidePoint z u) = φ j' (sidePoint 0 u') → j = j' ∧ z = 0 := fun {j j' z u u'} hz h => by
    obtain rfl : j = j' := by
      by_contra hne
      exact disjoint_left.1 (hφ.2.1 hne) ⟨_, rfl⟩ ⟨_, h.symm⟩
    exact ⟨rfl, (sidePoint_injective hz.le ((hφ.1 j).2 h)).1⟩
  have hR : ∀ b (u : Circle), φ j₀ (sidePoint 0 u) ∈ closure (linkPiece T φ Γ c (c (j₀, b))) := by
    intro b u
    have h1 : Continuous fun z : ℝ => ((endHeight b * z, u) : ℝ × Circle) :=
      (continuous_const.mul continuous_id).prodMk continuous_const
    have hcont := (isOpenEmbedding_tunnel hφ j₀).continuous.comp (continuous_sidePoint.comp h1)
    have hlim := (hcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    simp only [comp_apply, mul_zero] at hlim
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with z hz
    have hz1 : |endHeight b * z| < 1 := by
      rw [abs_mul, abs_endHeight, one_mul, abs_of_pos hz.1]
      exact hz.2
    refine ⟨⟨hfr j₀ u hz1, Or.inr (mem_iUnion.2 ⟨⟨(j₀, b), rfl⟩, (endHeight b * z, u),
      ⟨?_, mem_univ _⟩, rfl⟩)⟩, ?_⟩
    · cases b <;> simp [halfHeights, endHeight, hz.1.le, hz.2.le]
    · rintro (h | h)
      · obtain ⟨i, h⟩ := mem_iUnion.1 h
        exact disjoint_left.1 (hm i j₀) h (mem_range_self _)
      · obtain ⟨j, u', h⟩ := mem_iUnion.1 h
        have h0 := (hmid hz1 h.symm).2
        exact (mul_ne_zero (abs_pos.1 ((abs_endHeight b).symm ▸ one_pos)) hz.1.ne') h0
  have hset : frontier (linkBody T φ) \
      ((⋃ i, Γ i) ∪ ⋃ j : {j // j ≠ j₀}, range fun u : Circle => φ j (sidePoint 0 u)) =
      (linkPiece T φ Γ c (c (j₀, false)) ∪ R) ∪ (linkPiece T φ Γ c (c (j₀, true)) ∪ R) := by
    refine subset_antisymm ?_ ?_
    · rintro x ⟨hx, hn⟩
      by_cases hxR : x ∈ R
      · exact Or.inl (Or.inr hxR)
      have hx' : x ∈ frontier (linkBody T φ) \ surfaceCuts φ Γ := ⟨hx, fun h => h.elim
        (fun h => hn (Or.inl h)) fun h => by
          obtain ⟨j, hj⟩ := mem_iUnion.1 h
          rcases eq_or_ne j j₀ with rfl | hne
          · exact hxR hj
          · exact hn (Or.inr (mem_iUnion.2 ⟨⟨j, hne⟩, hj⟩))⟩
      rw [frontier_sdiff_surfaceCuts (c := c) hφ] at hx'
      obtain ⟨i, h⟩ := mem_iUnion.1 hx'
      obtain rfl | rfl : i = c (j₀, false) ∨ i = c (j₀, true) := by omega
      · exact Or.inl (Or.inl h)
      · exact Or.inr (Or.inl h)
    · have h1 : ∀ i, linkPiece T φ Γ c i ∪ R ⊆ frontier (linkBody T φ) \
          ((⋃ i, Γ i) ∪ ⋃ j : {j // j ≠ j₀}, range fun u : Circle => φ j (sidePoint 0 u)) := by
        rintro i x (⟨⟨h, -⟩, hn⟩ | ⟨u, rfl⟩)
        · exact ⟨h, fun h' => hn (h'.imp id fun h' => (iUnion_subset fun j : {j // j ≠ j₀} =>
            subset_iUnion (fun j => range fun u : Circle => φ j (sidePoint 0 u)) j.1) h')⟩
        · refine ⟨hfr j₀ u (by simp), ?_⟩
          rintro (h | h)
          · obtain ⟨i, h⟩ := mem_iUnion.1 h
            exact disjoint_left.1 (hm i j₀) h (mem_range_self _)
          · obtain ⟨j, u', h⟩ := mem_iUnion.1 h
            exact j.2 (hmid (by simp) h).1
      exact union_subset (h1 _) (h1 _)
  have hP : ∀ b, IsPreconnected (linkPiece T φ Γ c (c (j₀, b)) ∪ R) := fun b =>
    (isPreconnected_linkPiece hφ hc hΓ hm (hi _)).subset_closure subset_union_left
      (union_subset subset_closure (range_subset_iff.2 (hR b)))
  rw [hset]
  exact ⟨⟨_, Or.inl (Or.inr (mem_range_self 1))⟩,
    (hP false).union _ (Or.inr (mem_range_self 1)) (Or.inr (mem_range_self 1)) (hP true)⟩

end RefinedNotions

end
