/-
Isotopic graphs in the disc.
-/
import Canon.Lemmas.Skein.Spider.Drawing.DiscIsotopy
import Mathlib.Topology.OpenPartialHomeomorph.Composition

/-!
# Isotopic graphs in the disc

Sets in the closed disc are isotopic relative to the rim when a homeomorphism of the plane that does
not move the points off the open disc carries them onto each other.  Such a homeomorphism carries
bipartite webs to bipartite webs and non-elliptic ones to non-elliptic ones.

## Main results

* `Kuperberg.isIsotopicRelBoundary_iff_exists_homeomorph`: isotopy relative to the rim.
* `Kuperberg.IsA2NonEllipticWeb.of_isotopic`: isotopic webs are both non-elliptic.
-/

open Set Metric Topology

namespace Kuperberg

variable {G H Γ : Set ℂ} {x : ℂ} {h : ℂ ≃ₜ ℂ}

/-- A homeomorphism of the plane that does not move the points off the open disc preserves it. -/
theorem norm_lt_one_iff (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) (z : ℂ) : ‖h z‖ < 1 ↔ ‖z‖ < 1 := by
  refine not_iff_not.1 ⟨fun hz => ?_, fun hz => ?_⟩
  · rwa [h.injective (hh _ (not_lt.1 hz))] at hz
  · rwa [hh z (not_lt.1 hz)]

/-- The closed disc is preserved, too. -/
theorem norm_le_one_iff (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) (z : ℂ) : ‖h z‖ ≤ 1 ↔ ‖z‖ ≤ 1 := by
  rcases lt_or_ge ‖z‖ 1 with hz | hz
  · exact iff_of_true ((norm_lt_one_iff hh z).2 hz).le hz.le
  · rw [hh z hz]

/-- The part of an image on the rim. -/
theorem image_inter_sphere (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) (A : Set ℂ) :
    h '' A ∩ sphere 0 1 = A ∩ sphere 0 1 := by
  ext z
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hz⟩
    have := h.injective (hh _ (mem_sphere_zero_iff_norm.1 hz).ge)
    rw [this] at hz ⊢
    exact ⟨hx, hz⟩
  · rintro ⟨hx, hz⟩
    exact ⟨⟨z, hx, hh z (mem_sphere_zero_iff_norm.1 hz).ge⟩, hz⟩

/-- The inverse homeomorphism. -/
theorem symm_apply_of_le_norm (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) (z : ℂ) (hz : 1 ≤ ‖z‖) :
    h.symm z = z :=
  h.symm_apply_eq.2 (hh z hz).symm

/-- Isotopy relative to the rim: a homeomorphism of the plane that does not move the points off the
open disc carries one set onto the other. -/
theorem isIsotopicRelBoundary_iff_exists_homeomorph {G' : Set ℂ} (hG : G ⊆ closedBall 0 1) :
    IsIsotopicRelBoundary G G' ↔ ∃ h : ℂ ≃ₜ ℂ, (∀ z, 1 ≤ ‖z‖ → h z = z) ∧ h '' G = G' := by
  rw [isIsotopicRelBoundary_iff]
  constructor
  · rintro ⟨k, hk, rfl⟩
    have hk' : ∀ x : closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ = 1 → k.symm x = x := fun x hx =>
      k.symm_apply_eq.2 (hk x hx).symm
    have hc : ∀ k : closedBall (0 : ℂ) 1 ≃ₜ closedBall (0 : ℂ) 1,
        Continuous (AlexanderTrick.ext k) := fun k =>
      continuous_id.add (AlexanderTrick.continuous_disp k.continuous)
    refine ⟨⟨⟨AlexanderTrick.ext k, AlexanderTrick.ext k.symm, fun z => ?_, fun z => ?_⟩, hc k,
      hc k.symm⟩, fun z hz => AlexanderTrick.ext_of_one_le hk hz, Subset.antisymm ?_ ?_⟩
    · rw [← AlexanderTrick.ext_comp hk' hk, k.symm_comp_self, AlexanderTrick.ext_id]
    · rw [← AlexanderTrick.ext_comp hk hk', k.self_comp_symm, AlexanderTrick.ext_id]
    · rintro - ⟨z, hz, rfl⟩
      exact ⟨⟨z, hG hz⟩, hz,
        (AlexanderTrick.ext_of_norm_le k (mem_closedBall_zero_iff.1 (hG hz))).symm⟩
    · rintro - ⟨x, hx, rfl⟩
      exact ⟨x, hx, AlexanderTrick.ext_of_norm_le k (mem_closedBall_zero_iff.1 x.2)⟩
  · rintro ⟨h, hh, rfl⟩
    refine ⟨h.subtype fun z => ?_, fun x hx => Subtype.ext (hh x hx.ge), Subset.antisymm ?_ ?_⟩
    · rw [mem_closedBall_zero_iff, mem_closedBall_zero_iff, norm_le_one_iff hh]
    · rintro - ⟨z, hz, rfl⟩
      exact ⟨⟨z, hG hz⟩, hz, rfl⟩
    · rintro - ⟨x, hx, rfl⟩
      exact ⟨x, hx, rfl⟩

/-- Isotopy relative to the rim is reflexive on sets in the disc. -/
theorem IsIsotopicRelBoundary.refl (hG : G ⊆ closedBall 0 1) : IsIsotopicRelBoundary G G :=
  (isIsotopicRelBoundary_iff_exists_homeomorph hG).2 ⟨.refl _, fun _ _ => rfl, image_id _⟩

/-- Isotopy relative to the rim is symmetric on sets in the disc. -/
theorem IsIsotopicRelBoundary.symm {G' : Set ℂ} (hG : G ⊆ closedBall 0 1)
    (h : IsIsotopicRelBoundary G G') : IsIsotopicRelBoundary G' G := by
  obtain ⟨k, hh, rfl⟩ := (isIsotopicRelBoundary_iff_exists_homeomorph hG).1 h
  refine (isIsotopicRelBoundary_iff_exists_homeomorph ?_).2
    ⟨k.symm, symm_apply_of_le_norm hh, by rw [← image_comp, k.symm_comp_self, image_id]⟩
  rintro - ⟨z, hz, rfl⟩
  rw [mem_closedBall_zero_iff, norm_le_one_iff hh]
  exact mem_closedBall_zero_iff.1 (hG hz)

/-- Isotopy relative to the rim is transitive on sets in the disc. -/
theorem IsIsotopicRelBoundary.trans {G' G'' : Set ℂ} (hG : G ⊆ closedBall 0 1)
    (hG' : G' ⊆ closedBall 0 1) (h : IsIsotopicRelBoundary G G')
    (h' : IsIsotopicRelBoundary G' G'') : IsIsotopicRelBoundary G G'' := by
  obtain ⟨k, hk, rfl⟩ := (isIsotopicRelBoundary_iff_exists_homeomorph hG).1 h
  obtain ⟨k', hk', rfl⟩ := (isIsotopicRelBoundary_iff_exists_homeomorph hG').1 h'
  exact (isIsotopicRelBoundary_iff_exists_homeomorph hG).2 ⟨k.trans k', fun z hz => by
    rw [Homeomorph.trans_apply, hk z hz, hk' z hz], image_comp k' k G⟩

/-- The local models of the image of a set. -/
theorem HasDiskModel.image (hx : HasDiskModel G H Γ x) (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) :
    HasDiskModel (h '' G) H Γ (h x) := by
  obtain ⟨e, hs, h₀, h₁, h₂⟩ := hx
  have key : ∀ A : Set ℂ, (h.symm.transOpenPartialHomeomorph e) ''
      (h '' A ∩ (h.symm.transOpenPartialHomeomorph e).source) = e '' (A ∩ e.source) := fun A => by
    ext w
    constructor
    · rintro ⟨-, ⟨⟨z, hz, rfl⟩, hz'⟩, rfl⟩
      have hz' : h.symm (h z) ∈ e.source := hz'
      rw [h.symm_apply_apply] at hz'
      exact ⟨z, ⟨hz, hz'⟩, by simp⟩
    · rintro ⟨z, ⟨hz, hz'⟩, rfl⟩
      exact ⟨h z, ⟨⟨z, hz, rfl⟩, by simpa using hz'⟩, by simp⟩
  have hB : h '' closedBall 0 1 = closedBall 0 1 := by
    ext z
    rw [← h.apply_symm_apply z, h.injective.mem_set_image, mem_closedBall_zero_iff,
      mem_closedBall_zero_iff, norm_le_one_iff hh]
  have h₃ := key (closedBall 0 1)
  rw [hB] at h₃
  exact ⟨h.symm.transOpenPartialHomeomorph e, by simpa using hs, by simpa using h₀, h₃.trans h₁,
    (key G).trans h₂⟩

/-- A point and its image have the same local models. -/
theorem hasDiskModel_image_iff (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) :
    HasDiskModel (h '' G) H Γ (h x) ↔ HasDiskModel G H Γ x := by
  refine ⟨fun hx => ?_, fun hx => hx.image hh⟩
  have := hx.image (h := h.symm) (symm_apply_of_le_norm hh)
  rwa [h.symm_apply_apply, ← image_comp, h.symm_comp_self, image_id] at this

/-- The edges of the image of a graph. -/
theorem diskEdges_image (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) :
    diskEdges (h '' G) = (fun C => h '' C) '' diskEdges G := by
  have hV : h '' G \ {x | ‖x‖ < 1 ∧ HasDiskModel (h '' G) univ diskTripod x} =
      h '' (G \ {x | ‖x‖ < 1 ∧ HasDiskModel G univ diskTripod x}) := by
    ext z
    rw [← h.apply_symm_apply z, mem_sdiff, h.injective.mem_set_image, h.injective.mem_set_image,
      mem_ofPred_eq, norm_lt_one_iff hh, hasDiskModel_image_iff hh]
    rfl
  ext C
  simp only [diskEdges, hV]
  constructor
  · rintro ⟨-, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, h.image_connectedComponentIn hx⟩
  · rintro ⟨-, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨h x, ⟨x, hx, rfl⟩, h.image_connectedComponentIn hx⟩

/-- The image of a trivalent graph. -/
theorem IsTrivalentDiskGraph.image (hG : IsTrivalentDiskGraph G) (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) :
    IsTrivalentDiskGraph (h '' G) := by
  refine ⟨?_, fun z hz => ?_⟩
  · rintro - ⟨z, hz, rfl⟩
    rw [mem_closedBall_zero_iff, norm_le_one_iff hh]
    exact mem_closedBall_zero_iff.1 (hG.1 hz)
  · obtain ⟨x, rfl⟩ := h.surjective z
    rw [mem_closedBall_zero_iff, norm_le_one_iff hh] at hz
    rcases hG.2 x (mem_closedBall_zero_iff.2 hz) with ⟨U, hU, hU'⟩ | ⟨hx, Γ, hΓ, hx'⟩ | ⟨hx, hx'⟩
    · refine .inl ⟨h '' U, h.isOpenMap.image_mem_nhds hU, ?_⟩
      rw [← image_inter h.injective, hU', image_empty]
    · exact .inr (.inl ⟨(norm_lt_one_iff hh x).2 hx, Γ, hΓ, hx'.image hh⟩)
    · exact .inr (.inr ⟨by rw [hh x hx.ge, hx], hx'.image hh⟩)

/-- The image of a bipartite web. -/
theorem IsA2BipartiteWeb.image {s : A2Strand} (hG : IsA2BipartiteWeb s G)
    (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) : IsA2BipartiteWeb s (h '' G) := by
  obtain ⟨h₁, h₂, χ, h₃, h₄⟩ := hG
  refine ⟨h₁.image hh, by rw [image_inter_sphere hh, h₂], χ ∘ h.symm, fun k => ?_, ?_⟩
  · have hk := (h₂.ge (mem_range_self k)).2
    rw [Function.comp_apply, symm_apply_of_le_norm hh _ (mem_sphere_zero_iff_norm.1 hk).ge, h₃]
  · rw [diskEdges_image hh]
    rintro - ⟨C, hC, rfl⟩
    have e : closure (h '' C) \ h '' C ∪ h '' C ∩ sphere 0 1 =
        h '' (closure C \ C ∪ C ∩ sphere 0 1) := by
      rw [image_union, image_sdiff h.injective, h.image_closure, image_inter_sphere hh]
      congr 1
      exact ((image_congr fun z hz => hh z (mem_sphere_zero_iff_norm.1 hz.2).ge).trans
        (image_id' _)).symm
    simp only [e]
    rintro - ⟨p, hp, rfl⟩
    obtain ⟨r, hr, hpr⟩ := h₄ C hC p hp
    exact ⟨h r, ⟨r, hr, rfl⟩, by simpa using hpr⟩

/-- The image of a non-elliptic web. -/
theorem IsA2NonEllipticWeb.image {s : A2Strand} (hG : IsA2NonEllipticWeb s G)
    (hh : ∀ z, 1 ≤ ‖z‖ → h z = z) : IsA2NonEllipticWeb s (h '' G) := by
  have hB : ball 0 1 \ h '' G = h '' (ball 0 1 \ G) := by
    ext z
    rw [← h.apply_symm_apply z, mem_sdiff, h.injective.mem_set_image, h.injective.mem_set_image,
      mem_ball_zero_iff, norm_lt_one_iff hh, mem_sdiff, mem_ball_zero_iff]
  refine ⟨hG.1.image hh, fun z hz hd => ?_⟩
  rw [hB] at hz hd ⊢
  obtain ⟨x, hx, rfl⟩ := hz
  rw [← h.image_connectedComponentIn hx, ← h.image_closure, disjoint_iff_inter_eq_empty,
    image_inter_sphere hh, ← disjoint_iff_inter_eq_empty] at hd
  refine (hG.2 x hx hd).trans_eq ?_
  rw [← h.image_connectedComponentIn hx, ← h.image_frontier, diskEdges_image hh,
    ← ncard_image_of_injective _ h.injective.image_injective]
  congr 1
  ext C
  constructor
  · rintro ⟨C, ⟨hC, hC'⟩, rfl⟩
    exact ⟨⟨C, hC, rfl⟩, image_mono hC'⟩
  · rintro ⟨⟨C, hC, rfl⟩, hC'⟩
    exact ⟨C, ⟨hC, (image_subset_image_iff h.injective).1 hC'⟩, rfl⟩

/-- Isotopic sets in the disc are both non-elliptic webs. -/
theorem IsA2NonEllipticWeb.of_isotopic {G' : Set ℂ} {s : A2Strand} (hG : IsA2NonEllipticWeb s G)
    (h : IsIsotopicRelBoundary G G') : IsA2NonEllipticWeb s G' := by
  obtain ⟨h, hh, rfl⟩ := (isIsotopicRelBoundary_iff_exists_homeomorph hG.1.1.1).1 h
  exact hG.image hh

end Kuperberg
