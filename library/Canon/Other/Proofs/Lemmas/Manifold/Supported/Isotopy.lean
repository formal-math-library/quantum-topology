import Canon.Other.Proofs.Lemmas.Manifold.SquareAlexander

/-!
# Isotopies of a marked surface supported in the image of a plane region

A motion of the plane that is the identity outside a region is transported to the surface by a map
of a compact set that embeds the region as an open set and sends the rest of the compact set off
its image. The result is isotopic to the identity relative to the marked points.
-/

noncomputable section

open Set Function
open scoped unitInterval Topology

namespace Canon

variable {S : MarkedSurface}

/-- A motion of the plane supported in `U` is carried by `G`, which embeds `U` as an open set of
the surface, to an isotopy supported in the image of `U`. It fixes the marked points when the
motion fixes the points over them. -/
theorem exists_isIsotopicToId_of_supported {K U : Set ℂ} (hK : IsCompact K) (hUK : U ⊆ K)
    {G : ℂ → S.carrier} (hG : ContinuousOn G K) (hGi : InjOn G U) (hGo : IsOpen (G '' U))
    (hoff : ∀ z ∈ K, z ∉ U → G z ∉ G '' U) {H : I → ℂ → ℂ}
    (hH : Continuous fun p : I × ℂ => H p.1 p.2) (hHb : ∀ t, Bijective (H t))
    (hH₀ : ∀ x, H 0 x = x) (hfix : ∀ t x, x ∉ U → H t x = x)
    (hmarked : ∀ t, ∀ z ∈ U, G z ∈ S.marked → H t z = z) :
    ∃ φ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId φ ∧
      (∀ x ∉ G '' U, φ x = x) ∧ ∀ z ∈ K, φ (G z) = G (H 1 z) := by
  classical
  have hHU : ∀ t, ∀ z ∈ U, H t z ∈ U := fun t z hz => by
    by_contra h
    have := hfix t _ h
    rw [(hHb t).1 this] at h
    exact h hz
  have hHK : ∀ t, ∀ z ∈ K, H t z ∈ K := fun t z hz => by
    by_cases h : z ∈ U
    · exact hUK (hHU t z h)
    · rwa [hfix t z h]
  let Φ : I → S.carrier → S.carrier := fun t x =>
    if x ∈ G '' U then G (H t (invFunOn G U x)) else x
  have hin : ∀ t z, z ∈ K → Φ t (G z) = G (H t z) := by
    intro t z hz
    by_cases h : z ∈ U
    · simp only [Φ, if_pos (mem_image_of_mem G h), hGi.leftInvOn_invFunOn h]
    · rw [hfix t z h]
      exact if_neg (hoff z hz h)
  have hout : ∀ t, ∀ x ∉ G '' U, Φ t x = x := fun t x hx => if_neg hx
  have hcont : Continuous fun p : I × S.carrier => Φ p.1 p.2 := by
    let P := (fun p : I × ℂ => (p.1, G p.2)) '' (univ ×ˢ K)
    have hKc : IsCompact (univ ×ˢ K : Set (I × ℂ)) := isCompact_univ.prod hK
    have hmap : ContinuousOn (fun p : I × ℂ => (p.1, G p.2)) (univ ×ˢ K) :=
      continuousOn_fst.prodMk (hG.comp continuousOn_snd fun p hp => hp.2)
    have hP : IsClosed P := (hKc.image_of_continuousOn hmap).isClosed
    have hcover : (univ : Set (I × S.carrier)) = P ∪ univ ×ˢ (G '' U)ᶜ := by
      refine subset_antisymm (fun p _ => ?_) (subset_univ _)
      by_cases hp : p.2 ∈ G '' U
      · obtain ⟨z, hz, e⟩ := hp
        exact Or.inl ⟨(p.1, z), ⟨trivial, hUK hz⟩, Prod.ext rfl e⟩
      · exact Or.inr ⟨trivial, hp⟩
    rw [← continuousOn_univ, hcover]
    refine ContinuousOn.union_of_isClosed ?_
      (continuousOn_snd.congr fun p hp => hout p.1 p.2 hp.2) hP
      (isClosed_univ.prod hGo.isClosed_compl)
    refine continuousOn_iff_isClosed.2 fun C hC => ?_
    have hg : ContinuousOn ((fun p : I × S.carrier => Φ p.1 p.2) ∘
        fun p : I × ℂ => (p.1, G p.2)) (univ ×ˢ K) :=
      (hG.comp hH.continuousOn fun p hp => hHK p.1 p.2 hp.2).congr fun p hp => hin _ _ hp.2
    obtain ⟨V, hV, hV'⟩ := continuousOn_iff_isClosed.1 hg C hC
    refine ⟨_, ((hKc.inter_left hV).image_of_continuousOn
      (hmap.mono inter_subset_right)).isClosed, ?_⟩
    rw [inter_eq_left.2 (image_mono inter_subset_right), ← hV', preimage_comp,
      image_preimage_inter]
  have hbij : ∀ t, Bijective (Φ t) := by
    intro t
    refine ⟨fun x y e => ?_, fun y => ?_⟩
    · by_cases hx : x ∈ G '' U <;> by_cases hy : y ∈ G '' U
      · obtain ⟨z, hz, rfl⟩ := hx
        obtain ⟨w, hw, rfl⟩ := hy
        rw [hin t z (hUK hz), hin t w (hUK hw)] at e
        rw [(hHb t).1 (hGi (hHU t z hz) (hHU t w hw) e)]
      · obtain ⟨z, hz, rfl⟩ := hx
        rw [hin t z (hUK hz), hout t y hy] at e
        exact absurd ⟨_, hHU t z hz, e⟩ hy
      · obtain ⟨w, hw, rfl⟩ := hy
        rw [hin t w (hUK hw), hout t x hx] at e
        exact absurd ⟨_, hHU t w hw, e.symm⟩ hx
      · rwa [hout t x hx, hout t y hy] at e
    · by_cases hy : y ∈ G '' U
      · obtain ⟨w, hw, rfl⟩ := hy
        obtain ⟨z, rfl⟩ := (hHb t).2 w
        have hz : z ∈ U := by
          by_contra hn
          rw [hfix t z hn] at hw
          exact hn hw
        exact ⟨G z, hin t z (hUK hz)⟩
      · exact ⟨y, hout t y hy⟩
  have h₁ : Continuous (Φ 1) := hcont.comp (continuous_const.prodMk continuous_id)
  refine ⟨(show Continuous (Equiv.ofBijective (Φ 1) (hbij 1)) from h₁).homeoOfEquivCompactToT2,
    MarkedSurface.isIsotopicToId_of_bijective Φ hcont hbij (fun x => ?_) (fun x => rfl)
      fun t p hp => ?_, hout 1, fun z hz => hin 1 z hz⟩
  · by_cases hx : x ∈ G '' U
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hin 0 z (hUK hz), hH₀]
    · exact hout 0 x hx
  · by_cases hx : p ∈ G '' U
    · obtain ⟨z, hz, rfl⟩ := hx
      rw [hin t z (hUK hz), hmarked t z hz hp]
    · exact hout t p hx

end Canon
