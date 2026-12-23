import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.Band

/-!
# Closed strips of bands

A band in a marked surface whose ends shrink to two marked points maps closed sets of bounded
height to closed sets of the punctured surface.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon.MarkedSurface

variable {S : MarkedSurface}

/-- A map of the plane that shrinks to marked points at both ends has closed image in the
punctured surface on closed sets of bounded height. -/
theorem isClosed_preimage_image_of_tendsto {f : ℝ × ℝ → S.carrier} (hf : Continuous f)
    {p q : S.carrier} (hp : p ∈ S.marked) (hq : q ∈ S.marked)
    (hl : Tendsto f (atBot ×ˢ (⊤ : Filter ℝ)) (𝓝 p))
    (hr : Tendsto f (atTop ×ˢ (⊤ : Filter ℝ)) (𝓝 q))
    {A : Set (ℝ × ℝ)} (hA : IsClosed A) {c d : ℝ} (hAt : ∀ z ∈ A, z.2 ∈ Icc c d) :
    IsClosed (Subtype.val ⁻¹' (f '' A) : Set S.punctured) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  obtain ⟨u, v, hu, hv, hxu, hxv, huv⟩ :=
    t2_separation (show (x : S.carrier) ≠ p from fun e => x.2 (e ▸ hp))
  obtain ⟨u', v', hu', hv', hxu', hxv', huv'⟩ :=
    t2_separation (show (x : S.carrier) ≠ q from fun e => x.2 (e ▸ hq))
  obtain ⟨P, hP, Q, hQ, hPQ⟩ := mem_prod_iff.1 (hl (hv.mem_nhds hxv))
  obtain ⟨P', hP', Q', hQ', hPQ'⟩ := mem_prod_iff.1 (hr (hv'.mem_nhds hxv'))
  obtain rfl : Q = univ := mem_top.1 hQ
  obtain rfl : Q' = univ := mem_top.1 hQ'
  obtain ⟨m, hm⟩ := mem_atBot_sets.1 hP
  obtain ⟨n, hn⟩ := mem_atTop_sets.1 hP'
  have hK : IsCompact (A ∩ Icc m n ×ˢ Icc c d) :=
    (isCompact_Icc.prod isCompact_Icc).inter_left hA
  by_contra hxA
  have hopen : IsOpen (u ∩ u' ∩ (f '' (A ∩ Icc m n ×ˢ Icc c d))ᶜ) :=
    (hu.inter hu').inter (hK.image hf).isClosed.isOpen_compl
  have hxm : (x : S.carrier) ∈ u ∩ u' ∩ (f '' (A ∩ Icc m n ×ˢ Icc c d))ᶜ := by
    refine ⟨⟨?_, ?_⟩, fun ⟨z, hz, hzx⟩ => hxA ⟨z, hz.1, hzx⟩⟩ <;> assumption
  obtain ⟨y, ⟨⟨hyu, hyu'⟩, hyK⟩, z, hz, hzy⟩ :=
    mem_closure_iff.1 hx _ (hopen.preimage continuous_subtype_val) hxm
  rcases lt_or_ge z.1 m with hzm | hzm
  · exact disjoint_left.1 huv hyu
      (hzy ▸ hPQ (show z ∈ P ×ˢ (univ : Set ℝ) from ⟨hm _ hzm.le, mem_univ _⟩) : _ ∈ v)
  rcases lt_or_ge n z.1 with hzn | hzn
  · exact disjoint_left.1 huv' hyu'
      (hzy ▸ hPQ' (show z ∈ P' ×ˢ (univ : Set ℝ) from ⟨hn _ hzn.le, mem_univ _⟩) : _ ∈ v')
  · exact hyK ⟨z, ⟨hz, ⟨hzm, hzn⟩, hAt z hz⟩, hzy⟩

end Canon.MarkedSurface

end
