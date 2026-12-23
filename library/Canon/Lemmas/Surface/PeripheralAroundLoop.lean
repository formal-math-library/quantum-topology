/-
A loop around a puncture is a peripheral loop of the punctured surface.
-/
import Canon.Lemmas.Surface.PuncturedDisc
import Canon.Surface.Peripheral
import Canon.Surface.PeripheralAround
import Mathlib.Topology.Separation.Hausdorff

/-!
# Loops around a puncture are peripheral loops

Let `ι : S → Sbar` be an embedding, the punctures being the points which it misses.  A subset of
`S` whose image is a small loop around a puncture bounds in `S` a closed disc without one interior
point, which a Möbius transformation of the disc moves to the centre: so it is a peripheral loop.

## Main results

* `Surface.IsPeripheralLoopAround.isPeripheralLoop`.
-/

open Topology Set Metric

namespace Surface

variable {S Sbar : Type*} [TopologicalSpace S] [TopologicalSpace Sbar]

/-- A loop around a puncture of a punctured surface is a peripheral loop of it. -/
theorem IsPeripheralLoopAround.isPeripheralLoop [T2Space Sbar] {ι : S → Sbar} (hι : IsEmbedding ι)
    {v : Sbar} {C : Set S} (h : IsPeripheralLoopAround (range ι)ᶜ v (ι '' C)) :
    IsPeripheralLoop C := by
  obtain ⟨hv, f, hf, hfC, ⟨z₀, hz₀, rfl⟩, hsub⟩ := h
  have hz₀' : ‖(z₀ : ℂ)‖ < 1 := hz₀
  have hneg : ‖-(z₀ : ℂ)‖ < 1 := by rwa [norm_neg]
  have hle : ∀ z : closedBall (0 : ℂ) 1, ‖(z : ℂ)‖ ≤ 1 := fun z =>
    mem_closedBall_zero_iff.1 z.2
  let m : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨PuncturedDisc.moebius z₀ z,
      mem_closedBall_zero_iff.2 (PuncturedDisc.norm_moebius_le_one hz₀' (hle z))⟩
  let m' : closedBall (0 : ℂ) 1 → closedBall (0 : ℂ) 1 := fun z =>
    ⟨PuncturedDisc.moebius (-(z₀ : ℂ)) z,
      mem_closedBall_zero_iff.2 (PuncturedDisc.norm_moebius_le_one hneg (hle z))⟩
  have hm' : ∀ z, m' (m z) = z := fun z =>
    Subtype.ext (PuncturedDisc.moebius_neg_moebius hz₀' (hle z))
  have hm : ∀ z, m (m' z) = z := fun z => by
    refine Subtype.ext ?_
    have := PuncturedDisc.moebius_neg_moebius hneg (hle z)
    rwa [neg_neg] at this
  have hmc : Continuous m :=
    Continuous.subtype_mk
      (continuousOn_iff_continuous_domRestrict.1 (PuncturedDisc.continuousOn_moebius hz₀')) _
  have hme : IsEmbedding m :=
    (hmc.isClosedEmbedding (Function.LeftInverse.injective hm')).isEmbedding
  have hm0 : ∀ z : closedBall (0 : ℂ) 1, m z = z₀ ↔ (z : ℂ) = 0 := fun z => by
    rw [← PuncturedDisc.moebius_eq_iff hz₀' (hle z)]
    exact Subtype.ext_iff
  let incl : ↥(closedBall (0 : ℂ) 1 \ {0}) → closedBall (0 : ℂ) 1 := fun z => ⟨z, z.2.1⟩
  have hincl : IsEmbedding incl :=
    IsEmbedding.of_comp (by fun_prop) continuous_subtype_val IsEmbedding.subtypeVal
  have hmem : ∀ z : ↥(closedBall (0 : ℂ) 1 \ {0}), ∃ y, ι y = f (m (incl z)) := fun z => by
    by_contra hz
    exact z.2.2 ((hm0 (incl z)).1 (hf.injective (hsub ⟨mem_range_self _, hz⟩)))
  choose g hg using hmem
  have hge : IsEmbedding g := by
    have h1 : IsEmbedding (ι ∘ g) := by
      rw [show ι ∘ g = f ∘ m ∘ incl from funext hg]
      exact hf.comp (hme.comp hincl)
    exact IsEmbedding.of_comp (hι.continuous_iff.2 h1.continuous) hι.continuous h1
  refine ⟨g, ⟨hge, ?_⟩, ?_⟩
  · have hr : range g = ι ⁻¹' range f := by
      refine Subset.antisymm ?_ fun y hy => ?_
      · rintro _ ⟨z, rfl⟩
        exact ⟨m (incl z), (hg z).symm⟩
      obtain ⟨u, hu⟩ := hy
      have h0 : (m' u : ℂ) ≠ 0 := fun h0 => by
        have h1 := (hm0 (m' u)).2 h0
        rw [hm] at h1
        exact hv ⟨y, hu.symm.trans (congrArg f h1)⟩
      refine ⟨⟨m' u, (m' u).2, h0⟩, hι.injective ((hg _).trans ?_)⟩
      rw [show incl ⟨m' u, (m' u).2, h0⟩ = m' u from rfl, hm, hu]
    rw [hr]
    exact (isCompact_range hf.continuous).isClosed.preimage hι.continuous
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      have h1 : f (m (incl z)) ∈ ι '' C := hfC ▸ mem_image_of_mem f
        ((PuncturedDisc.norm_moebius_eq_one_iff hz₀' (hle (incl z))).2 hz)
      obtain ⟨y, hy, he⟩ := h1
      rwa [← hι.injective (he.trans (hg z).symm)]
    · intro hy
      obtain ⟨u, hu, huy⟩ := hfC.symm.subset (mem_image_of_mem ι hy)
      have hu1 : ‖(m' u : ℂ)‖ = 1 :=
        (PuncturedDisc.norm_moebius_eq_one_iff hneg (hle u)).2 hu
      have h0 : (m' u : ℂ) ≠ 0 := fun h0 => by
        rw [h0, norm_zero] at hu1
        exact zero_ne_one hu1
      refine ⟨⟨m' u, (m' u).2, h0⟩, hu1, hι.injective ((hg _).trans ?_)⟩
      rw [show incl ⟨m' u, (m' u).2, h0⟩ = m' u from rfl, hm, huy]

end Surface
