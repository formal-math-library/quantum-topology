import Canon.Lemmas.Skein.ComponentCount
import Canon.Lemmas.Skein.SameBands.AnnulusCore
import Canon.Lemmas.Skein.TwistedBandFamily
import Canon.Skein.Framing

/-!
# The link framed by a framed link is unique up to isotopy

The annuli of a framed link have many central curves. The links that they form, which are those
framed by it, are isotopic inside the annuli.

## Main results

* `Skein.FramedLink.IsFramingOf.exists_isotopy`: two links framed by one framed link are
  isotopic inside it.
-/

open Set
open scoped Manifold

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **Any two links framed by one framed link are isotopic inside it**: their components are the
first and the last curves of smooth families of embedded closed curves inside the framed link, which
are disjoint at every time. -/
theorem FramedLink.IsFramingOf.exists_isotopy {L : FramedLink I M} {K K' : Set M}
    (h : L.IsFramingOf K) (h' : L.IsFramingOf K') :
    ∃ (n : ℕ) (c : Fin n → ℝ → ℝ → M), (∀ i, IsCorePath I (L : Set M) (c i)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, Pairwise fun i j => Disjoint (range (c i u)) (range (c j u))) ∧
      ⋃ i, range (c i 0) = K ∧ ⋃ i, range (c i 1) = K' := by
  obtain ⟨_, _, n, b, hb, hL, rfl⟩ := h
  obtain ⟨-, -, n', b', hb', hL', rfl⟩ := h'
  have hB := hb.isTwistedBandFamily
  have hB' := hb'.isTwistedBandFamily
  have hs := (bandSet_comp_div_two_pi b).trans (hL.symm.trans
    (hL'.trans (bandSet_comp_div_two_pi b').symm))
  rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at hs
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv hB.isConnected_band
    (fun i => (hB.isCompact_band i).isClosed) hB.pairwise_disjoint_band hB'.isConnected_band
    (fun i => (hB'.isCompact_band i).isClosed) hB'.pairwise_disjoint_band hs
  choose κ c hκ hc hc0 hc1 using fun i => hB.exists_isCorePath_of_periodic hB' (he i) fun s u => by
    rw [add_div, div_self Real.two_pi_pos.ne']
    exact hb.2.1 i _ u
  have hπ := Real.two_pi_pos.ne'
  refine ⟨n, c, fun i => (hc i).mono ?_, fun u hu i j hij => ?_, ?_, ?_⟩
  · rw [hL, ← bandSet_comp_div_two_pi b, bandSet_eq_iUnion]
    exact subset_iUnion _ i
  · refine (hB.pairwise_disjoint_band hij).mono ?_ ?_ <;> rintro _ ⟨s, rfl⟩
    · exact (((hc i).2 u hu).2.2.2 s).2
    · exact (((hc j).2 u hu).2.2.2 s).2
  · ext x
    simp only [mem_iUnion, mem_range, hc0, mem_ofPred_eq]
    exact exists_congr fun i => ⟨fun ⟨s, hs⟩ => ⟨_, hs⟩, fun ⟨s, hs⟩ =>
      ⟨2 * Real.pi * s, by rwa [mul_div_cancel_left₀ _ hπ]⟩⟩
  · ext x
    simp only [mem_iUnion, mem_range, hc1, mem_ofPred_eq]
    refine ⟨fun ⟨i, s, hs⟩ => ⟨e i, _, hs⟩, fun ⟨i, s, hs⟩ =>
      ⟨e.symm i, κ (e.symm i) * (2 * Real.pi * s), ?_⟩⟩
    rcases hκ (e.symm i) with h | h <;> simp [h, mul_div_cancel_left₀ _ hπ, hs]

end Skein
