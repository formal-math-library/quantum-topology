/-
Banded graphs in open subsets of surfaces.
-/
import Canon.Lemmas.Manifold.Orientation.OpensMap
import Canon.Skein.StripGraph

/-!
# Banded graphs in open subsets

A banded graph of a surface which lies in an open subset is one of this subset.

## Main definitions and results

* `Skein.StripGraph.restrictOpens`: the banded graph of the open subset.
* `Skein.StripGraph.support_restrictOpens`: its support.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace

noncomputable section

namespace Skein.StripGraph

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  {nV nE : ℕ} (G : StripGraph F nV nE)

theorem disc_subset_support (v : Fin nV) : G.disc v ⊆ G.support :=
  (subset_iUnion G.disc v).trans subset_union_left

theorem strip_mem_support (e : Fin nE) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    G.strip e p ∈ G.support :=
  Or.inr (mem_iUnion.2 ⟨e, p, hp, rfl⟩)

variable (U : Opens F) (hU : G.support ⊆ U)

open Classical in
/-- A strip of a banded graph as a map to an open subset. -/
def restrictStrip (e : Fin nE) (p : ℝ × ℝ) : U :=
  if h : G.strip e p ∈ U then ⟨_, h⟩ else ⟨_, hU (G.strip_mem_support e (p := (0, 0))
    ⟨by simp, by simp⟩)⟩

theorem coe_restrictStrip (e : Fin nE) {p : ℝ × ℝ} (hp : p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) :
    (G.restrictStrip U hU e p : F) = G.strip e p := by
  have h : G.strip e p ∈ U := hU (G.strip_mem_support e hp)
  rw [restrictStrip, dif_pos h]

/-- A banded graph of a surface which lies in an open subset, as one of this subset. -/
def restrictOpens : StripGraph U nV nE where
  ends := G.ends
  disc v := Subtype.val ⁻¹' G.disc v
  strip := G.restrictStrip U hU
  valence_le := G.valence_le
  disc_homeomorph v := by
    obtain ⟨e⟩ := G.disc_homeomorph v
    exact ⟨((Topology.IsEmbedding.subtypeVal.homeomorphImage _).trans (Homeomorph.setCongr
      (image_preimage_eq_of_subset (by
        rw [Subtype.range_coe]
        exact (G.disc_subset_support v).trans hU)))).trans e⟩
  disjoint_disc v w h := (G.disjoint_disc v w h).preimage _
  contMDiffOn_strip e p hp := Manifold.contMDiffWithinAt_opens_iff.2
    ((G.contMDiffOn_strip e p hp).congr (fun _ hy => G.coe_restrictStrip U hU e hy)
      (G.coe_restrictStrip U hU e hp))
  mfderivWithin_strip_injective e q hq := by
    have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) q :=
      ((uniqueDiffOn_Icc one_pos).prod (uniqueDiffOn_Icc (by norm_num)) q hq).uniqueMDiffWithinAt
    have hs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡 2) ∞ (G.restrictStrip U hU e)
        (Icc 0 1 ×ˢ Icc (-1) 1) q := Manifold.contMDiffWithinAt_opens_iff.2
      ((G.contMDiffOn_strip e q hq).congr (fun _ hy => G.coe_restrictStrip U hU e hy)
        (G.coe_restrictStrip U hU e hq))
    have h := G.mfderivWithin_strip_injective e q hq
    rw [← mfderivWithin_congr (fun _ hy => G.coe_restrictStrip U hU e hy)
      (G.coe_restrictStrip U hU e hq)] at h
    have h1 := mfderiv_comp_mfderivWithin q
      ((contMDiff_subtype_val (U := U) (n := ∞) (I := 𝓡 2)).mdifferentiableAt (by simp)
        (x := G.restrictStrip U hU e q))
      (hs.mdifferentiableWithinAt (by simp)) hu
    rw [show (fun y => (G.restrictStrip U hU e y : F)) = Subtype.val ∘ G.restrictStrip U hU e
      from rfl, h1] at h
    exact Function.Injective.of_comp h
  strip_injective e e' q hq q' hq' h := G.strip_injective e e' q hq q' hq' (by
    rw [← G.coe_restrictStrip U hU e hq, ← G.coe_restrictStrip U hU e' hq', h])
  strip_inter_disc e v := by
    have hb : ∀ b : Bool, ∀ s ∈ Icc (-1 : ℝ) 1,
        ((if b then 1 else 0, s) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
      fun b s hs => ⟨by cases b <;> simp, hs⟩
    ext x
    constructor
    · rintro ⟨⟨q, hq, rfl⟩, hx⟩
      have hx' : G.strip e q ∈ G.disc v := by rwa [← G.coe_restrictStrip U hU e hq]
      obtain ⟨b, hv, s, hs, h⟩ := (G.strip_inter_disc e v).subset ⟨⟨q, hq, rfl⟩, hx'⟩
      refine ⟨b, hv, s, hs, Subtype.ext ?_⟩
      rw [G.coe_restrictStrip U hU e hq, G.coe_restrictStrip U hU e (hb b s hs), h]
    · rintro ⟨b, hv, s, hs, rfl⟩
      refine ⟨⟨_, hb b s hs, rfl⟩, ?_⟩
      rw [mem_preimage, G.coe_restrictStrip U hU e (hb b s hs)]
      exact ((G.strip_inter_disc e v).superset ⟨b, hv, s, hs, rfl⟩).2

theorem support_restrictOpens :
    (G.restrictOpens U hU).support = Subtype.val ⁻¹' G.support := by
  ext x
  refine or_congr (by simp [restrictOpens]) ?_
  simp only [mem_iUnion]
  refine exists_congr fun e => ⟨?_, ?_⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, (G.coe_restrictStrip U hU e hq).symm⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, Subtype.ext ((G.coe_restrictStrip U hU e hq).trans h)⟩

end Skein.StripGraph
