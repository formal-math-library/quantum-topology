/-
Parametrised relative framed links with collared rectangles are relative band germs.
-/
import Canon.Lemmas.Skein.BandGerm
import Canon.Lemmas.Skein.RelFibred.Basic
import Canon.Lemmas.Skein.Relative.EndCollar
import Canon.Lemmas.Skein.Relative.Push

/-!
# Collared relative framed links as relative band germs

A parametrisation of a relative framed link whose rectangles are collared at the charts of
framed points in standard position is a relative band germ (`Skein.RelFibred.IsRelBandGerm`).
This is how relative framed links are fed to the theory of shadows and values of relative band
germs.

## Main results

* `Skein.IsRelLinkParam.isRelBandGerm`: a collared parametrisation of a relative framed link is
  a relative band germ.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Skein

open RelFibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [T2Space W] [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)} {δ : ℝ}
  {N : Set W} {n m : ℕ}

/-- **A collared parametrisation of a relative framed link is a relative band germ.**  Let the
framed points `ξ i` be in standard position at the charts `χ i`, and let `b`, `a` parametrise a
relative framed link whose rectangles are collared of size `δ` at these charts.  Then the
closed bands `b i` and the rectangles `a j` form a relative band germ with collars of size
`δ`. -/
theorem IsRelLinkParam.isRelBandGerm {b : Fin n → ℝ × ℝ → W} {a : Fin m → ℝ × ℝ → W}
    (h : IsRelLinkParam I N ξ b a) (hst : IsStandardEnds s ξ χ) (hc : IsCollared s χ δ a) :
    IsRelBandGerm I s χ δ b a := by
  obtain ⟨hb, -, hsm, himm, hinj, hba, hbd, -, hsurj⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ σ ∈ Icc (0 : ℝ) 1, ((σ, 0) : ℝ × ℝ) ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
    fun σ hσ => ⟨hσ, h0⟩
  refine ⟨hb.isBandGerm, hsm, fun j σ hσ => himm j _ (hmem σ hσ),
    fun j j' σ hσ σ' hσ' heq => ?_,
    fun i j t σ hσ => hba i j t 0 (by simp) _ (hmem σ hσ), fun j σ hσ => ?_, hc, fun i => ?_⟩
  · obtain ⟨rfl, hp⟩ := hinj j j' _ (hmem σ hσ) _ (hmem σ' hσ') heq
    exact ⟨rfl, congrArg Prod.fst hp⟩
  · have hp := hbd j _ (hmem σ (Ioo_subset_Icc_self hσ))
    have hnb : a j (σ, 0) ∉ regionBoundary I N := fun hm =>
      (hp.2.1 hm).elim (fun e => hσ.1.ne' e) fun e => hσ.2.ne e
    exact (mem_diff_regionBoundary_iff.1 ⟨hp.1, hnb⟩).2
  · obtain ⟨j, hj⟩ := hsurj i
    refine ⟨j, ?_⟩
    rw [← hst.apply_eq i 0 h0]
    exact hj

end Skein
