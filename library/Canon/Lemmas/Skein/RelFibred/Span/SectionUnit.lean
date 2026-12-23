/-
Collared framings in the section of isotopic systems of curves have classes which differ by a
unit.
-/
import Canon.Lemmas.Skein.RelFibred.SectionIsotopy
import Canon.Lemmas.Skein.RelFibred.Span.SectionFraming
import Canon.Lemmas.Skein.Relative.Classes
import Canon.Lemmas.Skein.Relative.Unit

/-!
# Collared framings in the section of isotopic systems of curves

Let `p : W → F` be a smooth map from an oriented three-manifold to a surface with boundary, with
a smooth section `s`, and let the framed points `ξ` be in standard position.  The classes in the
relative skein module of two collared framings in the section
(`Skein.RelFibred.IsSectionFraming`) whose systems of curves are isotopic relative to the
boundary differ by a power of `-A³`.

A diffeomorphism of `W` carries the first framing, without changing its class, to a collared
framing with the centre lines of the second
(`Skein.RelFibred.exists_diffeomorph_of_smoothIsotopicRelBoundary`); and two framings with the
same centre lines and the same collars differ by a power of `-A³`
(`Skein.IsRelLinkParam.exists_zpow_smul_mk_eq_of_relCoreSet_eq`).

## Main results

* `Skein.RelFibred.IsSectionFraming.exists_units_smul_mk_eq`: the classes of two collared
  framings in the section of isotopic systems of curves differ by a unit.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein.RelFibred

open Skein.Fibred KRel

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [T2Space W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F] [T2Space F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F]
  {o : Manifold.Orientation I W} {p : W → F} {s : F → W} {k : ℕ}
  {ξ : Fin k → ℝ → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}
  {R : Type*} [CommRing R] {A : Rˣ}

/-- **Collared framings in the section of isotopic systems of curves.**  The classes of two
collared framings in the section whose systems of curves are isotopic relative to the boundary
differ by a unit, a power of `-A³`. -/
theorem IsSectionFraming.exists_units_smul_mk_eq (hE : Module.finrank ℝ E = 3)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ) {C C' : Set F} {L L' : Set W}
    (h : IsSectionFraming o p s ξ χ C L) (h' : IsSectionFraming o p s ξ χ C' L')
    (hiso : Surface.SmoothIsotopicRelBoundary C C') :
    ∃ u : Rˣ, Directed.RelSkeinModule.mk o univ ξ R A L' =
      u • Directed.RelSkeinModule.mk o univ ξ R A L := by
  obtain ⟨δ, n, m, b, a, hg, hsec, -, rfl, rfl⟩ := h
  obtain ⟨δ', n', m', b', a', hg', hsec', -, rfl, rfl⟩ := h'
  obtain ⟨hδ', hδ'2, hcol'⟩ := hg'.isCollared
  -- the first framing is carried to a framing with the centre lines of the second
  obtain ⟨Θ, η, hpar, hcolΘ, hcore, hisoΘ⟩ := exists_diffeomorph_of_smoothIsotopicRelBoundary hE
    hps hst hg.isRelLinkParam hg.isCollared hg.isClean hsec hδ' (by linarith) hg'.isClean hsec'
    hiso
  -- the two framings differ by a unit
  have hκ0 : ∀ i i', collarBand s (χ i) (0, 0) = collarBand s (χ i') (0, 0) → i = i' := by
    intro i i' hii
    have h1 := congrArg p hii
    rw [proj_collarBand hps.proj_section, proj_collarBand hps.proj_section] at h1
    exact hst.eq_of_mem_source (hst.symm_halfPoint_mem_source i zero_le_one (by simp))
      (h1 ▸ hst.symm_halfPoint_mem_source i' zero_le_one (by simp))
  obtain ⟨z, hz⟩ := IsRelLinkParam.exists_zpow_smul_mk_eq_of_relCoreSet_eq o hE R A hpar
    hg'.isRelLinkParam hcore.symm (κ := fun i => collarBand s (χ i)) (δ := min η δ')
    (lt_min hcolΘ.1 hδ') hκ0
    (fun j => by
      obtain ⟨i, i', hii⟩ := hcolΘ.2.2 j
      exact ⟨i, i', fun σ hσ t ht => hii σ ⟨hσ.1, hσ.2.trans (min_le_left _ _)⟩ t ht⟩)
    (fun j => by
      obtain ⟨i, i', hii⟩ := hcol' j
      exact ⟨i, i', fun σ hσ t ht => hii σ ⟨hσ.1, hσ.2.trans (min_le_right _ _)⟩ t ht⟩)
  refine ⟨(-(A ^ 3)) ^ z, ?_⟩
  rw [hz, Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hisoΘ]
  rfl

end Skein.RelFibred
