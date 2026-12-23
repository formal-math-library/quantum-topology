/-
The collared framings in the section span the relative skein module of an interval bundle over
a surface.
-/
import Canon.Lemmas.Skein.RelFibred.ClosedTail
import Canon.Lemmas.Skein.RelFibred.Span.SectionFraming
import Canon.Lemmas.Skein.RelFibred.Span.ShadowThin
import Canon.Lemmas.Skein.RelFibred.Span.Spanning
import Canon.Lemmas.Skein.RelFibred.Span.Vertical
import Canon.Lemmas.Skein.Relative.Classes

/-!
# Spanning by collared framings in the section

Let `p : W → F` be a smooth interval bundle over a surface with boundary, with zero section
`s`, and let the framed points `ξ` be in standard position.  The relative skein module of `W` is
spanned by the classes of the collared framings in the section
(`Skein.RelFibred.IsSectionFraming`): relative framed links with a good parametrisation whose
centre lines lie in the section, over a system of curves none of whose closed curves bounds a
disc.

The classes of the good parametrisations without crossings span
(`Skein.RelFibred.simpleSpan_eq_top`).  Such a link is made narrow, until the shadows of its
closed bands miss the shadows of its rectangles (`Skein.RelFibred.exists_isTaper_shadow_disjoint`);
its class is then a combination of classes of links with the same rectangles whose closed centre
lines lie in the section and bound no disc
(`Skein.RelFibred.mk_mem_span_closed_zeroSection`); and the rectangles of such a link are carried
into the section by a diffeomorphism which does not change the class
(`Skein.RelFibred.IsGenericParam.exists_diffeomorph_section`).

## Main results

* `Skein.RelFibred.span_isSectionFraming_eq_top`: the classes of the collared framings in the
  section span the relative skein module.
-/

open scoped Manifold ContDiff Topology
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

/-- **The collared framings in the section span.**  In a smooth interval bundle over a surface
with boundary, with framed points in standard position, the classes of the collared framings in
the section span the relative skein module. -/
theorem span_isSectionFraming_eq_top (hI : Module.finrank ℝ E = 3)
    (hE : Manifold.IsIBundleWithZeroSection I (𝓡∂ 2) p s) (hξ : IsFramedPoints I univ ξ)
    (hst : IsStandardEnds s ξ χ)
    (hsrc : ∀ i, ∃ x₀ : W, s '' (χ i).source ⊆ (chartAt H x₀).source) :
    Submodule.span R {x | ∃ C L, IsSectionFraming o p s ξ χ C L ∧
      x = Directed.RelSkeinModule.mk o univ ξ R A L} = ⊤ := by
  have hp : IsSmoothlyFibred o p := isSmoothlyFibred_of_isIBundleWithZeroSection hI hE o
  have hps : IsSectioned I (𝓡∂ 2) p s := hE.isSectioned
  have hhead : simpleSpan o p s ξ χ R A = ⊤ := simpleSpan_eq_top hI hE hξ hst hsrc
  have hpc : Continuous p := hps.contMDiff_proj.continuous
  have hbd : ∀ i, ¬ (𝓡∂ 2).IsInteriorPoint (p (ξ i 0)) := by
    intro i
    rw [hst.apply_eq i 0 ⟨by norm_num, by norm_num⟩, proj_collarBand hps.proj_section,
      ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint, not_not]
    exact (hst.isBoundaryPoint_symm_halfPoint_iff i zero_le_one (by simp)).2 le_rfl
  rw [eq_top_iff, ← hhead, simpleSpan, Submodule.span_le]
  rintro _ ⟨δ, n, m, b, a, hg, hcr, rfl⟩
  have hba := hg.isRelBandGerm hst
  obtain ⟨hδ, hδ', -⟩ := hg.isCollared
  have hinj : InjOn p (relCoreSet b a) := shadowCrossings_eq_empty_iff.1 hcr
  -- the closed centre lines do not pass over the centre lines and the collars of the rectangles
  have hcore : ∀ i σ j, ∀ τ ∈ Icc (0 : ℝ) 1, p (b i (σ, 0)) ≠ p (a j (τ, 0)) := by
    intro i σ j τ hτ heq
    exact hba.core_ne i j σ τ hτ
      (hinj (Or.inl ⟨i, σ, rfl⟩) (Or.inr ⟨j, τ, hτ.1, hτ.2, rfl⟩) heq)
  have hzone : ∀ i σ j, ∀ τ ∈ Icc (0 : ℝ) 1, τ ≤ δ ∨ 1 - δ ≤ τ → ∀ t ∈ Icc (-1 : ℝ) 1,
      p (b i (σ, 0)) ≠ p (a j (τ, t)) := by
    intro i σ j τ hτ hτδ t ht heq
    have hz : p (a j (τ, t)) ∈ zone χ δ := by
      obtain ⟨i₁, i₂, hii⟩ := hg.isCollared.2.2 j
      rcases hτδ with h1 | h1
      · rw [(hii τ ⟨hτ.1, h1⟩ t ht).1, proj_collarBand hps.proj_section]
        exact symm_halfPoint_mem_zone i₁ hτ.1 h1 (by rw [abs_neg]; exact abs_le.2 ht)
      · have h2 := (hii (1 - τ) ⟨by linarith [hτ.2], by linarith⟩ t ht).2
        rw [sub_sub_cancel] at h2
        rw [h2, proj_collarBand hps.proj_section]
        exact symm_halfPoint_mem_zone i₂ (by linarith [hτ.2]) (by linarith) (abs_le.2 ht)
    have h3 := (hba.mem_collar_of_mem_zone hps.proj_section hst hg.isClean le_rfl
      (x := Fin.castAdd m i) (σ := σ) (by rw [window_eq_univ (relPer_castAdd i)]; trivial)
      (by rw [relGerm_castAdd, heq]; exact hz)).1
    rw [relPer_castAdd] at h3
    exact absurd h3 (by simp)
  -- narrow the bands
  obtain ⟨c, w, hT, hw, hover, hmk⟩ := exists_isTaper_shadow_disjoint (o := o) (R := R) (A := A)
    hg.isRelLinkParam hpc hδ hδ' hcore hzone
  obtain ⟨hg₁, hcore₁⟩ := hg.narrow hps hst hT hw
  have hcr₁ : shadowCrossings p (relCoreSet (thinBand c b) (narrowArc (fun _ => w) a)) = ∅ := by
    rw [hcore₁, hcr]
  rw [SetLike.mem_coe, ← hmk]
  -- the closed bands go to the section
  refine Submodule.span_le.2 ?_ (mk_mem_span_closed_zeroSection hI hps o hp.1 R A
    hg₁.isRelLinkParam hbd hover)
  rintro _ ⟨n', b', h', hsec, hdisc, hover', rfl⟩
  obtain ⟨hg₂, hcr₂⟩ := hg₁.of_closed_section hcr₁ hps hst h' hsec
    fun i σ => hover' i σ 0 (by simp)
  -- the rectangles go to the section
  obtain ⟨Θ, hg₃, -, hΘ, hiso⟩ := hg₂.exists_diffeomorph_section hI hp hps hst hcr₂
  have hclass : ∀ {L L' : Set W}, Relation.EqvGen (Directed.RelBandIsotopic I univ ξ) L L' →
      Directed.RelSkeinModule.mk o univ ξ R A L = Directed.RelSkeinModule.mk o univ ξ R A L' := by
    intro L L' hLL
    induction hLL with
    | rel L L' hs => exact Directed.RelSkeinModule.mk_eq_mk_of_relBandIsotopic o univ ξ R A hs
    | refl L => rfl
    | symm L L' _ ih => exact ih.symm
    | trans L L' L'' _ _ ih ih' => exact ih.trans ih'
  rw [SetLike.mem_coe, hclass hiso]
  have hΘcore : ∀ x ∈ relCoreSet (fun i q => Θ (b' i q))
      (fun j q => Θ (narrowArc (fun _ => w) a j q)),
      ∃ y ∈ relCoreSet b' (narrowArc (fun _ => w) a), x = Θ y := by
    rintro x (⟨i, σ, rfl⟩ | ⟨j, σ, h0, h1, rfl⟩)
    · exact ⟨_, Or.inl ⟨i, σ, rfl⟩, rfl⟩
    · exact ⟨_, Or.inr ⟨j, σ, h0, h1, rfl⟩, rfl⟩
  refine Submodule.subset_span ⟨_, _, ⟨δ / 2 / 2, n', m, _, _, hg₃, fun x hx => ?_, fun i => ?_,
    rfl, rfl⟩, rfl⟩
  · obtain ⟨y, hy, rfl⟩ := hΘcore x hx
    rw [hΘ y hy, hps.proj_section]
  · have hf : (fun σ => p (Θ (b' i (σ, 0)))) = fun σ => p (b' i (σ, 0)) := funext fun σ => by
      rw [hΘ _ (Or.inl ⟨i, σ, rfl⟩), hps.proj_section]
    rw [hf]
    exact hdisc i

end Skein.RelFibred
