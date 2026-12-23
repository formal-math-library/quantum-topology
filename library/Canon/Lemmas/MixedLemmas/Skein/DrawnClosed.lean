/-
Links without ends drawn by disjoint curves.
-/
import Canon.Lemmas.Export.Skein.FlatLift
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.MixedLemmas.Skein.BandCores
import Canon.Lemmas.MixedLemmas.Skein.DrawnBands
import Canon.Lemmas.MixedLemmas.Skein.LinkDiagram
import Canon.Skein.FlatLift

/-!
# Drawn links without ends

On a surface without marked points the curves of a diagram without crossings that represents a link
have a flat lift, and they represent each of their flat lifts.

## Main results

* `MixedLemmas.Skein.IsDrawnBy.exists_isFlatLift`: a flat lift of the curves.
* `MixedLemmas.Skein.isFlatlyDrawnBy_of_isFlatLift`: a flat lift is drawn by the curves.
* `MixedLemmas.Skein.IsFlatlyDrawnBy.exists_diagram`: the curves are a diagram without crossings.
-/

open scoped Manifold ContDiff
open Set Function _root_.Skein

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] {o : Manifold.Orientation (𝓡∂ 2) F}

/-- **The curves of a diagram without crossings have a flat lift** if they represent a link. -/
theorem IsDrawnBy.exists_isFlatLift [T2Space F] {L : MarkedLink (𝓡∂ 2) (∅ : Set F)}
    {D : SurfaceDiagram (∅ : Set F)} (h : IsDrawnBy o L D) (hD : D.crossings = ∅) :
    ∃ K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ), K.IsFlatLift D.carrier 0 := by
  obtain ⟨n, c, hc, hf, -, hDc⟩ := isDrawnBy_iff_isLinkDiagramOver.1 h
  have hdia := (isDiagramOf_iff_isLinkDiagramOver hc hf).2 hDc
  obtain ⟨δ, hδ, hinj⟩ := exists_injOn_fst_scaleSnd (hc.isMarkedLinkParam (B := ∅)).1 hf
    (fun j : Fin 0 => j.elim0) (hdia.injOn_fst hD)
  have hthin : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) fun i => c i ∘ scaleSnd δ := by
    convert hc.thinBand hδ.1 hδ.2 using 3 with i
    exact funext fun p => (thinBand_apply δ c i p.1 p.2).symm
  have hb := (isBandSystem_fst (a := fun j : Fin 0 => j.elim0) (hthin.isMarkedLinkParam (B := ∅)).1
    (fun i => isFlatBand_comp_scaleSnd (hc.1 i).contMDiffOn (hf i) hδ)
    (fun j => j.elim0) (by convert hinj using 2)).1
  refine ⟨⟨_, n, _, Export.isBandFamily_levelCopy hb 0, rfl⟩, ⟨inferInstance, inferInstance, n, _,
    Export.isBandFamily_levelCopy hb 0, rfl, ?_⟩, ?_⟩
  · rw [hdia.2.2.2.1]
    have h0 : ∀ t, scaleSnd δ (t, 0) = (t, 0) := fun t => Prod.ext rfl (mul_zero δ)
    ext x
    simp only [comp_apply, h0]
    constructor
    · rintro ⟨⟨_, ⟨i, s, rfl⟩ | ⟨j, -⟩, hx⟩, h0⟩
      exacts [⟨i, s, Prod.ext hx (mem_singleton_iff.1 h0).symm⟩, j.elim0]
    · rintro ⟨i, s, rfl⟩
      exact ⟨⟨_, Or.inl ⟨i, s, rfl⟩, rfl⟩, rfl⟩
  · rintro _ ⟨i, s, t, -, rfl⟩
    exact ⟨mem_univ _, rfl⟩

/-- **A flat lift of the curves is drawn by them.** -/
theorem isFlatlyDrawnBy_of_isFlatLift (o : Manifold.Orientation (𝓡∂ 2) F) {C : Set F} {h : ℝ}
    {K : FramedLink ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (F × ℝ)} (hK : K.IsFlatLift C h)
    {L : MarkedLink (𝓡∂ 2) (∅ : Set F)} (hL : L.1 = (K : Set (F × ℝ))) : IsFlatlyDrawnBy o L C := by
  obtain ⟨⟨-, -, n, b, hb, hKb, hC⟩, hlev⟩ := hK
  have hcore : relCoreSet b (Fin.elim0 : Fin 0 → ℝ × ℝ → F × ℝ) = C ×ˢ {h} := by
    rw [hC]
    ext x
    exact ⟨fun hx => hx.resolve_right fun ⟨j, _⟩ => j.elim0, Or.inl⟩
  refine ⟨fun _ x => x, fun _ => h, n, 0, b, Fin.elim0, ⟨contMDiff_snd, fun _ => rfl,
    fun _ _ _ => rfl, fun b => b.2.elim, fun b => b.2.elim, fun b => b.2.elim, fun _ _ _ => rfl,
    fun b => b.2.elim⟩, contMDiff_const, hb.isMarkedLinkParam,
    (hL.trans hKb).trans (HalfPlaneBand.bandSystemSet_elim0_right b).symm, fun j => j.elim0,
    fun x hx => (hlev (hL ▸ hx)).2, ?_⟩
  rw [hcore]
  ext x
  exact ⟨fun hx => ⟨(x, h), ⟨hx, rfl⟩, rfl⟩, fun ⟨_, hy, e⟩ => e ▸ hy.1⟩

/-- **Curves that draw a link without ends are a diagram of this link without crossings.** -/
theorem IsFlatlyDrawnBy.exists_diagram [T2Space F] {L : MarkedLink (𝓡∂ 2) (∅ : Set F)} {C : Set F}
    (h : IsFlatlyDrawnBy o L C) :
    ∃ D : SurfaceDiagram (∅ : Set F), D.carrier = C ∧ D.crossings = ∅ ∧ IsDrawnBy o L D := by
  have harc : IsCompact C ∧ ∀ p ∈ C, SurfaceDiagram.IsArcAt C p := by
    obtain ⟨φ, η, n, m, c, a, hφ, hη, hp, hL, -, hgr, hC⟩ := h
    obtain rfl := hp.eq_zero_of_empty
    have hs := hφ.isBandSystem_push hη hp.1 (hL ▸ hgr)
    rw [← relCoreSet_comp] at hC
    rw [hC]
    refine ⟨isCompact_relCoreSet hs, ?_⟩
    rintro _ (⟨i, s, rfl⟩ | ⟨j, -⟩)
    exacts [isArcAt_relCoreSet_of_closed hs i s, j.elim0]
  exact ⟨SurfaceDiagram.ofArcs ∅ C harc.1 harc.2, rfl, SurfaceDiagram.crossings_ofArcs ..,
    IsFlatlyDrawnBy.isDrawnBy h⟩

end MixedLemmas.Skein
