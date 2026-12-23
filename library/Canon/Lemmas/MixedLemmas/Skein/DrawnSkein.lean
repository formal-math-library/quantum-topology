/-
The skein class of a link is the skein class of its diagram.
-/
import Canon.Lemmas.Checks.Skein.DiagramSkeinModule
import Canon.Lemmas.Export.Skein.BracketWitness.Values
import Canon.Lemmas.Skein.MarkedEmpty
import Canon.Lemmas.MixedLemmas.Skein.LinkDiagram
import Canon.Skein.MarkedSkeinModule

/-!
# Drawn links and the skein module of diagrams

On a surface without marked points the skein module of framed links is that of link diagrams.  The
isomorphism takes the class of a link to the class of every diagram that represents it.

## Main results

* `MixedLemmas.Skein.isRegularProjection_of_isFlatBand`: flat annuli have framing number zero.
* `MixedLemmas.Skein.exists_linearEquiv_isDrawnBy`: the isomorphism of the two skein modules.
-/

open scoped Manifold ContDiff Topology
open Set _root_.Skein _root_.Skein.Fibred

noncomputable section

namespace MixedLemmas.Skein

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F] [T2Space F]

/-- The framing of a system of flat annuli makes no half twist against the surface. -/
theorem isRegularProjection_of_isFlatBand {o : Manifold.Orientation (𝓡∂ 2) F} {n : ℕ}
    {c : Fin n → ℝ × ℝ → F × ℝ} (hc : IsBandFamily ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) c)
    (hf : ∀ i, IsFlatBand (𝓡∂ 2) (c i))
    (hr : Export.HasRegularShadows (thickenedOrientation o) Prod.fst fun i t => c i (t, 0)) :
    Export.IsRegularProjection (thickenedOrientation o) Prod.fst ⟨bandSet c, n, c, hc, rfl⟩ c ∧
      Export.IsFramingHalfTwists (thickenedOrientation o) Prod.fst c 0 := by
  have hp := isSmoothlyFibred_of_isSectioned (isFibred_fst (I := 𝓡∂ 2) (by simp) o) isSectioned_fst
  have hdet : ∀ e ψ, IsFibreChart (thickenedOrientation o) Prod.fst e ψ → ∀ i s,
      (c i (s, 0)).1 ∈ e.source → twistDet Prod.fst e c i s ≠ 0 := fun e ψ h i s hs => by
    obtain ⟨L, hL, hd⟩ := exists_hasFDerivAt_chart_fst hc hf (hp.2 e ψ h) (t := 0) (by simp) hs
    have h1 : HasDerivAt (fun t => e (c i (t, 0)).1) (L (1, 0)) s :=
      hd.comp_hasDerivAt (f := fun t => (t, (0 : ℝ))) s
        ((hasDerivAt_id s).prodMk (hasDerivAt_const s 0))
    have h2 : HasDerivAt (fun t => e (c i (s, t)).1) (L (0, 1)) 0 :=
      hd.comp_hasDerivAt (f := fun t => (s, t)) 0 ((hasDerivAt_const 0 s).prodMk (hasDerivAt_id 0))
    rw [twistDet, h1.deriv, h2.deriv]
    refine Diagram.planeDet_ne_zero_of_linearIndependent
      (LinearIndependent.pair_iff.2 fun a b h => ?_)
    rw [← map_smul, ← map_smul, ← map_add, ← map_zero L] at h
    simpa using hL h
  have hreg : IsRegularOver (thickenedOrientation o) Prod.fst (fun i s => c i (s, 0)) univ := by
    simpa only [Export.HasRegularShadows, IsRegularOver, isVerticalChart_iff, mem_univ,
      true_implies,
      implies_true] using hr
  exact Export.BracketWitness.presented_of_germ hp hc rfl
    ⟨hc.isBandGerm, hreg, fun e ψ h i s hs hz => absurd hz (hdet e ψ h i s hs)⟩
    ⟨∅, fun _ => 0, fun x => iff_of_false (Finset.notMem_empty x)
      fun ⟨_, e, ψ, h, hs, hz⟩ => hdet e ψ h x.1 x.2 hs hz,
      fun x hx => absurd hx (Finset.notMem_empty x), by simp⟩

/-- **Drawn links and link diagrams.**  On a surface without marked points the skein module of
framed links is the skein module of link diagrams, the class of each link drawn by a diagram being
the class of the diagram. -/
theorem exists_linearEquiv_isDrawnBy (o : Manifold.Orientation (𝓡∂ 2) F) (R : Type*) [CommRing R]
    (A : Rˣ) : ∃ e : MarkedSkeinModule o (∅ : Set F) R A ≃ₗ[R] DiagramSkeinModule R A (∅ : Set F),
      ∀ (L : MarkedLink (𝓡∂ 2) (∅ : Set F)) (D : SurfaceDiagram (∅ : Set F)), IsDrawnBy o L D →
        e (MarkedSkeinModule.mk o R A L) = DiagramSkeinModule.mk R A D := by
  obtain ⟨e₁, he₁, -⟩ := exists_linearEquiv_skeinModule o R A
  obtain ⟨e₂, he₂, -⟩ := Checks.existsUnique_linearEquiv_diagramSkeinModule_of_isSectioned (by simp)
    isSectioned_fst (thickenedOrientation o) (isFibred_fst (I := 𝓡∂ 2) (by simp) o) R A
  refine ⟨e₁.trans e₂, fun L D h => ?_⟩
  obtain ⟨n, c, hc, hf, hL, hD⟩ := isDrawnBy_iff_isLinkDiagramOver.1 h
  obtain ⟨hp, hh⟩ := isRegularProjection_of_isFlatBand hc hf hD.2.2.1
  have h1 := he₂ _ n c D 0 hp hD hh
  rw [Int.zero_ediv, zpow_zero, Units.val_one, one_smul] at h1
  exact (congrArg e₂ (he₁ L ⟨bandSet c, n, c, hc, rfl⟩ hL.symm)).trans h1

end MixedLemmas.Skein
