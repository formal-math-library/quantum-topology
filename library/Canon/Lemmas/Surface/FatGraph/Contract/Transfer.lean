/-
Moving a representative along an induced map of blown up graphs.
-/
import Canon.Lemmas.Surface.FatGraph.Growth
import Canon.Lemmas.Surface.FatGraph.Realised

/-!
# Transferring representatives

A representative can be moved along a map of blown up graphs which is induced by a homeomorphism
of the thickenings and carries the new map to the old one.  When darts are deleted from the
images, the growth does not increase.

* `Surface.FatGraph.Represents.of_intertwined`: the transfer.
* `Surface.FatGraph.FatMap.growth_le_of_word_filter`: deleting letters.
-/

noncomputable section

open scoped Manifold
open Classical

namespace Surface

namespace FatGraph

variable {G G' : FatGraph} {S : Type} [TopologicalSpace S]
  [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S] [IsManifold (𝓡 2) 1 S]
  {o : Manifold.Orientation (𝓡 2) S} {f : HomeoMod o (∅ : Set S)}

/-- **Transferring a representative.**  If a map of blown up graphs induced by a homeomorphism
carries the blow-up of `g'` to that of `g`, then `g'` represents what `g` does. -/
theorem Represents.of_intertwined {g : FatMap G G} {g' : FatMap G' G'} (hr : Represents g f)
    {w : WalkMap G'.blowUp G.blowUp} {Φ : G'.blowUp.Thickening ≃ₜ G.blowUp.Thickening}
    (hw : w.IsInducedBy Φ)
    (h : ∀ (P : C(G'.blowUp.Space, G.blowUp.Space)) (F : C(G.blowUp.Space, G.blowUp.Space))
      (F' : C(G'.blowUp.Space, G'.blowUp.Space)), w.IsSpaceMap P → g.IsBlowUpSpaceMap F →
        g'.IsBlowUpSpaceMap F' → (P.comp F').Homotopic (F.comp P)) :
    Represents g' f := by
  open ContinuousMap in
  obtain ⟨θ, φ, gb, F, hφ, hgw, hgb, hF, hh⟩ := hr
  obtain ⟨P, hP, hhP⟩ := hw
  obtain ⟨F', gb', hw', hb', hF'⟩ := g'.exists_isBlowUpSpaceMap
  refine ⟨Φ.trans θ, φ, gb', F', hφ, hw', hb', hF', ?_⟩
  set i := G.blowUp.toThickening
  set i' := G'.blowUp.toThickening
  set θc : C(G.blowUp.Thickening, S) := ⟨θ, θ.continuous⟩
  set Φc : C(G'.blowUp.Thickening, G.blowUp.Thickening) := ⟨Φ, Φ.continuous⟩
  have h1 : ((θc.comp (Φc.comp i')).comp F').Homotopic ((θc.comp (i.comp P)).comp F') :=
    Homotopic.comp (Homotopic.comp (.refl θc) hhP.symm) (.refl F')
  have h2 : ((θc.comp i).comp (P.comp F')).Homotopic ((θc.comp i).comp (F.comp P)) :=
    Homotopic.comp (.refl _) (h P F F' hP ⟨gb, hgw, hgb, hF⟩ ⟨gb', hw', hb', hF'⟩)
  have h3 : (((θc.comp i).comp F).comp P).Homotopic (((φ.1 : C(S, S)).comp θc).comp (i.comp P)) :=
    Homotopic.comp hh (.refl P)
  have h4 : (((φ.1 : C(S, S)).comp θc).comp (i.comp P)).Homotopic
      (((φ.1 : C(S, S)).comp θc).comp (Φc.comp i')) :=
    Homotopic.comp (.refl _) hhP
  exact ((h1.trans h2).trans h3).trans h4

/-- Deleting letters from the images does not raise the growth. -/
theorem FatMap.growth_le_of_word_filter {g : FatMap G G} {g' : FatMap G' G'}
    {ι : G'.Dart → G.Dart} (hι : Function.Injective ι) (keep : G.Dart → Bool)
    (hw : ∀ d, (g'.word d).map ι = (g.word (ι d)).filter keep) : g'.growth ≤ g.growth :=
  g.growth_le_of_matrix_le g' hι fun d e => by
    simp only [FatMap.matrix, Nat.cast_le]
    rw [← List.count_map_of_injective _ _ hι, hw]
    exact List.filter_sublist.count_le _

end FatGraph

end Surface

end
