import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.BridgesCompose
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.Flow
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.CutGraph.TriangleCrossing

/-!
# Bridges between three curves which cross one another once

Off the curves kept, three curves crossing one another once are coned down to triples with two
disjoint curves where two curves do not separate together. So their bridges compose as soon as
those of such triples do.

## Main results

* `CutVertex.bridgesCompose_of_pairwise_meetsOnce`
-/

noncomputable section

open Set Function CategoryTheory
open scoped Manifold ContDiff

namespace Canon.CutVertex

variable {F : Type} [TopologicalSpace F] [T2Space F] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) F]
  [IsManifold (𝓡 2) ∞ F] {n : ℕ} {K : Set (Set F)}

/-- If bridges compose for triples of near curves two of which are disjoint, they compose for
three curves crossing one another once, where two curves do not separate together. -/
theorem bridgesCompose_of_pairwise_meetsOnce (o : ManifoldOrientation (𝓡 2) F)
    {x : CutVertex n F} (hK : K ⊆ x.ranges)
    (hvertex : ∀ a : NonseparatingCurve (⋃₀ K)ᶜ, ∃ z : CutVertex n F,
      insert a.1.range K ⊆ z.ranges)
    (hbridge : ∀ a b : NonseparatingCurve (⋃₀ K)ᶜ, a.IsNear b → ∀ x y : CutVertex n F,
      insert a.1.range K ⊆ x.ranges → insert b.1.range K ⊆ y.ranges →
      ∃ f : x ⟶ y, IsBridge K a.1.range b.1.range f)
    (hdisj : ∀ a b c : NonseparatingCurve (⋃₀ K)ᶜ, a.IsNear b → b.IsNear c → a.IsNear c →
      Disjoint a.1.range b.1.range → BridgesCompose n K a.1.range b.1.range c.1.range)
    {a b c : NonseparatingCurve (⋃₀ K)ᶜ} (hab : a.1.MeetsOnce b.1) (hbc : b.1.MeetsOnce c.1)
    (hac : a.1.MeetsOnce c.1) {u v : NonseparatingCurve (⋃₀ K)ᶜ}
    (huv : Disjoint u.1.range v.1.range)
    (huv' : IsPreconnected (((⋃₀ K)ᶜ \ u.1.range) \ v.1.range)) :
    BridgesCompose n K a.1.range b.1.range c.1.range := by
  have hU : IsOpen (⋃₀ K)ᶜ := by
    rw [← biUnion_eq_sUnion hK]
    exact isOpen_compl_iff.2 ((toFinite _).isClosed_biUnion fun i _ =>
      (x.curve i).isCompact_range.isClosed)
  have hUc : IsPreconnected (⋃₀ K)ᶜ := isPreconnected_compl_sUnion hK
  refine rel_of_pairwise_meetsOnce o hU hUc
    (G := fun a b c => BridgesCompose n K a.range b.range c.range)
    ⟨fun h => h.swap, fun h => h.rotate, fun {a b c} h₁ h₂ h₃ hd => ?_,
      fun {a b c z} h₁ h₂ h₃ k₁ k₂ k₃ Hab Hbc Hac => ?_⟩
    a.2.1 b.2.1 c.2.1 hab.1 hbc.1 hac.1 hab.2 hbc.2 hac.2 u.2.1 v.2.1 huv u.2.2 huv'
  · exact hdisj ⟨a, h₁.subset_left, h₁.nonsep_left⟩ ⟨b, h₁.subset_right, h₁.nonsep_right⟩
      ⟨c, h₂.subset_right, h₂.nonsep_right⟩ (.inr ⟨h₁.transverse, h₁.ncard_le⟩)
      (.inr ⟨h₂.transverse, h₂.ncard_le⟩) (.inr ⟨h₃.transverse, h₃.ncard_le⟩) hd
  · obtain ⟨w, hw⟩ := hvertex ⟨z, k₁.subset_right, k₁.nonsep_right⟩
    have key : ∀ {p : SimpleClosedCurve (𝓡 2) F}, IsShortPairIn (⋃₀ K)ᶜ p z →
        ∀ y : CutVertex n F, insert p.range K ⊆ y.ranges →
          ∃ f : y ⟶ w, IsBridge K p.range z.range f := fun {p} hp y hy =>
      hbridge ⟨p, hp.subset_left, hp.nonsep_left⟩ ⟨z, hp.subset_right, hp.nonsep_right⟩
        (.inr ⟨hp.transverse, hp.ncard_le⟩) y w hy hw
    exact BridgesCompose.cone (key k₁) (key k₂) (key k₃) Hab Hbc Hac

end Canon.CutVertex
