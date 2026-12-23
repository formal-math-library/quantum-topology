import Canon.LanglandsSatake.GraphLift
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.LoopGraphs

/-!
# Points of products of graph ambients from loops

One, two or three loops up to their graphs are points of the products of the spaces of graphs.

## Main definitions

* `SatakeTheory.OneLabel.onePoints`, `SatakeTheory.OneLabel.twoPoints`,
  `SatakeTheory.OneLabel.threePoints`: the functors to the points of these schemes.
* `SatakeTheory.OneLabel.pairLocus`, `SatakeTheory.OneLabel.tripleLocus`: where these points lie.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake DerivedGeometry

namespace SatakeTheory.OneLabel

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H)

/-- Natural points of a scheme at families of loops, as a functor. -/
def LoopGraphs.points {ρ : MatrixRealisation k H} {n : ℕ} {l : Fin (n + 1) → ℕ}
    {hl : ∀ i : Fin n, l i.succ ≤ l i.castSucc} {Y : Over (Spec (.of k))}
    (y : ∀ P : LoopGraphs ρ hl, (algSpec (.of k)).obj (.op P.base) ⟶ Y)
    (hy : ∀ {P Q : LoopGraphs ρ hl} (f : P ⟶ Q),
      (algSpec (.of k)).map (LoopGraphs.Hom.base f).op ≫ y P = y Q) :
    (loopGraphs ρ hl).toBasedCategory ⥤ᵇ
      (ClassicalPrestack.ofFunctor ((Scheme.schemePoints (.of k)).obj Y)).toBasedCategory where
  toFunctor :=
    { obj := fun P : LoopGraphs ρ hl => ⟨P.base, y P⟩
      map := fun f => ⟨LoopGraphs.Hom.base f, hy f⟩ }
  w := rfl

/-- The graph of one loop. -/
def onePoints {l : Fin 2 → ℕ} (hl : ∀ i : Fin 1, l i.succ ≤ l i.castSucc) :
    (loopGraphs ρ hl).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor ((Scheme.schemePoints
      (.of k)).obj (graphAmbient ρ (l 1) (l 0)))).toBasedCategory :=
  LoopGraphs.points (fun P => P.graph 0) fun f => LoopGraphs.Hom.map_graph f 0

/-- The graphs of two loops. -/
def twoPoints {l : Fin 3 → ℕ} (hl : ∀ i : Fin 2, l i.succ ≤ l i.castSucc) :
    (loopGraphs ρ hl).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor ((Scheme.schemePoints
      (.of k)).obj (graphAmbient ρ (l 1) (l 0) ⨯ graphAmbient ρ (l 2) (l 1)))).toBasedCategory :=
  LoopGraphs.points (fun P => prod.lift (P.graph 0) (P.graph 1)) fun f =>
    (prod.comp_lift _ _ _).trans (congrArg₂ prod.lift (LoopGraphs.Hom.map_graph f 0)
      (LoopGraphs.Hom.map_graph f 1))

/-- The graphs of three loops. -/
def threePoints {l : Fin 4 → ℕ} (hl : ∀ i : Fin 3, l i.succ ≤ l i.castSucc) :
    (loopGraphs ρ hl).toBasedCategory ⥤ᵇ (ClassicalPrestack.ofFunctor ((Scheme.schemePoints
      (.of k)).obj ((graphAmbient ρ (l 1) (l 0) ⨯ graphAmbient ρ (l 2) (l 1)) ⨯
        graphAmbient ρ (l 3) (l 2)))).toBasedCategory :=
  LoopGraphs.points (fun P => prod.lift (prod.lift (P.graph 0) (P.graph 1)) (P.graph 2)) fun f =>
    (prod.comp_lift _ _ _).trans (congrArg₂ prod.lift ((prod.comp_lift _ _ _).trans
      (congrArg₂ prod.lift (LoopGraphs.Hom.map_graph f 0) (LoopGraphs.Hom.map_graph f 1)))
        (LoopGraphs.Hom.map_graph f 2))

/-- The locus of pairs of graphs of loops. -/
def pairLocus (a b c : ℕ) :
    TopologicalSpace.Closeds (graphAmbient ρ b c ⨯ graphAmbient ρ a b).left :=
  (graphLocus ρ b c).preimage (prod.fst (X := graphAmbient ρ b c)).left.continuous ⊓
    (graphLocus ρ a b).preimage (prod.snd (X := graphAmbient ρ b c)).left.continuous

/-- The locus of triples of graphs of loops. -/
def tripleLocus (a b c d : ℕ) : TopologicalSpace.Closeds
    ((graphAmbient ρ c d ⨯ graphAmbient ρ b c) ⨯ graphAmbient ρ a b).left :=
  (pairLocus ρ b c d).preimage
    (prod.fst (X := graphAmbient ρ c d ⨯ graphAmbient ρ b c)).left.continuous ⊓
      (graphLocus ρ a b).preimage
        (prod.snd (X := graphAmbient ρ c d ⨯ graphAmbient ρ b c)).left.continuous

end SatakeTheory.OneLabel

end
