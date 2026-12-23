import Canon.Lemmas.SatakeTheory.Existence.ActedPoints
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.ChainJets
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Graphs.GraphMoves
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.WindowFunctor

/-!
# Chains of modifications at one point and graphs

The changes of frames of a chain of modifications have jets, which move the graphs of the loops
between its bundles.

## Main definitions and results

* `SatakeTheory.OneLabel.LoopChain.jets`: the jets.
* `SatakeTheory.OneLabel.LoopChain.moveGraph_between`: they move the graphs.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry LanglandsStatement LanglandsSatake DerivedGeometry
  Opposite

namespace SatakeTheory.OneLabel.LoopChain

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {I : Type}

/-- The change of the coordinate does not depend on the arc. -/
theorem factor_truncate_jet {R S : CommAlgCat.{u} k} (c : DiscChange R S) {m n : ℕ} (h : m ≤ n)
    (a b : ArcGroup k H S) : (DiscJet.truncate h (c.jet n a)).factor = (c.jet m b).factor := by
  rw [DiscChange.truncate_jet]
  rfl

variable (k H) in
/-- The jets of the changes of frames of chains. -/
def jets (m : I → ℕ) : LoopChain k H I ⥤
    ActedFunctor.QuotientPoint (ActedFunctor.point (chainJets k H m)) where
  obj P := ⟨P.base, ⟨⟩⟩
  map f := ⟨(Hom.change f).base, ⟨fun i => (Hom.change f).jet (m i) (arc f i), fun _ _ h =>
    factor_truncate_jet _ h _ _⟩, rfl⟩
  map_id P := ActedFunctor.QuotientPoint.Hom.ext rfl <| Subtype.ext <| funext fun i =>
    (congrArg ((DiscChange.id P.base).jet (m i)) (arc_id i)).trans DiscChange.jet_id
  map_comp f g := ActedFunctor.QuotientPoint.Hom.ext rfl <| Subtype.ext <| funext fun i =>
    (congrArg (((Hom.change f).comp (Hom.change g)).jet (m i)) (arc_comp f g i)).trans
      (DiscChange.jet_comp _ _ _ _)

variable {ρ : MatrixRealisation k H} {i i' j : I} {a b N M : ℕ}

/-- **The changes of frames of a chain move the graphs of its loops.** -/
theorem moveGraph_between {P Q : LoopChain k H I} (f : P ⟶ Q) (h : hasLevel ρ N i j P)
    (hab : a + N ≤ b) : moveGraph ((Hom.change f).jet (2 * b) (arc f i))
      ((Hom.change f).jet (2 * a) (arc f j))
        ((algSpec (.of k)).map (Hom.change f).base.op ≫ graphPointOver h hab) =
          graphPointOver (h.map f) hab := by
  refine (moveGraph_graphPointOver (Hom.change f) (arc f i) (arc f j) h hab).trans ?_
  congr 1
  exact (between_eq f i j).symm

theorem hasLevel_mono (h : N ≤ M) : hasLevel (k := k) (H := H) ρ N i j ≤ hasLevel ρ M i j :=
  fun _ hP => ⟨fun j a b i hi => hP.1 j a b i (by omega), fun j a b i hi => hP.2 j a b i (by omega)⟩

theorem between_mul (P : LoopChain k H I) (i i' j : I) :
    P.between i i' * P.between i' j = P.between i j := by
  rw [between, between, between]
  group

end SatakeTheory.OneLabel.LoopChain

end
