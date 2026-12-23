import Canon.Lemmas.Surface.FatGraph.Gluing.Data
import Canon.Skein.Teichmuller.Fock.RibbonGraph

/-!
# The boundary cycles of a fat graph are the faces of a combinatorial map

A fat graph is an official combinatorial map with the opposite rotation: the fat graph turns
clockwise round its vertices, the combinatorial map counterclockwise. Under this translation the
boundary cycles of the fat graph, which have the boundary on their left, are the faces of the map.

## Main results

* `Published3.Links.BoundaryCycles.permCongr_nextPerm`: the boundary cycles are the faces.
* `Published3.Links.BoundaryCycles.exists_combinatorialMap`,
  `Published3.Links.BoundaryCycles.exists_fatGraph`: every fat graph is a combinatorial map and
  conversely.
-/

namespace Published3.Links.BoundaryCycles

open Surface

/-- A bijection `e` between the darts of a fat graph and those of a combinatorial map is a
*translation* if it carries the reversal of darts to the reversal and the clockwise rotation of the
fat graph to the inverse of the counterclockwise rotation of the map. -/
def IsTranslation (G : FatGraph) (Γ : CombinatorialMap) (e : G.Dart ≃ Γ.H) : Prop :=
  (∀ d, e (G.τ d) = Γ.opp (e d)) ∧ ∀ d, e (G.σ d) = Γ.rot.symm (e d)

/-- **The boundary cycles agree**: a translation of a fat graph into a combinatorial map carries the
permutation of the boundary cycles to the permutation of the faces. -/
theorem permCongr_nextPerm {G : FatGraph} {Γ : CombinatorialMap} {e : G.Dart ≃ Γ.H}
    (h : IsTranslation G Γ e) : e.permCongr G.nextPerm = Γ.facePerm := by
  ext x
  obtain ⟨d, rfl⟩ := e.surjective x
  change e (G.σ (G.τ (e.symm (e d)))) = Γ.rot.symm (Γ.opp (e d))
  rw [e.symm_apply_apply, h.2, h.1]

/-- Every fat graph translates into a combinatorial map. -/
theorem exists_combinatorialMap (G : FatGraph) :
    ∃ (Γ : CombinatorialMap) (e : G.Dart ≃ Γ.H), IsTranslation G Γ e :=
  ⟨{ H := G.Dart
     decEq := Classical.decEq _
     rot := G.σ.symm
     opp := Function.Involutive.toPerm G.τ G.τ_τ
     opp_opp := G.τ_τ
     opp_ne := G.τ_ne }, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

/-- Every combinatorial map is the translation of a fat graph. -/
theorem exists_fatGraph (Γ : CombinatorialMap) :
    ∃ (G : FatGraph) (e : G.Dart ≃ Γ.H), IsTranslation G Γ e :=
  ⟨{ Dart := Γ.H
     σ := Γ.rot.symm
     τ := Γ.opp
     τ_τ := Γ.opp_opp
     τ_ne := Γ.opp_ne
     marked := ∅
     σ_mem_marked := fun _ => Iff.rfl }, Equiv.refl _, fun _ => rfl, fun _ => rfl⟩

end Published3.Links.BoundaryCycles
