/-
Pull-back along maps of families carries elements of data to elements of pulled back data.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Sheafified.LocalConePullback
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GermPullback

/-!
# Naturality of the elements of data

Pull-back of twisted vanishing cycles along a map of families carries the element of a datum to
the element of the pulled back datum.

## Main results

* `FarTopology.SkeinFloer.OrientedDatum.stalkHomologyMap_element`.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FarTopology.SkeinFloer

variable (K : Type) [Field K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : PairData V} {k m : ℕ} {c c' : ChartFamily L}
  {e : Fin L.halfDim ≃ Fin m ⊕ Fin k} {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ}

/-- **Pull-back carries the element of a datum to that of the pulled back datum.** -/
theorem OrientedDatum.stalkHomologyMap_element (g : ChartFamily.Hom c' c) {z : c'.crit}
    (D : OrientedDatum c e ν (g.critMap z)) :
    stalkHomologyMap (g.vanishingCyclesPullback K) z (-(k : ℤ)) (D.element K) =
      (D.pullback g).element K := by
  have h := ConcreteCategory.congr_hom (stalkHomologyMap_localConeClass K
    (i := c.critIncl) (i' := c'.critIncl) (j := g.critMap) (G := g.baseMap) rfl
    (W := D.nhd) (W' := (Opens.map g.baseMap).obj D.nhd) (fun _ hu => hu) (x := z) D.mem D.mem
    (f := fun w : c.base => c.gen w.1) (f' := fun w : c'.base => c'.gen w.1)
    (fun u => g.gen_eq u.1 u.2)
    (φ := fun w : c.base => projectionRatio L c.map c.gen w.1)
    (φ' := fun w : c'.base => projectionRatio L c'.map c'.gen w.1)
    (fun u => g.projectionRatio_eq u.2) (L.halfDim : ℤ) (degree_eq e)) (D.localClass K)
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at h
  rw [OrientedDatum.element, OrientedDatum.element, D.localClass_pullback K g,
    ChartFamily.Hom.vanishingCyclesPullback]
  exact h

end FarTopology.SkeinFloer

end
