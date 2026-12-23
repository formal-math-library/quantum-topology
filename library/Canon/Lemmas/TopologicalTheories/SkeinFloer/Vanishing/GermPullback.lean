/-
The class of an oriented datum pulled back along a map of families.
-/
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Cochains.SheetPullback
import Canon.Lemmas.TopologicalTheories.SkeinFloer.Vanishing.GermElement

/-!
# Pull-back of the classes of data

The class of a datum pulled back along a map of families is the pull-back of its class.

## Main results

* `FarTopology.SkeinFloer.OrientedDatum.localClass_pullback`.
-/

open CategoryTheory TopologicalSpace

noncomputable section

namespace FarTopology.SkeinFloer

variable (K : Type) [Field K] {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {L : PairData V} {k m : ℕ} {c c' : ChartFamily L}
  {e : Fin L.halfDim ≃ Fin m ⊕ Fin k} {ν : V → V [⋀^Fin k]→ₗ[ℂ] ℂ}

/-- **The class of a pulled back datum is the pulled back class.** -/
theorem OrientedDatum.localClass_pullback (g : ChartFamily.Hom c' c) {z : c'.crit}
    (D : OrientedDatum c e ν (g.critMap z)) :
    (D.pullback g).localClass K =
      HomologicalComplex.homologyMap
        (localConePullback K g.baseMap (W := D.nhd) (W' := (Opens.map g.baseMap).obj D.nhd)
          (fun _ hu => hu) (f := fun w : c.base => c.gen w.1)
          (f' := fun w : c'.base => c'.gen w.1) (fun u => g.gen_eq u.1 u.2)
          (φ := fun w : c.base => projectionRatio L c.map c.gen w.1)
          (φ' := fun w : c'.base => projectionRatio L c'.map c'.gen w.1)
          (fun u => g.projectionRatio_eq u.2)) ((m : ℤ) - 1) (D.localClass K) :=
  (localConePullback_sheetGenerator K g.baseMap _ _ _ D.root D.root_sq D.root_ne_zero _ _ _
    (fun _ => rfl) (D.coordWithin le_rfl) (D.sum_sq_coordWithin le_rfl) _ _ (fun _ => rfl)).symm

end FarTopology.SkeinFloer

end
