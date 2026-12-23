import Canon.Lemmas.WFoam.OrientRelation
import Canon.WFoam.Compatible

/-!
# The map `α` on classes of chord diagrams

`α`, which sends a chord to the sum of its two directions, sends the relations of chord diagrams
to relations of arrow diagrams, so compatibility holds for every combination that represents a
value of an expansion of knotted graphs.

## Main results

* `WFoamB.IsCompatible.mk_alphaLin_eq`: equal classes have equal images under `α`.
* `WFoamB.IsCompatible.mk_alphaLin`: compatibility on every representing combination.
-/

namespace WFoamB

open Diagram

namespace IsCompatible

variable {K : Type*} [Field K]

/-- Two combinations of chord diagrams with one class have one image under `α`. -/
theorem mk_alphaLin_eq {c c' : ChordRel.Diag →₀ K}
    (h : ChordSpace.mk K c = ChordSpace.mk K c') :
    ArrowSpace.mk K true (alphaLin K c) = ArrowSpace.mk K true (alphaLin K c') := by
  have key : ((ArrowSpace.mk K true).comp (alphaLin K)) =
      Finsupp.linearCombination K fun d : ChordRel.Diag => ArrowSpace.mk K true
        (Orientation.orientSum K (SKTG.relabel (IsFoamOf.foamType d.1) d.1)) :=
    Finsupp.lhom_ext' fun d => LinearMap.ext_ring <| by
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply, Finsupp.linearCombination_single,
        one_smul, alphaLin]
      rfl
  rw [← sub_eq_zero, ← map_sub, ← map_sub]
  refine (DFunLike.congr_fun key (c - c')).trans ?_
  exact (Orientation.respects_orientSum (K := K) (o := true) IsFoamOf.foamType
    fun d d' hv hs => by
      funext v
      unfold IsFoamOf.foamType
      rw [hv, hs, hs]).map_eq_zero (fun d : ChordRel.Diag => ArrowSpace.mk K true
    (Orientation.orientSum K (SKTG.relabel (IsFoamOf.foamType d.1) d.1))) (fun _ => rfl)
    ((Submodule.Quotient.eq _).1 h)

/-- A compatible expansion has the image of every representative of the value of the graph as
its value on the foam. -/
theorem mk_alphaLin {Zu : ∀ α : sKTGSig.Kind, sKTG.Obj α → ∀ m, ChordSpace K α m}
    {Zw : ∀ α : oSkeletonSig.Kind, wTFo.Obj α → ∀ m, ArrowSpace K true α m}
    (h : IsCompatible K Zu Zw) {x : Σ β : sKTGSig.Kind, sKTG.Obj β}
    {y : Σ β : oSkeletonSig.Kind, wTFo.Obj β} (hxy : IsFoamOf x y) {m : ℕ}
    {c : ChordRel.Diag →₀ K} (hc : ChordSpace.mk K c = (Zu x.1 x.2 m).1) :
    ArrowSpace.mk K true (alphaLin K c) = (Zw y.1 y.2 m).1 := by
  obtain ⟨c', h1, h2⟩ := h x y hxy m
  rw [← h2]
  exact mk_alphaLin_eq (hc.trans h1.symm)

end IsCompatible

end WFoamB
