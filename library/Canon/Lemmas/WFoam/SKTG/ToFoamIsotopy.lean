import Canon.Lemmas.WFoam.SKTG.ToFoamSwitch
import Canon.Lemmas.WFoam.Symbol.Generated

/-!
# The map from knotted graphs to foams respects isotopy

Isotopic diagrams of knotted graphs are read as congruent foam diagrams, so each knotted graph
has exactly one image under the map `a` to the orientable w-tangled foams.

## Main results

* `WFoamB.SKTG.cong_toFoam_of_isotopic`: the map respects isotopy.
* `WFoamB.IsFoamOf.existsUnique`: each knotted graph has exactly one image.
-/

namespace WFoamB

open SKTG
open IsFoamOf (toFoam)

namespace SKTG

/-- The map `a` sends isotopic diagrams of knotted graphs to congruent foam diagrams. -/
theorem cong_toFoam_of_isotopic {a b : Diagram Bool} (h : Isotopic a b) :
    Cong ORel ofoamAux (toFoam a) (toFoam b) := by
  induction h with
  | rel a b h =>
    rw [toFoam_eq_relabel a, toFoam_eq_relabel b, foamType_eq_of_move h]
    exact cong_relabel_of_move _ h
  | refl a => exact Cong.refl _ _ _
  | symm a b _ ih => exact Cong.symm _ _ ih
  | trans a b c _ _ ih ih' => exact Cong.trans _ _ ih ih'

/-- The foam read off a plane diagram of a knotted graph is made of the generators of orientable
w-tangled foams. -/
theorem isGenerated_toFoam {d : Diagram Bool} (hd : IsDiagram d) :
    IsGenerated ORel ofoamAux (fun g => foamGen (Sum.inl g)) (Quot.mk _ (toFoam d)) :=
  isGenerated_classOf_wTFo (valid_toFoam hd.1) (wenFree_toFoam hd.2.2.1)

end SKTG

/-- **Each knotted graph has exactly one image**: the graph of the map `a` is that of a map. -/
theorem IsFoamOf.existsUnique (x : Σ β : sKTGSig.Kind, sKTG.Obj β) :
    ∃! y : Σ β : oSkeletonSig.Kind, wTFo.Obj β, IsFoamOf x y := by
  obtain ⟨d, hd, hx⟩ := x.2.2.1
  have hg := isGenerated_toFoam hd
  refine ⟨⟨⟨_, _, hg, rfl⟩, ⟨_, hg, rfl⟩⟩, ⟨d, hx.symm, rfl⟩, ?_⟩
  rintro ⟨β, y⟩ ⟨e, hxe, hye⟩
  have hc : (Quot.mk _ (toFoam d) : FoamClass _ _) = Quot.mk _ (toFoam e) :=
    Quot.sound (cong_toFoam_of_isotopic (Class.mk_eq_mk_iff.1 (hx.trans hxe)))
  have hk : β = ⟨_, _, hg, rfl⟩ :=
    Subtype.ext (y.2.2.symm.trans (congrArg FoamClass.skeleton (hye.trans hc.symm)))
  subst hk
  exact congrArg (Sigma.mk _) (Subtype.ext (hye.trans hc.symm))

end WFoamB
