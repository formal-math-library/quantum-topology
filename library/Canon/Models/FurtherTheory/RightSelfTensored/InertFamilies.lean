/-
The infinity-category of the right action, as inert morphisms over the operad of right modules.
-/
import Canon.Models.FurtherTheory.RightSelfTensored.RightCut
import Canon.AlgebraicTopology.Quasicategory.Operad.EkModule.ConeSlice
import Canon.Lemmas.FurtherTheory.RightSelfTensored.InertLifts
import Canon.Lemmas.FoundationalLemmas.OverAlgebra.NerveHornUnique
import Canon.Lemmas.InfinityCat.CoCartesianEdgeComp
import Canon.Lemmas.InfinityCat.MonoidNerveEdges
import Canon.Lemmas.InfinityCat.RightSelfTensored
import Canon.Lemmas.SSet.NerveCocartesianEdge

/-!
# The right action as inert morphisms over the operad of right modules

For a map `r : O ⟶ RM^⊗` the edges of `O` over those of `gammaRight` form a simplicial set over
`N(Δᵒᵖ)`, and those of them that are inert morphisms of `O` a full part of it.  For a fibration of
infinity-operads `q : V ⟶ Assoc^⊗`, acting on itself from the right as its base change to
`RM^⊗`, this part is the right action of the planar form of `q`.

## Main definitions and results

* `FurtherTheory.RightCut.markedEdges`, `FurtherTheory.RightCut.inertMarkedEdges`
* `FurtherTheory.RightCut.exists_iso_inertMarkedEdges`
-/

universe u

open CategoryTheory SSet Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open MonoidalClosed (curry uncurry)
open InfinityCat InfinityCat.Straightening

noncomputable section

namespace FurtherTheory.RightCut

/-- The edges of `O` over the forgetting of the marked first point: the fibre product of `N(Δᵒᵖ)`
and the edges of `O` over the edges of `RM^⊗`. -/
abbrev markedEdges {O : SSet.{u}} (r : O ⟶ rmNerve.{u}) : SSet.{u} :=
  pullback ((ihom (Δ[1] : SSet.{u})).map r) (curry gammaRight)

/-- The full part on the edges that are inert morphisms of `O`. -/
def inertMarkedEdges {O : SSet.{u}} (r : O ⟶ rmNerve.{u}) : (markedEdges r).Subcomplex :=
  InfinityCat.fullSubcomplex _ {v | IsInertOver (r ≫ rmProj)
    (ihomEdge ((pullback.fst _ _ : markedEdges r ⟶ _).app _ v))}

/-- The map of edges under the forgetting of colours. -/
theorem curry_gammaRight_comp :
    curry gammaRight.{u} ≫ (ihom (Δ[1] : SSet.{u})).map EkModule.rmToAss =
      NDelta.markedFirstArrow ≫ (ihom (Δ[1] : SSet.{u})).map assocCut := by
  rw [← MonoidalClosed.curry_natural_right, gammaRight_comp, MonoidalClosed.curry_natural_right,
    MonoidalClosed.curry_uncurry]

/-- The cut of the forgetting of the marked first vertex is inert in pointed sets. -/
theorem inert_markedFirstArrow (t : (NDelta.{u} 1) _⦋0⦌) :
    FinPointed.inert (assProj.app _
      (assocCut.app _ (ihomEdge ((NDelta.markedFirstArrow.{u}).app _ t)))).down.hom := by
  obtain ⟨X, rfl⟩ := nerveEquiv.symm.surjective t
  rw [show ihomEdge ((NDelta.markedFirstArrow.{u}).app _ (nerveEquiv.symm X)) =
    ComposableArrows.mk₁
      ((NatTrans.op DeltaN.skipMarkedFirst.{u} : DeltaN.addMarkedFirst.op ⟶ 𝟭 _).app X) from
    ihomEdge_curry_nerveHomotopy _ _]
  let n := (X.unop.shape 0).len
  have key : ∀ (k : Fin (n + 1)) (j : Fin n),
      SimplexCategory.cutMap (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom k = some j ↔
        k = j.succ := fun k j => by
    rw [AssociativeCut.cutMap_eq_some_iff]
    change (0 : Fin (n + 2)).succAbove j.castSucc ≤ k.castSucc ∧
      k.succ ≤ (0 : Fin (n + 2)).succAbove j.succ ↔ _
    rw [Fin.succAbove_zero, Fin.le_def, Fin.le_def, Fin.ext_iff]
    simp only [Fin.val_succ, Fin.val_castSucc]
    omega
  intro j
  change ∃! i : Option (Fin (n + 1)), (FinPointed.ofPartial (SimplexCategory.cutMap
    (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom)).hom.toFun i = some (show Fin n from j)
  refine ⟨some (Fin.succ (show Fin n from j)), (key _ _).2 rfl, fun i hi => ?_⟩
  rcases i with _ | i
  · exact absurd hi (Option.some_ne_none _).symm
  · exact congrArg some ((key _ _).1 hi)

/-- An edge of `RM^⊗` over an inert map of pointed sets is coCartesian. -/
theorem isCocartesianEdge_rmProj (e : rmNerve.{u} _⦋1⦌)
    (he : FinPointed.inert (rmProj.app _ e).down.hom) : IsCocartesianEdge rmProj e := by
  obtain ⟨e⟩ := e
  obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective e
  refine isCocartesianEdge_uliftFunctor_nerveMap (RM.toAss ⋙ Ass.toFinPointed) f fun z g w hw => ?_
  obtain ⟨h, ⟨h₁, h₂⟩, hu⟩ := (SSet.LMCocartesian.isStronglyCocartesian_iff _ _).1
    (RMCocartesian.isStronglyCocartesian_of_inert f he) g w hw
  exact ⟨h, ⟨h₂, h₁⟩, fun h' hh => hu h' hh.symm⟩

variable {V : SSet.{u}} (q : V ⟶ assNerve.{u})

/-- An edge of the base change to `RM^⊗` over an inert map of pointed sets is inert exactly when its
image is coCartesian over `Assoc^⊗`. -/
theorem isInertOver_iff (hq : IsFibrationOfOperads assProj q)
    (e : (pullback q EkModule.rmToAss.{u}) _⦋1⦌)
    (he : FinPointed.inert (rmProj.app _ ((pullback.snd q EkModule.rmToAss).app _ e)).down.hom) :
    IsInertOver (pullback.snd q EkModule.rmToAss ≫ rmProj) e ↔
      IsCoCartesianEdge q ((pullback.fst q EkModule.rmToAss).app _ e) := by
  have sq := IsPullback.of_hasPullback q EkModule.rmToAss.{u}
  have hr := (InertLifts.isCocartesianEdge_iff _ _).1 (isCocartesianEdge_rmProj _ he)
  have hi : InnerFibration (pullback.snd q EkModule.rmToAss.{u}) :=
    innerFibration_of_isPullback sq ⟨hq.1.1⟩
  rw [InertLifts.isCoCartesianEdge_app_iff hq sq e
    ⟨he, AssCocartesian.isCocartesianEdge_assProj _ he⟩]
  exact ⟨fun h => ((InertLifts.isCocartesianEdge_iff _ _).1 h.2).of_comp hi hr,
    fun h => ⟨he, (InertLifts.isCocartesianEdge_iff _ _).2 (h.comp_of_app hr)⟩⟩

/-- The edge of a vertex of the edges over `gammaRight` forgets to the cut of a marked edge. -/
theorem rmToAss_ihomEdge {O : SSet.{u}} (r : O ⟶ rmNerve.{u}) (v : (markedEdges r) _⦋0⦌) :
    (EkModule.rmToAss.{u}).app _ (r.app _ (ihomEdge
        ((pullback.fst _ _ : markedEdges r ⟶ _).app _ v))) =
      assocCut.app _ (ihomEdge ((NDelta.markedFirstArrow.{u}).app _
        ((pullback.snd _ _ : markedEdges r ⟶ _).app _ v))) := by
  rw [← ihomEdge_map_app, ← ihomEdge_map_app, ← ihomEdge_map_app]
  refine congrArg ihomEdge ?_
  have h : pullback.fst ((ihom (Δ[1] : SSet.{u})).map r) (curry gammaRight) ≫
      (ihom (Δ[1] : SSet.{u})).map r ≫ (ihom (Δ[1] : SSet.{u})).map EkModule.rmToAss =
      pullback.snd _ _ ≫ NDelta.markedFirstArrow ≫ (ihom (Δ[1] : SSet.{u})).map assocCut := by
    rw [← Category.assoc, pullback.condition, Category.assoc, curry_gammaRight_comp]
  exact congrArg (fun φ => φ.app _ v) h

/-- An edge over `gammaRight` is an inert morphism exactly when the edge of the planar form with the
same image is coCartesian. -/
theorem isInertOver_iff_planar (hq : IsFibrationOfOperads assProj q)
    (v : (markedEdges (pullback.snd q EkModule.rmToAss.{u})) _⦋0⦌)
    (e : (pullback q assocCut.{u}) _⦋1⦌)
    (h₁ : (pullback.fst q assocCut).app _ e = (pullback.fst q EkModule.rmToAss).app _
      (ihomEdge ((pullback.fst _ _ : markedEdges (pullback.snd q EkModule.rmToAss) ⟶ _).app _ v)))
    (h₂ : (pullback.snd q assocCut).app _ e = ihomEdge ((NDelta.markedFirstArrow.{u}).app _
      ((pullback.snd _ _ : markedEdges (pullback.snd q EkModule.rmToAss) ⟶ _).app _ v))) :
    IsInertOver (pullback.snd q EkModule.rmToAss ≫ rmProj) (ihomEdge
        ((pullback.fst _ _ : markedEdges (pullback.snd q EkModule.rmToAss) ⟶ _).app _ v)) ↔
      IsCoCartesianEdge (pullback.snd q assocCut) e := by
  have h₀ := inert_markedFirstArrow
    ((pullback.snd _ _ : markedEdges (pullback.snd q EkModule.rmToAss) ⟶ _).app _ v)
  rw [isInertOver_iff q hq _ ((congrArg (fun x => FinPointed.inert (assProj.app _ x).down.hom)
    (rmToAss_ihomEdge _ v)).mpr h₀), ← h₁]
  exact InertLifts.isCoCartesianEdge_app_iff hq (IsPullback.of_hasPullback q assocCut) e
    (by rw [h₂]; exact ⟨h₀, AssCocartesian.isCocartesianEdge_assProj _ h₀⟩)

/-- The edges over `gammaRight` as a fibre product over the edges of `Assoc^⊗`. -/
theorem isPullback_markedEdges :
    IsPullback (pullback.fst ((ihom (Δ[1] : SSet.{u})).map (pullback.snd q EkModule.rmToAss.{u}))
        (curry gammaRight) ≫ (ihom (Δ[1] : SSet.{u})).map (pullback.fst q EkModule.rmToAss))
      (pullback.snd _ _) ((ihom (Δ[1] : SSet.{u})).map q)
      (NDelta.markedFirstArrow ≫ (ihom (Δ[1] : SSet.{u})).map assocCut) := by
  have hpres : PreservesLimitsOfSize.{0, 0} (ihom (Δ[1] : SSet.{u})) :=
    (ihom.adjunction (Δ[1] : SSet.{u})).rightAdjoint_preservesLimits
  have h := (IsPullback.of_hasPullback ((ihom (Δ[1] : SSet.{u})).map
    (pullback.snd q EkModule.rmToAss.{u})) (curry gammaRight)).paste_horiz
      ((IsPullback.of_hasPullback q EkModule.rmToAss).map (ihom (Δ[1] : SSet.{u})))
  rwa [curry_gammaRight_comp] at h

/-- The objects of the right action as inert morphisms over `gammaRight`. -/
theorem exists_toInertMarkedEdges (hq : IsFibrationOfOperads assProj q) :
    ∃ a : (rightSelfTensored (pullback.snd q assocCut.{u}) : SSet.{u}) ⟶
        (inertMarkedEdges (pullback.snd q EkModule.rmToAss.{u}) : SSet.{u}),
      a ≫ (inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.snd _ _ =
          rightSelfTensored.toBase (pullback.snd q assocCut) ∧
        a ≫ (inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.fst _ _ ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) =
          (rightSelfTensored (pullback.snd q assocCut)).ι ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) := by
  have big := isPullback_markedEdges q
  have w : ((rightSelfTensored (pullback.snd q assocCut)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (pullback.fst q assocCut)) ≫ (ihom (Δ[1] : SSet.{u})).map q =
      rightSelfTensored.toBase _ ≫ NDelta.markedFirstArrow ≫
        (ihom (Δ[1] : SSet.{u})).map assocCut := by
    rw [Category.assoc, ← Functor.map_comp, pullback.condition, Functor.map_comp, ← Category.assoc,
      rightSelfTensored.ι_map, Category.assoc]
  have h₁ := big.lift_fst _ _ w
  have h₂ := big.lift_snd _ _ w
  generalize big.lift _ _ w = a at h₁ h₂
  have h₃ : (rightSelfTensored (pullback.snd q assocCut)).ι ≫
      (ihom (Δ[1] : SSet.{u})).map (pullback.snd q assocCut) =
      (a ≫ pullback.snd _ _) ≫ NDelta.markedFirstArrow := by rw [h₂, rightSelfTensored.ι_map]
  have hle : Subcomplex.range a ≤ inertMarkedEdges (pullback.snd q EkModule.rmToAss) := by
    refine range_le_fullSubcomplex a fun y => ?_
    refine (isInertOver_iff_planar q hq (a.app _ y) (ihomEdge y.1) ?_ ?_).2
        (rightSelfTensored.isCoCartesianEdge_vertex y)
    · rw [← ihomEdge_map_app, ← ihomEdge_map_app]
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) y) h₁
      simp only [NatTrans.comp_app_apply] at h
      exact congrArg ihomEdge h.symm
    · rw [← ihomEdge_map_app]
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) y) h₃
      simp only [NatTrans.comp_app_apply] at h
      exact congrArg ihomEdge h
  exact ⟨Subcomplex.lift a hle, by rw [Subcomplex.lift_ι_assoc, h₂],
    by rw [Subcomplex.lift_ι_assoc, h₁]⟩

/-- Inert morphisms over `gammaRight` as objects of the right action. -/
theorem exists_ofInertMarkedEdges (hq : IsFibrationOfOperads assProj q) :
    ∃ b : (inertMarkedEdges (pullback.snd q EkModule.rmToAss.{u}) : SSet.{u}) ⟶
        (rightSelfTensored (pullback.snd q assocCut.{u}) : SSet.{u}),
      b ≫ rightSelfTensored.toBase (pullback.snd q assocCut) =
          (inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.snd _ _ ∧
        b ≫ (rightSelfTensored (pullback.snd q assocCut)).ι ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) =
          (inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.fst _ _ ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) := by
  have hpres : PreservesLimitsOfSize.{0, 0} (ihom (Δ[1] : SSet.{u})) :=
    (ihom.adjunction (Δ[1] : SSet.{u})).rightAdjoint_preservesLimits
  have sq := (IsPullback.of_hasPullback q assocCut.{u}).map (ihom (Δ[1] : SSet.{u}))
  have w : ((inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.fst _ _ ≫
      (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _)) ≫ (ihom (Δ[1] : SSet.{u})).map q =
      ((inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.snd _ _ ≫
        NDelta.markedFirstArrow) ≫ (ihom (Δ[1] : SSet.{u})).map assocCut := by
    rw [Category.assoc, (isPullback_markedEdges q).w, Category.assoc, Category.assoc]
  have h₁ := sq.lift_fst _ _ w
  have h₂ := sq.lift_snd _ _ w
  generalize sq.lift _ _ w = b at h₁ h₂
  have h₃ : b ≫ arrowEnd _ 1 ≫ pullback.snd q assocCut =
      (inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.snd _ _ := by
    rw [← map_arrowEnd, ← Category.assoc, h₂, Category.assoc, Category.assoc,
      NDelta.markedFirstArrow_arrowEnd_one, Category.comp_id]
  have hle : Subcomplex.range b ≤ rightSelfTensored (pullback.snd q assocCut) := by
    refine rightSelfTensored.range_le b (by rw [h₂, h₃, Category.assoc]) fun y => ?_
    refine (isInertOver_iff_planar q hq y.1 (ihomEdge (b.app _ y)) ?_ ?_).1
      ((vertex_mem_fullSubcomplex_iff _).1 y.2)
    · rw [← ihomEdge_map_app, ← ihomEdge_map_app]
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) y) h₁
      simp only [NatTrans.comp_app_apply] at h
      exact congrArg ihomEdge h
    · rw [← ihomEdge_map_app]
      have h := congrArg (fun φ => φ.app (op ⦋0⦌) y) h₂
      simp only [NatTrans.comp_app_apply] at h
      exact congrArg ihomEdge h
  exact ⟨Subcomplex.lift b hle, by
    rw [rightSelfTensored.toBase, rightSelfTensored.toOperad, Category.assoc,
      Subcomplex.lift_ι_assoc, h₃], by rw [Subcomplex.lift_ι_assoc, h₁]⟩

/-- **The right action is the source's construction over the operad of right modules.** -/
theorem exists_iso_inertMarkedEdges (hq : IsFibrationOfOperads assProj q) :
    ∃ e : (rightSelfTensored (pullback.snd q assocCut.{u}) : SSet.{u}) ≅
        (inertMarkedEdges (pullback.snd q EkModule.rmToAss.{u}) : SSet.{u}),
      e.hom ≫ (inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.snd _ _ =
          rightSelfTensored.toBase (pullback.snd q assocCut) ∧
        e.hom ≫ (inertMarkedEdges (pullback.snd q EkModule.rmToAss)).ι ≫ pullback.fst _ _ ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) =
          (rightSelfTensored (pullback.snd q assocCut)).ι ≫
            (ihom (Δ[1] : SSet.{u})).map (pullback.fst _ _) := by
  have hpres : PreservesLimitsOfSize.{0, 0} (ihom (Δ[1] : SSet.{u})) :=
    (ihom.adjunction (Δ[1] : SSet.{u})).rightAdjoint_preservesLimits
  have sq := (IsPullback.of_hasPullback q assocCut.{u}).map (ihom (Δ[1] : SSet.{u}))
  obtain ⟨a, ha₁, ha₂⟩ := exists_toInertMarkedEdges q hq
  obtain ⟨b, hb₁, hb₂⟩ := exists_ofInertMarkedEdges q hq
  refine ⟨⟨a, b, ?_, ?_⟩, ha₁, ha₂⟩
  · rw [← cancel_mono (rightSelfTensored _).ι, Category.id_comp]
    refine sq.hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, hb₂, ha₂]
    · rw [Category.assoc, Category.assoc, rightSelfTensored.ι_map, ← Category.assoc b, hb₁,
        Category.assoc, ← Category.assoc a, ← Category.assoc, Category.assoc a, ha₁]
  · rw [← cancel_mono (inertMarkedEdges _).ι, Category.id_comp]
    refine (isPullback_markedEdges q).hom_ext ?_ ?_
    · rw [Category.assoc, Category.assoc, ha₂, hb₂]
    · rw [Category.assoc, Category.assoc, ha₁, hb₁]

end FurtherTheory.RightCut
