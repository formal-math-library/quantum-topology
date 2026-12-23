/-
The colours that the tangle of a cut closed diagram admits.
-/
import Canon.Lemmas.FurtherNotions.KirbyPair.FootEnds
import Canon.Lemmas.RibbonGraph.Eval.Centred

/-!
# The tangle of a closed ribbon diagram whose coupons are cut out

When the coupons of a closed ribbon diagram are cut out, a tangle is left whose end points are the
legs of the coupons.  Its strings are the ribbons: colours of its end points are the colours of its
strings exactly when they are given by a colour of every ribbon.

## Main results

* `Supplements.StateSum.admits_tangleClass_iff`.
-/

open CategoryTheory RibbonGraphB RibbonGraphB.Diagram FurtherNotions.KirbyPair Set

noncomputable section

universe w v u

namespace Supplements.StateSum

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [RightRigidCategory V]
  {D : Diagram (Boundary.empty : Boundary V) Boundary.empty}

/-- The tangle of a cut closed diagram admits the colours that are given by colours of the
ribbons. -/
theorem admits_tangleClass_iff (hann : ∀ r, D.graph.annular r = false) (X : D.Cutting)
    {S : Type w} [Nonempty S] {α : List S} :
    (X.diagram.tangleClass X.isCut.coupons_eq_zero (X.isCut.isCentred Boundary.isCentred_empty)
      Boundary.isCentred_empty).Admits α [] ↔
      ∃ l : Fin D.graph.ribbons → S, (X.order.flatMap (feet D.graph)).map (fun b => l b.1) = α := by
  obtain ⟨δ₁, hδ₁, hX⟩ := X.exists_tangleClass_eq Boundary.isCentred_empty Boundary.isCentred_empty
  obtain ⟨p, hp, hf⟩ := TailSystem.exists_forall_isFine X.isClear.isSeparated
  have hδ : min δ₁ p.1 / 2 ∈ Ioo 0 (min δ₁ p.1) :=
    ⟨half_pos (lt_min hδ₁ hp), half_lt_self (lt_min hδ₁ hp)⟩
  have hf' := hf _ ⟨hδ.1, hδ.2.trans_le (min_le_right _ _)⟩
  rw [hX _ _ hf' (hδ.2.trans_le (min_le_left _ _))]
  set E := X.tails.cutDiagram X.isClear.isSeparated hf' X.bottom X.isCut.pts_eq
  have hA := X.isCut.isCentred (Boundary.isCentred_empty (C := V))
  have hT : (E.tangleClass rfl hA Boundary.isCentred_empty).IsClassOf
      (E.tangle rfl hA Boundary.isCentred_empty) := TangleB.FramedHom.isClassOf_mk _ _
  have hbot := drop_faceEnds X hann hf' hA Boundary.isCentred_empty
  rw [Boundary.pointList_empty, List.length_nil, List.drop_zero] at hbot
  have htop : (E.tangle rfl hA Boundary.isCentred_empty).toTangleB.faceEnds true = [] := by
    have h := congrArg List.length (E.map_endPoint_faceEnds rfl hA Boundary.isCentred_empty
      E.graph.arcEquiv E.graph.circleEquiv true)
    rw [List.length_map, List.length_map, if_pos rfl, Boundary.pointList_empty] at h
    exact List.length_eq_zero_iff.1 h
  rw [hT.admits_iff, TangleB.admits_iff_exists_colWord]
  simp only [TangleB.colWord, htop, List.map_nil, and_true, List.map_map]
  let ea := D.graph.cut.arcEquiv
  constructor
  · rintro ⟨col, rfl⟩
    refine ⟨fun r => col (ea.symm (⟨r, hann r⟩ : {r // D.graph.annular r = false})), ?_⟩
    exact ((congrArg (List.map fun e : Fin _ × Bool => col e.1) hbot).trans List.map_map).symm
  · rintro ⟨l, rfl⟩
    refine ⟨fun i => l (ea i).1, ?_⟩
    refine (congrArg (List.map fun e : Fin _ × Bool => l (ea e.1).1) hbot).trans
      (List.map_map.trans ?_)
    exact List.map_congr_left fun b _ => congrArg l (congrArg Subtype.val (ea.apply_symm_apply _))

end Supplements.StateSum

end
