/-
The mate of the twist of an object of the category of coloured ribbon diagrams over the
square, from the twisted zigzag in standard position (Cooke, Excision of skein categories and
factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.RigidStructure

/-!
# The mate of the twist, from the twisted zigzag in standard position

The ribbon law of the category of coloured ribbon diagrams over the square says that the mate
of the twist of an object is the twist of its dual. The mate of the twist of `P` is the cap of
`P` beside the identity of the dual, followed by the twist of `P` on the middle factor and by
the cup of `P`. This file moves the three layers to the standard position, in which the square
is cut into three equal strips in the second coordinate, and shows that the ribbon law for `P`
follows from the statement that the zigzag in standard position with the full turn of `P` on
the middle strip and the reversed full turn of the dual on the third strip is the straight
slide of the dual from the first strip to the third.

## Main results

* `RibbonGraphB.RibbonCat.stackHom_zigzag_mid_of_standard`: the zigzag with a middle layer, from
  the standard position.
* `RibbonGraphB.RibbonCat.rightAdjointMate_twist_of_standard`: the mate of the twist of an
  object is the twist of its dual, from the twisted zigzag in standard position.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace RibbonCat

open Block

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [MonoidalCategory C]
  [RightRigidCategory C]

/-- **The zigzag with a middle layer, reduced to standard position.** Let `E` be a diagram
from the unit object to `P ⊗ Q`, `F` a diagram from `Q ⊗ P` to the unit object, and `G`, `G'`
diagrams from `P` to `P` and from `Q` to `Q`. Suppose that in standard position, where the
square is cut into three strips, the vertical ribbons over `Q` in the first strip beside `E` in
the last two, followed by the vertical ribbons over `Q` in the first strip beside `G` in the
second and `G'` in the third, followed by `F` in the first two strips beside the vertical
ribbons over `Q` in the third, is the straight slide of `Q` from the first strip to the third.
Then the identity of `Q` beside `E`, followed by the identity of `Q` beside `G` beside `G'`, by
the inverse associator and by `F` beside the identity of `Q`, is the right unitor followed by
the inverse of the left unitor. -/
theorem stackHom_zigzag_mid_of_standard (P Q : Boundary C)
    (E : Diagram Boundary.empty (P.tensor Q)) (F : Diagram (Q.tensor P) Boundary.empty)
    (G : Diagram P P) (G' : Diagram Q Q)
    (hstd : ∀ {X₁ W X₃ : Boundary C} (T₁ : Diagram X₁ W) (M : Diagram W W) (T₂ : Diagram W X₃)
      (S : Diagram X₁ X₃),
      T₁.figure = Q.cylinder.map (tube fun _ => lThird) ⊔
        E.figure.map (tube fun _ => rTwoThirds) →
      M.figure = Q.cylinder.map (tube fun _ => lThird) ⊔ G.figure.map (tube fun _ => mThird) ⊔
        G'.figure.map (tube fun _ => rThird) →
      T₂.figure = F.figure.map (tube fun _ => lTwoThirds) ⊔
        Q.cylinder.map (tube fun _ => rThird) →
      S.figure = Q.tubeFigure (slide lThird rThird) →
      stackHom k (stackHom k (T₁.toHom k) (M.toHom k)) (T₂.toHom k) = S.toHom k) :
    stackHom k (tensorHom k (idHom k Q) (E.toHom k))
        (stackHom k (tensorHom k (idHom k Q) (tensorHom k (G.toHom k) (G'.toHom k)))
          (stackHom k (assocInvHom k Q P Q) (tensorHom k (F.toHom k) (idHom k Q)))) =
      stackHom k (rightUnitorHom k Q) (leftUnitorInvHom k Q) := by
  obtain ⟨V, hV⟩ := Q.exists_isVertical
  have hVfig : V.figure = Q.cylinder := hV
  -- the objects of the standard position
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : Boundary C, X₁.pts = ⋃ _ : Fin 1, Boundary.movePt lThird '' Q.pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => Q)
      (isStrip_single isRect_lThird).isConfig Finset.univ
    exact ⟨X, by simpa [iUnion_const] using hX⟩
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : Boundary C, X₃.pts = ⋃ _ : Fin 1, Boundary.movePt rThird '' Q.pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => Q)
      (isStrip_single isRect_rThird).isConfig Finset.univ
    exact ⟨X, by simpa [iUnion_const] using hX⟩
  obtain ⟨W, hW⟩ : ∃ W : Boundary C, W.pts = ⋃ j : Fin 3,
      Boundary.movePt (![lThird, mThird, rThird] j) '' (![Q, P, Q] j).pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt ![Q, P, Q]
      isStrip_thirds.isConfig Finset.univ
    exact ⟨X, by simpa using hX⟩
  have hX₁' : X₁.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lThird, rTwoThirds] j) '' (![Q, Boundary.empty] j).pts := by
    rw [hX₁, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_two, iSup_const]
    simp [Boundary.empty]
  have hX₃' : X₃.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lTwoThirds, rThird] j) '' (![Boundary.empty, Q] j).pts := by
    rw [hX₃, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_two, iSup_const]
    simp [Boundary.empty]
  have hW₁ : W.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lThird, rTwoThirds] j) '' (![Q, P.tensor Q] j).pts := by
    rw [hW, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_three, iSup_fin_two]
    show Boundary.movePt lThird '' Q.pts ∪ Boundary.movePt mThird '' P.pts ∪
        Boundary.movePt rThird '' Q.pts =
      Boundary.movePt lThird '' Q.pts ∪ Boundary.movePt rTwoThirds ''
        (Boundary.movePt lHalf '' P.pts ∪ Boundary.movePt rHalf '' Q.pts)
    rw [image_union, ← Boundary.image_movePt_comp, ← Boundary.image_movePt_comp,
      rTwoThirds_comp_lHalf, rTwoThirds_comp_rHalf, union_assoc]
  have hW₂ : W.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lTwoThirds, rThird] j) '' (![Q.tensor P, Q] j).pts := by
    rw [hW, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_three, iSup_fin_two]
    show Boundary.movePt lThird '' Q.pts ∪ Boundary.movePt mThird '' P.pts ∪
        Boundary.movePt rThird '' Q.pts =
      Boundary.movePt lTwoThirds '' (Boundary.movePt lHalf '' Q.pts ∪
        Boundary.movePt rHalf '' P.pts) ∪ Boundary.movePt rThird '' Q.pts
    rw [image_union, ← Boundary.image_movePt_comp, ← Boundary.image_movePt_comp,
      lTwoThirds_comp_lHalf, lTwoThirds_comp_rHalf]
  -- the diagrams
  obtain ⟨T, hT⟩ := V.exists_isTensor E
  obtain ⟨T', hT'⟩ := F.exists_isTensor V
  obtain ⟨T₁, hT₁⟩ := exists_diagram_tubes (Diagram.pair V E)
    (isPath_const isStrip_lThird_rTwoThirds.isConfig) X₁ W hX₁' hW₁
  obtain ⟨T₂, hT₂⟩ := exists_diagram_tubes (Diagram.pair F V)
    (isPath_const isStrip_lTwoThirds_rThird.isConfig) W X₃ hW₂ hX₃'
  obtain ⟨S, hS⟩ := exists_diagram_slide (A := fun _ : Fin 1 => Q)
    (isStrip_single isRect_lThird) (isStrip_single isRect_rThird) hX₁ hX₃
  obtain ⟨H, hH⟩ := G.exists_isTensor G'
  obtain ⟨Tm, hTm⟩ := V.exists_isTensor H
  obtain ⟨M, hM⟩ := exists_diagram_tubes (Diagram.triple V G G')
    (isPath_const isStrip_thirds.isConfig) W W hW hW
  -- the standard position
  have std : stackHom k (stackHom k (T₁.toHom k) (M.toHom k)) (T₂.toHom k) = S.toHom k := by
    refine hstd T₁ M T₂ S ?_ ?_ ?_ (hS.trans iSup_const)
    · rw [hT₁, iSup_fin_two, ← hVfig]
      rfl
    · rw [hM, iSup_fin_three, ← hVfig]
      rfl
    · rw [hT₂, iSup_fin_two, ← hVfig]
      rfl
  -- naturality of the slides between the halves and the strips
  have n₁ := stackHom_toHom_slideHom k (Diagram.pair V E) isStrip_halves
    isStrip_lThird_rTwoThirds (Boundary.tensor_pts_eq_iUnion Q Boundary.empty) hX₁'
    (Boundary.tensor_pts_eq_iUnion Q (P.tensor Q)) hW₁ (Diagram.isTensor_iff.1 hT) hT₁
  have n₂ := stackHom_toHom_slideHom k (Diagram.pair F V) isStrip_lTwoThirds_rThird
    isStrip_halves hW₂ (Boundary.tensor_pts_eq_iUnion (Q.tensor P) Q) hX₃'
    (Boundary.tensor_pts_eq_iUnion Boundary.empty Q) hT₂ (Diagram.isTensor_iff.1 hT')
  have n₃ := stackHom_toHom_slideHom k (Diagram.triple V G G') isStrip_assoc_target
    isStrip_thirds (Boundary.tensor_tensor_pts' Q P Q) hW (Boundary.tensor_tensor_pts' Q P Q) hW
    (T := Tm) (T' := M) (by
      have e : Tm.figure = _ := hTm
      have e₁ : H.figure = _ := hH
      rw [iSup_fin_three, e, e₁, Figure.map_sup,
        Figure.map_tube_tube contDiff_const contDiff_const,
        Figure.map_tube_tube contDiff_const contDiff_const, sup_assoc]
      rfl) hM
  -- the slides between the halves and the strips, as slides of the tensor factors
  have hb : slideHom k ![Q, P.tensor Q] isStrip_lThird_rTwoThirds isStrip_halves hW₁
      (Boundary.tensor_pts_eq_iUnion Q (P.tensor Q)) =
      slideHom k ![Q, P, Q] isStrip_thirds isStrip_assoc_target hW
        (Boundary.tensor_tensor_pts' Q P Q) := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_fin_three]
    show Q.tubeFigure (slide lThird lHalf) ⊔ (P.tensor Q).tubeFigure (slide rTwoThirds rHalf) =
      Q.tubeFigure (slide lThird lHalf) ⊔ P.tubeFigure (slide mThird (rHalf.comp lHalf)) ⊔
        Q.tubeFigure (slide rThird (rHalf.comp rHalf))
    rw [Boundary.tubeFigure_tensor_slide, rTwoThirds_comp_lHalf, rTwoThirds_comp_rHalf,
      sup_assoc]
  have hc : slideHom k ![Q.tensor P, Q] isStrip_halves isStrip_lTwoThirds_rThird
      (Boundary.tensor_pts_eq_iUnion (Q.tensor P) Q) hW₂ =
      slideHom k ![Q, P, Q] isStrip_assoc_source isStrip_thirds
        (Boundary.tensor_tensor_pts Q P Q) hW := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_fin_three]
    show (Q.tensor P).tubeFigure (slide lHalf lTwoThirds) ⊔ Q.tubeFigure (slide rHalf rThird) =
      Q.tubeFigure (slide (lHalf.comp lHalf) lThird) ⊔
        P.tubeFigure (slide (lHalf.comp rHalf) mThird) ⊔ Q.tubeFigure (slide rHalf rThird)
    rw [Boundary.tubeFigure_tensor_slide, lTwoThirds_comp_lHalf, lTwoThirds_comp_rHalf]
  have ha : slideHom k ![Q, Boundary.empty] isStrip_halves isStrip_lThird_rTwoThirds
      (Boundary.tensor_pts_eq_iUnion Q Boundary.empty) hX₁' =
      slideHom k (fun _ : Fin 1 => Q) (isStrip_single isRect_lHalf)
        (isStrip_single isRect_lThird) (Boundary.tensor_empty_pts Q) hX₁ := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_const]
    show Q.tubeFigure (slide lHalf lThird) ⊔
      (Boundary.empty : Boundary C).tubeFigure (slide rHalf rTwoThirds) =
        Q.tubeFigure (slide lHalf lThird)
    rw [Boundary.tubeFigure_empty, sup_bot_eq]
  have hd : slideHom k ![Boundary.empty, Q] isStrip_lTwoThirds_rThird isStrip_halves hX₃'
      (Boundary.tensor_pts_eq_iUnion Boundary.empty Q) =
      slideHom k (fun _ : Fin 1 => Q) (isStrip_single isRect_rThird)
        (isStrip_single isRect_rHalf) hX₃ (Boundary.empty_tensor_pts Q) := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_const]
    show (Boundary.empty : Boundary C).tubeFigure (slide lTwoThirds lHalf) ⊔
      Q.tubeFigure (slide rThird rHalf) = Q.tubeFigure (slide rThird rHalf)
    rw [Boundary.tubeFigure_empty, bot_sup_eq]
  -- the two juxtapositions, moved to the standard position
  have eT : T.toHom k = stackHom k
      (slideHom k ![Q, Boundary.empty] isStrip_halves isStrip_lThird_rTwoThirds
        (Boundary.tensor_pts_eq_iUnion Q Boundary.empty) hX₁')
      (stackHom k (T₁.toHom k) (slideHom k ![Q, P.tensor Q] isStrip_lThird_rTwoThirds
        isStrip_halves hW₁ (Boundary.tensor_pts_eq_iUnion Q (P.tensor Q)))) := by
    rw [← stackHom_assoc, ← n₁, stackHom_assoc, stackHom_slideHom_slideHom_self,
      stackHom_idHom_right]
  have eT' : T'.toHom k = stackHom k
      (slideHom k ![Q.tensor P, Q] isStrip_halves isStrip_lTwoThirds_rThird
        (Boundary.tensor_pts_eq_iUnion (Q.tensor P) Q) hW₂)
      (stackHom k (T₂.toHom k) (slideHom k ![Boundary.empty, Q] isStrip_lTwoThirds_rThird
        isStrip_halves hX₃' (Boundary.tensor_pts_eq_iUnion Boundary.empty Q))) := by
    rw [n₂, ← stackHom_assoc, stackHom_slideHom_slideHom_self, stackHom_idHom_left]
  have eTm : Tm.toHom k = stackHom k
      (slideHom k ![Q, P, Q] isStrip_assoc_target isStrip_thirds
        (Boundary.tensor_tensor_pts' Q P Q) hW)
      (stackHom k (M.toHom k) (slideHom k ![Q, P, Q] isStrip_thirds isStrip_assoc_target hW
        (Boundary.tensor_tensor_pts' Q P Q))) := by
    rw [← stackHom_assoc, ← n₃, stackHom_assoc, stackHom_slideHom_slideHom_self,
      stackHom_idHom_right]
  have mid₁ : ∀ {Z : Boundary C} (g : RibbonCat.Hom k W Z),
      stackHom k (slideHom k ![Q, P.tensor Q] isStrip_lThird_rTwoThirds isStrip_halves
        hW₁ (Boundary.tensor_pts_eq_iUnion Q (P.tensor Q)))
        (stackHom k (slideHom k ![Q, P, Q] isStrip_assoc_target isStrip_thirds
          (Boundary.tensor_tensor_pts' Q P Q) hW) g) = g := by
    intro Z g
    rw [hb, ← stackHom_assoc, stackHom_slideHom, slideHom_self, stackHom_idHom_left]
  have mid₂ : ∀ {Z : Boundary C} (g : RibbonCat.Hom k W Z),
      stackHom k (slideHom k ![Q, P, Q] isStrip_thirds isStrip_assoc_target hW
        (Boundary.tensor_tensor_pts' Q P Q))
        (stackHom k (assocInvHom k Q P Q) (stackHom k (slideHom k ![Q.tensor P, Q] isStrip_halves
          isStrip_lTwoThirds_rThird (Boundary.tensor_pts_eq_iUnion (Q.tensor P) Q) hW₂) g)) =
      g := by
    intro Z g
    rw [hc, assocInvHom, ← stackHom_assoc k (slideHom k _ _ _ _ _), stackHom_slideHom,
      ← stackHom_assoc, stackHom_slideHom, slideHom_self, stackHom_idHom_left]
  have std' : ∀ {Z : Boundary C} (g : RibbonCat.Hom k X₃ Z),
      stackHom k (T₁.toHom k) (stackHom k (M.toHom k) (stackHom k (T₂.toHom k) g)) =
        stackHom k (S.toHom k) g := by
    intro Z g
    rw [← std, stackHom_assoc, stackHom_assoc]
  have hS' : S.toHom k = slideHom k (fun _ : Fin 1 => Q) (isStrip_single isRect_lThird)
      (isStrip_single isRect_rThird) hX₁ hX₃ :=
    (slideHom_eq k _ _ _ _ hS).symm
  rw [idHom_eq k hV, tensorHom_toHom k hH, tensorHom_toHom k hT, tensorHom_toHom k hTm,
    tensorHom_toHom k hT', eT, eTm, eT']
  simp only [stackHom_assoc]
  rw [mid₁, mid₂, std', ha, hd, hS', stackHom_slideHom, stackHom_slideHom, rightUnitorHom,
    leftUnitorInvHom, stackHom_slideHom]

/-! ### The mate of the twist -/

/-- The vertical ribbons over an object carried along the full turn run backwards form a
diagram. -/
theorem exists_diagram_twistInv (A : Boundary C) :
    ∃ E : Diagram A A, E.figure = A.tubeFigure fun t => fullTurn (1 - t) := by
  obtain ⟨E, hE⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => A) isPath_fullTurn.rev A A
    (by rw [Block.rev_zero]; exact pts_fullTurn_one A)
    (by rw [Block.rev_one]; exact pts_fullTurn_zero A)
  exact ⟨E, hE.trans (iSup_const (a := A.tubeFigure fun t => fullTurn (1 - t)))⟩

/-- The inverse of the twist of an object is the morphism of every diagram whose figure is the
tube of the object along the full turn run backwards. -/
theorem twistInvHom_eq (A : Boundary C) {E : Diagram A A}
    (hE : E.figure = A.tubeFigure fun t => fullTurn (1 - t)) : twistInvHom k A = E.toHom k :=
  pathHom_eq k _ _ _ (hE.trans (iSup_const (a := A.tubeFigure fun t => fullTurn (1 - t))).symm)

/-- The zigzag of the cap and the cup of an object `P` with the twist of `P` on the middle
factor and the inverse of the twist of the dual on the last factor is the right unitor followed
by the inverse of the left unitor, if in standard position the zigzag with the full turn of `P`
on the middle strip and the reversed full turn of the dual on the third strip is the straight
slide of the dual from the first strip to the third. -/
theorem stackHom_capHom_twistHom_cupHom_of_standard (P : Boundary C)
    (hstd : ∀ {c c' : ℝ}, P.IsPush c → P.IsPush c' → ∀ {X₁ W X₃ : Boundary C}
      (T₁ : Diagram X₁ W) (M : Diagram W W) (T₂ : Diagram W X₃) (S : Diagram X₁ X₃),
      T₁.figure = P.dual.cylinder.map (tube fun _ => lThird) ⊔
        (P.arcsFigure true c).map (tube fun _ => rTwoThirds) →
      M.figure = P.dual.cylinder.map (tube fun _ => lThird) ⊔
        (P.tubeFigure fullTurn).map (tube fun _ => mThird) ⊔
        (P.dual.tubeFigure fun t => fullTurn (1 - t)).map (tube fun _ => rThird) →
      T₂.figure = (P.arcsFigure false c').map (tube fun _ => lTwoThirds) ⊔
        P.dual.cylinder.map (tube fun _ => rThird) →
      S.figure = P.dual.tubeFigure (slide lThird rThird) →
      stackHom k (stackHom k (T₁.toHom k) (M.toHom k)) (T₂.toHom k) = S.toHom k) :
    stackHom k (tensorHom k (idHom k P.dual) (capHom k P))
        (stackHom k (tensorHom k (idHom k P.dual)
            (tensorHom k (twistHom k P) (twistInvHom k P.dual)))
          (stackHom k (assocInvHom k P.dual P P.dual)
            (tensorHom k (cupHom k P) (idHom k P.dual)))) =
      stackHom k (rightUnitorHom k P.dual) (leftUnitorInvHom k P.dual) := by
  obtain ⟨c, hc⟩ := P.exists_isPush
  obtain ⟨E, hE⟩ := exists_diagram_arcs true P hc Boundary.empty (P.tensor P.dual) rfl rfl
  obtain ⟨F, hF⟩ := exists_diagram_arcs false P hc (P.dual.tensor P) Boundary.empty rfl rfl
  obtain ⟨G, hG⟩ := exists_diagram_twist P
  obtain ⟨G', hG'⟩ := exists_diagram_twistInv P.dual
  rw [capHom_eq k P hc hE, cupHom_eq k P hc hF, twistHom_eq k P hG, twistInvHom_eq k P.dual hG']
  refine stackHom_zigzag_mid_of_standard k P P.dual E F G G' fun T₁ M T₂ S h₁ hM h₂ hS => ?_
  exact hstd hc hc T₁ M T₂ S (by rw [h₁, hE]) (by rw [hM, hG, hG']) (by rw [h₂, hF]) hS

variable (C) in
/-- **The ribbon law for an object, from the twisted zigzag in standard position.** The mate
of the twist of an object `P` is the twist of the dual of `P`, if in standard position the
zigzag of the cap and the cup of `P` with the full turn of `P` on the middle strip and the
reversed full turn of the dual on the third strip is the straight slide of the dual from the
first strip to the third. -/
theorem rightAdjointMate_twist_of_standard (P : Boundary C)
    (hstd : ∀ {c c' : ℝ}, P.IsPush c → P.IsPush c' → ∀ {X₁ W X₃ : Boundary C}
      (T₁ : Diagram X₁ W) (M : Diagram W W) (T₂ : Diagram W X₃) (S : Diagram X₁ X₃),
      T₁.figure = P.dual.cylinder.map (tube fun _ => lThird) ⊔
        (P.arcsFigure true c).map (tube fun _ => rTwoThirds) →
      M.figure = P.dual.cylinder.map (tube fun _ => lThird) ⊔
        (P.tubeFigure fullTurn).map (tube fun _ => mThird) ⊔
        (P.dual.tubeFigure fun t => fullTurn (1 - t)).map (tube fun _ => rThird) →
      T₂.figure = (P.arcsFigure false c').map (tube fun _ => lTwoThirds) ⊔
        P.dual.cylinder.map (tube fun _ => rThird) →
      S.figure = P.dual.tubeFigure (slide lThird rThird) →
      stackHom k (stackHom k (T₁.toHom k) (M.toHom k)) (T₂.toHom k) = S.toHom k) :
    letI := monoidalCategory k C
    letI := rightRigidCategory k C
    rightAdjointMate ((twistIso k C).hom.app P) = (twistIso k C).hom.app (Boundary.dual P) := by
  let _ := monoidalCategory k C
  let _ := rightRigidCategory k C
  let P' : RibbonCat k C := P
  let Q : RibbonCat k C := Boundary.dual P
  let η : 𝟙_ (RibbonCat k C) ⟶ P' ⊗ Q := capHom k P
  let ε : Q ⊗ P' ⟶ 𝟙_ (RibbonCat k C) := cupHom k P
  let θ : P' ⟶ P' := twistHom k P
  let τ : Q ⟶ Q := twistHom k (Boundary.dual P)
  let τ' : Q ⟶ Q := twistInvHom k (Boundary.dual P)
  have key : Q ◁ η ≫ Q ◁ (θ ⊗ₘ τ') ≫ (α_ Q P' Q).inv ≫ ε ▷ Q = (ρ_ Q).hom ≫ (λ_ Q).inv :=
    stackHom_capHom_twistHom_cupHom_of_standard k P hstd
  have hτ : τ' ≫ τ = 𝟙 Q := stackHom_twistInvHom_twistHom k _
  have h2 : Q ◁ (θ ⊗ₘ τ') ≫ (α_ Q P' Q).inv ≫ ε ▷ Q ≫ (λ_ Q).hom =
      Q ◁ θ ▷ Q ≫ (α_ Q P' Q).inv ≫ ε ▷ Q ≫ (λ_ Q).hom ≫ τ' := by
    rw [tensorHom_def, MonoidalCategory.whiskerLeft_comp, Category.assoc,
      associator_inv_naturality_right_assoc, whisker_exchange_assoc, leftUnitor_naturality]
  have h1 : Q ◁ η ≫ Q ◁ θ ▷ Q ≫ (α_ Q P' Q).inv ≫ ε ▷ Q ≫ (λ_ Q).hom ≫ τ' = (ρ_ Q).hom := by
    rw [← h2]
    have h := congrArg (· ≫ (λ_ Q).hom) key
    simpa using h
  show (ρ_ Q).inv ≫ Q ◁ η ≫ Q ◁ θ ▷ Q ≫ (α_ Q P' Q).inv ≫ ε ▷ Q ≫ (λ_ Q).hom = τ
  calc (ρ_ Q).inv ≫ Q ◁ η ≫ Q ◁ θ ▷ Q ≫ (α_ Q P' Q).inv ≫ ε ▷ Q ≫ (λ_ Q).hom
      = (ρ_ Q).inv ≫ (Q ◁ η ≫ Q ◁ θ ▷ Q ≫ (α_ Q P' Q).inv ≫ ε ▷ Q ≫ (λ_ Q).hom ≫ τ') ≫ τ := by
        simp only [Category.assoc, hτ, Category.comp_id]
    _ = τ := by rw [h1, Iso.inv_hom_id_assoc]

end RibbonCat

end RibbonGraphB

end
