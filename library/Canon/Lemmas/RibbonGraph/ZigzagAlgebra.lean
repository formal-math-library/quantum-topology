/-
The zigzag identities of a cap and a cup of the category of ribbon diagrams over the square,
reduced to the zigzag in standard position (Cooke, Excision of skein categories and
factorisation homology, Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.MonoidalStructure
import Canon.Lemmas.RibbonGraph.ZigzagCurves

/-!
# The zigzag identities, reduced to standard position

The zigzag identities of a duality in the category of ribbon diagrams over the square compare
a cap beside an identity, followed by an associator and by an identity beside a cup, with two
unitors. The juxtapositions and the associator place the three tensor factors in halves and
quarters of the square. This file moves them to the standard position, in which the square is
cut into three equal strips in the second coordinate, by straight slides of the tensor factors:
the slides cancel against the associator and compose to the unitors, so that each zigzag
identity follows from the corresponding statement in standard position, which says that the
zigzag is the straight slide of an object from one outer strip to the other.

## Main results

* `RibbonGraphB.RibbonCat.stackHom_zigzag_of_standard`: the first zigzag identity, from the
  zigzag in standard position.
* `RibbonGraphB.RibbonCat.stackHom_zigzag_of_standard'`: the second zigzag identity.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

namespace Block

/-! ### The three strips -/

/-- The strip `y < 1 / 3` is a rectangle. -/
theorem isRect_lThird : IsRect lThird := by
  norm_num [IsRect, lThird, rect]

/-- The strip `2 / 3 < y` is a rectangle. -/
theorem isRect_rThird : IsRect rThird := by
  norm_num [IsRect, rThird, rect]

/-- The three strips of the square form a configuration of strips. -/
theorem isStrip_thirds : IsStrip ![lThird, mThird, rThird] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> norm_num [IsRect, lThird, mThird, rThird, rect]
  · fin_cases i <;> fin_cases j <;> simp at h <;>
      norm_num [YBelow, lThird, mThird, rThird, rect]

/-- The first two strips together and the third strip form a configuration of strips. -/
theorem isStrip_lTwoThirds_rThird : IsStrip ![lTwoThirds, rThird] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> norm_num [IsRect, lTwoThirds, rThird, rect]
  · fin_cases i <;> fin_cases j <;> simp at h
    norm_num [YBelow, lTwoThirds, rThird, rect]

/-- The first strip and the last two strips together form a configuration of strips. -/
theorem isStrip_lThird_rTwoThirds : IsStrip ![lThird, rTwoThirds] := by
  refine ⟨fun j => ?_, fun i j h => ?_⟩
  · fin_cases j <;> norm_num [IsRect, lThird, rTwoThirds, rect]
  · fin_cases i <;> fin_cases j <;> simp at h
    norm_num [YBelow, lThird, rTwoThirds, rect]

/-- The first half of the first two strips is the first strip. -/
theorem lTwoThirds_comp_lHalf : lTwoThirds.comp lHalf = lThird := by
  simp only [lTwoThirds, lHalf, lThird, comp_rect]
  norm_num

/-- The second half of the first two strips is the second strip. -/
theorem lTwoThirds_comp_rHalf : lTwoThirds.comp rHalf = mThird := by
  simp only [lTwoThirds, rHalf, mThird, comp_rect]
  norm_num

/-- The first half of the last two strips is the second strip. -/
theorem rTwoThirds_comp_lHalf : rTwoThirds.comp lHalf = mThird := by
  simp only [rTwoThirds, lHalf, mThird, comp_rect]
  norm_num

/-- The second half of the last two strips is the third strip. -/
theorem rTwoThirds_comp_rHalf : rTwoThirds.comp rHalf = rThird := by
  simp only [rTwoThirds, rHalf, rThird, comp_rect]
  norm_num

end Block

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

namespace RibbonCat

open Block

/-- A straight slide followed by the slide back is the identity. -/
theorem stackHom_slideHom_slideHom_self {n : ℕ} {A : Fin n → Boundary C} {c c' : Fin n → Block}
    {X Y : Boundary C} (hc : IsStrip c) (hc' : IsStrip c')
    (hX : X.pts = ⋃ j, Boundary.movePt (c j) '' (A j).pts)
    (hY : Y.pts = ⋃ j, Boundary.movePt (c' j) '' (A j).pts) :
    stackHom k (slideHom k A hc hc' hX hY) (slideHom k A hc' hc hY hX) = idHom k X := by
  rw [stackHom_slideHom, slideHom_self]

/-- **The first zigzag identity, reduced to standard position.** Let `E` be a diagram from the
unit object to `P ⊗ Q` and `F` a diagram from `Q ⊗ P` to the unit object. Suppose that in
standard position, where the square is cut into three strips, the diagram `E` in the first two
strips beside the vertical ribbons over `P` in the third, followed by the vertical ribbons over
`P` in the first strip beside `F` in the last two, is the straight slide of `P` from the third
strip to the first. Then `E` beside the identity of `P`, followed by the associator and the
identity of `P` beside `F`, is the left unitor followed by the inverse of the right unitor. -/
theorem stackHom_zigzag_of_standard (P Q : Boundary C)
    (E : Diagram Boundary.empty (P.tensor Q)) (F : Diagram (Q.tensor P) Boundary.empty)
    (hstd : ∀ {X₃ W X₁ : Boundary C} (T₁ : Diagram X₃ W) (T₂ : Diagram W X₁)
      (S : Diagram X₃ X₁),
      T₁.figure = E.figure.map (tube fun _ => lTwoThirds) ⊔
        P.cylinder.map (tube fun _ => rThird) →
      T₂.figure = P.cylinder.map (tube fun _ => lThird) ⊔
        F.figure.map (tube fun _ => rTwoThirds) →
      S.figure = P.tubeFigure (slide rThird lThird) →
      stackHom k (T₁.toHom k) (T₂.toHom k) = S.toHom k) :
    stackHom k (tensorHom k (E.toHom k) (idHom k P))
        (stackHom k (assocHom k P Q P) (tensorHom k (idHom k P) (F.toHom k))) =
      stackHom k (leftUnitorHom k P) (rightUnitorInvHom k P) := by
  obtain ⟨V, hV⟩ := P.exists_isVertical
  have hVfig : V.figure = P.cylinder := hV
  -- the objects of the standard position
  obtain ⟨X₃, hX₃⟩ : ∃ X₃ : Boundary C, X₃.pts = ⋃ _ : Fin 1, Boundary.movePt rThird '' P.pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => P)
      (isStrip_single isRect_rThird).isConfig Finset.univ
    exact ⟨X, by simpa [iUnion_const] using hX⟩
  obtain ⟨X₁, hX₁⟩ : ∃ X₁ : Boundary C, X₁.pts = ⋃ _ : Fin 1, Boundary.movePt lThird '' P.pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt (fun _ : Fin 1 => P)
      (isStrip_single isRect_lThird).isConfig Finset.univ
    exact ⟨X, by simpa [iUnion_const] using hX⟩
  obtain ⟨W, hW⟩ : ∃ W : Boundary C, W.pts = ⋃ j : Fin 3,
      Boundary.movePt (![lThird, mThird, rThird] j) '' (![P, Q, P] j).pts := by
    obtain ⟨X, hX⟩ := Boundary.exists_pts_eq_biUnion_movePt ![P, Q, P]
      isStrip_thirds.isConfig Finset.univ
    exact ⟨X, by simpa using hX⟩
  have hX₃' : X₃.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lTwoThirds, rThird] j) '' (![Boundary.empty, P] j).pts := by
    rw [hX₃, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_two, iSup_const]
    simp [Boundary.empty]
  have hX₁' : X₁.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lThird, rTwoThirds] j) '' (![P, Boundary.empty] j).pts := by
    rw [hX₁, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_two, iSup_const]
    simp [Boundary.empty]
  have hW₁ : W.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lTwoThirds, rThird] j) '' (![P.tensor Q, P] j).pts := by
    rw [hW, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_three, iSup_fin_two]
    show Boundary.movePt lThird '' P.pts ∪ Boundary.movePt mThird '' Q.pts ∪
        Boundary.movePt rThird '' P.pts =
      Boundary.movePt lTwoThirds '' (Boundary.movePt lHalf '' P.pts ∪
        Boundary.movePt rHalf '' Q.pts) ∪ Boundary.movePt rThird '' P.pts
    rw [image_union, ← Boundary.image_movePt_comp, ← Boundary.image_movePt_comp,
      lTwoThirds_comp_lHalf, lTwoThirds_comp_rHalf]
  have hW₂ : W.pts = ⋃ j : Fin 2,
      Boundary.movePt (![lThird, rTwoThirds] j) '' (![P, Q.tensor P] j).pts := by
    rw [hW, ← iSup_eq_iUnion, ← iSup_eq_iUnion, iSup_fin_three, iSup_fin_two]
    show Boundary.movePt lThird '' P.pts ∪ Boundary.movePt mThird '' Q.pts ∪
        Boundary.movePt rThird '' P.pts =
      Boundary.movePt lThird '' P.pts ∪ Boundary.movePt rTwoThirds ''
        (Boundary.movePt lHalf '' Q.pts ∪ Boundary.movePt rHalf '' P.pts)
    rw [image_union, ← Boundary.image_movePt_comp, ← Boundary.image_movePt_comp,
      rTwoThirds_comp_lHalf, rTwoThirds_comp_rHalf, union_assoc]
  -- the diagrams
  obtain ⟨T, hT⟩ := E.exists_isTensor V
  obtain ⟨T', hT'⟩ := V.exists_isTensor F
  obtain ⟨T₁, hT₁⟩ := exists_diagram_tubes (Diagram.pair E V)
    (isPath_const isStrip_lTwoThirds_rThird.isConfig) X₃ W hX₃' hW₁
  obtain ⟨T₂, hT₂⟩ := exists_diagram_tubes (Diagram.pair V F)
    (isPath_const isStrip_lThird_rTwoThirds.isConfig) W X₁ hW₂ hX₁'
  obtain ⟨S, hS⟩ := exists_diagram_slide (A := fun _ : Fin 1 => P)
    (isStrip_single isRect_rThird) (isStrip_single isRect_lThird) hX₃ hX₁
  -- the standard position
  have std : stackHom k (T₁.toHom k) (T₂.toHom k) = S.toHom k := by
    refine hstd T₁ T₂ S ?_ ?_ (hS.trans iSup_const)
    · rw [hT₁, iSup_fin_two, ← hVfig]
      rfl
    · rw [hT₂, iSup_fin_two, ← hVfig]
      rfl
  -- naturality of the slides between the halves and the strips
  have n₁ := stackHom_toHom_slideHom k (Diagram.pair E V) isStrip_halves
    isStrip_lTwoThirds_rThird (Boundary.tensor_pts_eq_iUnion Boundary.empty P) hX₃'
    (Boundary.tensor_pts_eq_iUnion (P.tensor Q) P) hW₁ (Diagram.isTensor_iff.1 hT) hT₁
  have n₂ := stackHom_toHom_slideHom k (Diagram.pair V F) isStrip_lThird_rTwoThirds
    isStrip_halves hW₂ (Boundary.tensor_pts_eq_iUnion P (Q.tensor P)) hX₁'
    (Boundary.tensor_pts_eq_iUnion P Boundary.empty) hT₂ (Diagram.isTensor_iff.1 hT')
  -- the slides between the halves and the strips, as slides of the tensor factors
  have hb : slideHom k ![P.tensor Q, P] isStrip_lTwoThirds_rThird isStrip_halves hW₁
      (Boundary.tensor_pts_eq_iUnion (P.tensor Q) P) =
      slideHom k ![P, Q, P] isStrip_thirds isStrip_assoc_source hW
        (Boundary.tensor_tensor_pts P Q P) := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_fin_three]
    show (P.tensor Q).tubeFigure (slide lTwoThirds lHalf) ⊔ P.tubeFigure (slide rThird rHalf) =
      P.tubeFigure (slide lThird (lHalf.comp lHalf)) ⊔
        Q.tubeFigure (slide mThird (lHalf.comp rHalf)) ⊔ P.tubeFigure (slide rThird rHalf)
    rw [Boundary.tubeFigure_tensor_slide, lTwoThirds_comp_lHalf, lTwoThirds_comp_rHalf]
  have hc : slideHom k ![P, Q.tensor P] isStrip_halves isStrip_lThird_rTwoThirds
      (Boundary.tensor_pts_eq_iUnion P (Q.tensor P)) hW₂ =
      slideHom k ![P, Q, P] isStrip_assoc_target isStrip_thirds
        (Boundary.tensor_tensor_pts' P Q P) hW := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_fin_three]
    show P.tubeFigure (slide lHalf lThird) ⊔ (Q.tensor P).tubeFigure (slide rHalf rTwoThirds) =
      P.tubeFigure (slide lHalf lThird) ⊔ Q.tubeFigure (slide (rHalf.comp lHalf) mThird) ⊔
        P.tubeFigure (slide (rHalf.comp rHalf) rThird)
    rw [Boundary.tubeFigure_tensor_slide, rTwoThirds_comp_lHalf, rTwoThirds_comp_rHalf,
      sup_assoc]
  have ha : slideHom k ![Boundary.empty, P] isStrip_halves isStrip_lTwoThirds_rThird
      (Boundary.tensor_pts_eq_iUnion Boundary.empty P) hX₃' =
      slideHom k (fun _ : Fin 1 => P) (isStrip_single isRect_rHalf)
        (isStrip_single isRect_rThird) (Boundary.empty_tensor_pts P) hX₃ := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_const]
    show (Boundary.empty : Boundary C).tubeFigure (slide lHalf lTwoThirds) ⊔
      P.tubeFigure (slide rHalf rThird) = P.tubeFigure (slide rHalf rThird)
    rw [Boundary.tubeFigure_empty, bot_sup_eq]
  have hd : slideHom k ![P, Boundary.empty] isStrip_lThird_rTwoThirds isStrip_halves hX₁'
      (Boundary.tensor_pts_eq_iUnion P Boundary.empty) =
      slideHom k (fun _ : Fin 1 => P) (isStrip_single isRect_lThird)
        (isStrip_single isRect_lHalf) hX₁ (Boundary.tensor_empty_pts P) := by
    refine slideHom_eq_of_figure k _ _ _ _ _ _ _ _ ?_
    rw [iSup_fin_two, iSup_const]
    show P.tubeFigure (slide lThird lHalf) ⊔
      (Boundary.empty : Boundary C).tubeFigure (slide rTwoThirds rHalf) =
        P.tubeFigure (slide lThird lHalf)
    rw [Boundary.tubeFigure_empty, sup_bot_eq]
  -- the two juxtapositions, moved to the standard position
  have eT : T.toHom k = stackHom k
      (slideHom k ![Boundary.empty, P] isStrip_halves isStrip_lTwoThirds_rThird
        (Boundary.tensor_pts_eq_iUnion Boundary.empty P) hX₃')
      (stackHom k (T₁.toHom k) (slideHom k ![P.tensor Q, P] isStrip_lTwoThirds_rThird
        isStrip_halves hW₁ (Boundary.tensor_pts_eq_iUnion (P.tensor Q) P))) := by
    rw [← stackHom_assoc, ← n₁, stackHom_assoc, stackHom_slideHom_slideHom_self,
      stackHom_idHom_right]
  have eT' : T'.toHom k = stackHom k
      (slideHom k ![P, Q.tensor P] isStrip_halves isStrip_lThird_rTwoThirds
        (Boundary.tensor_pts_eq_iUnion P (Q.tensor P)) hW₂)
      (stackHom k (T₂.toHom k) (slideHom k ![P, Boundary.empty] isStrip_lThird_rTwoThirds
        isStrip_halves hX₁' (Boundary.tensor_pts_eq_iUnion P Boundary.empty))) := by
    rw [n₂, ← stackHom_assoc, stackHom_slideHom_slideHom_self, stackHom_idHom_left]
  have mid : stackHom k (slideHom k ![P.tensor Q, P] isStrip_lTwoThirds_rThird isStrip_halves
      hW₁ (Boundary.tensor_pts_eq_iUnion (P.tensor Q) P))
      (stackHom k (assocHom k P Q P) (slideHom k ![P, Q.tensor P] isStrip_halves
        isStrip_lThird_rTwoThirds (Boundary.tensor_pts_eq_iUnion P (Q.tensor P)) hW₂)) =
      idHom k W := by
    rw [hb, hc, assocHom, stackHom_slideHom, stackHom_slideHom, slideHom_self]
  have hS' : S.toHom k = slideHom k (fun _ : Fin 1 => P) (isStrip_single isRect_rThird)
      (isStrip_single isRect_lThird) hX₃ hX₁ :=
    (slideHom_eq k _ _ _ _ hS).symm
  rw [idHom_eq k hV, tensorHom_toHom k hT, tensorHom_toHom k hT', eT, eT']
  simp only [stackHom_assoc]
  rw [← stackHom_assoc k (assocHom k P Q P), ← stackHom_assoc k _ (stackHom k _ _), mid,
    stackHom_idHom_left, ← stackHom_assoc k (T₁.toHom k), std, ha, hd, hS', stackHom_slideHom,
    stackHom_slideHom, leftUnitorHom, rightUnitorInvHom, stackHom_slideHom]

/-- **The second zigzag identity, reduced to standard position.** Let `E` be a diagram from
the unit object to `P ⊗ Q` and `F` a diagram from `Q ⊗ P` to the unit object. Suppose that in
standard position, where the square is cut into three strips, the vertical ribbons over `Q` in
the first strip beside `E` in the last two, followed by `F` in the first two strips beside the
vertical ribbons over `Q` in the third, is the straight slide of `Q` from the first strip to
the third. Then the identity of `Q` beside `E`, followed by the inverse associator and `F`
beside the identity of `Q`, is the right unitor followed by the inverse of the left unitor. -/
theorem stackHom_zigzag_of_standard' (P Q : Boundary C)
    (E : Diagram Boundary.empty (P.tensor Q)) (F : Diagram (Q.tensor P) Boundary.empty)
    (hstd : ∀ {X₁ W X₃ : Boundary C} (T₁ : Diagram X₁ W) (T₂ : Diagram W X₃)
      (S : Diagram X₁ X₃),
      T₁.figure = Q.cylinder.map (tube fun _ => lThird) ⊔
        E.figure.map (tube fun _ => rTwoThirds) →
      T₂.figure = F.figure.map (tube fun _ => lTwoThirds) ⊔
        Q.cylinder.map (tube fun _ => rThird) →
      S.figure = Q.tubeFigure (slide lThird rThird) →
      stackHom k (T₁.toHom k) (T₂.toHom k) = S.toHom k) :
    stackHom k (tensorHom k (idHom k Q) (E.toHom k))
        (stackHom k (assocInvHom k Q P Q) (tensorHom k (F.toHom k) (idHom k Q))) =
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
  -- the standard position
  have std : stackHom k (T₁.toHom k) (T₂.toHom k) = S.toHom k := by
    refine hstd T₁ T₂ S ?_ ?_ (hS.trans iSup_const)
    · rw [hT₁, iSup_fin_two, ← hVfig]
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
  have mid : stackHom k (slideHom k ![Q, P.tensor Q] isStrip_lThird_rTwoThirds isStrip_halves
      hW₁ (Boundary.tensor_pts_eq_iUnion Q (P.tensor Q)))
      (stackHom k (assocInvHom k Q P Q) (slideHom k ![Q.tensor P, Q] isStrip_halves
        isStrip_lTwoThirds_rThird (Boundary.tensor_pts_eq_iUnion (Q.tensor P) Q) hW₂)) =
      idHom k W := by
    rw [hb, hc, assocInvHom, stackHom_slideHom, stackHom_slideHom, slideHom_self]
  have hS' : S.toHom k = slideHom k (fun _ : Fin 1 => Q) (isStrip_single isRect_lThird)
      (isStrip_single isRect_rThird) hX₁ hX₃ :=
    (slideHom_eq k _ _ _ _ hS).symm
  rw [idHom_eq k hV, tensorHom_toHom k hT, tensorHom_toHom k hT', eT, eT']
  simp only [stackHom_assoc]
  rw [← stackHom_assoc k (assocInvHom k Q P Q), ← stackHom_assoc k _ (stackHom k _ _), mid,
    stackHom_idHom_left, ← stackHom_assoc k (T₁.toHom k), std, ha, hd, hS', stackHom_slideHom,
    stackHom_slideHom, rightUnitorHom, leftUnitorInvHom, stackHom_slideHom]

end RibbonCat

end RibbonGraphB

end
