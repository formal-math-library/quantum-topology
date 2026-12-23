/-
The braiding of the category of coloured ribbon diagrams over the square as a morphism: it is
invertible and natural (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.PathHom
import Canon.Lemmas.RibbonGraph.TensorHom
import Canon.Lemmas.RibbonGraph.BraidPaths

/-!
# The braiding of ribbon diagrams as a morphism

The braiding of two objects is the morphism given by the vertical ribbons over the two objects
carried along the crossing of the two halves of the square, the first object passing through
the front half and the second through the back half. The crossing run backwards gives its
inverse, and the braiding commutes with the juxtapositions of morphisms.

## Main definitions and results

* `RibbonGraphB.RibbonCat.braidHom`: the braiding of two objects, the morphism of every diagram
  whose figure is the figure of the braiding (`RibbonGraphB.RibbonCat.braidHom_eq`).
* `RibbonGraphB.RibbonCat.braidInvHom`: the morphism of the crossing run backwards. It is the
  inverse of the braiding (`RibbonGraphB.RibbonCat.stackHom_braidHom_braidInvHom`,
  `RibbonGraphB.RibbonCat.stackHom_braidInvHom_braidHom`).
* `RibbonGraphB.RibbonCat.stackHom_tensorHom_braidHom`: the braiding is natural.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-- The two halves of the square in the second coordinate, in the opposite order, form a block
configuration. -/
theorem Block.isConfig_halves_swap : Block.IsConfig ![Block.rHalf, Block.lHalf] := by
  have h : Block.IsConfig ![Block.cross Block.front Block.lHalf Block.rHalf 1,
      Block.cross Block.back Block.rHalf Block.lHalf 1] := Block.isPath_cross.isConfig 1
  rwa [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_ge _ _ _ (by norm_num)] at h

variable (k : Type w) [CommRing k]

namespace RibbonCat

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `A ⊗ B` are the points of the two factors moved by the blocks at the start of
the crossing. -/
theorem pts_cross_zero (A B : Boundary C) :
    (A.tensor B).pts = ⋃ j : Fin 2, Boundary.movePt
      (![Block.cross Block.front Block.lHalf Block.rHalf 0,
        Block.cross Block.back Block.rHalf Block.lHalf 0] j) '' (![A, B] j).pts := by
  rw [Block.cross_of_le _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)]
  exact Boundary.tensor_pts_eq_iUnion A B

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of `B ⊗ A` are the points of the two factors moved by the blocks at the end of
the crossing. -/
theorem pts_cross_one (A B : Boundary C) :
    (B.tensor A).pts = ⋃ j : Fin 2, Boundary.movePt
      (![Block.cross Block.front Block.lHalf Block.rHalf 1,
        Block.cross Block.back Block.rHalf Block.lHalf 1] j) '' (![A, B] j).pts := by
  rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_ge _ _ _ (by norm_num)]
  exact Boundary.tensor_pts_eq_iUnion' A B

/-- The braiding of two objects: the class of the diagrams that consist of the vertical ribbons
over the two objects carried along the crossing, the first object from the half `y < 1 / 2` to
the half `y > 1 / 2` through the front half of the square, and the second the other way through
the back half. -/
def braidHom (A B : Boundary C) : RibbonCat.Hom k (A.tensor B) (B.tensor A) :=
  pathHom k ![A, B] Block.isPath_cross (pts_cross_zero A B) (pts_cross_one A B)

/-- The braiding of two objects is the morphism of every diagram whose figure is the figure of
the braiding. -/
theorem braidHom_eq (A B : Boundary C) {E : Diagram (A.tensor B) (B.tensor A)}
    (hE : E.figure = Boundary.braidFigure A B) : braidHom k A B = E.toHom k := by
  refine pathHom_eq k _ _ _ (hE.trans ?_)
  rw [iSup_fin_two]
  rfl

/-- The inverse of the braiding of two objects: the class of the diagrams that consist of the
vertical ribbons over the two objects carried along the crossing run backwards. -/
def braidInvHom (A B : Boundary C) : RibbonCat.Hom k (B.tensor A) (A.tensor B) :=
  pathHom k ![A, B] Block.isPath_cross.rev
    (by rw [Block.rev_zero]; exact pts_cross_one A B)
    (by rw [Block.rev_one]; exact pts_cross_zero A B)

/-- The braiding followed by the morphism of the crossing run backwards is the identity. -/
theorem stackHom_braidHom_braidInvHom (A B : Boundary C) :
    stackHom k (braidHom k A B) (braidInvHom k A B) = idHom k (A.tensor B) := by
  rw [braidHom, braidInvHom, stackHom_pathHom k Block.isPath_cross Block.isPath_cross.rev
    (Block.isPath_const Block.isConfig_halves)
    (Block.rev_zero fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t]).symm
    Block.braid_concat_rev_homotopic _ _ _ _ (Boundary.tensor_pts_eq_iUnion A B)
    (Boundary.tensor_pts_eq_iUnion A B), pathHom_const k Block.isConfig_halves]

/-- The morphism of the crossing run backwards followed by the braiding is the identity. -/
theorem stackHom_braidInvHom_braidHom (A B : Boundary C) :
    stackHom k (braidInvHom k A B) (braidHom k A B) = idHom k (B.tensor A) := by
  rw [braidHom, braidInvHom, stackHom_pathHom k Block.isPath_cross.rev Block.isPath_cross
    (Block.isPath_const Block.isConfig_halves_swap)
    (Block.rev_one fun t => ![Block.cross Block.front Block.lHalf Block.rHalf t,
      Block.cross Block.back Block.rHalf Block.lHalf t])
    Block.rev_concat_braid_homotopic _ _ _ _ (Boundary.tensor_pts_eq_iUnion' A B)
    (Boundary.tensor_pts_eq_iUnion' A B), pathHom_const k Block.isConfig_halves_swap]

/-- **Naturality of the braiding.** The juxtaposition of two morphisms followed by the braiding
of their targets is the braiding of their sources followed by the juxtaposition of the two
morphisms in the opposite order. -/
theorem stackHom_tensorHom_braidHom {A B A' B' : Boundary C} (f : RibbonCat.Hom k A B)
    (g : RibbonCat.Hom k A' B') :
    stackHom k (tensorHom k f g) (braidHom k B B') =
      stackHom k (braidHom k A A') (tensorHom k g f) := by
  obtain ⟨M, hM⟩ := exists_diagram_tubeFigure ![B, B'] Block.isPath_cross _ _
    (pts_cross_zero B B') (pts_cross_one B B')
  obtain ⟨M', hM'⟩ := exists_diagram_tubeFigure ![A, A'] Block.isPath_cross _ _
    (pts_cross_zero A A') (pts_cross_one A A')
  rw [braidHom, braidHom, pathHom_eq k _ _ _ hM, pathHom_eq k _ _ _ hM']
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f f' hf hf' => simp only [map_add, LinearMap.add_apply, hf, hf']
  | single a x =>
    induction g using Finsupp.induction_linear with
    | zero => simp
    | add g g' hg hg' => simp only [map_add, LinearMap.add_apply, hg, hg']
    | single b y =>
      obtain ⟨F, rfl⟩ := Quot.exists_rep a
      obtain ⟨G, rfl⟩ := Quot.exists_rep b
      obtain ⟨T, hT⟩ := F.exists_isTensor G
      obtain ⟨T', hT'⟩ := G.exists_isTensor F
      obtain ⟨L, hL⟩ := T.exists_isStack M
      obtain ⟨R, hR⟩ := M'.exists_isStack T'
      have hTfig : T.figure = ⨆ j, (Diagram.pair F G j).figure.map (Block.tube fun _ =>
          ![Block.cross Block.front Block.lHalf Block.rHalf 0,
            Block.cross Block.back Block.rHalf Block.lHalf 0] j) := by
        rw [Block.cross_of_le _ _ _ (by norm_num), Block.cross_of_le _ _ _ (by norm_num)]
        exact Diagram.isTensor_iff.1 hT
      have hT'fig : T'.figure = ⨆ j, (Diagram.pair F G j).figure.map (Block.tube fun _ =>
          ![Block.cross Block.front Block.lHalf Block.rHalf 1,
            Block.cross Block.back Block.rHalf Block.lHalf 1] j) := by
        rw [Block.cross_of_ge _ _ _ (by norm_num), Block.cross_of_ge _ _ _ (by norm_num),
          iSup_fin_two]
        exact (show T'.figure = _ from hT').trans (sup_comm _ _)
      unfold Diagram.toHom
      rw [tensorHom_single, tensorHom_single, tensorClass_mk hT, tensorClass_mk hT',
        stackHom_single, stackHom_single, stackClass_mk hL, stackClass_mk hR, mul_one, one_mul,
        mul_comm y x, Quot.sound (isomorphic_stack_tubes_comm (Diagram.pair F G)
          Block.isPath_cross (pts_cross_zero A A') (pts_cross_one B B') hTfig hM hM' hT'fig
          hL hR)]

end RibbonCat

end RibbonGraphB

end
