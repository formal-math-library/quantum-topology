/-
The twist of the category of coloured ribbon diagrams over the square as a morphism: it is
invertible and natural (Cooke, Excision of skein categories and factorisation homology,
Remark 1.7).
-/
import Canon.Lemmas.RibbonGraph.BraidPaths
import Canon.Lemmas.RibbonGraph.TubeAlgebra

/-!
# The twist of ribbon diagrams as a morphism

The twist of an object is the morphism given by the vertical ribbons over the object carried
along the full turn of the square. The full turn run backwards gives its inverse, and the twist
commutes with every morphism.

## Main definitions and results

* `RibbonGraphB.RibbonCat.twistHom`: the twist of an object, the morphism of every diagram whose
  figure is the tube of the object along the full turn (`RibbonGraphB.RibbonCat.twistHom_eq`).
* `RibbonGraphB.RibbonCat.twistInvHom`: the morphism of the full turn run backwards. It is the
  inverse of the twist (`RibbonGraphB.RibbonCat.stackHom_twistHom_twistInvHom`,
  `RibbonGraphB.RibbonCat.stackHom_twistInvHom_twistHom`).
* `RibbonGraphB.RibbonCat.stackHom_twistHom`: the twist is natural.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable (k : Type w) [CommRing k]

namespace RibbonCat

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of an object are its points moved by the block at the start of the full turn. -/
theorem pts_fullTurn_zero (A : Boundary C) :
    A.pts = ⋃ _ : Fin 1, Boundary.movePt (Block.fullTurn 0) '' A.pts := by
  rw [Block.fullTurn_zero]
  exact A.pts_eq_iUnion_one

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The points of an object are its points moved by the block at the end of the full turn. -/
theorem pts_fullTurn_one (A : Boundary C) :
    A.pts = ⋃ _ : Fin 1, Boundary.movePt (Block.fullTurn 1) '' A.pts := by
  rw [Block.fullTurn_one]
  exact A.pts_eq_iUnion_one

/-- The twist of an object: the class of the diagrams that consist of the vertical ribbons over
the object carried along the full turn of the square. -/
def twistHom (A : Boundary C) : RibbonCat.Hom k A A :=
  pathHom k (fun _ : Fin 1 => A) Block.isPath_fullTurn (pts_fullTurn_zero A) (pts_fullTurn_one A)

/-- The twist of an object is the morphism of every diagram whose figure is the tube of the
object along the full turn. -/
theorem twistHom_eq (A : Boundary C) {E : Diagram A A}
    (hE : E.figure = A.tubeFigure Block.fullTurn) : twistHom k A = E.toHom k :=
  pathHom_eq k _ _ _ (hE.trans iSup_const.symm)

/-- The inverse of the twist of an object: the class of the diagrams that consist of the
vertical ribbons over the object carried along the full turn of the square run backwards. -/
def twistInvHom (A : Boundary C) : RibbonCat.Hom k A A :=
  pathHom k (fun _ : Fin 1 => A) Block.isPath_fullTurn.rev
    (by rw [Block.rev_zero]; exact pts_fullTurn_one A)
    (by rw [Block.rev_one]; exact pts_fullTurn_zero A)

/-- The twist followed by the morphism of the full turn run backwards is the identity. -/
theorem stackHom_twistHom_twistInvHom (A : Boundary C) :
    stackHom k (twistHom k A) (twistInvHom k A) = idHom k A := by
  have hc : Block.IsConfig fun _ : Fin 1 => Block.one := Block.isConfig_one
  rw [twistHom, twistInvHom, stackHom_pathHom k Block.isPath_fullTurn Block.isPath_fullTurn.rev
    (Block.isPath_const hc) (Block.rev_zero fun t (_ : Fin 1) => Block.fullTurn t).symm
    Block.fullTurn_concat_rev_homotopic _ _ _ _
    A.pts_eq_iUnion_one A.pts_eq_iUnion_one, pathHom_const k hc]

/-- The morphism of the full turn run backwards followed by the twist is the identity. -/
theorem stackHom_twistInvHom_twistHom (A : Boundary C) :
    stackHom k (twistInvHom k A) (twistHom k A) = idHom k A := by
  have hc : Block.IsConfig fun _ : Fin 1 => Block.one := Block.isConfig_one
  rw [twistHom, twistInvHom, stackHom_pathHom k Block.isPath_fullTurn.rev Block.isPath_fullTurn
    (Block.isPath_const hc) (Block.rev_one fun t (_ : Fin 1) => Block.fullTurn t)
    Block.rev_concat_fullTurn_homotopic _ _ _ _
    A.pts_eq_iUnion_one A.pts_eq_iUnion_one, pathHom_const k hc]

/-- **Naturality of the twist.** A morphism followed by the twist of its target is the twist of
its source followed by the morphism. -/
theorem stackHom_twistHom {A B : Boundary C} (f : RibbonCat.Hom k A B) :
    stackHom k f (twistHom k B) = stackHom k (twistHom k A) f := by
  obtain ⟨M, hM⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => B) Block.isPath_fullTurn B B
    (pts_fullTurn_zero B) (pts_fullTurn_one B)
  obtain ⟨M', hM'⟩ := exists_diagram_tubeFigure (fun _ : Fin 1 => A) Block.isPath_fullTurn A A
    (pts_fullTurn_zero A) (pts_fullTurn_one A)
  rw [twistHom, twistHom, pathHom_eq k _ _ _ hM, pathHom_eq k _ _ _ hM']
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => rw [map_add, map_add, LinearMap.add_apply, hf, hg]
  | single q c =>
    obtain ⟨F, rfl⟩ := Quot.exists_rep q
    obtain ⟨L, hL⟩ := F.exists_isStack M
    obtain ⟨R, hR⟩ := M'.exists_isStack F
    have hT : F.figure = ⨆ _ : Fin 1, F.figure.map (Block.tube fun _ => Block.fullTurn 0) := by
      rw [iSup_const, Block.fullTurn_zero, Block.tube_one, Figure.map_id]
    have hT' : F.figure = ⨆ _ : Fin 1, F.figure.map (Block.tube fun _ => Block.fullTurn 1) := by
      rw [iSup_const, Block.fullTurn_one, Block.tube_one, Figure.map_id]
    unfold Diagram.toHom
    rw [stackHom_single, stackHom_single, stackClass_mk hL, stackClass_mk hR, mul_one, one_mul,
      Quot.sound (isomorphic_stack_tubes_comm (fun _ : Fin 1 => F) Block.isPath_fullTurn
        (pts_fullTurn_zero A) (pts_fullTurn_one B) hT hM hM' hT' hL hR)]

end RibbonCat

end RibbonGraphB

end
