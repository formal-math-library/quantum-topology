/-
The evaluation of a face of a boundary surface and of its free 2-cell.
-/
import Canon.Lemmas.TuraevViro.BoundaryPiece
import Canon.Lemmas.TuraevViro.GluedPairing

/-!
# Evaluations on the boundary

The colours of a face of a surface on the boundary of a 3-manifold and those of the face with the
opposite orientation are evaluated as those of the free 2-cell on the boundary of its 3-cell.

## Main results

* `TuraevViro.BoundaryPiece.faceDuality_eq`: the two evaluations agree.
-/

universe w v u

namespace TuraevViro.BoundaryPiece

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet CombinatorialThreeManifold

variable {M : CombinatorialThreeManifold} {D V E F : Type} [Finite D]
  {N : CombinatorialMapB D V E F} (P : BoundaryPiece M N) (o : M.EdgeOrientation) (b : M.FirstSides)

/-- The sides of the free 2-cell of a face. -/
theorem sides_face (f : F) :
    M.sides b (P.face f).1 = (walk N ((P.base b).1 f)).map fun d => (P.side d).1 := by
  have h : (M.freeSides b (P.face f)).map (fun d : M.FreeDart => d.1) = M.sides b (P.face f).1 := by
    simp [CombinatorialThreeManifold.freeSides, Function.comp_def]
  rw [← h, P.freeSides_face b f, List.map_map]
  rfl

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  (X : M.toCellGluing.MEdge → C)

/-- The label along a dart of the surface is the label along its side. -/
theorem sideLabel_side (d : D) :
    M.sideLabel o X (P.side d).1 = leg N (P.orientation o) (fun e => X (P.edge e).1) d :=
  congrArg (fun e => signed (o.1 (P.side d).1) (X e)) (congrArg Subtype.val (P.edge_apply d)).symm

/-- The label along the other dart of the edge of a dart of the surface. -/
theorem backLabel_side (d : D) : M.backLabel o X (P.side d).1 =
    leg N (P.orientation o) (fun e => X (P.edge e).1) (N.flip d) := by
  rw [M.backLabel_eq]
  refine congrArg₂ signed ((P.orientation o).2 d).symm ?_
  rw [N.edge_flip_eq]
  exact congrArg X (congrArg Subtype.val (P.edge_apply d)).symm

/-- The word of a face is the word of its free 2-cell, for any labels of the edges. -/
theorem boundaryWord_face (f : F) :
    boundaryWord N (P.orientation o) (P.base b).1 (fun e => X (P.edge e).1) f =
      boundaryWord (M.sphere (P.face f).1.1) (o.onCell (P.face f).1.1) (b.1 (P.face f).1.1).1
        (M.cellLabel X (P.face f).1.1) (P.face f).1.2 := by
  rw [M.word_eq, P.sides_face b f, listObj_map]
  exact congrArg (fun g => listObj g _) (funext fun d => (P.sideLabel_side o X d).symm)

variable [PivotalCategoryB C]

/-- The same for the opposite orientation. -/
theorem mirrorWord_face (f : F) :
    boundaryWord N.mirror (mirrorOrientation N (P.orientation o)) (mirrorBase N (P.base b)).1
        (fun e => X (P.edge e).1) f =
      boundaryWord (M.sphere (P.face f).1.1).mirror
        (mirrorOrientation (M.sphere (P.face f).1.1) (o.onCell (P.face f).1.1))
        (mirrorBase (M.sphere (P.face f).1.1) (b.1 (P.face f).1.1)).1
        (M.cellLabel X (P.face f).1.1) (P.face f).1.2 := by
  rw [M.mirrorWord_eq, boundaryWord_mirror, P.sides_face b f, ← List.map_reverse, listObj_map]
  exact congrArg (fun g => listObj g _) (funext fun d => (P.backLabel_side o X d).symm)

/-- The nested evaluations agree. -/
theorem heq_wordDuality_evaluation (f : F) :
    HEq (wordDuality N (P.orientation o) (fun e => X (P.edge e).1) (P.base b) f).evaluation
      (wordDuality (M.sphere (P.face f).1.1) (o.onCell (P.face f).1.1)
        (M.cellLabel X (P.face f).1.1) (b.1 (P.face f).1.1) (P.face f).1.2).evaluation := by
  have key : ∀ {T T' A : C} (e : T = T') (ε : T' ⊗ A ⟶ 𝟙_ C),
      HEq ((eqToIso e).hom ▷ A ≫ ε) ε := by
    rintro T T' A rfl ε
    simp
  refine (key (boundaryWord_mirror _ _ _ _ _) _).trans
    (HEq.trans ?_ (M.heq_wordDuality_evaluation o b X (P.face f).1).symm)
  rw [P.sides_face b f]
  refine (heq_wordEval_congr (fun d => (P.side d).1) (M.backDuality o X)
    (funext fun d => P.sideLabel_side o X d) (funext fun d => ?_) (fun d => ?_)
    (walk N ((P.base b).1 f))).symm
  · exact P.backLabel_side o X d
  · have hsd : ∀ {b₁ : Bool} {Z₁ : C} {T : C} (e : T = signed (!b₁) Z₁),
        HEq ((eqToIso e).hom ▷ signed b₁ Z₁ ≫ (signedDuality b₁ Z₁).evaluation)
          (signedDuality b₁ Z₁).evaluation := by
      rintro b₁ Z₁ T rfl
      simp
    refine (hsd _).trans (HEq.trans ?_ (hsd _).symm)
    exact congr_arg_heq (fun Z => (signedDuality (o.1 (P.side d).1) Z).evaluation)
      (congrArg X (congrArg Subtype.val (P.edge_apply d)).symm)

variable (k : Type w) [Field k] [Preadditive C] [Linear k C] [IsFusion k C]

/-- **The two evaluations agree.** Colours of a free 2-cell and of the cell seen from outside its
3-cell are evaluated as colours of the face of the surface. -/
theorem faceDuality_eq (f : F)
    (φ : 𝟙_ C ⟶ boundaryWord (M.sphere (P.face f).1.1).mirror
      (mirrorOrientation (M.sphere (P.face f).1.1) (o.onCell (P.face f).1.1))
      (mirrorBase (M.sphere (P.face f).1.1) (b.1 (P.face f).1.1)).1
      (M.cellLabel X (P.face f).1.1) (P.face f).1.2)
    (ψ : M.faceColours o b X (P.face f).1)
    (φ' : 𝟙_ C ⟶ boundaryWord N.mirror (mirrorOrientation N (P.orientation o))
      (mirrorBase N (P.base b)).1 (fun e => X (P.edge e).1) f)
    (ψ' : 𝟙_ C ⟶ boundaryWord N (P.orientation o) (P.base b).1 (fun e => X (P.edge e).1) f)
    (hφ : HEq φ' φ) (hψ : HEq ψ' ψ) :
    faceDuality N (P.orientation o) k (fun e => X (P.edge e).1) (P.base b) f φ' ψ' =
      M.coFaceColours k o b X (P.face f).1.1 (P.face f).1.2 φ ψ := by
  have hunit := IsFusion.unit_end (k := k) (C := C)
  refine smul_id_injective k (id_ne_zero_of_bijective_algebraMap hunit) ?_
  change _ • 𝟙 (𝟙_ C) = _ • 𝟙 (𝟙_ C)
  rw [← faceDuality_spec, coFaceColours, ← faceDuality_spec]
  refine pairing_congr ?_ ?_ (P.heq_wordDuality_evaluation o b X f) hφ hψ
  · exact P.boundaryWord_face o b X f
  · exact P.mirrorWord_face o b X f

end TuraevViro.BoundaryPiece
