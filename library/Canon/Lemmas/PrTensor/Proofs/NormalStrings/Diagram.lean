import Canon.Lemmas.ComparisonTheorems.TCPresentation.Proofs.Cells.PointClass
import Canon.PrTensor.Presentation.Proofs.Model.EndsLift
import Canon.PrTensor.Presentation.Proofs.Model.VerticesLift

/-!
# Normal strings of presentable level diagrams

A string of level diagrams is normal when its edges from each vertex to itself are identities, with
identity comparisons.  Every string is isomorphic to a normal one, and isomorphic normal points are
equal, so the normal strings form a diagram of strings.

## Main definitions

* `BraidedDualizability.TensModel.constPoints`: the constant points of a diagram of strings.
* `BraidedDualizability.TensModel.normalStrings`: the diagram of normal strings of Morita diagrams.
-/

universe u

noncomputable section

open CategoryTheory Simplicial Opposite
open ComparisonTheorems.TCPresentation (PointClass StringClass)

namespace BraidedDualizability.TensModel

open LevelCondition BrTensModel.Universe

variable {k : Type u} [Field k]

/-- The constant points of a diagram of strings. -/
def constPoints (C : LevelCondition k) : PointClass C.stringDiagram where
  mem {γ a} x := ∃ L : C.Obj γ.card (Fin (a.unop.len + 1)), x = constString L
  map_mem := fun _ _ _ ↦ by
    rintro ⟨L, rfl⟩
    exact ⟨_, restrictStrings_constString L _ _ _⟩

variable {C : LevelCondition k}

/-- Every string is isomorphic to one with constant vertices. -/
theorem isNormalForm_constPoints : (constPoints C).strings.IsNormalForm where
  exists_iso {X} x := by
    obtain ⟨y, u, hy, -⟩ := exists_lift_vertices (C := C) (m := X.1.card)
      (P := Fin (X.2.1.unop.len + 1)) (Q := Fin 1) (κ := Empty) (R := Fin (X.2.2.unop.len + 1)) id
      Function.injective_id (fun j ↦ j.elim) x (fun i ↦ constString (x.1 i))
      (fun _ ↦ (nonempty_iso_constString _).some.symm) fun _ j ↦ j.elim
    refine ⟨y, fun i ↦ ⟨x.1 (i.unop.toOrderHom 0), ?_⟩, ⟨u⟩⟩
    refine Eq.trans ?_ (hy (i.unop.toOrderHom 0))
    have hi : i.unop.toOrderHom = OrderHom.const _ (i.unop.toOrderHom 0) :=
      OrderHom.ext _ _ (funext fun q ↦ congrArg _ (Subsingleton.elim (α := Fin 1) q 0))
    exact congrArg (fun f ↦ (restrictStrings (C := C) (ColourMap.id _) OrderHom.id f).obj y) hi
  eq_of_iso := by
    rintro γ a x y hx hy ⟨e⟩
    have key : ∀ {z : C.stringDiagram.obj (γ, a, op ⦋0⦌)}, (constPoints C).strings.mem z →
        ∃ L : C.Obj γ.card (Fin (a.unop.len + 1)), z = constString L := fun {z} hz ↦ by
      obtain ⟨L, hL⟩ := hz (𝟙 _)
      refine ⟨L, Eq.trans ?_ hL⟩
      exact (Functor.congr_obj (congrArg Cat.Hom.toFunctor (C.stringDiagram.map_id _)) z).symm
    obtain ⟨L, rfl⟩ := key hx
    obtain ⟨L', rfl⟩ := key hy
    exact congrArg constString (congrFun (fst_eq e.hom) 0)

variable (k) in
/-- The diagram of normal strings of Morita diagrams. -/
def normalStrings : TensorMoritaDiagram.{u + 1} :=
  (constPoints (moritaCondition k)).strings.diagram

/-- The normal strings form a diagram of strings. -/
theorem normalStrings.isStringDiagram : (normalStrings k).IsStringDiagram := by
  have h := moritaCondition.isStringDiagram (k := k)
  have h' := StringClass.isStringDiagram isNormalForm_constPoints
    (P := (moritaCondition k).stringDiagram) ⟨fun γ a ↦ by
      obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h.isStringColumn γ a
      exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h.isInvertibleString, h.isGroupoid⟩
  exact ⟨fun γ a ↦ by
    obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := h'.isStringColumn γ a
    exact ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩, h'.isInvertibleString, h'.isGroupoid⟩

end BraidedDualizability.TensModel

end
