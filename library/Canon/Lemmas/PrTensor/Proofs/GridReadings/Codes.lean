/-
The codes of the members of a Segal diagram at the unit boxes.
-/
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.PrTensor.AlgebraReading.Memberwise
import Canon.Lemmas.PrTensor.AlgebraReading.Operations
import Canon.Lemmas.PrTensor.DeligneKellyPrecomp
import Canon.Lemmas.PrTensor.PrOp2.Cells
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Algebra
import Canon.PrTensor.Presentation.Proofs.Model.Code

/-!
# Segal diagrams at grids of one box

The family of a Segal diagram at a grid of one box has a single member, which is equivalent to the
category of a code.  The category at any grid is the product of those at its unit boxes, and a
restriction to a grid of one box is a functor of several variables that is cocontinuous and linear
in each of them.

## Main definitions and results

* `PrTensor.Grid`: the category of grids in a product of simplices.
* `PrTensor.IsSegalDiagram.code`: the code of the category at a grid of one box.
* `PrTensor.IsSegalDiagram.isSpine_parts`: the category at a grid is the product of those at its
  unit boxes.
* `PrTensor.IsSegalDiagram.isCocontinuousMultilinear_operation`: the operations on these categories
  are cocontinuous and linear in each variable.
-/

universe u

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.TensModel (PrCode)

namespace PrTensor

variable {n : ℕ} {I : Fin n → SimplexCategory} {k : Type u} [Field k]

/-- The category of grids. -/
abbrev Grid (I : Fin n → SimplexCategory) : Type (u + 2) :=
  (Over (DeltaN.of.{u + 2} I))ᵒᵖ

/-- The lengths of the chains of a grid. -/
abbrev Grid.shape (s : Grid.{u} I) : Fin n → SimplexCategory :=
  s.unop.left.shape

namespace IsSegalDiagram

variable {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : IsSegalDiagram X)

/-- The family of a diagram at a grid. -/
abbrev family (X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)) (s : Grid.{u} I) : PrOp2.{u} k :=
  X.obj (nerveEquiv.symm s)

/-- The unit boxes to which the members of the family at a grid belong. -/
def box (s : Grid.{u} I) : Fin (family X s).size ≃ DeltaN.Cell s.shape :=
  unitBox (hX.size_eq (nerveEquiv.symm s))

/-- The 1-cell of a restriction of grids. -/
abbrev restriction (X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)) {s t : Grid.{u} I}
    (f : s ⟶ t) : family X s ⟶ family X t :=
  X.map (nerve.edgeMk f)

/-- A restriction sends the member of a unit box to that of the unit box that contains it. -/
theorem index_restriction {s t : Grid.{u} I} (f : s ⟶ t) {c : DeltaN.Cell s.shape}
    {d : DeltaN.Cell t.shape} (h : DeltaN.cutCell f.unop.left c = some d) :
    (restriction X f).index ((hX.box s).symm c) = some ((hX.box t).symm d) := by
  have e : ((restriction X f).index ((hX.box s).symm c)).map (hX.box t) = some d :=
    (hX.index_eq (nerve.edgeMk f) ((hX.box s).symm c)).trans ((congrArg₂ DeltaN.cutCell
      (congrArg (fun g : s ⟶ t => g.unop.left) (nerve.homEquiv_edgeMk f))
        ((hX.box s).apply_symm_apply c)).trans h)
  obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 e
  rw [hj, Equiv.symm_apply_apply]

/-! ### Grids of one box -/

section Code

variable {s t : Grid.{u} I}

/-- The only unit box of a grid with one step in every direction. -/
def onlyBox (hs : ∀ i, (s.shape i).len = 1) : DeltaN.Cell s.shape :=
  fun i => Fin.cast (hs i).symm 0

variable (hs : ∀ i, (s.shape i).len = 1)

/-- The only member of the family at a grid of one box. -/
abbrev member : Fin (family X s).size :=
  (hX.box s).symm (onlyBox hs)

/-- The category at a grid of one box has a code. -/
theorem exists_code : ∃ (A : PrCode k) (e : A.Obj ≌ (family X s).cat (hX.member hs)),
    Canon.IsCocontinuousLinear k e.functor :=
  PrCode.exists_equivalence k _

/-- A code of the category at a grid of one box. -/
noncomputable def code : PrCode k :=
  (hX.exists_code hs).choose

/-- The category of the code is equivalent to that at the grid. -/
noncomputable def codeEquivalence : (hX.code hs).Obj ≌ (family X s).cat (hX.member hs) :=
  (hX.exists_code hs).choose_spec.choose

instance : (hX.codeEquivalence hs).functor.Additive :=
  (hX.exists_code hs).choose_spec.choose_spec.additive

instance : (hX.codeEquivalence hs).functor.Linear k :=
  (hX.exists_code hs).choose_spec.choose_spec.linear

/-- The functor from the product of the family at a grid of one box to the category of the code of
its member. -/
noncomputable def toCode : (totalDiagram X).value s ⥤ (hX.code hs).Obj :=
  Pi.eval (fun i => ((family X s).cat i : Type (u + 1))) (hX.member hs) ⋙
    (hX.codeEquivalence hs).inverse

end Code

/-! ### Grids as products of their boxes -/

section Parts

variable {s t b : Grid.{u} I}

/-- An inert restriction of a grid to one of its unit boxes is an equivalence from the member of
that box. -/
theorem exists_arrow_iso (f : s ⟶ t) (hf : DeltaN.IsInert f.unop.left)
    (ht : ∀ i, (t.shape i).len = 1) {c : DeltaN.Cell s.shape}
    (h : DeltaN.cutCell f.unop.left c = some (onlyBox ht)) :
    ∃ e : (family X s).cat ((hX.box s).symm c) ⥤ (hX.code ht).Obj, e.IsEquivalence ∧ e.Additive ∧
      e.Linear k ∧ Nonempty ((totalDiagram X).arrow f ⋙ hX.toCode ht ≅
        Pi.eval (fun i => ((family X s).cat i : Type (u + 1))) ((hX.box s).symm c) ⋙ e) := by
  have hf' : DeltaN.IsInert (gridHom (nerve.edgeMk f)) := by
    have e : gridHom (nerve.edgeMk f) = f.unop.left :=
      congrArg (fun g : s ⟶ t => g.unop.left) (nerve.homEquiv_edgeMk f)
    rw [e]
    exact hf
  obtain ⟨F, hF, ⟨h₁, h₂, -⟩, ⟨α⟩⟩ := hX.exists_equivalence (nerve.edgeMk f) hf'
    (hX.index_restriction f h)
  exact ⟨F ⋙ (hX.codeEquivalence ht).inverse, inferInstance, inferInstance, inferInstance,
    ⟨Functor.isoWhiskerRight α (hX.codeEquivalence ht).inverse⟩⟩

variable {K : Type} {t : K → Grid.{u} I} (f : ∀ c, s ⟶ t c) (ht : ∀ c i, ((t c).shape i).len = 1)

/-- The restrictions of a grid to grids of one box. -/
noncomputable def parts : (totalDiagram X).Parts s fun c => (hX.code (ht c)).Obj where
  target := t
  part := f
  toCat c := hX.toCode (ht c)

variable {f} (i : K ≃ DeltaN.Cell s.shape) (hf : ∀ c, DeltaN.IsInert (f c).unop.left)
  (h : ∀ c, DeltaN.cutCell (f c).unop.left (i c) = some (onlyBox (ht c)))

include i hf h

/-- The restrictions of a grid to its unit boxes are equivalences of one variable each. -/
theorem exists_parts_iso :
    ∃ e : ∀ c, (family X s).cat ((i.trans (hX.box s).symm) c) ⥤ (hX.code (ht c)).Obj,
      (∀ c, (e c).IsEquivalence) ∧ (∀ c, (e c).Additive) ∧ (∀ c, (e c).Linear k) ∧
        ∀ c, Nonempty ((totalDiagram X).arrow (f c) ⋙ hX.toCode (ht c) ≅
          Pi.eval (fun j => ((family X s).cat j : Type (u + 1))) _ ⋙ e c) := by
  choose e h₁ h₂ h₃ α using fun c => hX.exists_arrow_iso (f c) (hf c) (ht c) (h c)
  exact ⟨e, h₁, h₂, h₃, α⟩

/-- The category at a grid is the product of those at its unit boxes. -/
theorem isSpine_parts : (hX.parts f ht).IsSpine := by
  obtain ⟨e, he, -, -, α⟩ := hX.exists_parts_iso ht i hf h
  exact ⟨isEquivalence_pi'_of_iso (i.trans (hX.box s).symm) he fun c => (α c).some⟩

omit i hf h in
/-- A restriction of a grid to a grid of one box that contains the unit boxes of the first one is
cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_arrow (o : s ⟶ b) (hb : ∀ i, (b.shape i).len = 1)
    (ho : ∀ c, DeltaN.cutCell o.unop.left c = some (onlyBox hb)) :
    IsCocontinuousMultilinear k ((totalDiagram X).arrow o ⋙ hX.toCode hb) := fun j x => by
  have e : (restriction X o).index j = some (hX.member hb) := by
    have e' := hX.index_restriction o (ho (hX.box s j))
    rwa [Equiv.symm_apply_apply] at e'
  exact (PrOp2.Hom.isCocontinuousLinear_single_comp (restriction X o) e x).comp k
    (isCocontinuousLinear_equivalence_inverse (hX.codeEquivalence hb))

/-- The operation on the categories at the unit boxes of a grid that a restriction to a grid of one
box defines is cocontinuous and linear in each variable. -/
theorem isCocontinuousMultilinear_operation [DecidableEq K] (o : s ⟶ b)
    (hb : ∀ i, (b.shape i).len = 1)
    (ho : ∀ c, DeltaN.cutCell o.unop.left c = some (onlyBox hb)) :
    haveI := hX.isSpine_parts ht i hf h
    IsCocontinuousMultilinear k ((hX.parts f ht).operation o (hX.toCode hb)) := by
  obtain ⟨e, h₁, h₂, h₃, α⟩ := hX.exists_parts_iso ht i hf h
  exact isCocontinuousMultilinear_inv_comp k (i.trans (hX.box s).symm) (fun c => (α c).some)
    (hX.isSpine_parts ht i hf h).isEquivalence (hX.isCocontinuousMultilinear_arrow o hb ho)

end Parts

end IsSegalDiagram

end PrTensor
