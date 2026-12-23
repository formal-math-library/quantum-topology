/-
The categories of a Segal diagram of chains at the chains of two elements, and their composition.
-/
import Canon.Lemmas.InfinityCat.DeltaCut
import Canon.Lemmas.Links.Proofs.CategoryTheory.CocontinuousLinear
import Canon.Lemmas.PrTensor.AlgebraReading.Memberwise
import Canon.Lemmas.PrTensor.PrOp2.Cells
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Algebra
import Canon.Lemmas.PrTensor.Proofs.LineAlgebras.System
import Canon.Lemmas.PrTensor.Proofs.LineReadings.Algebra
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Coherent
import Canon.Lemmas.PrTensor.Tensor

/-!
# The categories of a Segal diagram of chains

A Segal diagram of finite families of locally presentable categories on the chains of elements of
`[N]` has one category at every chain of two elements, and its families consist of those of the
steps.  So it is a diagram of categories that is determined by the steps, with a composition that is
cocontinuous and linear in each variable.

## Main definitions and results

* `PrTensor.IsSegalDiagram.lineCodes`: the categories at the chains of two elements.
* `PrTensor.IsSegalDiagram.exists_step_iso`: the members of a family are those of the steps.
-/

noncomputable section

open CategoryTheory Simplicial SSet Published2.DuskinNerve
open BraidedDualizability.TensModel (LineCodes PrCode chain₁ chain₁Rec chain₂
  isCocontinuousLinear_curry_flip_obj isCocontinuousLinear_curry_obj le₀₁' le₀₂)
open ComparisonTheorems.TCPresentation (chainEdge chainLength chainMap chainShape chainVertex)
open InfinityCat (DeltaN)
open Published.Links.CocontinuousLinear (isCocontinuousLinear_iff)

namespace PrTensor

universe u

variable {k : Type u} [Field k] {N r : ℕ} {X : Diagram (chainShape.{u + 2} N) (PrOp2.{u} k)}

instance (A : PrCode k) : Nonempty A.Obj :=
  inferInstanceAs (Nonempty Ordinal.{u})

namespace IsSegalDiagram

variable (hX : IsSegalDiagram X)

include hX

/-- The family at a chain has a member for every step of the chain. -/
theorem size_eq_chainLength (s : (chainShape.{u + 2} N) _⦋0⦌) : (X.obj s).size = chainLength s :=
  (hX.size_eq s).trans (Fin.prod_univ_one fun i => (gridShape s i).len)

/-- A member belongs, after a restriction, to the step that contains its own one. -/
theorem index_eq_some_iff {s s' : (chainShape.{u + 2} N) _⦋0⦌} (e : Edge s s')
    (i : Fin (X.obj s).size) (j : Fin (X.obj s').size) : (X.map e).index i = some j ↔
      (chainMap e (Fin.cast (hX.size_eq_chainLength s') j).castSucc : ℕ) ≤ i ∧
        i < (chainMap e (Fin.cast (hX.size_eq_chainLength s') j).succ : ℕ) := by
  have h (t : (chainShape.{u + 2} N) _⦋0⦌) (i : Fin (X.obj t).size) :
      (unitBox (hX.size_eq t) i 0 : ℕ) = i := by
    rw [← DeltaN.cellEquiv_one]
    exact congrArg Fin.val (Equiv.apply_symm_apply _ _)
  have e₁ := hX.index_eq e i
  rw [← (Option.map_injective (unitBox (hX.size_eq s')).injective).eq_iff, e₁, Option.map_some,
    DeltaN.cutCell_eq_some_iff, Fin.forall_fin_one]
  have hj : unitBox (hX.size_eq s') j 0 = Fin.cast (hX.size_eq_chainLength s') j :=
    Fin.ext (h s' j)
  rw [hj, Fin.le_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ, h s i, Nat.succ_le_iff]
  exact Iff.rfl

/-- The family at a chain of `r` steps has `r` members. -/
theorem size_chainVertex (x : Fin (r + 1) →o Fin (N + 1)) : (X.obj (chainVertex x)).size = r :=
  hX.size_eq_chainLength (chainVertex x)

/-- The members of the family at a chain belong to its steps. -/
def stepMember (x : Fin (r + 1) →o Fin (N + 1)) : Fin r ≃ Fin (X.obj (chainVertex x)).size :=
  finCongr (hX.size_chainVertex x).symm

/-- The only member at a chain of two elements. -/
abbrev stepCat {i j : Fin (N + 1)} (h : i ≤ j) : Pr.{u, u, u + 1} k :=
  (X.obj (chainVertex (chain₁ h))).cat (hX.stepMember (chain₁ h) 0)

/-- The code of the category at a chain of two elements. -/
def stepCode {i j : Fin (N + 1)} (h : i ≤ j) : PrCode k :=
  (PrCode.exists_equivalence k (hX.stepCat h)).choose

/-- The category at a chain of two elements is equivalent to that of the code. -/
def decodeStep {i j : Fin (N + 1)} (h : i ≤ j) : (hX.stepCode h).Obj ≌ hX.stepCat h :=
  (PrCode.exists_equivalence k (hX.stepCat h)).choose_spec.choose

/-- The equivalence is cocontinuous and linear. -/
theorem isCocontinuousLinear_decodeStep {i j : Fin (N + 1)} (h : i ≤ j) :
    Canon.IsCocontinuousLinear k (hX.decodeStep h).functor :=
  (PrCode.exists_equivalence k (hX.stepCat h)).choose_spec.choose_spec

/-- The codes of the categories at the chains of two elements. -/
def lineCodes : LineCodes k (totalDiagram X) where
  code := hX.stepCode
  toCode h := Pi.eval _ (hX.stepMember (chain₁ h) 0) ⋙ (hX.decodeStep h).inverse

/-- The only member at a chain of two elements is equivalent to the category of its code. -/
theorem exists_cell_iso (x : Fin 2 →o Fin (N + 1)) (j : Fin (X.obj (chainVertex x)).size) :
    ∃ G : (X.obj (chainVertex x)).cat j ⥤ (hX.lineCodes.code (x.monotone le₀₁')).Obj,
      G.IsEquivalence ∧ IsCocontinuousLinear k G ∧
        Nonempty (hX.lineCodes.cell x ≅ Pi.eval _ j ⋙ G) := by
  refine chain₁Rec (motive := fun x => ∀ j : Fin (X.obj (chainVertex x)).size,
    ∃ G : (X.obj (chainVertex x)).cat j ⥤ (hX.lineCodes.code (x.monotone le₀₁')).Obj,
      G.IsEquivalence ∧ IsCocontinuousLinear k G ∧
        Nonempty (hX.lineCodes.cell x ≅ Pi.eval _ j ⋙ G)) (fun h j => ?_) x j
  obtain rfl : j = hX.stepMember (chain₁ h) 0 :=
    Fin.ext (Nat.lt_one_iff.1 (j.isLt.trans_eq (hX.size_chainVertex (chain₁ h))))
  have h₁ := (hX.isCocontinuousLinear_decodeStep h).additive
  have h₂ := (hX.isCocontinuousLinear_decodeStep h).linear
  have h₃ : IsCocontinuousLinear k (hX.decodeStep h).inverse :=
    ⟨(hX.decodeStep h).inverse_additive, inferInstance, inferInstance⟩
  exact ⟨(hX.decodeStep h).inverse, (hX.decodeStep h).isEquivalence_inverse, h₃, ⟨Iso.refl _⟩⟩

omit hX in
/-- The edge to a step of a chain is inert. -/
theorem isInert_chainEdge (x : Fin (r + 1) →o Fin (N + 1)) (s : Fin r) :
    DeltaN.IsInert (gridHom (chainEdge.{u + 2} x
      (chain₁ (Fin.castSucc_lt_succ (i := s)).le))) := by
  intro i j
  fin_cases j
  · rfl
  · rfl

/-- The cell over a step of a chain is the corresponding member. -/
theorem exists_step_iso (x : Fin (r + 1) →o Fin (N + 1)) (s : Fin r) :
    ∃ F : (X.obj (chainVertex x)).cat (hX.stepMember x s) ⥤
        (hX.lineCodes.code (x.monotone (Fin.castSucc_lt_succ (i := s)).le)).Obj,
      F.IsEquivalence ∧ IsCocontinuousLinear k F ∧
        Nonempty (hX.lineCodes.step x Fin.castSucc_lt_succ.le ≅
          Pi.eval _ (hX.stepMember x s) ⋙ F) := by
  have hj : (X.map (chainEdge x (chain₁ (Fin.castSucc_lt_succ (i := s)).le))).index
      (hX.stepMember x s) = some (hX.stepMember _ 0) :=
    (hX.index_eq_some_iff _ _ _).2 ⟨le_rfl, Nat.lt_succ_self _⟩
  obtain ⟨F, hF, hF', ⟨α⟩⟩ := hX.exists_equivalence _ (isInert_chainEdge x s) hj
  obtain ⟨G, hG, hG', ⟨β⟩⟩ := hX.exists_cell_iso _ (hX.stepMember _ 0)
  exact ⟨F ⋙ G, Functor.isEquivalence_trans F G, hF'.comp k hG',
    ⟨Functor.isoWhiskerLeft _ β ≪≫ Functor.isoWhiskerRight α G⟩⟩

instance : hX.lineCodes.IsSegal where
  isEquivalence_steps x := by
    choose F hF _ α using hX.exists_step_iso x
    exact isEquivalence_pi'_of_iso (hX.stepMember x) hF fun s => (α s).some

/-- The cell over two successive steps is cocontinuous and linear in each of the two cells. -/
theorem isCocontinuousMultilinear_step {i j l : Fin (N + 1)} (h : i ≤ j) (h' : j ≤ l) :
    IsCocontinuousMultilinear k (hX.lineCodes.step (chain₂ h h') le₀₂) := by
  obtain ⟨G, hG, hG', ⟨β⟩⟩ :=
    hX.exists_cell_iso ((chain₂ h h').comp (chain₁ le₀₂)) (hX.stepMember _ 0)
  refine IsCocontinuousMultilinear.of_iso k (Functor.isoWhiskerLeft _ β.symm) fun i x => ?_
  have hi : (i : ℕ) < 2 := i.isLt.trans_eq (hX.size_chainVertex (chain₂ h h'))
  exact (PrOp2.Hom.isCocontinuousLinear_single_comp (X.map (chainEdge (chain₂ h h') (chain₁ le₀₂)))
    ((hX.index_eq_some_iff _ _ _).2 ⟨Nat.zero_le _, hi⟩) x).comp k hG'

/-- The composition of cells is cocontinuous and linear in each of the two cells. -/
theorem isCocontinuousMultilinear_inv_comp_step {i j l : Fin (N + 1)} (h : i ≤ j) (h' : j ≤ l) :
    IsCocontinuousMultilinear k ((hX.lineCodes.steps (chain₂ h h')).inv ⋙
      hX.lineCodes.step (chain₂ h h') le₀₂) := by
  choose F hF hF' α using hX.exists_step_iso (chain₂ h h')
  have h₁ := fun s => (hF' s).1
  have h₂ := fun s => (hF' s).2.1
  exact isCocontinuousMultilinear_inv_comp k (hX.stepMember (chain₂ h h')) (fun s => (α s).some)
    (LineCodes.IsSegal.isEquivalence_steps _) (hX.isCocontinuousMultilinear_step h h')

instance : hX.lineCodes.IsCocontinuous where
  left h h' V := (isCocontinuousLinear_iff _).2
    (isCocontinuousLinear_curry_obj (hX.isCocontinuousMultilinear_inv_comp_step h h') V)
  right h h' V := (isCocontinuousLinear_iff _).2
    (isCocontinuousLinear_curry_flip_obj (hX.isCocontinuousMultilinear_inv_comp_step h h') V)

end IsSegalDiagram

end PrTensor
