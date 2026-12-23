/-
The operator of the empty cobordism.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator
import Canon.Lemmas.TuraevViro.CylinderCells.LabelSummand
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorValue

/-!
# The empty cobordism

Between two surfaces without cells there is the combinatorial cobordism without cells. Its operator
is the identity of the ground field.

## Main definitions

* `TuraevViro.CombinatorialCobordism.ofIsEmpty`: the cobordism without cells.

## Main results

* `TuraevViro.CombinatorialCobordism.isOperator_ofIsEmpty`: its operator.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct DirectSum

/-- The combinatorial manifold without cells. -/
def CombinatorialThreeManifold.empty : CombinatorialThreeManifold where
  Cell := Empty
  Dart := Empty.elim
  Vertex := Empty.elim
  Edge := Empty.elim
  Face := Empty.elim
  finiteDart p := p.elim
  sphere p := p.elim
  hasGenus_sphere p := p.elim
  glue := Equiv.refl _
  glue_glue d := d.1.elim
  glue_next_eq_iff d := d.1.elim
  next_glue_next d := d.1.elim
  face_glue_ne d := d.1.elim
  twiceLinkEulerChar_eq v := by
    obtain ⟨w⟩ := v
    exact w.1.elim

/-- It has no 3-cells. -/
instance : IsEmpty CombinatorialThreeManifold.empty.Cell :=
  inferInstanceAs (IsEmpty Empty)

namespace CombinatorialCobordism

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂] {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁}
  {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂} {o₁ : Orientation N₁}
  {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}

/-- Linear maps from a state space agree when they do on products of colours. -/
theorem stateHom_ext {P : Type*} [AddCommGroup P] [Module k P]
    {f g : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] P}
    (h : ∀ l ψ, f (labelIncl k C N₁ o₁ b₁.1 l
        (PiTensorProduct.tprod k ψ : labelSpace k C N₁ o₁ b₁.1 l)) =
      g (labelIncl k C N₁ o₁ b₁.1 l
        (PiTensorProduct.tprod k ψ : labelSpace k C N₁ o₁ b₁.1 l))) : f = g := by
  classical
  exact DirectSum.linearMap_ext k fun l =>
    PiTensorProduct.ext (MultilinearMap.ext fun ψ => h l ψ)

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]

variable [IsEmpty D₁] [IsEmpty D₂]

/-- The cobordism without cells between two surfaces without cells. -/
def ofIsEmpty (N₁ : CombinatorialMapB D₁ V₁ E₁ F₁) (N₂ : CombinatorialMapB D₂ V₂ E₂ F₂) :
    CombinatorialCobordism N₁ N₂ where
  manifold := .empty
  side := Equiv.equivOfIsEmpty _ _
  step_inl := isEmptyElim
  step_inr := isEmptyElim
  flip_class := isEmptyElim

variable (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

/-- A linear map that sends products of colours to products of colours is the operator of the empty
cobordism. -/
theorem isOperator_ofIsEmpty
    (f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂)
    (hf : ∀ l ψ l' ψ', f (labelIncl k C N₁ o₁ b₁.1 l
        (PiTensorProduct.tprod k ψ : labelSpace k C N₁ o₁ b₁.1 l)) =
      labelIncl k C N₂ o₂ b₂.1 l' (PiTensorProduct.tprod k ψ' : labelSpace k C N₂ o₂ b₂.1 l')) :
    (ofIsEmpty N₁ N₂).IsOperator k r Dg f := by
  have hE₁ : IsEmpty E₁ := Function.isEmpty (Function.surjInv N₁.edge_surjective)
  have hE₂ : IsEmpty E₂ := Function.isEmpty (Function.surjInv N₂.edge_surjective)
  have hF₁ : IsEmpty F₁ := Function.isEmpty (Function.surjInv N₁.face_surjective)
  have hF₂ : IsEmpty F₂ := Function.isEmpty (Function.surjInv N₂.face_surjective)
  have hC : IsEmpty (ofIsEmpty N₁ N₂).manifold.Cell := inferInstanceAs (IsEmpty Empty)
  have hM : IsEmpty (ofIsEmpty N₁ N₂).manifold.toCellGluing.MEdge :=
    ⟨fun e => by obtain ⟨x⟩ := e; exact hC.elim x.1⟩
  have hV : IsEmpty (ofIsEmpty N₁ N₂).manifold.toCellGluing.MVertex :=
    ⟨fun e => by obtain ⟨x⟩ := e; exact hC.elim x.1⟩
  let o : (ofIsEmpty N₁ N₂).manifold.EdgeOrientation := ⟨isEmptyElim, isEmptyElim, isEmptyElim⟩
  let b : (ofIsEmpty N₁ N₂).manifold.FirstSides := ⟨isEmptyElim, isEmptyElim⟩
  have h : (ofIsEmpty N₁ N₂).Restricts o b o₁ b₁ o₂ b₂ :=
    ⟨Subtype.ext (funext isEmptyElim), Subtype.ext (funext isEmptyElim),
      Subtype.ext (funext isEmptyElim), Subtype.ext (funext isEmptyElim)⟩
  have hn : (ofIsEmpty N₁ N₂).manifold.twiceVertexNumber = 0 := by
    simp [CombinatorialThreeManifold.twiceVertexNumber, Set.eq_empty_of_isEmpty]
  refine ⟨o, b, h, stateHom_ext k fun l ψ => ?_⟩
  let l' : E₂ → SimpleClass C := isEmptyElim
  let ψ' : ∀ f : F₂, 𝟙_ C ⟶ boundaryWord N₂ o₂ b₂.1 (fun e => (l' e).out) f := isEmptyElim
  rw [hf l ψ l' ψ', operatorOf, hn, pow_zero, one_smul, finsum_unique, finprod_of_isEmpty, one_smul]
  refine Eq.trans (congrArg _ ?_) (labelOperator_labelIncl h k (l := default) (l₂ := l')
    (Subsingleton.elim _ _) (Subsingleton.elim _ _) _).symm
  -- the labelled invariant has the value one
  let B : labelledStateSpace k N₁ o₁ b₁ (fun e => (l e).out) →ₗ[k]
      labelledStateSpace k N₂ o₂ b₂ fun e => (l' e).out :=
    LinearMap.toSpanSingleton k _ (PiTensorProduct.tprod k ψ') ∘ₗ
      (PiTensorProduct.isEmptyEquiv F₁).toLinearMap
  have hB : ∀ u, B (PiTensorProduct.tprod k u) = PiTensorProduct.tprod k ψ' := fun u =>
    (congrArg (LinearMap.toSpanSingleton k (labelledStateSpace k N₂ o₂ b₂
      fun e => (l' e).out) (PiTensorProduct.tprod k ψ'))
      (PiTensorProduct.isEmptyEquiv_apply_tprod F₁ u)).trans (one_smul k _)
  refine (hB ψ).symm.trans
    (LinearMap.congr_fun (labelHom_eq k h _ _ _ B fun u φ χ _ _ => ?_).symm _)
  have := Fintype.ofFinite (ofIsEmpty N₁ N₂).manifold.Cell
  obtain ⟨S⟩ := (ofIsEmpty N₁ N₂).manifold.nonempty_sideChoice b
  have : IsEmpty S.chosen := ⟨fun s => hC.elim s.1.1⟩
  have := Fintype.ofFinite S.chosen
  refine (CombinatorialThreeManifold.dualDistrib_labelledInvariant k _ o b _ S
    (J := fun _ => Empty) isEmptyElim isEmptyElim isEmptyElim χ (fun _ i => hC.elim i.1)
    (fun _ t => hC.elim t.1.1) (fun _ => isEmptyElim) fun _ => isEmptyElim).trans ?_
  rw [hB]
  have := Fintype.ofFinite F₂
  refine Eq.trans ?_ (PiTensorProduct.dualDistrib_apply _ _).symm
  simp

end CombinatorialCobordism

end TuraevViro
