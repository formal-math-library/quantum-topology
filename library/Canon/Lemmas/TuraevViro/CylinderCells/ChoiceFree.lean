/-
The operator of a combinatorial cobordism for other choices.
-/
import Canon.Lemmas.StringNet.StateRecolour
import Canon.Lemmas.TuraevViro.CylinderCells.ExtendChoices
import Canon.Lemmas.TuraevViro.CylinderCells.LabelSummand
import Canon.Lemmas.TuraevViro.CylinderCells.RecolourEnds

/-!
# The operator of a cobordism and the choices

The operator of a combinatorial cobordism is written with an orientation of the edges and first
sides of the 2-cells. It commutes with the isomorphisms between the state spaces of the two surfaces
for other choices. In particular it does not depend on the choices inside.

## Main results

* `TuraevViro.CombinatorialCobordism.operatorOf_comp_stateReorientRebase`: the operator for other
  choices.
* `TuraevViro.CombinatorialCobordism.IsOperator.unique`: there is at most one operator.
* `TuraevViro.CombinatorialCobordism.isOperator_stateReorient_iff`: the operator for other
  orientations of the edges of the surfaces.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

/-- The labels for another orientation of the edges. -/
noncomputable def CombinatorialThreeManifold.reverseLabel {M : CombinatorialThreeManifold}
    (o o' : M.EdgeOrientation) (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
    [IsMultifusion k C] (l : M.toCellGluing.MEdge → SimpleClass C) (e : M.toCellGluing.MEdge) :
    SimpleClass C :=
  cond (M.agreeOn o o' e) (l e) (SimpleClass.dual k (l e))

namespace CombinatorialCobordism

open CombinatorialThreeManifold

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {M : CombinatorialCobordism N₁ N₂} {o o' : M.manifold.EdgeOrientation}
  {b b' : M.manifold.FirstSides} {o₁ o₁' : Orientation N₁}
  {b₁ b₁' : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ o₂' : Orientation N₂}
  {b₂ b₂' : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}
  (h : M.Restricts o b o₁ b₁ o₂ b₂) (h' : M.Restricts o' b' o₁' b₁' o₂' b₂')
  (k : Type w) [Field k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Labels

variable [IsMultifusion k C] (l : M.manifold.toCellGluing.MEdge → SimpleClass C)
include h h'

/-- The labels of the first surface for another orientation. -/
theorem reverseLabel_source : (fun e => reverseLabel o o' k l (M.source.edge e).1) =
    StringNet.reverseLabel k N₁ o₁ o₁' fun e => l (M.source.edge e).1 :=
  funext fun e => by
    rw [reverseLabel_eq_cond, agree_source h h', CombinatorialThreeManifold.reverseLabel]

/-- The labels of the second surface for another orientation. -/
theorem reverseLabel_target : (fun e => reverseLabel o o' k l (M.target.edge e).1) =
    StringNet.reverseLabel k N₂ o₂ o₂' fun e => l (M.target.edge e).1 :=
  funext fun e => by
    rw [reverseLabel_eq_cond, agree_target h h', CombinatorialThreeManifold.reverseLabel]

/-- Isomorphisms of the labels for another orientation that are the given ones on the surfaces. -/
theorem exists_reverseOutIso [RightRigidCategory C] : ∃ φ : ∀ e,
    cond (M.manifold.agreeOn o o' e) (l e).out ((l e).outᘁ : C) ≅ (reverseLabel o o' k l e).out,
    (∀ e, HEq (reverseOutIso k N₁ o₁ o₁' (fun e => l (M.source.edge e).1) e)
      (φ (M.source.edge e).1)) ∧
    ∀ e, HEq (reverseOutIso k N₂ o₂ o₂' (fun e => l (M.target.edge e).1) e)
      (φ (M.target.edge e).1) := by
  have hne : ∀ e, Nonempty (cond (M.manifold.agreeOn o o' e) (l e).out ((l e).outᘁ : C) ≅
      (reverseLabel o o' k l e).out) := fun e => by
    rw [CombinatorialThreeManifold.reverseLabel]
    cases M.manifold.agreeOn o o' e
    · obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (l e)
      exact ⟨rightDualIso (inferInstance : ExactPairing (l e).out ((l e).outᘁ : C)) p⟩
    · exact ⟨Iso.refl _⟩
  have key : ∀ {A B A' B' : C} (_ : A' = A) (_ : B' = B) (p : Nonempty (A' ≅ B'))
      (q : Nonempty (A ≅ B)), HEq (Classical.choice p) (Classical.choice q) := by
    rintro A B _ _ rfl rfl p q
    rfl
  exact ⟨fun e => Classical.choice (hne e),
    fun e => key (congrArg (cond · _ _) (agree_source h h' e))
      (congrArg SimpleClass.out (congrFun (reverseLabel_source h h' k l).symm e)) _ _,
    fun e => key (congrArg (cond · _ _) (agree_target h h' e))
      (congrArg SimpleClass.out (congrFun (reverseLabel_target h h' k l).symm e)) _ _⟩

end Labels

section Operator

variable [IsAlgClosed k] [CharZero k] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]
  [IsFusion k C]

/-- The term of a labelling in the operator of a cobordism, for other choices. -/
theorem labelOperator_comp_stateReorientRebase
    (l : M.manifold.toCellGluing.MEdge → SimpleClass C) :
    labelOperator h' k (reverseLabel o o' k l) ∘ₗ (stateReorientRebase k o₁ o₁'
        (fun f => (b₁.2 f).trans (b₁'.2 f).symm)).toLinearMap =
      (stateReorientRebase k o₂ o₂' (fun f => (b₂.2 f).trans (b₂'.2 f).symm)).toLinearMap ∘ₗ
        labelOperator h k l := by
  have h₁ := reverseLabel_source h h' k l
  have h₂ := reverseLabel_target h h' k l
  obtain ⟨φ, hφ₁, hφ₂⟩ := exists_reverseOutIso h h' k l
  refine stateSpace_hom_ext fun l' u => ?_
  refine (congrArg (labelOperator h' k (reverseLabel o o' k l))
    (stateReorientRebase_labelIncl k N₁ o₁ o₁' b₁ b₁' l' (PiTensorProduct.tprod k u))).trans
      (Eq.trans ?_ (LinearMap.comp_apply _ _ _).symm)
  by_cases hl : (fun e => l (M.source.edge e).1) = l'
  · subst hl
    refine (labelOperator_labelIncl h' k h₁ h₂ _).trans ?_
    refine (congrArg (labelIncl k C N₂ o₂' b₂'.1 _)
      (Eq.trans (congrArg _ (PiTensorProduct.map_tprod _ u))
        (labelHom_labelledInvariant_recolour h h' k φ rfl rfl
          (congrArg (fun l e => (l e).out) h₁) (congrArg (fun l e => (l e).out) h₂)
          hφ₁ hφ₂ u))).trans ?_
    refine (stateReorientRebase_labelIncl k N₂ o₂ o₂' b₂ b₂' _ _).symm.trans ?_
    exact congrArg (stateReorientRebase k o₂ o₂' fun f => (b₂.2 f).trans (b₂'.2 f).symm)
      (labelOperator_labelIncl h k rfl rfl _).symm
  · refine (labelOperator_labelIncl_of_ne h' k (fun h => hl
      ((reverseLabelEquiv k N₁ o₁ o₁').injective (h₁.symm.trans h))) _).trans ?_
    exact (map_zero (stateReorientRebase k o₂ o₂' fun f =>
      (b₂.2 f).trans (b₂'.2 f).symm)).symm.trans
        (congrArg _ (labelOperator_labelIncl_of_ne h k hl _).symm)

variable (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

omit [IsAlgClosed k] [CharZero k] in
/-- The weights of the labels do not depend on the orientation of the edges. -/
theorem edgeWeight_reverseLabel (o o' : M.manifold.EdgeOrientation)
    (l : M.manifold.toCellGluing.MEdge → SimpleClass C) (e) :
    M.manifold.edgeWeight k r.1 (reverseLabel o o' k l) e = M.manifold.edgeWeight k r.1 l e := by
  unfold edgeWeight CombinatorialThreeManifold.reverseLabel
  cases M.manifold.agreeOn o o' e
  · split_ifs
    · exact r.2.2 _
    · obtain ⟨p⟩ := SimpleClass.nonempty_exactPairing_out_dual k (l e)
      exact (PivotalCategoryB.scalarDim_eq_of_iso k
        (rightDualIso p (inferInstance : ExactPairing (l e).out ((l e).outᘁ : C)))).trans
          (PivotalCategoryB.scalarDim_rightDual_of_isSpherical k (‹IsFusion k C›).unit_end _)
  · rfl

/-- **The operator of a cobordism for other choices.** -/
theorem operatorOf_comp_stateReorientRebase :
    operatorOf h' k r Dg ∘ₗ (stateReorientRebase k o₁ o₁'
        (fun f => (b₁.2 f).trans (b₁'.2 f).symm)).toLinearMap =
      (stateReorientRebase k o₂ o₂' (fun f => (b₂.2 f).trans (b₂'.2 f).symm)).toLinearMap ∘ₗ
        operatorOf h k r Dg := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let Φ : (M.manifold.toCellGluing.MEdge → SimpleClass C) ≃
      (M.manifold.toCellGluing.MEdge → SimpleClass C) :=
    Function.Involutive.toPerm (reverseLabel o o' k) fun l => funext fun e => by
      unfold CombinatorialThreeManifold.reverseLabel
      cases M.manifold.agreeOn o o' e
      · exact SimpleClass.dual_dual k (l e)
      · rfl
  let T : surfaceStateSpace k C N₂ o₂ b₂ ≃ₗ[k] surfaceStateSpace k C N₂ o₂' b₂' :=
    stateReorientRebase k o₂ o₂' fun f => (b₂.2 f).trans (b₂'.2 f).symm
  refine LinearMap.ext fun x => ?_
  refine (operatorOf_apply h' k r Dg _).trans
    (Eq.trans ?_ (congrArg T (operatorOf_apply h k r Dg x)).symm)
  refine Eq.trans (congrArg _ ?_) (map_smul T _ _).symm
  refine (finsum_comp_equiv Φ).symm.trans (Eq.trans ?_ (map_finsum T (Set.toFinite _)).symm)
  refine finsum_congr fun l => Eq.trans ?_ (map_smul T _ _).symm
  exact congrArg₂ _ (finprod_congr fun e => edgeWeight_reverseLabel k r o o' l e)
    (LinearMap.congr_fun (labelOperator_comp_stateReorientRebase h h' k l) x)

variable {k r Dg}

/-- **A cobordism has at most one operator** between the state spaces of its surfaces, written with
given choices. -/
theorem IsOperator.unique
    {f g : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}
    (hf : M.IsOperator k r Dg f) (hg : M.IsOperator k r Dg g) : f = g := by
  obtain ⟨o, b, h, rfl⟩ := hf
  obtain ⟨o', b', h', rfl⟩ := hg
  refine LinearMap.ext fun x => ?_
  have e := LinearMap.congr_fun (operatorOf_comp_stateReorientRebase h h' k r Dg) x
  refine (stateReorientRebase_self k o₂ b₂ _).symm.trans (e.symm.trans ?_)
  exact congrArg (operatorOf h' k r Dg) (stateReorientRebase_self k o₁ b₁ x)

/-- **The operator of a cobordism for other choices on the surfaces.** -/
theorem IsOperator.stateReorientRebase
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}
    (hf : M.IsOperator k r Dg f) (o₁' : Orientation N₁)
    (b₁' : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}) (o₂' : Orientation N₂)
    (b₂' : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}) :
    M.IsOperator k r Dg (o₁ := o₁') (b₁ := b₁') (o₂ := o₂') (b₂ := b₂')
      ((StringNet.stateReorientRebase k o₂ o₂'
          fun f => (b₂.2 f).trans (b₂'.2 f).symm).toLinearMap ∘ₗ f ∘ₗ
        (StringNet.stateReorientRebase k o₁ o₁'
          fun f => (b₁.2 f).trans (b₁'.2 f).symm).symm.toLinearMap) := by
  obtain ⟨o, b, h, rfl⟩ := hf
  obtain ⟨o', b', h', -⟩ := M.exists_restricts o b o₁' b₁' o₂' b₂'
  refine ⟨o', b', h', LinearMap.ext fun x => ?_⟩
  have e := LinearMap.congr_fun (operatorOf_comp_stateReorientRebase h h' k r Dg)
    ((StringNet.stateReorientRebase k o₁ o₁' fun f => (b₁.2 f).trans (b₁'.2 f).symm).symm x)
  refine e.symm.trans (congrArg (operatorOf h' k r Dg) ?_)
  exact LinearEquiv.apply_symm_apply _ x

/-- **The operator of a cobordism for other orientations of the edges of the surfaces.** -/
theorem isOperator_stateReorient_iff
    {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂}
    (o₁' : Orientation N₁) (o₂' : Orientation N₂) :
    M.IsOperator k r Dg (o₁ := o₁') (b₁ := b₁) (o₂ := o₂') (b₂ := b₂)
      ((stateReorient k N₂ o₂ o₂' b₂.1).toLinearMap ∘ₗ f ∘ₗ
        (stateReorient k N₁ o₁ o₁' b₁.1).symm.toLinearMap) ↔ M.IsOperator k r Dg f := by
  have h : ∀ {f : surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂},
      M.IsOperator k r Dg f → M.IsOperator k r Dg (o₁ := o₁') (b₁ := b₁) (o₂ := o₂') (b₂ := b₂)
        ((stateReorient k N₂ o₂ o₂' b₂.1).toLinearMap ∘ₗ f ∘ₗ
          (stateReorient k N₁ o₁ o₁' b₁.1).symm.toLinearMap) := fun {f} hf => by
    have hT : ∀ {D V E F : Type} [Finite D] (N : CombinatorialMapB D V E F) (o o' : Orientation N)
        (b : {s : F → D // ∀ f, N.face (s f) = f}), StringNet.stateReorientRebase k (C := C) o o'
          (fun f => (b.2 f).trans (b.2 f).symm) = stateReorient k N o o' b.1 := fun N o o' b =>
      LinearEquiv.ext fun x => stateRebase_self k o' _ _
    have h := hf.stateReorientRebase o₁' b₁ o₂' b₂
    rw [hT, hT] at h
    exact h
  refine ⟨fun hg => ?_, h⟩
  obtain ⟨f₀, hf₀⟩ := M.exists_isOperator k r Dg o₁ b₁ o₂ b₂
  have e := (h hf₀).unique hg
  have : f₀ = f := LinearMap.ext fun x => (stateReorient k N₂ o₂ o₂' b₂.1).injective <| by
    have e' := LinearMap.congr_fun e (stateReorient k N₁ o₁ o₁' b₁.1 x)
    have hx := (stateReorient k N₁ o₁ o₁' b₁.1).symm_apply_apply x
    exact (congrArg (fun x => stateReorient k N₂ o₂ o₂' b₂.1 (f₀ x)) hx).symm.trans
      (e'.trans (congrArg (fun x => stateReorient k N₂ o₂ o₂' b₂.1 (f x)) hx))
  exact this ▸ hf₀

end Operator

end CombinatorialCobordism

end TuraevViro
