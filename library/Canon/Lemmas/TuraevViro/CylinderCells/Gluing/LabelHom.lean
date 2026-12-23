/-
The operator of a combinatorial cobordism on the summands of the state spaces.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.BoundaryPairing
import Canon.TuraevViro.CobordismOperator

/-!
# The operator of a labelled cobordism

A vector of the labelled boundary of a cobordism is a linear map between the state spaces of its two
labelled surfaces, written with any choices and labels with which those of the manifold agree. The
operator of the cobordism is the sum of these maps over the labels.

## Main definitions

* `TuraevViro.CombinatorialCobordism.Restricts`: the choices on the manifold give those on the
  surfaces.
* `TuraevViro.CombinatorialCobordism.labelHom`: a vector of the labelled boundary as a linear map.
* `TuraevViro.CombinatorialCobordism.operatorOf`: the operator of the cobordism, written with given
  choices on the two surfaces.

## Main results

* `TuraevViro.CombinatorialCobordism.labelHom_tprod`: the map on products of colours.
* `TuraevViro.CombinatorialCobordism.operator_eq`: the operator as a sum over the labels.
-/

universe w v u

namespace TuraevViro.CombinatorialCobordism

open CategoryTheory MonoidalCategory TensorCat StringNet
open scoped TensorProduct DirectSum

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  (M : CombinatorialCobordism N₁ N₂)

/-- The orientation and the first sides of the manifold give those of the two surfaces. -/
structure Restricts (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides)
    (o₁ : Orientation N₁) (b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f})
    (o₂ : Orientation N₂) (b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}) : Prop where
  sourceOrientation_eq : M.sourceOrientation o = o₁
  sourceBase_eq : M.sourceBase b = b₁
  targetOrientation_eq : M.target.orientation o = o₂
  targetBase_eq : M.target.base b = b₂

/-- The choices on the surfaces that those on the manifold give. -/
theorem restricts (o : M.manifold.EdgeOrientation) (b : M.manifold.FirstSides) :
    M.Restricts o b (M.sourceOrientation o) (M.sourceBase b) (M.target.orientation o)
      (M.target.base b) :=
  ⟨rfl, rfl, rfl, rfl⟩

variable {M} {o : M.manifold.EdgeOrientation} {b : M.manifold.FirstSides} {o₁ : Orientation N₁}
  {b₁ : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ : Orientation N₂}
  {b₂ : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}} (h : M.Restricts o b o₁ b₁ o₂ b₂)

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {X : M.manifold.toCellGluing.MEdge → C} {X₁ : E₁ → C} {X₂ : E₂ → C}
include h

/-- The word of a face of the first surface, with the opposite orientation. -/
theorem Restricts.sourceWord_eq (h₁ : (fun e => X (M.source.edge e).1) = X₁) (f : F₁) :
    boundaryWord (M.manifold.sphere (M.source.face f).1.1) (o.onCell (M.source.face f).1.1)
        (b.1 (M.source.face f).1.1).1 (M.manifold.cellLabel X (M.source.face f).1.1)
        (M.source.face f).1.2 =
      boundaryWord N₁.mirror (mirrorOrientation N₁ o₁) (mirrorBase N₁ b₁).1 X₁ f := by
  obtain ⟨rfl, rfl, -, -⟩ := h
  subst h₁
  rw [M.mirrorBase_sourceBase]
  exact (M.source.boundaryWord_face o b X f).symm

/-- The word of a face of the second surface. -/
theorem Restricts.targetWord_eq (h₂ : (fun e => X (M.target.edge e).1) = X₂) (f : F₂) :
    boundaryWord (M.manifold.sphere (M.target.face f).1.1) (o.onCell (M.target.face f).1.1)
        (b.1 (M.target.face f).1.1).1 (M.manifold.cellLabel X (M.target.face f).1.1)
        (M.target.face f).1.2 =
      boundaryWord N₂ o₂ b₂.1 X₂ f := by
  obtain ⟨-, -, rfl, rfl⟩ := h
  subst h₂
  exact (M.target.boundaryWord_face o b X f).symm

end Word

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {X : M.manifold.toCellGluing.MEdge → C} {X₁ : E₁ → C} {X₂ : E₂ → C}
  (h₁ : (fun e => X (M.source.edge e).1) = X₁) (h₂ : (fun e => X (M.target.edge e).1) = X₂)

/-- A vector of the labelled boundary of a cobordism as a linear map between the state spaces of the
two labelled surfaces. -/
noncomputable def labelHom :
    (⨂[k] t : M.manifold.BoundaryFace, M.manifold.faceColours o b X t.1) →ₗ[k]
      labelledStateSpace k N₁ o₁ b₁ X₁ →ₗ[k] labelledStateSpace k N₂ o₂ b₂ X₂ :=
  haveI : Finite F₁ := Finite.of_surjective _ N₁.face_surjective
  PiTensorProduct.splitHom (Equiv.ofBijective _ M.bijective_face)
    (V := fun t => M.manifold.faceColours o b X t.1)
    (fun f => (faceDuality N₁ o₁ k X₁ b₁ f).toLinearMap ∘ₗ
      Linear.rightComp k (𝟙_ C) (eqToHom (h.sourceWord_eq h₁ f)))
    fun f => Linear.rightComp k (𝟙_ C) (eqToHom (h.targetWord_eq h₂ f))

/-- On products, the colours of the first surface are evaluated and those of the second kept. -/
theorem labelHom_tprod [Fintype F₁]
    (u : ∀ t : M.manifold.BoundaryFace, M.manifold.faceColours o b X t.1)
    (v : ∀ f, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f) :
    labelHom h k h₁ h₂ (⨂ₜ[k] t, u t) (⨂ₜ[k] f, v f) =
      (∏ f, faceDuality N₁ o₁ k X₁ b₁ f (u (M.source.face f) ≫ eqToHom (h.sourceWord_eq h₁ f))
        (v f)) • ⨂ₜ[k] f, u (M.target.face f) ≫ eqToHom (h.targetWord_eq h₂ f) :=
  PiTensorProduct.splitHom_tprod (Equiv.ofBijective _ M.bijective_face)
    (V := fun t => M.manifold.faceColours o b X t.1)
    (A := fun f => (faceDuality N₁ o₁ k X₁ b₁ f).toLinearMap ∘ₗ
      Linear.rightComp k (𝟙_ C) (eqToHom (h.sourceWord_eq h₁ f)))
    (B := fun f => Linear.rightComp k (𝟙_ C) (eqToHom (h.targetWord_eq h₂ f))) u v

/-- The vector of a labelled boundary in the state space of the boundary gives the same map. -/
theorem summandHom_map (M : CombinatorialCobordism N₁ N₂) (o : M.manifold.EdgeOrientation)
    (b : M.manifold.FirstSides) (l : M.manifold.toCellGluing.MEdge → SimpleClass C)
    (z : ⨂[k] t : M.manifold.BoundaryFace, M.manifold.faceColours o b (fun e => (l e).out) t.1) :
    M.summandHom k o b (fun e => l e.1) (PiTensorProduct.map (fun t =>
        Linear.rightComp k (𝟙_ C) (eqToHom (M.manifold.boundaryFaceWord_eq o b l t))) z) =
      labelHom (M.restricts o b) k rfl rfl z := by
  have : Fintype F₁ := @Fintype.ofFinite _ (Finite.of_surjective _ N₁.face_surjective)
  refine LinearMap.congr_fun (f := M.summandHom k o b (fun e => l e.1) ∘ₗ
    PiTensorProduct.map fun t =>
      Linear.rightComp k (𝟙_ C) (eqToHom (M.manifold.boundaryFaceWord_eq o b l t))) ?_ z
  refine PiTensorProduct.ext (MultilinearMap.ext fun u => PiTensorProduct.ext
    (MultilinearMap.ext fun v => ?_))
  refine Eq.trans ?_ (labelHom_tprod (M.restricts o b) k rfl rfl u v).symm
  refine Eq.trans (congrArg (fun z => M.summandHom k o b (fun e => l e.1) z (⨂ₜ[k] f, v f))
    (PiTensorProduct.map_tprod _ _)) ?_
  refine (M.summandHom_tprod k o b (fun e => l e.1) _ v).trans ?_
  refine congrArg₂ _ (Finset.prod_congr rfl fun f _ => ?_) (congrArg _ (funext fun f => ?_))
  · refine congrArg (fun φ => faceDuality N₁ _ k _ _ f φ (v f)) ?_
    exact (Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))
  · exact (Category.assoc _ _ _).trans (congrArg _ (eqToHom_trans _ _))

section Operator

variable [IsAlgClosed k] [CharZero k] [MonoidalPreadditive C] [MonoidalLinear k C]
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    ∀ i, r (SimpleClass.dual k i) = r i})
  (Dg : {a : k // a ^ 2 • 𝟙 (𝟙_ C) =
    ∑ᶠ i : SimpleClass C, PivotalCategoryB.dim i.out ≫ PivotalCategoryB.dim i.out})

open Classical in
/-- The term of a labelling in the operator of a cobordism. -/
noncomputable def labelOperator (l : M.manifold.toCellGluing.MEdge → SimpleClass C) :
    surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂ :=
  DirectSum.entryHom k
    (fun l₁ : E₁ → SimpleClass C => labelledStateSpace k N₁ o₁ b₁ fun e => (l₁ e).out)
    (fun l₂ : E₂ → SimpleClass C => labelledStateSpace k N₂ o₂ b₂ fun e => (l₂ e).out)
    (fun e => l (M.source.edge e).1) (fun e => l (M.target.edge e).1)
    (labelHom h k rfl rfl (M.manifold.labelledInvariant k o b fun e => (l e).out))

open Classical in
/-- The term of a labelling, with the labels on the two surfaces named. -/
theorem labelOperator_eq {l : M.manifold.toCellGluing.MEdge → SimpleClass C}
    {l₁ : E₁ → SimpleClass C} {l₂ : E₂ → SimpleClass C}
    (h₁ : (fun e => l (M.source.edge e).1) = l₁) (h₂ : (fun e => l (M.target.edge e).1) = l₂) :
    labelOperator h k l = DirectSum.entryHom k
      (fun l₁ : E₁ → SimpleClass C => labelledStateSpace k N₁ o₁ b₁ fun e => (l₁ e).out)
      (fun l₂ : E₂ → SimpleClass C => labelledStateSpace k N₂ o₂ b₂ fun e => (l₂ e).out) l₁ l₂
      (labelHom h k (congrArg (fun l e => (l e).out) h₁) (congrArg (fun l e => (l e).out) h₂)
        (M.manifold.labelledInvariant k o b fun e => (l e).out)) := by
  subst h₁ h₂
  rfl

/-- The operator of a cobordism, between state spaces written with given choices. -/
noncomputable def operatorOf :
    surfaceStateSpace k C N₁ o₁ b₁ →ₗ[k] surfaceStateSpace k C N₂ o₂ b₂ :=
  Dg.1⁻¹ ^ M.manifold.twiceVertexNumber •
    ∑ᶠ l, (∏ᶠ e, M.manifold.edgeWeight k r.1 l e) • labelOperator h k l

/-- The operator is the sum over the labels. -/
theorem operator_eq (M : CombinatorialCobordism N₁ N₂) (o : M.manifold.EdgeOrientation)
    (b : M.manifold.FirstSides) :
    M.operator k o b r Dg = operatorOf (M.restricts o b) k r Dg := by
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  refine (map_smul (M.boundaryHom k o b) _ _).trans (congrArg _ ?_)
  refine (map_finsum _ (Set.toFinite _)).trans (finsum_congr fun l => ?_)
  refine (map_smul _ _ _).trans (congrArg _ ?_)
  refine LinearMap.ext fun y => ?_
  refine (M.boundaryHom_lof k o b (fun e => l e.1) _ y).trans ?_
  rw [M.summandHom_map k o b l]
  rfl

end Operator

end TuraevViro.CombinatorialCobordism
