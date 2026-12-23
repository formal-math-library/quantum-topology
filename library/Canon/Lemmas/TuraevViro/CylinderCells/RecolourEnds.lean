/-
The linear map of a labelled combinatorial cobordism for other choices.
-/
import Canon.Lemmas.TuraevViro.CylinderCells.Gluing.IsOperator
import Canon.Lemmas.TuraevViro.CylinderCells.OperatorValue
import Canon.Lemmas.TuraevViro.CylinderCells.Recolour

/-!
# The linear map of a labelled cobordism for other choices

The colours of the faces of the two surfaces of a combinatorial cobordism change with the choices
like those of the free 2-cells of the manifold. So the linear map of a labelled cobordism commutes
with the change of the choices.

## Main results

* `TuraevViro.heq_outerRecolour_face`: the colours of a free 2-cell change like those of its face.
* `TuraevViro.CombinatorialCobordism.labelHom_labelledInvariant_recolour`: the linear map of a
  labelled cobordism for other choices.
-/

universe w v u

namespace TuraevViro

open CategoryTheory MonoidalCategory Autonomous TensorCat StringNet
open scoped TensorProduct

section Piece

variable {M : CombinatorialThreeManifold} {D V E F : Type} [Finite D]
  {N N' : CombinatorialMapB D V E F} {P : BoundaryPiece M N} {o o' : M.EdgeOrientation}
  {b b' : M.FirstSides} {p p' : Orientation N'} {s s' : {b : F → D // ∀ f, N'.face (b f) = f}}

/-- The walk along a free 2-cell, seen from outside, is the walk along its face. -/
theorem map_outerWalk_eq (hw : ∀ f, walk N' (s.1 f) = (walk N ((P.base b).1 f)).reverse.map N.flip)
    (f : F) :
    (walk (M.sphere (P.face f).1.1).mirror ((mirrorBase _ (b.1 _)).1 (P.face f).1.2)).map
        (fun d => M.toCellGluing.flip ⟨_, d⟩) =
      (walk N' (s.1 f)).map fun d => (P.side (N.flip d)).1 := by
  have h : walk (M.sphere (P.face f).1.1).mirror ((mirrorBase _ (b.1 _)).1 (P.face f).1.2) =
      (walk (M.sphere (P.face f).1.1) ((b.1 _).1 (P.face f).1.2)).reverse.map
        (M.sphere (P.face f).1.1).flip :=
    walk_mirror_rot _ (M' := (M.sphere (P.face f).1.1).mirror) rfl rfl _
  have h' : (walk N' (s.1 f)).map (fun d => (P.side (N.flip d)).1) =
      (walk N ((P.base b).1 f)).reverse.map fun d => (P.side d).1 := by
    rw [hw, List.map_map]
    exact List.map_congr_left fun d _ => congrArg (fun d => (P.side d).1) (N.flip_flip d)
  rw [h, h', List.map_map, List.map_reverse, List.map_reverse, ← P.sides_face, M.sides_eq_map_walk]
  exact congrArg _ (List.map_congr_left fun d _ => M.flip_flip' ⟨_, d⟩)

variable (hw : ∀ f, walk N' (s.1 f) = (walk N ((P.base b).1 f)).reverse.map N.flip)
  (hw' : ∀ f, walk N' (s'.1 f) = (walk N ((P.base b').1 f)).reverse.map N.flip)
  (he : ∀ d, N'.edge d = N.edge d) (hp : ∀ d, p.1 d = (P.orientation o).1 d)
  (hp' : ∀ d, p'.1 d = (P.orientation o').1 d)

include he hp hp' in
/-- Two orientations agree on an edge of the surface when they agree on the edge of the manifold. -/
theorem agree_eq_agreeOn (e : E) : agree N' p p' e = M.agreeOn o o' (P.edge e).1 := by
  obtain ⟨d, rfl⟩ := N'.edge_surjective e
  rw [← beq_eq_agree, hp, hp', he, P.edge_apply]
  exact M.beq_eq_agreeOn o o' (P.side d).1

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RightRigidCategory C]
  [PivotalCategoryB C] {X Y : M.toCellGluing.MEdge → C}
  (φ : ∀ e, cond (M.agreeOn o o' e) (X e) ((X e)ᘁ : C) ≅ Y e)

include hw hw' he hp hp' in
/-- The colours of a free 2-cell, seen from outside, change like those of its face. -/
theorem heq_outerRecolour_face
    {ψ : ∀ e, reverseColour N' p p' (fun e => X (P.edge e).1) e ≅ Y (P.edge e).1}
    (hψ : ∀ e, HEq (ψ e) (φ (P.edge e).1)) {f : F} {x : M.outerColours o b X (P.face f).1}
    {u : 𝟙_ C ⟶ boundaryWord N' p s.1 (fun e => X (P.edge e).1) f} (hx : HEq x u) :
    HEq (CombinatorialThreeManifold.outerRecolour b b' k φ (P.face f).1 x)
      (StringNet.recolour k N' ψ s s' f u) := by
  have h := map_outerWalk_eq hw f
  have h' := apply_eq_of_map_walk_eq (map_outerWalk_eq hw' f)
  refine heq_recolour k φ (fun _ => rfl) (agree_eq_agreeOn he hp hp') (fun _ => .rfl) hψ ?_
    (walkIndex_congr (((mirrorBase _ _).2 _).trans ((mirrorBase _ _).2 _).symm)
      ((s.2 f).trans (s'.2 f).symm) h
      (Subtype.val_injective.comp (P.injective.comp N.flip.injective)) h') hx
  have hl := congrArg (List.map fun x => (!o.1 x, M.toCellGluing.edgeOf x)) h
  rw [List.map_map, List.map_map] at hl
  refine (List.map_congr_left fun d _ => ?_).trans (hl.trans (List.map_congr_left fun d _ => ?_))
  · exact Prod.ext ((Bool.not_not _).symm.trans (congrArg (!·) (o.2.1 ⟨_, d⟩).symm))
      (M.edgeOf_flip ⟨_, d⟩).symm
  · refine Prod.ext ((congrArg (!·) ((P.orientation o).2 d)).trans
      ((Bool.not_not _).trans (hp d).symm)) ?_
    rw [he, ← N.edge_flip_eq, P.edge_apply]
    rfl

end Piece

namespace CombinatorialCobordism

variable {D₁ V₁ E₁ F₁ D₂ V₂ E₂ F₂ : Type} [Finite D₁] [Finite D₂]
  {N₁ : CombinatorialMapB D₁ V₁ E₁ F₁} {N₂ : CombinatorialMapB D₂ V₂ E₂ F₂}
  {M : CombinatorialCobordism N₁ N₂} {o o' : M.manifold.EdgeOrientation}
  {b b' : M.manifold.FirstSides} {o₁ o₁' : Orientation N₁}
  {b₁ b₁' : {s : F₁ → D₁ // ∀ f, N₁.face (s f) = f}} {o₂ o₂' : Orientation N₂}
  {b₂ b₂' : {s : F₂ → D₂ // ∀ f, N₂.face (s f) = f}}

/-- The walk along a face of the first surface. -/
theorem Restricts.walk_source (h : M.Restricts o b o₁ b₁ o₂ b₂) (f : F₁) :
    walk N₁ (b₁.1 f) = (walk N₁.mirror ((M.source.base b).1 f)).reverse.map N₁.mirror.flip := by
  obtain ⟨-, rfl, -, -⟩ := h
  have hw : walk N₁.mirror ((mirrorBase N₁ (M.sourceBase b)).1 f) =
      (walk N₁ ((M.sourceBase b).1 f)).reverse.map N₁.flip :=
    walk_mirror_rot N₁ (M' := N₁.mirror) rfl rfl _
  rw [← M.mirrorBase_sourceBase, hw, ← List.map_reverse, List.reverse_reverse, List.map_map]
  exact (List.map_id _).symm.trans (List.map_congr_left fun d _ => (N₁.flip_flip d).symm)

/-- The walk along a face of the second surface, seen from outside. -/
theorem Restricts.walk_target (h : M.Restricts o b o₁ b₁ o₂ b₂) (f : F₂) :
    walk N₂.mirror ((mirrorBase N₂ b₂).1 f) =
      (walk N₂ ((M.target.base b).1 f)).reverse.map N₂.flip := by
  obtain ⟨-, -, -, rfl⟩ := h
  exact walk_mirror_rot N₂ (M' := N₂.mirror) rfl rfl _

section Agree

variable (h : M.Restricts o b o₁ b₁ o₂ b₂) (h' : M.Restricts o' b' o₁' b₁' o₂' b₂')
include h h'

/-- Two orientations agree on an edge of the first surface. -/
theorem agree_source (e : E₁) : agree N₁ o₁ o₁' e = M.manifold.agreeOn o o' (M.source.edge e).1 :=
  agree_eq_agreeOn (P := M.source) (fun _ => rfl)
    (fun d => congrFun (congrArg Subtype.val h.sourceOrientation_eq.symm) d)
    (fun d => congrFun (congrArg Subtype.val h'.sourceOrientation_eq.symm) d) e

/-- Two orientations agree on an edge of the second surface. -/
theorem agree_target (e : E₂) : agree N₂ o₂ o₂' e = M.manifold.agreeOn o o' (M.target.edge e).1 :=
  agree_eq_agreeOn (P := M.target) (fun _ => rfl)
    (fun d => congrFun (congrArg Subtype.val h.targetOrientation_eq.symm) d)
    (fun d => congrFun (congrArg Subtype.val h'.targetOrientation_eq.symm) d) e

end Agree

variable (h : M.Restricts o b o₁ b₁ o₂ b₂) (h' : M.Restricts o' b' o₁' b₁' o₂' b₂')
  (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {X Y : M.manifold.toCellGluing.MEdge → C}
  (φ : ∀ e, cond (M.manifold.agreeOn o o' e) (X e) ((X e)ᘁ : C) ≅ Y e)

/-- **The linear map of a labelled cobordism for other choices.** -/
theorem labelHom_labelledInvariant_recolour {X₁ Y₁ : E₁ → C} {X₂ Y₂ : E₂ → C}
    (h₁ : (fun e => X (M.source.edge e).1) = X₁) (h₂ : (fun e => X (M.target.edge e).1) = X₂)
    (h₁' : (fun e => Y (M.source.edge e).1) = Y₁) (h₂' : (fun e => Y (M.target.edge e).1) = Y₂)
    {φ₁ : ∀ e, reverseColour N₁ o₁ o₁' X₁ e ≅ Y₁ e} {φ₂ : ∀ e, reverseColour N₂ o₂ o₂' X₂ e ≅ Y₂ e}
    (hφ₁ : ∀ e, HEq (φ₁ e) (φ (M.source.edge e).1)) (hφ₂ : ∀ e, HEq (φ₂ e) (φ (M.target.edge e).1))
    (u : ∀ f, 𝟙_ C ⟶ boundaryWord N₁ o₁ b₁.1 X₁ f) :
    labelHom h' k h₁' h₂' (M.manifold.labelledInvariant k o' b' Y)
        (⨂ₜ[k] f, StringNet.recolour k N₁ φ₁ b₁ b₁' f (u f)) =
      PiTensorProduct.map (fun f => (StringNet.recolour k N₂ φ₂ b₂ b₂' f).toLinearMap)
        (labelHom h k h₁ h₂ (M.manifold.labelledInvariant k o b X) (⨂ₜ[k] f, u f)) := by
  subst h₁ h₂ h₁' h₂'
  have : Finite F₂ := Finite.of_surjective _ N₂.face_surjective
  have := fun f : F₂ => IsLocallyFinite.finite_hom (k := k) (𝟙_ C)
    (boundaryWord N₂ o₂' b₂'.1 (fun e => Y (M.target.edge e).1) f)
  refine PiTensorProduct.ext_of_pairing fun χ => ?_
  let χ' : ∀ f, 𝟙_ C ⟶ boundaryWord N₂.mirror (mirrorOrientation N₂ o₂') (mirrorBase N₂ b₂').1
      (fun e => Y (M.target.edge e).1) f := fun f =>
    (faceDuality N₂ o₂' k (fun e => Y (M.target.edge e).1) b₂' f).symm (χ f)
  let v : ∀ f, 𝟙_ C ⟶ boundaryWord N₂.mirror (mirrorOrientation N₂ o₂) (mirrorBase N₂ b₂).1
      (fun e => X (M.target.edge e).1) f := fun f =>
    (StringNet.recolour k N₂.mirror (o := mirrorOrientation N₂ o₂) (o' := mirrorOrientation N₂ o₂')
      φ₂ (mirrorBase N₂ b₂) (mirrorBase N₂ b₂') f).symm (χ' f)
  have hv : ∀ f, StringNet.recolour k N₂.mirror (o := mirrorOrientation N₂ o₂)
      (o' := mirrorOrientation N₂ o₂') φ₂ (mirrorBase N₂ b₂) (mirrorBase N₂ b₂') f (v f) = χ' f :=
    fun f => LinearEquiv.apply_symm_apply _ _
  obtain ⟨ψ, hψ₁, hψ₂⟩ := exists_outerColours h rfl rfl u v
  have e₁ := dualDistrib_labelHom k h rfl rfl (M.manifold.labelledInvariant k o b X) u v ψ hψ₁ hψ₂
  have e₂ := dualDistrib_labelHom k h' rfl rfl (M.manifold.labelledInvariant k o' b' Y)
    (fun f => StringNet.recolour k N₁ φ₁ b₁ b₁' f (u f)) χ'
    (fun t => CombinatorialThreeManifold.outerRecolour b b' k φ t.1 (ψ t))
    (fun f => heq_outerRecolour_face h.walk_source h'.walk_source (fun _ => rfl)
      (fun d => congrFun (congrArg Subtype.val h.sourceOrientation_eq.symm) d)
      (fun d => congrFun (congrArg Subtype.val h'.sourceOrientation_eq.symm) d) k φ hφ₁ (hψ₁ f))
    (fun f => (heq_outerRecolour_face h.walk_target h'.walk_target (fun _ => rfl)
      (fun d => congrFun (congrArg Subtype.val h.targetOrientation_eq.symm) d)
      (fun d => congrFun (congrArg Subtype.val h'.targetOrientation_eq.symm) d) k φ hφ₂
        (hψ₂ f)).trans (heq_of_eq (hv f)))
  have e₃ := CombinatorialThreeManifold.dualDistrib_labelledInvariant_recolour b b' k φ ψ
  have e₄ := e₂.trans (e₃.trans e₁.symm)
  have hχ : (fun f => faceDuality N₂ o₂' k (fun e => Y (M.target.edge e).1) b₂' f (χ' f)) = χ :=
    funext fun f => LinearEquiv.apply_symm_apply _ _
  rw [hχ] at e₄
  refine e₄.trans ?_
  have := Fintype.ofFinite F₂
  refine LinearMap.congr_fun (g := PiTensorProduct.dualDistrib (⨂ₜ[k] f, χ f) ∘ₗ
    PiTensorProduct.map fun f => (StringNet.recolour k N₂ φ₂ b₂ b₂' f).toLinearMap)
    (PiTensorProduct.ext (MultilinearMap.ext fun z => ?_)) _
  refine (PiTensorProduct.dualDistrib_apply _ _).trans (Eq.trans ?_
    ((congrArg _ (PiTensorProduct.map_tprod _ z)).trans
      (PiTensorProduct.dualDistrib_apply _ _)).symm)
  refine Finset.prod_congr rfl fun f _ => ?_
  rw [← congrFun hχ f, ← hv f]
  exact (faceDuality_recolour k N₂ φ₂ b₂ b₂' f (v f) (z f)).symm

end CombinatorialCobordism

end TuraevViro
