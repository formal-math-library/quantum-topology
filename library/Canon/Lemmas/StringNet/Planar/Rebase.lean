/-
The evaluation of a graph on the sphere does not depend on the first sides of the faces.
-/
import Canon.Lemmas.StringNet.ClosedIndependent
import Canon.Lemmas.StringNet.LoopUnit
import Canon.Lemmas.StringNet.SphereCompose

/-!
# The evaluation on the sphere and the first sides of the faces

The colours of the vertices of a graph on the sphere are written with a first side of every face.
When they are turned to other first sides, the evaluation of the graph does not change.

## Main results

* `StringNet.graphEvaluation_turnWalk`: the evaluation with other first sides.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat PivotalCategoryB

section Unit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [PivotalCategoryB C]

/-- Two legs coloured by the unit object may change places. -/
theorem turnEquiv_unit : turnEquiv (𝟙_ C) (𝟙_ C) (λ_ (𝟙_ C)).inv = (λ_ (𝟙_ C)).inv := by
  have h : Pivotal.bendLeft (𝟙_ C) (unitDual C) (λ_ (𝟙_ C)).inv = (unitDualIso C).hom := by
    rw [Pivotal.bendLeft, ← unitDualIso_hom_whiskerRight_comp]
    monoidal
  rw [turnEquiv_apply]
  exact (congrArg (fun t => pivotalCoevaluation (𝟙_ C) ≫ t ▷ 𝟙_ C) h).trans
    (pivotalCoevaluation_unit.trans unitors_inv_equal.symm)

/-- Turning a vertex of the empty graph does not change it. -/
theorem turnList_unitWordIso {D : Type t} (s : D → Bool) {K K' : List D} (L₁ L₂ : List D)
    (e₁ : K = L₁ ++ L₂) (e₂ : K' = L₂ ++ L₁) :
    turnList (fun d => signed (s d) (𝟙_ C)) L₁ L₂ e₁ e₂ (unitWordIso s K).inv =
      (unitWordIso s K').inv := by
  subst e₁ e₂
  have h1 := unitWordIso_append (C := C) s L₁ L₂
  have h2 := unitWordIso_append (C := C) s L₂ L₁
  simp only [turnList, Equiv.trans_apply, Iso.homCongr_apply, Iso.refl_inv, Category.id_comp,
    Iso.trans_hom, castIso_refl, Iso.refl_hom, Iso.symm_hom, Iso.refl_symm, Category.comp_id]
  rw [h1, turnEquiv_comp_tensorHom, turnEquiv_unit, ← h2, Category.assoc, Iso.hom_inv_id,
    Category.comp_id]

end Unit

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C]
  [MonoidalLinear k C] [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}

/-- **The evaluation of a graph on the sphere does not depend on the first sides of the faces**,
when the colours of the vertices are turned along. -/
theorem graphEvaluation_turnWalk (hM : M.HasGenus 0) (o : Orientation M)
    (base base' : {b : F → D // ∀ f, M.face (b f) = f}) (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o base' X
        (fun f => turnWalk M (leg M o X) ((base.2 f).trans (base'.2 f).symm) (ψ f)) =
      graphEvaluation k M hM o base X ψ := by
  have h : ∀ f, M.face (base.1 f) = M.face (base'.1 f) := fun f =>
    (base.2 f).trans (base'.2 f).symm
  obtain ⟨T, hT⟩ := exists_linearEquiv_rebase k (C := C) o h
  have h1 : sphereEvaluation k M hM o base' ∘ₗ T.toLinearMap = sphereEvaluation k M hM o base := by
    refine (existsUnique_sphereFunctional k hM
      (isTrivialNet_emptyNet k (C := C) M o base.1)).unique ?_
        (graphEvaluation_empty k (C := C) M hM o base)
    rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, emptyNet, rebase_mk]
    refine Eq.trans (congrArg (fun ψ => sphereEvaluation k M hM o base' (toClosed k C M o base'.1
      (mk k M o base'.1 (fun _ => 𝟙_ C) ψ))) (funext fun f => ?_))
        (graphEvaluation_empty k (C := C) M hM o base')
    exact turnList_unitWordIso o.1 _ _ _ _
  have h2 := LinearMap.congr_fun h1 (toClosed k C M o base.1 (mk k M o base.1 X ψ))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, rebase_mk] at h2
  exact h2

end StringNet
