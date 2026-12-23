import Canon.Lemmas.ShortProofs.TuraevViro.GeneratorValues.SphereChoices
import Canon.Lemmas.StringNet.ClosedIndependent
import Canon.Lemmas.StringNet.LabelNatural
import Canon.Lemmas.StringNet.SphereLoop

/-!
# The evaluation on the sphere and the orientation of the edges

A coloured graph dual to a cell decomposition is written with an orientation of the edges. Written
with another orientation it has the same evaluation on the sphere.

## Main results

* `StringNet.graphEvaluation_reverseLeg`: another orientation of the edges.
-/

universe w v u t

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous TensorCat
open ShortProofs.TuraevViroExtended (reverseUnitIso signedUnitIso_comp_reverseLeg)

section Empty

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C] [RigidCategory C]
  [PivotalCategoryB C]
  {D V E F : Type t} [Finite D] {M : CombinatorialMapB D V E F} (o o' : Orientation M)

/-- The empty graph read for another orientation of the edges. -/
theorem reorient_emptyNet (base : F → D) :
    reorient k M o o' base (emptyNet k (C := C) M o base) = emptyNet k M o' base := by
  have key : ∀ {A₁ A₂ B₁ B₂ : C} (a : 𝟙_ C ⟶ A₁) (b : 𝟙_ C ⟶ A₂) (c : A₁ ⟶ B₁) (d : A₂ ⟶ B₂),
      ((λ_ (𝟙_ C)).inv ≫ (a ⊗ₘ b)) ≫ (c ⊗ₘ d) =
        (λ_ (𝟙_ C)).inv ≫ ((a ≫ c) ⊗ₘ (b ≫ d)) := by
    intro A₁ A₂ B₁ B₂ a b c d
    rw [Category.assoc, tensorHom_comp_tensorHom]
  have hword : ∀ l : List D,
      (unitWordIso (C := C) o.1 l).inv ≫
          listMap (fun d => (reverseLegIso M o o' (fun _ => 𝟙_ C) d).hom) l =
        (unitWordIso o'.1 l).inv ≫ listMap (fun d => signedMap (o'.1 d)
          (reverseUnitIso (C := C) (agree M o o' (M.edge d))).inv (reverseUnitIso _).hom) l := by
    intro l
    induction l with
    | nil => rfl
    | cons x l ih =>
      exact (key _ _ _ _).trans ((congrArg₂ (fun m n => (λ_ (𝟙_ C)).inv ≫ (m ⊗ₘ n))
        (signedUnitIso_comp_reverseLeg _ _ _ _) ih).trans (key _ _ _ _).symm)
  rw [emptyNet, reorient_mk, emptyNet, ← mk_wordMap M o' k base (X := fun _ => 𝟙_ C)
    (Y := reverseColour M o o' fun _ => 𝟙_ C) fun e => (reverseUnitIso (agree M o o' e)).symm]
  exact congrArg _ (funext fun f => hword _)

end Empty

section Evaluation

variable (k : Type w) [Field k] [IsAlgClosed k] [CharZero k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  {D V E F : Type} [Finite D] {M : CombinatorialMapB D V E F}

/-- **The evaluation of a graph on the sphere does not depend on the orientation of the edges.** -/
theorem graphEvaluation_reverseLeg (hM : M.HasGenus 0) (o o' : Orientation M)
    (base : {b : F → D // ∀ f, M.face (b f) = f}) (X : E → C)
    (ψ : ∀ f, 𝟙_ C ⟶ boundaryWord M o base.1 X f) :
    graphEvaluation k M hM o' base (reverseColour M o o' X)
        (fun f => ψ f ≫ listMap (fun d => (reverseLegIso M o o' X d).hom) (walk M (base.1 f))) =
      graphEvaluation k M hM o base X ψ := by
  obtain ⟨T, hT⟩ := exists_linearEquiv_reorient k (C := C) o o' base.1
  have h1 := (existsUnique_sphereFunctional k hM
    (isTrivialNet_emptyNet k (C := C) M o base.1)).unique
      (y₁ := sphereEvaluation k M hM o' base ∘ₗ T.toLinearMap)
      (y₂ := sphereEvaluation k M hM o base)
      ((congrArg (sphereEvaluation k M hM o' base) ((hT _).trans (congrArg _
        (reorient_emptyNet k o o' _)))).trans (graphEvaluation_empty k M hM o' base))
      (graphEvaluation_empty k M hM o base)
  have h := LinearMap.congr_fun h1 (toClosed k C M o base.1 (mk k M o _ X ψ))
  rw [LinearMap.comp_apply, LinearEquiv.coe_coe, hT, reorient_mk] at h
  exact h

end Evaluation

end StringNet
