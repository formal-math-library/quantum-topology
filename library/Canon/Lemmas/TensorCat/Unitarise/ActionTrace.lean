/-
Weighted partial traces over the acting category of a module category.
-/
import Canon.Lemmas.Ocneanu.Averaging
import Canon.Lemmas.TensorCat.ModuleCategory

/-!
# The sliding lemma for an action

Let a monoidal category `C` act on a category `M`. An object `A` of `C` with a two-sided dual
`A'` gives every morphism `A ⊙ m ⟶ A ⊙ n` a partial trace `m ⟶ n`. For averaging data of `C`
(`TensorCat.Ocneanu.AveragingData`) and a bilinear action, the weighted sum of these partial
traces satisfies the sliding lemma
`avg (U ↦ t (U ⊗ X)) = X ⊴ avg t`.

## Main definitions

* `TensorCat.ActionTrace.ptrace`: the partial trace over the acting object.
* `TensorCat.Ocneanu.AveragingData.actionAvg`: the weighted sum of partial traces.

## Main results

* `TensorCat.Ocneanu.AveragingData.actionAvg_slide`: the sliding lemma.
* `TensorCat.Ocneanu.AveragingData.actionAvg_id_eq_zeta`: the average of the identities is
  the action of the natural endomorphism of the weights at the unit object.
-/

universe w v₁ v₂ u₁ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat

namespace ActionTrace

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [MonoidalLeftAction C M]

/-- The inverse left unitor acting on an object, in terms of the constraints of the action. -/
theorem leftUnitor_inv_actionHomLeft (c : C) (m : M) :
    (λ_ c).inv ⊵ₗ m = (λₗ (c ⊙ₗ m)).inv ≫ (αₗ (𝟙_ C) c m).inv := by
  have : IsIso ((λ_ c).hom ⊵ₗ m) := inferInstance
  rw [← IsIso.Iso.inv_hom, ← inv_actionHomLeft]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  simp

/-- The inverse right unitor acting on an object, in terms of the constraints of the action. -/
theorem rightUnitor_inv_actionHomLeft (c : C) (m : M) :
    (ρ_ c).inv ⊵ₗ m = c ⊴ₗ (λₗ m).inv ≫ (αₗ c (𝟙_ C) m).inv := by
  rw [← IsIso.Iso.inv_hom, ← inv_actionHomLeft]
  refine IsIso.inv_eq_of_hom_inv_id ?_
  simp [← actionHomRight_comp_assoc]

/-- The pentagon of an action, solved for the associator of the acting category. -/
@[reassoc]
theorem assocIso_inv_associator_hom (a b c : C) (m : M) :
    (αₗ (a ⊗ b) c m).inv ≫ (α_ a b c).hom ⊵ₗ m ≫ (αₗ a (b ⊗ c) m).hom =
      (αₗ a b (c ⊙ₗ m)).hom ≫ a ⊴ₗ (αₗ b c m).inv := by
  have h := associator_actionHom a b c m
  rw [← cancel_mono (a ⊴ₗ (αₗ b c m).hom)]
  simp only [Category.assoc, h, Iso.inv_hom_id_assoc, ← actionHomRight_comp, Iso.inv_hom_id,
    actionHomRight_id, Category.comp_id]

/-- The pentagon of an action, solved for the inverse associator of the acting category. -/
@[reassoc]
theorem assocIso_inv_associator_inv (a b c : C) (m : M) :
    (αₗ a (b ⊗ c) m).inv ≫ (α_ a b c).inv ⊵ₗ m ≫ (αₗ (a ⊗ b) c m).hom =
      a ⊴ₗ (αₗ b c m).hom ≫ (αₗ a b (c ⊙ₗ m)).inv := by
  rw [← cancel_mono (αₗ a b (c ⊙ₗ m)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ← associator_actionHom,
    inv_hom_actionHomLeft_assoc, Iso.inv_hom_id_assoc]

variable (A A' : C) [ExactPairing A A'] [ExactPairing A' A]

/-- The partial trace over `A` of a morphism `A ⊙ m ⟶ A ⊙ n`. -/
def ptrace {m n : M} (h : A ⊙ₗ m ⟶ A ⊙ₗ n) : m ⟶ n :=
  (λₗ m).inv ≫ η_ A' A ⊵ₗ m ≫ (αₗ A' A m).hom ≫ A' ⊴ₗ h ≫ (αₗ A' A n).inv ≫
    ε_ A A' ⊵ₗ n ≫ (λₗ n).hom

/-- The partial trace commutes with precomposition on the untraced object. -/
theorem ptrace_comp_left {l m n : M} (g : l ⟶ m) (h : A ⊙ₗ m ⟶ A ⊙ₗ n) :
    ptrace A A' (A ⊴ₗ g ≫ h) = g ≫ ptrace A A' h := by
  dsimp only [ptrace]
  have h1 : g ≫ (λₗ[C] m).inv = (λₗ l).inv ≫ (𝟙_ C) ⊴ₗ g := by
    simp [unit_actionHomRight]
  rw [reassoc_of% h1, ← Category.assoc ((𝟙_ C) ⊴ₗ g), action_exchange,
    Category.assoc, tensor_actionHomRight]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, actionHomRight_comp]

/-- The partial trace commutes with postcomposition on the untraced object. -/
theorem ptrace_comp_right {m n l : M} (h : A ⊙ₗ m ⟶ A ⊙ₗ n) (g : n ⟶ l) :
    ptrace A A' (h ≫ A ⊴ₗ g) = ptrace A A' h ≫ g := by
  dsimp only [ptrace]
  have h1 : A' ⊴ₗ A ⊴ₗ g ≫ (αₗ A' A l).inv = (αₗ A' A n).inv ≫ (A' ⊗ A) ⊴ₗ g := by
    rw [tensor_actionHomRight]; simp
  simp only [Category.assoc, actionHomRight_comp]
  rw [reassoc_of% h1, ← Category.assoc ((A' ⊗ A) ⊴ₗ g), action_exchange]
  simp only [Category.assoc, ← actionUnitIso_hom_naturality]

variable (B B' : C) [ExactPairing B B'] [ExactPairing B' B]

/-- The morphism `X ⊙ m ⟶ X ⊙ n` obtained from `u : B ⊙ m ⟶ B ⊙ n` and an endomorphism `e` of
`X ⊗ B'`, the strand `B` being closed through `B'`. -/
def slide {X : C} {m n : M} (e : X ⊗ B' ⟶ X ⊗ B') (u : B ⊙ₗ m ⟶ B ⊙ₗ n) : X ⊙ₗ m ⟶ X ⊙ₗ n :=
  X ⊴ₗ ((λₗ m).inv ≫ η_ B' B ⊵ₗ m ≫ (αₗ B' B m).hom ≫ B' ⊴ₗ u) ≫
    (αₗ X B' (B ⊙ₗ n)).inv ≫ e ⊵ₗ (B ⊙ₗ n) ≫ (αₗ X B' (B ⊙ₗ n)).hom ≫
    X ⊴ₗ ((αₗ B' B n).inv ≫ ε_ B B' ⊵ₗ n ≫ (λₗ n).hom)

/-- For the identity of `X ⊗ B'`, `slide` is the partial trace acted on by `X`. -/
theorem slide_id {X : C} {m n : M} (u : B ⊙ₗ m ⟶ B ⊙ₗ n) :
    slide B B' (𝟙 (X ⊗ B')) u = X ⊴ₗ ptrace B B' u := by
  simp [slide, ptrace, actionHomRight_comp]

/-- The partial trace over `A` of `u` conjugated by `p : A ⊗ X ⟶ B` and `f : B ⟶ A ⊗ X`, in
terms of the bent morphisms. -/
theorem ptrace_conj {X : C} {m n : M} (p : A ⊗ X ⟶ B) (u : B ⊙ₗ m ⟶ B ⊙ₗ n) (f : B ⟶ A ⊗ X) :
    ptrace A A' ((αₗ A X m).inv ≫ p ⊵ₗ m ≫ u ≫ f ⊵ₗ n ≫ (αₗ A X n).hom) =
      slide B B' (Ocneanu.bendProj A A' B B' X p ≫ Ocneanu.bendHom A A' B B' X f) u := by
  have hκ : tensorLeftHomEquiv X A' A B p =
      tensorRightHomEquiv X B' B A' (Ocneanu.bendProj A A' B B' X p) :=
    (Equiv.apply_symm_apply _ _).symm
  have hθ : (tensorLeftHomEquiv B A A' X).symm f =
      (tensorRightHomEquiv A' B B' X).symm (Ocneanu.bendHom A A' B B' X f) :=
    (Equiv.symm_apply_apply _ _).symm
  generalize Ocneanu.bendProj A A' B B' X p = κ at hκ ⊢
  generalize Ocneanu.bendHom A A' B B' X f = θ at hθ ⊢
  calc
    _ = tensorLeftHomEquiv X A' A B p ⊵ₗ m ≫ (αₗ A' B m).hom ≫ A' ⊴ₗ u ≫ (αₗ A' B n).inv ≫
          (tensorLeftHomEquiv B A A' X).symm f ⊵ₗ n := by
      dsimp only [ptrace, tensorLeftHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      simp only [comp_actionHomLeft, leftUnitor_inv_actionHomLeft, whiskerLeft_actionHomLeft,
        whiskerRight_actionHomLeft, leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
        actionHomRight_comp, assocIso_inv_associator_hom_assoc,
        assocIso_inv_associator_inv_assoc]
    _ = (X ⊴ₗ (λₗ m).inv ≫ X ⊴ₗ η_ B' B ⊵ₗ m ≫ X ⊴ₗ (αₗ B' B m).hom ≫
            (αₗ X B' (B ⊙ₗ m)).inv ≫ κ ⊵ₗ (B ⊙ₗ m)) ≫ A' ⊴ₗ u ≫
          θ ⊵ₗ (B ⊙ₗ n) ≫ (αₗ X B' (B ⊙ₗ n)).hom ≫ X ⊴ₗ (αₗ B' B n).inv ≫
            X ⊴ₗ ε_ B B' ⊵ₗ n ≫ X ⊴ₗ (λₗ n).hom := by
      rw [hκ, hθ]
      dsimp only [tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      simp only [comp_actionHomLeft, rightUnitor_inv_actionHomLeft, whiskerLeft_actionHomLeft,
        whiskerRight_actionHomLeft, rightUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
        assocIso_inv_associator_hom_assoc, assocIso_inv_associator_inv_assoc]
    _ = _ := by
      dsimp only [slide]
      simp only [Category.assoc, comp_actionHomLeft, actionHomRight_comp]
      rw [← Category.assoc (κ ⊵ₗ (B ⊙ₗ m)), ← action_exchange, tensor_actionHomRight]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]

variable {k : Type w} [Field k] [Preadditive C] [Linear k C] [Preadditive M] [Linear k M]
  [ActionLinear k C M]

include k in
/-- The partial trace is additive. -/
theorem ptrace_add {m n : M} (g h : A ⊙ₗ m ⟶ A ⊙ₗ n) :
    ptrace A A' (g + h) = ptrace A A' g + ptrace A A' h := by
  simp [ptrace, ActionLinear.actionHomRight_add (k := k)]

include k in
/-- The partial trace commutes with finite sums. -/
theorem ptrace_sum {m n : M} {J : Type*} (s : Finset J) (h : J → (A ⊙ₗ m ⟶ A ⊙ₗ n)) :
    ptrace A A' (∑ j ∈ s, h j) = ∑ j ∈ s, ptrace A A' (h j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ptrace, ActionLinear.actionHomRight_zero k]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ptrace_add A A' (k := k), ih]

include k in
/-- A bilinear action commutes with finite sums of morphisms of the acting category. -/
theorem sum_actionHomLeft {J : Type*} (s : Finset J) {c c' : C} (f : J → (c ⟶ c')) (m : M) :
    (∑ j ∈ s, f j) ⊵ₗ m = ∑ j ∈ s, f j ⊵ₗ m := by
  have : (actionRight C m).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g m⟩
  exact (actionRight C m).map_sum f s

include k in
/-- A bilinear action commutes with finite sums of morphisms of the module category. -/
theorem actionHomRight_sum {J : Type*} (s : Finset J) (c : C) {m n : M} (f : J → (m ⟶ n)) :
    c ⊴ₗ (∑ j ∈ s, f j) = ∑ j ∈ s, c ⊴ₗ f j := by
  have : (actionLeft M c).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.actionHomRight_add (k := k) c f g⟩
  exact (actionLeft M c).map_sum f s

/-- `slide` is linear in the endomorphism. -/
theorem slide_smul {X : C} {m n : M} (a : k) (e : X ⊗ B' ⟶ X ⊗ B') (u : B ⊙ₗ m ⟶ B ⊙ₗ n) :
    slide B B' (a • e) u = a • slide B B' e u := by
  simp only [slide, ActionLinear.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul]

include k in
/-- `slide` commutes with finite sums in the endomorphism. -/
theorem slide_sum {X : C} {m n : M} {J : Type*} (s : Finset J) (e : J → (X ⊗ B' ⟶ X ⊗ B'))
    (u : B ⊙ₗ m ⟶ B ⊙ₗ n) :
    slide B B' (∑ j ∈ s, e j) u = ∑ j ∈ s, slide B B' (e j) u := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [slide, ActionLinear.zero_actionHomLeft k]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    simp only [slide, ActionLinear.add_actionHomLeft (k := k), Preadditive.add_comp,
      Preadditive.comp_add]

end ActionTrace

namespace Ocneanu.AveragingData

attribute [local instance] AveragingData.fintype AveragingData.pairing AveragingData.pairing'

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction C M] (d : AveragingData k C)

/-- The weighted partial trace over the acting object: for a family `t U : U ⊙ m ⟶ U ⊙ n` the
morphism `∑ i, w i • ptrace_{S i} (t (S i)) : m ⟶ n`. -/
noncomputable def actionAvg {m n : M} (t : ∀ U : C, U ⊙ₗ m ⟶ U ⊙ₗ n) : m ⟶ n :=
  ∑ i, d.w i • ActionTrace.ptrace (d.S i) (d.S' i) (t (d.S i))

/-- The weighted partial trace commutes with precomposition. -/
theorem actionAvg_comp_left {l m n : M} (g : l ⟶ m) (t : ∀ U : C, U ⊙ₗ m ⟶ U ⊙ₗ n) :
    d.actionAvg (fun U => U ⊴ₗ g ≫ t U) = g ≫ d.actionAvg t := by
  simp only [actionAvg, ActionTrace.ptrace_comp_left, Preadditive.comp_sum, Linear.comp_smul]

/-- The weighted partial trace commutes with postcomposition. -/
theorem actionAvg_comp_right {m n l : M} (t : ∀ U : C, U ⊙ₗ m ⟶ U ⊙ₗ n) (g : n ⟶ l) :
    d.actionAvg (fun U => t U ≫ U ⊴ₗ g) = d.actionAvg t ≫ g := by
  simp only [actionAvg, ActionTrace.ptrace_comp_right, Preadditive.sum_comp, Linear.smul_comp]

variable [ActionLinear k C M]

/-- The weighted partial trace is additive. -/
theorem actionAvg_add {m n : M} (s t : ∀ U : C, U ⊙ₗ m ⟶ U ⊙ₗ n) :
    d.actionAvg (fun U => s U + t U) = d.actionAvg s + d.actionAvg t := by
  rw [actionAvg, actionAvg, actionAvg, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ActionTrace.ptrace_add (d.S i) (d.S' i) (k := k), smul_add]

variable [MonoidalPreadditive C] [MonoidalLinear k C]

/-- **Sliding lemma for an action.** For a family `t U : U ⊙ m ⟶ U ⊙ n` natural in `U`, the
weighted partial trace of the `t (U ⊗ X)` is `X` acting on the weighted partial trace of
`t`. -/
theorem actionAvg_slide (X : C) {m n : M} (t : ∀ U : C, U ⊙ₗ m ⟶ U ⊙ₗ n)
    (ht : ∀ {U U' : C} (g : U ⟶ U'), g ⊵ₗ m ≫ t U' = t U ≫ g ⊵ₗ n) :
    d.actionAvg (fun U => (αₗ U X m).inv ≫ t (U ⊗ X) ≫ (αₗ U X n).hom) =
      X ⊴ₗ d.actionAvg t := by
  have D : ∀ i, SquaredNorm.Decomp d.S (d.S i ⊗ X) := fun i => (d.decomp _).some
  have D' : ∀ j, SquaredNorm.Decomp d.S' (X ⊗ d.S' j) := fun j => (d.decomp' _).some
  have h1 : ∀ i, t (d.S i ⊗ X) =
      ∑ j, ∑ a, (D i).π j a ⊵ₗ m ≫ t (d.S j) ≫ (D i).ι j a ⊵ₗ n := by
    intro i
    calc
      t (d.S i ⊗ X) = (∑ j, ∑ a, (D i).π j a ≫ (D i).ι j a) ⊵ₗ m ≫ t (d.S i ⊗ X) := by
        rw [(D i).total, id_actionHomLeft, Category.id_comp]
      _ = ∑ j, ∑ a, (D i).π j a ⊵ₗ m ≫ (D i).ι j a ⊵ₗ m ≫ t (d.S i ⊗ X) := by
        simp only [ActionTrace.sum_actionHomLeft (k := k), Preadditive.sum_comp,
          comp_actionHomLeft, Category.assoc]
      _ = _ := by simp only [ht]
  have h2 : ∀ i, ActionTrace.ptrace (d.S i) (d.S' i)
        ((αₗ (d.S i) X m).inv ≫ t (d.S i ⊗ X) ≫ (αₗ (d.S i) X n).hom) =
      ∑ j, ∑ a, ActionTrace.slide (d.S j) (d.S' j)
        (bendProj (d.S i) (d.S' i) (d.S j) (d.S' j) X ((D i).π j a) ≫
          bendHom (d.S i) (d.S' i) (d.S j) (d.S' j) X ((D i).ι j a)) (t (d.S j)) := by
    intro i
    rw [h1 i]
    simp only [Preadditive.comp_sum, Preadditive.sum_comp,
      ActionTrace.ptrace_sum (d.S i) (d.S' i) (k := k)]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ => ?_
    rw [← ActionTrace.ptrace_conj]
    simp only [Category.assoc]
  calc
    _ = ∑ j, ActionTrace.slide (d.S j) (d.S' j)
          (∑ i, ∑ a, d.w i • (bendProj (d.S i) (d.S' i) (d.S j) (d.S' j) X ((D i).π j a) ≫
            bendHom (d.S i) (d.S' i) (d.S j) (d.S' j) X ((D i).ι j a))) (t (d.S j)) := by
      simp only [actionAvg, h2, Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ActionTrace.slide_sum (d.S j) (d.S' j) (k := k), ActionTrace.slide_smul]
    _ = ∑ j, d.w j • X ⊴ₗ ActionTrace.ptrace (d.S j) (d.S' j) (t (d.S j)) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sum_smul_bendProj_comp_bendHom d.S d.S' d.frame d.frame' d.w d.link D j (D' j),
        ActionTrace.slide_smul, ActionTrace.slide_id]
    _ = _ := by
      simp only [actionAvg, ActionTrace.actionHomRight_sum (k := k),
        ActionLinear.actionHomRight_smul]

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The average of the identities is the action of `zeta` at the unit object. -/
theorem actionAvg_id_eq_zeta (m : M) :
    d.actionAvg (fun U => 𝟙 (U ⊙ₗ m)) = (λₗ m).inv ≫ d.zeta (𝟙_ C) ⊵ₗ m ≫ (λₗ m).hom := by
  simp only [zeta, actionAvg, ActionTrace.sum_actionHomLeft (k := k),
    Preadditive.comp_sum, Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ActionLinear.smul_actionHomLeft, Linear.smul_comp, Linear.comp_smul]
  congr 1
  simp [ActionTrace.ptrace, Pivotal.leftTrace, unitors_equal, unitors_inv_equal]

end Ocneanu.AveragingData

end TensorCat
