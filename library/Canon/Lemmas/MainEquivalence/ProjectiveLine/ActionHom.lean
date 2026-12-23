import Canon.Lemmas.CategoryTheory.Triangulated.LinearTruncations
import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Maps between objects on which algebras act

Let an algebra `D` act on the right on an object `X` of a linear category, and an algebra `A` on an
object `G`. Then the maps from `X` to `G` are a module over `A ⊗ D`.

## Main definitions

* `CategoryTheory.ActionHom`: the maps, as a module.
* `CategoryTheory.ActionHom.linearMap`: linear maps between such modules.
* `CategoryTheory.ActionHom.smulEnd`: the operators that commute with an algebra on the source.
-/

noncomputable section

open scoped TensorProduct

namespace CategoryTheory

/-- A functor on an object on which an algebra acts on the right. -/
def Functor.mapRight {k D C C' : Type*} [Field k] [Ring D] [Algebra k D] [Category* C]
    [Preadditive C] [CategoryTheory.Linear k C] [Category* C'] [Preadditive C']
    [CategoryTheory.Linear k C'] (F : C ⥤ C') [F.Additive] [F.Linear k] {X : C}
    (σ : D →ₐ[k] (End X)ᵐᵒᵖ) : D →ₐ[k] (End (F.obj X))ᵐᵒᵖ :=
  (AlgHom.op (F.mapEndAlgHom X)).comp σ

variable {k A D C C' : Type*} [CommRing k] [Ring A] [Algebra k A] [Ring D] [Algebra k D]
  [Category* C] [Preadditive C] [Linear k C] [Category* C'] [Preadditive C'] [Linear k C']
  {X G : C} {X' G' : C'}

/-- **Maps between objects on which algebras act**, `D` on the right on the source and `A` on the
target. -/
def ActionHom (_ : D →ₐ[k] (End X)ᵐᵒᵖ) (_ : A →ₐ[k] End G) : Type _ := X ⟶ G

namespace ActionHom

variable (ρ : D →ₐ[k] (End X)ᵐᵒᵖ) (α : A →ₐ[k] End G)

instance : AddCommGroup (ActionHom ρ α) := inferInstanceAs (AddCommGroup (X ⟶ G))

/-- The actions on maps. -/
def action : A ⊗[k] D →ₐ[k] Module.End k (X ⟶ G) :=
  Algebra.TensorProduct.lift
    { toFun a := Linear.rightComp k X (α a)
      map_one' := by ext; simp
      map_mul' a b := by ext; simp
      map_zero' := by ext; simp
      map_add' a b := by
        ext x
        rw [map_add]
        exact Preadditive.comp_add _ _ _ x _ _
      commutes' c := by
        ext x
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact (Linear.comp_smul _ _ _ x c _).trans (congrArg (c • ·) (Category.comp_id x)) }
    { toFun P := Linear.leftComp k G (ρ P).unop
      map_one' := by ext; simp
      map_mul' P Q := by ext; simp
      map_zero' := by ext; simp
      map_add' P Q := by
        ext x
        rw [map_add]
        exact Preadditive.add_comp _ _ _ _ _ x
      commutes' c := by
        ext x
        rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one]
        exact (Linear.smul_comp _ _ _ c _ x).trans (congrArg (c • ·) (Category.id_comp x)) }
    fun a P => by ext; simp

theorem action_tmul (a : A) (P : D) (x : X ⟶ G) :
    action ρ α (a ⊗ₜ P) x = (ρ P).unop ≫ x ≫ α a :=
  (LinearMap.congr_fun (Algebra.TensorProduct.lift_tmul _ _ _ a P) x).trans (Category.assoc _ _ _)

theorem action_one_tmul (P : D) (x : X ⟶ G) : action ρ α (1 ⊗ₜ P) x = (ρ P).unop ≫ x := by
  rw [action_tmul, map_one]
  exact congrArg ((ρ P).unop ≫ ·) (Category.comp_id x)

instance : Module (A ⊗[k] D) (ActionHom ρ α) := Module.compHom (X ⟶ G) (action ρ α).toRingHom

theorem smul_def (r : A ⊗[k] D) (x : ActionHom ρ α) : r • x = action ρ α r x := rfl

variable {ρ α} {ρ' : D →ₐ[k] (End X')ᵐᵒᵖ} {α' : A →ₐ[k] End G'}

theorem map_action {f : (X ⟶ G) →+ (X' ⟶ G')} (hA : ∀ a x, f (x ≫ α a) = f x ≫ α' a)
    (hD : ∀ P x, f ((ρ P).unop ≫ x) = (ρ' P).unop ≫ f x) (r : A ⊗[k] D) (x : X ⟶ G) :
    f (action ρ α r x) = action ρ' α' r (f x) := by
  induction r with
  | zero => simp
  | add r s hr hs =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, hr, hs]
  | tmul a P => rw [action_tmul, action_tmul, hD, hA]

/-- **Linear maps between such modules**: additive maps that are compatible with the actions. -/
def linearMap (f : (X ⟶ G) →+ (X' ⟶ G')) (hA : ∀ a x, f (x ≫ α a) = f x ≫ α' a)
    (hD : ∀ P x, f ((ρ P).unop ≫ x) = (ρ' P).unop ≫ f x) :
    ActionHom ρ α →ₗ[A ⊗[k] D] ActionHom ρ' α' where
  toFun := f
  map_add' := f.map_add
  map_smul' r x := map_action hA hD r x

/-- Maps preceded by one that commutes with the action. -/
def comp {Y : C} {σ : D →ₐ[k] (End Y)ᵐᵒᵖ} (u : Y ⟶ X)
    (hu : ∀ P, u ≫ (ρ P).unop = (σ P).unop ≫ u) : ActionHom ρ α →ₗ[A ⊗[k] D] ActionHom σ α :=
  linearMap (Preadditive.leftComp G u) (fun _ _ => (Category.assoc _ _ _).symm) fun P x =>
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ x) (hu P)).trans (Category.assoc _ _ _))

section

variable {E : Type*} [Ring E] [Algebra k E] {φ : D →ₐ[k] E} (ρ : E →ₐ[k] (End X)ᵐᵒᵖ) (α)

theorem unop_mul_comp (Q Q' : E) (x : X ⟶ G) :
    (ρ (Q * Q')).unop ≫ x = (ρ Q).unop ≫ (ρ Q').unop ≫ x := by
  rw [map_mul]
  exact Category.assoc _ _ _

/-- An operator that commutes with the action. -/
def smulEnd (Q : E) (hQ : ∀ P, φ P * Q = Q * φ P) :
    Module.End (A ⊗[k] D) (ActionHom (ρ.comp φ) α) :=
  comp (ρ Q).unop fun P => by
    have h := congrArg (fun Q' => (ρ Q').unop) (hQ P)
    rw [map_mul, map_mul] at h
    exact h.symm

theorem smulEnd_pow_apply (Q : E) (hQ : ∀ P, φ P * Q = Q * φ P) (n : ℕ) (x : X ⟶ G) :
    (smulEnd α ρ Q hQ ^ n) x = (ρ (Q ^ n)).unop ≫ x := by
  induction n with
  | zero =>
    rw [pow_zero, pow_zero, map_one]
    exact (Category.id_comp x).symm
  | succ n ih =>
    rw [pow_succ', pow_succ', unop_mul_comp, ← ih]
    rfl

theorem unop_comp_unop_comp {Q Q' : E} (h : Q * Q' = Q' * Q + 1) (x : X ⟶ G) :
    (ρ Q).unop ≫ (ρ Q').unop ≫ x = (ρ Q').unop ≫ (ρ Q).unop ≫ x + x := by
  rw [← unop_mul_comp, ← unop_mul_comp, h, map_add, map_one]
  exact (Preadditive.add_comp _ _ _ _ _ x).trans (congrArg (_ + ·) (Category.id_comp x))

/-- A larger algebra on the source. -/
@[reducible] def moduleOfComp : Module (A ⊗[k] E) (ActionHom (ρ.comp φ) α) :=
  inferInstanceAs (Module (A ⊗[k] E) (ActionHom ρ α))

variable (φ) in
theorem action_map (r : A ⊗[k] D) :
    action ρ α (Algebra.TensorProduct.map (AlgHom.id k A) φ r) = action (ρ.comp φ) α r := by
  have h : (action ρ α).comp (Algebra.TensorProduct.map (AlgHom.id k A) φ) =
      action (ρ.comp φ) α := Algebra.TensorProduct.ext' fun a P => LinearMap.ext fun x => by
    rw [AlgHom.comp_apply, Algebra.TensorProduct.map_tmul, action_tmul, action_tmul]
    rfl
  exact DFunLike.congr_fun h r

end

end ActionHom

end CategoryTheory
