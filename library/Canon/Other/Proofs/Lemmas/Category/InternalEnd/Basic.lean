import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Monoidal.Action.Basic

/-!
# Internal morphism objects out of an object of a module category

Let `g` be an object of a left `A`-module category `N` whose action functor `a ↦ a ⊙ₗ g` has a
right adjoint `U`. Then `U` is lax linear, and `U g` is an algebra acting on each `U n` from the
right. No duals are needed.

See more: Etingof, Gelaki, Nikshych, Ostrik, *Tensor categories*, Section 7.9.
-/

open CategoryTheory MonoidalCategory
open scoped MonoidalLeftAction

namespace Canon.InternalEnd

universe v₁ v₂ u₁ u₂

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]
  {N : Type u₂} [Category.{v₂} N] [MonoidalLeftAction A N] {g : N} {U : N ⥤ A}
  (adj : MonoidalLeftAction.actionRight A g ⊣ U)

/-- The evaluation `U n ⊙ₗ g ⟶ n`. -/
def ev (n : N) : U.obj n ⊙ₗ g ⟶ n :=
  adj.counit.app n

@[reassoc (attr := simp)]
lemma map_ev {n n' : N} (f : n ⟶ n') : U.map f ⊵ₗ g ≫ ev adj n' = ev adj n ≫ f :=
  adj.counit_naturality f

/-- The morphism `a ⟶ U n` corresponding to a morphism `a ⊙ₗ g ⟶ n`. -/
def transpose {a : A} {n : N} (f : a ⊙ₗ g ⟶ n) : a ⟶ U.obj n :=
  adj.homEquiv a n f

@[reassoc (attr := simp)]
lemma transpose_ev {a : A} {n : N} (f : a ⊙ₗ g ⟶ n) : transpose adj f ⊵ₗ g ≫ ev adj n = f :=
  (adj.homEquiv_counit a n (transpose adj f)).symm.trans ((adj.homEquiv a n).symm_apply_apply f)

include adj in
/-- Morphisms into `U n` agree if they agree after evaluation. -/
lemma ext {a : A} {n : N} {f f' : a ⟶ U.obj n}
    (h : f ⊵ₗ g ≫ ev adj n = f' ⊵ₗ g ≫ ev adj n) : f = f' :=
  (adj.homEquiv a n).symm.injective
    (((adj.homEquiv_counit a n f).trans h).trans (adj.homEquiv_counit a n f').symm)

/-- The lineator `c ⊗ U n ⟶ U (c ⊙ₗ n)`. -/
def tau (c : A) (n : N) : c ⊗ U.obj n ⟶ U.obj (c ⊙ₗ n) :=
  transpose adj ((αₗ c (U.obj n) g).hom ≫ c ⊴ₗ ev adj n)

@[reassoc (attr := simp)]
lemma tau_ev (c : A) (n : N) :
    tau adj c n ⊵ₗ g ≫ ev adj (c ⊙ₗ n) = (αₗ c (U.obj n) g).hom ≫ c ⊴ₗ ev adj n :=
  transpose_ev adj _

lemma tau_naturality_left {c c' : A} (f : c ⟶ c') (n : N) :
    f ▷ U.obj n ≫ tau adj c' n = tau adj c n ≫ U.map (f ⊵ₗ n) := by
  refine ext adj ?_
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, tau_ev, map_ev,
    tau_ev_assoc, MonoidalLeftAction.action_exchange]
  simp [MonoidalLeftAction.actionHomLeft_action]

lemma tau_naturality_right (c : A) {n n' : N} (f : n ⟶ n') :
    c ◁ U.map f ≫ tau adj c n' = tau adj c n ≫ U.map (c ⊴ₗ f) := by
  refine ext adj ?_
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, tau_ev, map_ev,
    tau_ev_assoc, MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp]

lemma tau_assoc (c c' : A) (n : N) :
    tau adj (c ⊗ c') n ≫ U.map (αₗ c c' n).hom =
      (α_ c c' (U.obj n)).hom ≫ c ◁ tau adj c' n ≫ tau adj c (c' ⊙ₗ n) := by
  refine ext adj ?_
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, tau_ev, map_ev,
    tau_ev_assoc, MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp]
  simp

lemma tau_unit (n : N) :
    tau adj (𝟙_ A) n ≫ U.map (λₗ n).hom = (λ_ (U.obj n)).hom := by
  refine ext adj ?_
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, map_ev, tau_ev_assoc,
    MonoidalLeftAction.leftUnitor_actionHom]
  simp

/-- The unit of the internal endomorphism algebra `U g`. -/
def one : 𝟙_ A ⟶ U.obj g :=
  transpose adj (λₗ g).hom

/-- The right action of `U g` on `U n`; at `n = g` it is the multiplication of `U g`. -/
def act (n : N) : U.obj n ⊗ U.obj g ⟶ U.obj n :=
  tau adj (U.obj n) g ≫ U.map (ev adj n)

@[reassoc (attr := simp)]
lemma act_ev (n : N) : act adj n ⊵ₗ g ≫ ev adj n =
    (αₗ (U.obj n) (U.obj g) g).hom ≫ U.obj n ⊴ₗ ev adj g ≫ ev adj n := by
  simp only [act, MonoidalLeftAction.comp_actionHomLeft, Category.assoc, map_ev,
    tau_ev_assoc]

@[reassoc (attr := simp)]
lemma one_ev : one adj ⊵ₗ g ≫ ev adj g = (λₗ g).hom :=
  transpose_ev adj _

lemma act_one (n : N) : U.obj n ◁ one adj ≫ act adj n = (ρ_ (U.obj n)).hom := by
  refine ext adj ?_
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, act_ev,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp_assoc, one_ev]
  simp

lemma one_act : one adj ▷ U.obj g ≫ act adj g = (λ_ (U.obj g)).hom := by
  refine ext adj ?_
  have h : (one adj ▷ U.obj g) ⊵ₗ g ≫ (αₗ (U.obj g) (U.obj g) g).hom =
      (αₗ (𝟙_ A) (U.obj g) g).hom ≫ one adj ⊵ₗ (U.obj g ⊙ₗ g) := by
    simp
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, act_ev]
  rw [reassoc_of% h, ← MonoidalLeftAction.action_exchange_assoc, one_ev]
  simp

/-- Acting by a composite is acting twice. -/
lemma act_mul (n : N) :
    (α_ (U.obj n) (U.obj g) (U.obj g)).hom ≫ U.obj n ◁ act adj g ≫ act adj n =
      act adj n ▷ U.obj g ≫ act adj n := by
  refine ext adj ?_
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, act_ev,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, MonoidalLeftAction.whiskerRight_actionHomLeft,
    Iso.inv_hom_id_assoc]
  rw [← MonoidalLeftAction.actionHomRight_comp_assoc, act_ev,
    ← MonoidalLeftAction.action_exchange_assoc, act_ev]
  simp

/-- The composition is natural. -/
@[reassoc]
lemma act_naturality {n n' : N} (f : n ⟶ n') :
    act adj n ≫ U.map f = U.map f ▷ U.obj g ≫ act adj n' := by
  simp only [act, Category.assoc, ← Functor.map_comp, ← map_ev]
  rw [Functor.map_comp, ← Category.assoc, ← Category.assoc, tau_naturality_left, Category.assoc]

lemma tau_act (c : A) (n : N) : tau adj c n ▷ U.obj g ≫ act adj (c ⊙ₗ n) =
    (α_ c (U.obj n) (U.obj g)).hom ≫ c ◁ act adj n ≫ tau adj c n := by
  refine ext adj ?_
  have h : (tau adj c n ▷ U.obj g) ⊵ₗ g ≫ (αₗ (U.obj (c ⊙ₗ n)) (U.obj g) g).hom =
      (αₗ (c ⊗ U.obj n) (U.obj g) g).hom ≫ tau adj c n ⊵ₗ (U.obj g ⊙ₗ g) := by
    simp
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, act_ev, tau_ev,
    MonoidalLeftAction.whiskerLeft_actionHomLeft, Iso.inv_hom_id_assoc,
    ← MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% h, ← MonoidalLeftAction.action_exchange_assoc, tau_ev]
  simp

end Canon.InternalEnd
