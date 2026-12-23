/-
Injective presheaves of modules are injective over every object.
-/
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.DirectSum.Module
import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Injective presheaves over an object

The restriction of an injective presheaf of modules to the objects over `X` is injective. A presheaf
over `X` extends to a presheaf on the whole category: its value at `E` is the direct sum of the
values at all maps `E ⟶ X`.

## Main results

* `EtaleCohomology.exists_comp_eq_of_injective`
-/

universe v u u'

open CategoryTheory Limits Opposite DirectSum

noncomputable section

namespace StatementNotions.EtaleCohomology

variable {C : Type u} [Category.{v} C] {R : Type u'} [Ring R] {X : C}

namespace OverSum

variable (A B : (Over X)ᵒᵖ ⥤ ModuleCat.{v} R) {E E' E'' : C}

/-- The direct sum of the values of a presheaf over `X` at all maps to `X`. -/
abbrev Obj (E : C) : Type v := ⨁ f : E ⟶ X, A.obj (op (Over.mk f))

open scoped Classical in
/-- The inclusion of the value at a map to `X`. -/
def of (f : E ⟶ X) : A.obj (op (Over.mk f)) →ₗ[R] Obj A E :=
  DirectSum.lof R _ (fun f : E ⟶ X => A.obj (op (Over.mk f))) f

section

variable {A} {M : Type*} [AddCommGroup M] [Module R M]

lemma hom_ext {φ ψ : Obj A E →ₗ[R] M} (h : ∀ f x, φ (of A f x) = ψ (of A f x)) : φ = ψ := by
  classical
  exact DirectSum.linearMap_ext R fun f => LinearMap.ext fun x => h f x

open scoped Classical in
/-- The linear map with given values at all maps to `X`. -/
def lift (φ : ∀ f : E ⟶ X, A.obj (op (Over.mk f)) →ₗ[R] M) : Obj A E →ₗ[R] M :=
  DirectSum.toModule R _ M φ

open scoped Classical in
lemma lift_of (φ : ∀ f : E ⟶ X, A.obj (op (Over.mk f)) →ₗ[R] M) (f : E ⟶ X) (x) :
    lift φ (of A f x) = φ f x :=
  DirectSum.toModule_lof (M := fun f : E ⟶ X => A.obj (op (Over.mk f))) R f x

end

lemma of_map (g : E' ⟶ E) {f : E ⟶ X} {f' : E' ⟶ X} (h : g ≫ f = f')
    (x : A.obj (op (Over.mk f))) :
    of A (g ≫ f) (A.map (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op x) =
      of A f' (A.map (Over.homMk g h : Over.mk f' ⟶ Over.mk f).op x) := by
  subst h
  rfl

/-- The restriction along a morphism. -/
def map (g : E' ⟶ E) : Obj A E →ₗ[R] Obj A E' :=
  lift fun f => (of A (g ≫ f)).comp (A.map (Over.homMk g : Over.mk (g ≫ f) ⟶ Over.mk f).op).hom

lemma map_of (g : E' ⟶ E) {f : E ⟶ X} {f' : E' ⟶ X} (h : g ≫ f = f')
    (x : A.obj (op (Over.mk f))) :
    map A g (of A f x) = of A f' (A.map (Over.homMk g h : Over.mk f' ⟶ Over.mk f).op x) :=
  (lift_of _ f x).trans (of_map A g h x)

/-- The presheaf of the direct sums. -/
def presheaf : Cᵒᵖ ⥤ ModuleCat.{v} R where
  obj E := .of R (Obj A E.unop)
  map g := ModuleCat.ofHom (map A g.unop)
  map_id E := by
    refine ModuleCat.hom_ext (hom_ext fun f x => (map_of A _ (Category.id_comp f) x).trans ?_)
    rw [show (Over.homMk (𝟙 E.unop) (Category.id_comp f) : Over.mk f ⟶ Over.mk f) = 𝟙 _ from rfl,
      op_id, A.map_id]
    rfl
  map_comp {E E' E''} g g' := by
    refine ModuleCat.hom_ext (hom_ext fun f x => ?_)
    refine (map_of A _ (f' := g'.unop ≫ g.unop ≫ f) (Category.assoc _ _ _) x).trans ?_
    refine Eq.trans ?_ (congrArg (map A g'.unop) (map_of A g.unop rfl x)).symm
    rw [map_of A g'.unop rfl, ← ConcreteCategory.comp_apply, ← A.map_comp, ← op_comp]
    rfl

variable {A B}

open scoped Classical in
lemma lmap_of (φ : ∀ f : E ⟶ X, A.obj (op (Over.mk f)) →ₗ[R] B.obj (op (Over.mk f))) (f : E ⟶ X)
    (x : A.obj (op (Over.mk f))) : DirectSum.lmap φ (of A f x) = of B f (φ f x) :=
  DirectSum.lmap_lof φ f x

/-- The direct sums of a map of presheaves over `X`. -/
def mapPresheaf (u : A ⟶ B) : presheaf A ⟶ presheaf B where
  app E := ModuleCat.ofHom (DirectSum.lmap fun f => (u.app (op (Over.mk f))).hom)
  naturality E E' g := by
    refine ModuleCat.hom_ext (hom_ext fun f x => ?_)
    change DirectSum.lmap _ (map A g.unop (of A f x)) = map B g.unop (DirectSum.lmap _ (of A f x))
    rw [map_of A g.unop rfl, lmap_of, lmap_of, map_of B g.unop rfl]
    exact congrArg _ (NatTrans.naturality_apply u _ x)

variable {I : Cᵒᵖ ⥤ ModuleCat.{v} R} (w : A ⟶ (Over.forget X).op ⋙ I)

/-- The map on the direct sum that a map over `X` gives. -/
def toObj (E : C) : Obj A E →ₗ[R] I.obj (op E) :=
  lift fun f => (w.app (op (Over.mk f))).hom

lemma toObj_of (f : E ⟶ X) (x : A.obj (op (Over.mk f))) :
    toObj w E (of A f x) = w.app (op (Over.mk f)) x :=
  lift_of _ f x

/-- The map from the direct sums to a presheaf that a map over `X` gives. -/
def toPresheaf : presheaf A ⟶ I where
  app E := ModuleCat.ofHom (toObj w E.unop)
  naturality E E' g := by
    refine ModuleCat.hom_ext (hom_ext fun f x => ?_)
    change toObj w E'.unop (map A g.unop (of A f x)) = I.map g (toObj w E.unop (of A f x))
    rw [map_of A g.unop rfl, toObj_of, toObj_of]
    exact NatTrans.naturality_apply w (Over.homMk g.unop : Over.mk (g.unop ≫ f) ⟶ Over.mk f).op x

open scoped Classical in
lemma toObj_eq_zero {y : Obj A E} (h : ∀ f, w.app (op (Over.mk f)) (y f) = 0) :
    toObj w E y = 0 := by
  rw [← DirectSum.sum_support_of y, map_sum]
  exact Finset.sum_eq_zero fun f _ => (toObj_of w f (y f)).trans (h f)

end OverSum

open OverSum in
/-- **Injective presheaves are injective over every object** `X`. -/
theorem exists_comp_eq_of_injective {A B : (Over X)ᵒᵖ ⥤ ModuleCat.{v} R}
    {I : Cᵒᵖ ⥤ ModuleCat.{v} R} [Injective I] (u : A ⟶ B) (w : A ⟶ (Over.forget X).op ⋙ I)
    (h : ∀ E (x : A.obj E), u.app E x = 0 → w.app E x = 0) :
    ∃ r : B ⟶ (Over.forget X).op ⋙ I, u ≫ r = w := by
  have hS := ShortComplex.exact_kernel (mapPresheaf u)
  have h0 : kernel.ι (mapPresheaf u) ≫ toPresheaf w = 0 := by
    ext E y
    have hy := ConcreteCategory.congr_hom
      (NatTrans.congr_app (kernel.condition (mapPresheaf u)) E) y
    exact toObj_eq_zero w fun f => h _ _ (congrArg (fun t : Obj B E.unop => t f) hy)
  let φ := hS.descToInjective (toPresheaf w) h0
  have hφ : mapPresheaf u ≫ φ = toPresheaf w := hS.comp_descToInjective _ h0
  refine ⟨{
    app Y := ModuleCat.ofHom ((φ.app (op Y.unop.left)).hom ∘ₗ of B Y.unop.hom)
    naturality Y Y' g := ?_ }, ?_⟩
  · ext x
    have h1 := NatTrans.naturality_apply φ g.unop.left.op (of B Y.unop.hom x)
    have h2 := map_of B g.unop.left (Over.w g.unop) x
    exact (congrArg (φ.app (op Y'.unop.left)) h2.symm).trans h1
  · ext Y x
    have h1 := ConcreteCategory.congr_hom (NatTrans.congr_app hφ (op Y.unop.left))
      (of A Y.unop.hom x)
    have h2 := lmap_of (fun f => (u.app (op (Over.mk f))).hom) Y.unop.hom x
    exact (congrArg (φ.app (op Y.unop.left)) h2.symm).trans (h1.trans (toObj_of w _ x))

/-- Two maps to a presheaf over `X` extend together to an injective presheaf. -/
theorem exists_comp_eq_and_comp_eq_of_injective {A A' B : (Over X)ᵒᵖ ⥤ ModuleCat.{v} R}
    {I : Cᵒᵖ ⥤ ModuleCat.{v} R} [Injective I] (u : A ⟶ B) (u' : A' ⟶ B)
    (w : A ⟶ (Over.forget X).op ⋙ I) (w' : A' ⟶ (Over.forget X).op ⋙ I)
    (h : ∀ E (x : A.obj E) (x' : A'.obj E), u.app E x + u'.app E x' = 0 →
      w.app E x + w'.app E x' = 0) :
    ∃ r : B ⟶ (Over.forget X).op ⋙ I, u ≫ r = w ∧ u' ≫ r = w' := by
  obtain ⟨r, hr⟩ := exists_comp_eq_of_injective (biprod.desc u u') (biprod.desc w w')
    fun E x hx => by
      have key {D : (Over X)ᵒᵖ ⥤ ModuleCat.{v} R} (a : A ⟶ D) (a' : A' ⟶ D) :
          (biprod.desc a a').app E x = a.app E ((biprod.fst : A ⊞ A' ⟶ A).app E x) +
            a'.app E ((biprod.snd : A ⊞ A' ⟶ A').app E x) := by
        rw [biprod.desc_eq]
        rfl
      rw [key] at hx ⊢
      exact h E _ _ hx
  exact ⟨r, by rw [← biprod.inl_desc w w', ← hr, biprod.inl_desc_assoc],
    by rw [← biprod.inr_desc w w', ← hr, biprod.inr_desc_assoc]⟩

end StatementNotions.EtaleCohomology
