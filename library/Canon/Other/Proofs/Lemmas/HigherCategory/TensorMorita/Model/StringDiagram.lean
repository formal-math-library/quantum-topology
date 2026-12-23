import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.Diagram
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.LevelString
import Mathlib.CategoryTheory.Sigma.Basic

/-!
# The diagram of categories of strings of level diagrams

At `(⟨m⟩, [a], [b])` are the strings of length `b` of level-`m` diagrams on `[a]` that satisfy a
given condition, stable under restriction, such as being diagrams of the Morita 3-category. Finite
pointed sets act by preimages of subsets, so that the diagram is strictly functorial.

Original citation: Segal, Categories and cohomology theories.
See more: Douglas, Schommer-Pries, Snyder, Dualizable tensor categories, Section 2.2; Mandell, An
inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4; Lenz, G-global
homotopy theory and algebraic K-theory, arXiv:2012.12676 (after Segal, 1974).
-/

noncomputable section

open CategoryTheory Simplicial Opposite

namespace Canon

variable {k : Type} [Field k]

@[ext]
theorem ColourMap.ext {m m' : ℕ} {φ ψ : ColourMap m m'} (h : φ.toFun = ψ.toFun) : φ = ψ := by
  cases φ
  cases ψ
  cases h
  rfl

/-- The preimage of subsets along a map of finite pointed sets. -/
def SegalGamma.colour {γ γ' : SegalGamma} (f : γ ⟶ γ') : ColourMap γ'.card γ.card where
  toFun S i := (f.toFun i).elim false S
  map_sum {T U W} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j
  map_empty {S} h i := by
    cases e : f.toFun i with
    | none => simp [e]
    | some j => simpa [e] using h j

theorem SegalGamma.colour_comp {γ γ' γ'' : SegalGamma} (f : γ ⟶ γ') (g : γ' ⟶ γ'') :
    SegalGamma.colour (f ≫ g) = (SegalGamma.colour g).comp (SegalGamma.colour f) := by
  ext S i
  change ((f.toFun i).bind g.toFun).elim false S =
    (f.toFun i).elim false fun j ↦ (g.toFun j).elim false S
  cases f.toFun i <;> rfl

/-- A condition on level diagrams that restriction preserves. -/
structure LevelCondition (k : Type) [Field k] where
  /-- The condition. -/
  holds : ∀ {m : ℕ} {P : Type} [Preorder P], LevelData k m P → Prop
  /-- It is preserved by restriction. -/
  pullback : ∀ {m m' : ℕ} {P Q : Type} [Preorder P] [Preorder Q] {L : LevelData k m P}
    (φ : ColourMap m' m) (f : Q →o P), holds L → holds (L.pullback φ f)

variable {C : LevelCondition k} {m m' : ℕ} {P Q R R' : Type} [Preorder P] [Preorder Q]
  [Preorder R] [Preorder R']

variable (C m P) in
/-- The level diagrams satisfying a condition. -/
def LevelCondition.Obj : Type :=
  { L : LevelData k m P // C.holds L }

/-- Restriction of a level diagram satisfying a condition. -/
def LevelCondition.Obj.pullback (L : C.Obj m P) (φ : ColourMap m' m) (f : Q →o P) : C.Obj m' Q :=
  ⟨L.1.pullback φ f, C.pullback φ f L.2⟩

variable (C) in
/-- The strings over `R` with given vertices. -/
abbrev LevelCondition.StringsWith (V : R → C.Obj m P) : Type :=
  LevelString fun β ↦ (V β).1

variable (C m P R) in
/-- The strings over `R`, with any vertices. -/
abbrev LevelCondition.StringCat : Type :=
  Σ V : R → C.Obj m P, C.StringsWith V

namespace LevelCondition

/-- The inclusion of the strings with given vertices. -/
abbrev stringIncl (V : R → C.Obj m P) : C.StringsWith V ⥤ C.StringCat m P R :=
  CategoryTheory.Sigma.incl (C := fun W : R → C.Obj m P ↦ C.StringsWith W) V

/-- Functors out of strings are equal when they agree on those with given vertices. -/
theorem stringCat_functor_ext {E : Type} [Category.{0} E] {F G : C.StringCat m P R ⥤ E}
    (h : ∀ V, C.stringIncl V ⋙ F = C.stringIncl V ⋙ G) : F = G := by
  refine CategoryTheory.Functor.hext (fun ⟨V, x⟩ ↦ Functor.congr_obj (h V) x) ?_
  rintro ⟨V, x⟩ ⟨V', y⟩ ⟨η⟩
  exact congr_arg_heq (fun F : C.StringsWith V ⥤ E ↦ F.map η) (h V)

/-- Restriction of strings with given vertices, as strings with any vertices. -/
def restrictFibre (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (V : R → C.Obj m P) :
    C.StringsWith V ⥤ C.StringCat m' Q R' :=
  LevelString.pullbackFunctor φ f g ⋙ C.stringIncl fun β ↦ (V (g β)).pullback φ f

/-- Restriction of strings. -/
def restrictStrings (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) :
    C.StringCat m P R ⥤ C.StringCat m' Q R' :=
  CategoryTheory.Sigma.desc (restrictFibre φ f g)

theorem restrictStrings_id :
    restrictStrings (C := C) (ColourMap.id m) (OrderHom.id : P →o P) (OrderHom.id : R →o R) =
      𝟭 _ := by
  refine stringCat_functor_ext fun V ↦ ?_
  have h : C.stringIncl V ⋙ restrictStrings (ColourMap.id m) OrderHom.id OrderHom.id =
      restrictFibre (ColourMap.id m) OrderHom.id OrderHom.id V :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  rw [h]
  exact congrArg (fun G : C.StringsWith V ⥤ C.StringsWith V ↦ G ⋙ C.stringIncl V)
    (LevelString.pullbackFunctor_id (V := fun β ↦ (V β).1))

theorem restrictStrings_comp {m'' : ℕ} {Q' R'' : Type} [Preorder Q'] [Preorder R'']
    (φ : ColourMap m' m) (f : Q →o P) (g : R' →o R) (ψ : ColourMap m'' m') (f' : Q' →o Q)
    (g' : R'' →o R') :
    restrictStrings (C := C) (ψ.comp φ) (f.comp f') (g.comp g') =
      restrictStrings φ f g ⋙ restrictStrings ψ f' g' := by
  refine stringCat_functor_ext fun V ↦ ?_
  have h₁ : C.stringIncl V ⋙ restrictStrings (ψ.comp φ) (f.comp f') (g.comp g') =
      restrictFibre (ψ.comp φ) (f.comp f') (g.comp g') V :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  have h₂ : C.stringIncl V ⋙ restrictStrings φ f g ⋙ restrictStrings ψ f' g' =
      LevelString.pullbackFunctor φ f g ⋙
        restrictFibre ψ f' g' fun β ↦ (V (g β)).pullback φ f :=
    CategoryTheory.Functor.hext (fun _ ↦ rfl) fun _ _ _ ↦ HEq.rfl
  rw [h₁, h₂]
  exact congrArg (fun G : C.StringsWith V ⥤ C.StringsWith
      (fun β ↦ ((V (g (g' β))).pullback φ f).pullback ψ f') ↦
        G ⋙ C.stringIncl fun β ↦ ((V (g (g' β))).pullback φ f).pullback ψ f')
    (LevelString.pullbackFunctor_comp (V := fun β ↦ (V β).1) φ f g ψ f' g')

variable (C) in
/-- The diagram of categories of strings of level diagrams satisfying a condition. -/
def stringDiagram : TensorMoritaDiagram where
  obj X := Cat.of (C.StringCat X.1.card (Fin (X.2.1.unop.len + 1)) (Fin (X.2.2.unop.len + 1)))
  map u := (restrictStrings (SegalGamma.colour u.1) u.2.1.unop.toOrderHom
    u.2.2.unop.toOrderHom).toCatHom
  map_id X := by
    refine Cat.Hom.ext ?_
    exact restrictStrings_id
  map_comp u v := by
    refine Cat.Hom.ext ?_
    refine Eq.trans ?_ (restrictStrings_comp (SegalGamma.colour u.1) u.2.1.unop.toOrderHom
      u.2.2.unop.toOrderHom (SegalGamma.colour v.1) v.2.1.unop.toOrderHom v.2.2.unop.toOrderHom)
    exact congrArg (fun φ ↦ restrictStrings (C := C) φ
      (u.2.1.unop.toOrderHom.comp v.2.1.unop.toOrderHom)
      (u.2.2.unop.toOrderHom.comp v.2.2.unop.toOrderHom)) (SegalGamma.colour_comp u.1 v.1)

end LevelCondition

end Canon

end
