/-
Natural transformations of module functors out of Deligne tensor products: existence from
components at the objects `m ⊠ n`, and compatibility with the lineators detected on the
objects `(a₁ ⊠ a₂) ⊙ (m ⊠ n)`.
-/
import Canon.Lemmas.TensorCat.CentralUnitEnd
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.RightExactLinear
import Mathlib.CategoryTheory.Monoidal.Action.LinearFunctor

/-!
# Transformations out of a Deligne tensor product, and their lineators

* `TensorCat.IsDeligneTensorProduct.exists_natTrans_app`: morphisms between the values of two
  right exact linear functors out of a Deligne tensor product at the objects `m ⊠ n`, natural
  in `m` and `n`, are the components of a natural transformation.

Let a monoidal category `C`, presented as a Deligne tensor product of `A₁` and `A₂`, act on
`P` and on `P'`, right exactly and linearly in each variable, let `P` be presented as a
Deligne tensor product of `M` and `N`, and let `H`, `H' : P ⥤ P'` be right exact linear
functors with lineators for the two actions. A natural transformation `φ : H ⟶ H'` commutes
with the lineators at all objects as soon as it does at the objects `a₁ ⊠ a₂` of `C` and
`m ⊠ n` of `P`.

* `TensorCat.δₗ_comp_actionHomRight_eq_of_generators`: for left actions.
* `TensorCat.δᵣ_comp_actionHomLeft_eq_of_generators`: for right actions.
-/

namespace TensorCat

open CategoryTheory CategoryTheory.Limits MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A₁ : Type u} [Category.{v} A₁] [Preadditive A₁] [Linear k A₁]
variable {A₂ : Type u} [Category.{v} A₂] [Preadditive A₂] [Linear k A₂]
variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']

/-- Morphisms between the values of two right exact linear functors out of a Deligne tensor
product at the objects `m ⊠ n`, natural in `m` and `n`, are the components of a natural
transformation of the two functors. -/
theorem IsDeligneTensorProduct.exists_natTrans_app {T : M ⥤ N ⥤ P}
    (hT : IsDeligneTensorProduct k T)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›) {H H' : P ⥤ P'}
    (hH : IsRightExactLinear k H) (hH' : IsRightExactLinear k H')
    (θ : ∀ (m : M) (n : N), H.obj ((T.obj m).obj n) ⟶ H'.obj ((T.obj m).obj n))
    (hθ : ∀ {m m' : M} {n n' : N} (f : m ⟶ m') (g : n ⟶ n'),
      H.map ((T.map f).app n ≫ (T.obj m').map g) ≫ θ m' n' =
        θ m n ≫ H'.map ((T.map f).app n ≫ (T.obj m').map g)) :
    ∃ γ : H ⟶ H', ∀ (m : M) (n : N), γ.app ((T.obj m).obj n) = θ m n := by
  obtain ⟨ab, hab⟩ := hL
  subst hab
  have hE := hT.isEquivalence P'
  let X : (rightExactLinear k P P').FullSubcategory := ⟨H, hH⟩
  let X' : (rightExactLinear k P P').FullSubcategory := ⟨H', hH'⟩
  have hθ₁ : ∀ (m : M) {n n' : N} (g : n ⟶ n'),
      H.map ((T.obj m).map g) ≫ θ m n' = θ m n ≫ H'.map ((T.obj m).map g) := by
    intro m n n' g
    simpa using hθ (𝟙 m) g
  have hθ₂ : ∀ {m m' : M} (f : m ⟶ m') (n : N),
      H.map ((T.map f).app n) ≫ θ m' n = θ m n ≫ H'.map ((T.map f).app n) := by
    intro m m' f n
    simpa using hθ f (𝟙 n)
  let τ : (postcompBilinear k P' T hT.isRightExactBilinear).obj X ⟶
      (postcompBilinear k P' T hT.isRightExactBilinear).obj X' :=
    ObjectProperty.homMk
      { app := fun m => { app := fun n => θ m n, naturality := fun {n n'} g => hθ₁ m g }
        naturality := fun {m m'} f => NatTrans.ext (funext fun n => hθ₂ f n) }
  refine ⟨((postcompBilinear k P' T hT.isRightExactBilinear).preimage τ).hom, fun m n => ?_⟩
  have h := (postcompBilinear k P' T hT.isRightExactBilinear).map_preimage τ
  exact congrArg (fun t => (t.hom.app m).app n) h

section Left

variable [MonoidalLeftAction C P] [MonoidalLeftAction C P']

/-- A natural transformation between right exact linear functors with lineators for left
actions of `C` commutes with the lineators as soon as it does at the objects `a₁ ⊠ a₂` of `C`
and `m ⊠ n` of the source. -/
theorem δₗ_comp_actionHomRight_eq_of_generators {T : A₁ ⥤ A₂ ⥤ C}
    (hT : IsDeligneTensorProduct k T) {E : M ⥤ N ⥤ P} (hE : IsDeligneTensorProduct k E)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C P))
    (hP' : IsRightExactBilinear k (MonoidalLeftAction.curriedAction C P'))
    {H H' : P ⥤ P'} [H.LeftLinear C] [H'.LeftLinear C] (hH : IsRightExactLinear k H)
    (hH' : IsRightExactLinear k H') (φ : H ⟶ H')
    (h : ∀ (a₁ : A₁) (a₂ : A₂) (m : M) (n : N),
      δₗ H ((T.obj a₁).obj a₂) ((E.obj m).obj n) ≫
          ((T.obj a₁).obj a₂ ⊴ₗ φ.app ((E.obj m).obj n)) =
        φ.app ((T.obj a₁).obj a₂ ⊙ₗ (E.obj m).obj n) ≫
          δₗ H' ((T.obj a₁).obj a₂) ((E.obj m).obj n))
    (c : C) (p : P) :
    δₗ H c p ≫ (c ⊴ₗ φ.app p) = φ.app (c ⊙ₗ p) ≫ δₗ H' c p := by
  -- first all `p`, for `c = a₁ ⊠ a₂`
  have h₁ : ∀ (a₁ : A₁) (a₂ : A₂) (p : P),
      δₗ H ((T.obj a₁).obj a₂) p ≫ ((T.obj a₁).obj a₂ ⊴ₗ φ.app p) =
        φ.app ((T.obj a₁).obj a₂ ⊙ₗ p) ≫ δₗ H' ((T.obj a₁).obj a₂) p := by
    intro a₁ a₂ p
    let c := (T.obj a₁).obj a₂
    let L₁ : MonoidalLeftAction.actionLeft P c ⋙ H ⟶ H' ⋙ MonoidalLeftAction.actionLeft P' c :=
      { app := fun p => δₗ H c p ≫ (c ⊴ₗ φ.app p)
        naturality := fun p p' f => by
          change H.map (c ⊴ₗ f) ≫ δₗ H c p' ≫ (c ⊴ₗ φ.app p') =
            (δₗ H c p ≫ (c ⊴ₗ φ.app p)) ≫ (c ⊴ₗ H'.map f)
          rw [δₗ_naturality_right_assoc, Category.assoc,
            ← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
            φ.naturality] }
    let L₂ : MonoidalLeftAction.actionLeft P c ⋙ H ⟶ H' ⋙ MonoidalLeftAction.actionLeft P' c :=
      { app := fun p => φ.app (c ⊙ₗ p) ≫ δₗ H' c p
        naturality := fun p p' f => by
          change H.map (c ⊴ₗ f) ≫ φ.app (c ⊙ₗ p') ≫ δₗ H' c p' =
            (φ.app (c ⊙ₗ p) ≫ δₗ H' c p) ≫ (c ⊴ₗ H'.map f)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δₗ_naturality_right] }
    have h₂ : L₁ = L₂ := hE.natTrans_ext hL ((hP.1 c).comp hH) (hH'.comp (hP'.1 c))
      fun m n => h a₁ a₂ m n
    exact congrArg (fun t => t.app p) h₂
  -- then all `c`
  let K₁ : (MonoidalLeftAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalLeftAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => δₗ H c p ≫ (c ⊴ₗ φ.app p)
      naturality := fun c c' f => by
        change H.map (f ⊵ₗ p) ≫ δₗ H c' p ≫ (c' ⊴ₗ φ.app p) =
          (δₗ H c p ≫ (c ⊴ₗ φ.app p)) ≫ (f ⊵ₗ H'.obj p)
        rw [δₗ_naturality_left_assoc, Category.assoc, MonoidalLeftAction.action_exchange] }
  let K₂ : (MonoidalLeftAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalLeftAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => φ.app (c ⊙ₗ p) ≫ δₗ H' c p
      naturality := fun c c' f => by
        change H.map (f ⊵ₗ p) ≫ φ.app (c' ⊙ₗ p) ≫ δₗ H' c' p =
          (φ.app (c ⊙ₗ p) ≫ δₗ H' c p) ≫ (f ⊵ₗ H'.obj p)
        rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
          δₗ_naturality_left] }
  have h₃ : K₁ = K₂ := hT.natTrans_ext hL ((hP.2 p).comp hH) (hP'.2 (H'.obj p))
    fun a₁ a₂ => h₁ a₁ a₂ p
  exact congrArg (fun t => t.app c) h₃

end Left

section Right

variable [MonoidalRightAction C P] [MonoidalRightAction C P']

/-- A natural transformation between right exact linear functors with lineators for right
actions of `C` commutes with the lineators as soon as it does at the objects `a₁ ⊠ a₂` of `C`
and `m ⊠ n` of the source. -/
theorem δᵣ_comp_actionHomLeft_eq_of_generators {T : A₁ ⥤ A₂ ⥤ C}
    (hT : IsDeligneTensorProduct k T) {E : M ⥤ N ⥤ P} (hE : IsDeligneTensorProduct k E)
    (hL : ∃ a : Abelian P', a.toPreadditive = ‹Preadditive P'›)
    (hP : IsRightExactBilinear k (MonoidalRightAction.curriedAction C P))
    (hP' : IsRightExactBilinear k (MonoidalRightAction.curriedAction C P'))
    {H H' : P ⥤ P'} [H.RightLinear C] [H'.RightLinear C] (hH : IsRightExactLinear k H)
    (hH' : IsRightExactLinear k H') (φ : H ⟶ H')
    (h : ∀ (m : M) (n : N) (b₁ : A₁) (b₂ : A₂),
      δᵣ H ((E.obj m).obj n) ((T.obj b₁).obj b₂) ≫
          (φ.app ((E.obj m).obj n) ⊵ᵣ (T.obj b₁).obj b₂) =
        φ.app ((E.obj m).obj n ⊙ᵣ (T.obj b₁).obj b₂) ≫
          δᵣ H' ((E.obj m).obj n) ((T.obj b₁).obj b₂))
    (p : P) (c : C) :
    δᵣ H p c ≫ (φ.app p ⊵ᵣ c) = φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c := by
  have h₁ : ∀ (b₁ : A₁) (b₂ : A₂) (p : P),
      δᵣ H p ((T.obj b₁).obj b₂) ≫ (φ.app p ⊵ᵣ (T.obj b₁).obj b₂) =
        φ.app (p ⊙ᵣ (T.obj b₁).obj b₂) ≫ δᵣ H' p ((T.obj b₁).obj b₂) := by
    intro b₁ b₂ p
    let c := (T.obj b₁).obj b₂
    let L₁ : MonoidalRightAction.actionRight P c ⋙ H ⟶
        H' ⋙ MonoidalRightAction.actionRight P' c :=
      { app := fun p => δᵣ H p c ≫ (φ.app p ⊵ᵣ c)
        naturality := fun p p' f => by
          change H.map (f ⊵ᵣ c) ≫ δᵣ H p' c ≫ (φ.app p' ⊵ᵣ c) =
            (δᵣ H p c ≫ (φ.app p ⊵ᵣ c)) ≫ (H'.map f ⊵ᵣ c)
          rw [δᵣ_naturality_left_assoc, Category.assoc,
            ← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
            φ.naturality] }
    let L₂ : MonoidalRightAction.actionRight P c ⋙ H ⟶
        H' ⋙ MonoidalRightAction.actionRight P' c :=
      { app := fun p => φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c
        naturality := fun p p' f => by
          change H.map (f ⊵ᵣ c) ≫ φ.app (p' ⊙ᵣ c) ≫ δᵣ H' p' c =
            (φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c) ≫ (H'.map f ⊵ᵣ c)
          rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
            δᵣ_naturality_left] }
    have h₂ : L₁ = L₂ := hE.natTrans_ext hL ((hP.1 c).comp hH) (hH'.comp (hP'.1 c))
      fun m n => h m n b₁ b₂
    exact congrArg (fun t => t.app p) h₂
  let K₁ : (MonoidalRightAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalRightAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => δᵣ H p c ≫ (φ.app p ⊵ᵣ c)
      naturality := fun c c' f => by
        change H.map (p ⊴ᵣ f) ≫ δᵣ H p c' ≫ (φ.app p ⊵ᵣ c') =
          (δᵣ H p c ≫ (φ.app p ⊵ᵣ c)) ≫ (H'.obj p ⊴ᵣ f)
        rw [δᵣ_naturality_right_assoc, Category.assoc, ← MonoidalRightAction.action_exchange] }
  let K₂ : (MonoidalRightAction.curriedAction C P).flip.obj p ⋙ H ⟶
      (MonoidalRightAction.curriedAction C P').flip.obj (H'.obj p) :=
    { app := fun c => φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c
      naturality := fun c c' f => by
        change H.map (p ⊴ᵣ f) ≫ φ.app (p ⊙ᵣ c') ≫ δᵣ H' p c' =
          (φ.app (p ⊙ᵣ c) ≫ δᵣ H' p c) ≫ (H'.obj p ⊴ᵣ f)
        rw [← Category.assoc, φ.naturality, Category.assoc, Category.assoc,
          δᵣ_naturality_right] }
  have h₃ : K₁ = K₂ := hT.natTrans_ext hL ((hP.2 p).comp hH) (hP'.2 (H'.obj p))
    fun b₁ b₂ => h₁ b₁ b₂ p
  exact congrArg (fun t => t.app c) h₃

end Right

end TensorCat
