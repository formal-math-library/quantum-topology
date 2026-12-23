/-
The relation of a pair of bimodule functors to an induced functor respects isomorphisms.
-/
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.TensorCat.BimoduleBalanced
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Induced functors of isomorphic pairs

* `TensorCat.IsInducedFunctor.congr`: a functor induced by `(F, G)` is induced by every pair of
  bimodule functors isomorphic to `(F, G)`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

variable {k : Type w} [Field k]
variable {A B C : Type u} [Category.{v} A] [MonoidalCategory A] [Category.{v} B]
  [MonoidalCategory B] [Category.{v} C] [MonoidalCategory C]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M]
  [MonoidalLeftAction A M] [MonoidalRightAction B M] [BimoduleCategory A B M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N]
  [MonoidalLeftAction B N] [MonoidalRightAction C N] [BimoduleCategory B C N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]
  [MonoidalLeftAction A P] [MonoidalRightAction C P] [BimoduleCategory A C P]
variable {M' : Type u} [Category.{v} M'] [Preadditive M'] [Linear k M']
  [MonoidalLeftAction A M'] [MonoidalRightAction B M'] [BimoduleCategory A B M']
variable {N' : Type u} [Category.{v} N'] [Preadditive N'] [Linear k N']
  [MonoidalLeftAction B N'] [MonoidalRightAction C N'] [BimoduleCategory B C N']
variable {P' : Type u} [Category.{v} P'] [Preadditive P'] [Linear k P']
  [MonoidalLeftAction A P'] [MonoidalRightAction C P'] [BimoduleCategory A C P']
variable {b : BalancedFunctor k B M N P}
  [∀ n : N, Functor.LeftLinear (b.functor.flip.obj n) A]
  [∀ m : M, Functor.RightLinear (b.functor.obj m) C]
  {b' : BalancedFunctor k B M' N' P'}
  [∀ n : N', Functor.LeftLinear (b'.functor.flip.obj n) A]
  [∀ m : M', Functor.RightLinear (b'.functor.obj m) C]

/-- The component at an object of an isomorphism of bimodule functors. -/
def BimoduleFunctor.isoApp {F G : BimoduleFunctor k A B M M'} (φ : F ≅ G) (m : M) :
    F.toFunctor.obj m ≅ G.toFunctor.obj m :=
  ⟨φ.hom.1.app m, φ.inv.1.app m, congrArg (fun t : F ⟶ F => t.1.app m) φ.hom_inv_id,
    congrArg (fun t : G ⟶ G => t.1.app m) φ.inv_hom_id⟩

/-- A functor induced by a pair is induced by every isomorphic pair. -/
theorem IsInducedFunctor.congr (hb' : b'.IsBimoduleBalanced A C)
    {F F₂ : BimoduleFunctor k A B M M'} {G G₂ : BimoduleFunctor k B C N N'}
    {H : BimoduleFunctor k A C P P'} (φ : F ≅ F₂) (ψ : G ≅ G₂)
    (h : IsInducedFunctor b b' F G H) : IsInducedFunctor b b' F₂ G₂ H := by
  obtain ⟨e, enat, eB, el, er⟩ := h
  let A₁ : ∀ (m : M) (y : N'), (b'.functor.obj (F.toFunctor.obj m)).obj y ⟶
      (b'.functor.obj (F₂.toFunctor.obj m)).obj y :=
    fun m y => (b'.functor.map (φ.hom.1.app m)).app y
  have φnat : ∀ {m m' : M} (f : m ⟶ m') (y : N'),
      (b'.functor.map (F.toFunctor.map f)).app y ≫ A₁ m' y =
        A₁ m y ≫ (b'.functor.map (F₂.toFunctor.map f)).app y := by
    intro m m' f y
    simp only [A₁, ← NatTrans.comp_app, ← Functor.map_comp, φ.hom.1.naturality f]
  refine ⟨fun m n => e m n ≪≫
    (b'.functor.mapIso (BimoduleFunctor.isoApp φ m)).app (G.toFunctor.obj n) ≪≫
      (b'.functor.obj (F₂.toFunctor.obj m)).mapIso (BimoduleFunctor.isoApp ψ n), ?_, ?_, ?_, ?_⟩
  · intro m m' n n' f g
    change H.toFunctor.map ((b.functor.map f).app n ≫ (b.functor.obj m').map g) ≫
        (e m' n').hom ≫ A₁ m' (G.toFunctor.obj n') ≫
          (b'.functor.obj (F₂.toFunctor.obj m')).map (ψ.hom.1.app n') =
      ((e m n).hom ≫ A₁ m (G.toFunctor.obj n) ≫
          (b'.functor.obj (F₂.toFunctor.obj m)).map (ψ.hom.1.app n)) ≫
        (b'.functor.map (F₂.toFunctor.map f)).app (G₂.toFunctor.obj n) ≫
          (b'.functor.obj (F₂.toFunctor.obj m')).map (G₂.toFunctor.map g)
    rw [reassoc_of% enat f g]
    simp only [A₁, Category.assoc, NatTrans.naturality_assoc]
    rw [← Functor.map_comp, ψ.hom.1.naturality g, Functor.map_comp]
    congr 1
    simp only [← NatTrans.comp_app_assoc, ← Functor.map_comp, φ.hom.1.naturality f]
  · intro m β n
    have hn : (b'.balancing (F.toFunctor.obj m) β (G.toFunctor.obj n)).hom ≫
          A₁ m (β ⊙ₗ G.toFunctor.obj n) ≫
            (b'.functor.obj (F₂.toFunctor.obj m)).map (β ⊴ₗ ψ.hom.1.app n) =
        (b'.functor.map (φ.hom.1.app m ⊵ᵣ β)).app (G.toFunctor.obj n) ≫
          (b'.functor.obj (F₂.toFunctor.obj m ⊙ᵣ β)).map (ψ.hom.1.app n) ≫
            (b'.balancing (F₂.toFunctor.obj m) β (G₂.toFunctor.obj n)).hom := by
      simpa [A₁] using
        (b'.balancing_naturality (φ.hom.1.app m) (𝟙 β) (ψ.hom.1.app n)).symm
    have hφ := congrArg (fun t => (b'.functor.map t).app (G.toFunctor.obj n))
      (φ.hom.2.2 m β)
    simp only [Functor.map_comp, NatTrans.comp_app] at hφ
    change H.toFunctor.map (b.balancing m β n).hom ≫
        ((e m (β ⊙ₗ n)).hom ≫ A₁ m (G.toFunctor.obj (β ⊙ₗ n)) ≫
          (b'.functor.obj (F₂.toFunctor.obj m)).map (ψ.hom.1.app (β ⊙ₗ n))) ≫
          (b'.functor.obj (F₂.toFunctor.obj m)).map (δₗ G₂.toFunctor β n) =
      ((e (m ⊙ᵣ β) n).hom ≫ A₁ (m ⊙ᵣ β) (G.toFunctor.obj n) ≫
          (b'.functor.obj (F₂.toFunctor.obj (m ⊙ᵣ β))).map (ψ.hom.1.app n)) ≫
        (b'.functor.map (δᵣ F₂.toFunctor m β)).app (G₂.toFunctor.obj n) ≫
          (b'.balancing (F₂.toFunctor.obj m) β (G₂.toFunctor.obj n)).hom
    simp only [Category.assoc]
    rw [← Functor.map_comp, ← ψ.hom.2.1 β n, Functor.map_comp]
    simp only [A₁, NatTrans.naturality_assoc] at hn ⊢
    rw [← (b'.functor.map (φ.hom.1.app m)).naturality_assoc, reassoc_of% eB m β n, hn,
      reassoc_of% hφ]
  · intro α m n
    have hn := δₗ_naturality_right (b'.functor.flip.obj (G.toFunctor.obj n)) α (φ.hom.1.app m)
    dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at hn
    have hφ := congrArg (fun t => (b'.functor.map t).app (G.toFunctor.obj n))
      (φ.hom.2.1 α m)
    simp only [Functor.map_comp, NatTrans.comp_app] at hφ
    have hb := hb'.1 α (F₂.toFunctor.obj m) (ψ.hom.1.app n)
    change H.toFunctor.map (δₗ (b.functor.flip.obj n) α m) ≫
        δₗ H.toFunctor α ((b.functor.obj m).obj n) ≫
          α ⊴ₗ ((e m n).hom ≫ A₁ m (G.toFunctor.obj n) ≫
            (b'.functor.obj (F₂.toFunctor.obj m)).map (ψ.hom.1.app n)) =
      ((e (α ⊙ₗ m) n).hom ≫ A₁ (α ⊙ₗ m) (G.toFunctor.obj n) ≫
          (b'.functor.obj (F₂.toFunctor.obj (α ⊙ₗ m))).map (ψ.hom.1.app n)) ≫
        (b'.functor.map (δₗ F₂.toFunctor α m)).app (G₂.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G₂.toFunctor.obj n)) α (F₂.toFunctor.obj m)
    simp only [A₁, MonoidalLeftAction.actionHomRight_comp, Category.assoc,
      NatTrans.naturality_assoc]
    rw [reassoc_of% el α m n, hb]
    erw [← reassoc_of% hn, reassoc_of% hφ]
  · intro m n c
    have h2 := hb'.2.1 (φ.hom.1.app m) (G.toFunctor.obj n) c
    have hψ := congrArg (b'.functor.obj (F₂.toFunctor.obj m)).map (ψ.hom.2.2 n c)
    simp only [Functor.map_comp] at hψ
    change H.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
        δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫
          (((e m n).hom ≫ A₁ m (G.toFunctor.obj n) ≫
            (b'.functor.obj (F₂.toFunctor.obj m)).map (ψ.hom.1.app n)) ⊵ᵣ c) =
      ((e m (n ⊙ᵣ c)).hom ≫ A₁ m (G.toFunctor.obj (n ⊙ᵣ c)) ≫
          (b'.functor.obj (F₂.toFunctor.obj m)).map (ψ.hom.1.app (n ⊙ᵣ c))) ≫
        (b'.functor.obj (F₂.toFunctor.obj m)).map (δᵣ G₂.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F₂.toFunctor.obj m)) (G₂.toFunctor.obj n) c
    simp only [A₁, MonoidalRightAction.comp_actionHomLeft, Category.assoc]
    rw [reassoc_of% er m n c, ← reassoc_of% h2, ← δᵣ_naturality_left, ← reassoc_of% hψ,
      NatTrans.naturality_assoc]

end TensorCat
