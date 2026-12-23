/-
Bimodule transformations between the functors that bimodule functors induce on balanced products.
-/
import Canon.Lemmas.TensorCat.CurriedMonoidal
import Canon.Lemmas.TensorCat.FullyFaithfulBalanced.Transformation
import Canon.Lemmas.TensorCat.InducedFunctor
import Canon.TensorCat.BimoduleFunctorCategory

/-!
# Induced transformations

Let `b : M × N → P` be a balanced functor of bimodule categories that is universal for `P'`, and let
`H, H₁ : P ⟶ P'` be induced by bimodule functors `F, F₁` out of `M` and `G, G₁` out of `N`. Bimodule
transformations `F ⟶ F₁` and `G ⟶ G₁` induce one from `H` to `H₁`.

* `TensorCat.isInducedFunctorIso_refl`: the identities induce the identity.
* `TensorCat.IsInducedFunctorIso.exists_hom_of_universal`: transformations induce a transformation.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory BalancedFunctor

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

/-- Conjugates of a morphism by isomorphisms commute with the morphisms with which the isomorphisms
and the morphism do. -/
theorem conj_comm {V : Type*} [Category* V] {x y p q t x₁ y₁ p₁ q₁ t₁ : V} {f : x ⟶ y} {e : x ≅ p}
    {e' : y ≅ q} {u : q ⟶ t} {v : p ⟶ t} {f₁ : x₁ ⟶ y₁} {e₁ : x₁ ≅ p₁} {e₁' : y₁ ≅ q₁}
    {u₁ : q₁ ⟶ t₁} [Mono u₁] {v₁ : p₁ ⟶ t₁} {τ : p ⟶ p₁} {τ' : q ⟶ q₁} {σ : t ⟶ t₁}
    (h : f ≫ e'.hom ≫ u = e.hom ≫ v) (h₁ : f₁ ≫ e₁'.hom ≫ u₁ = e₁.hom ≫ v₁)
    (hu : u ≫ σ = τ' ≫ u₁) (hv : v ≫ σ = τ ≫ v₁) :
    f ≫ e'.hom ≫ τ' ≫ e₁'.inv = (e.hom ≫ τ ≫ e₁.inv) ≫ f₁ := by
  rw [← cancel_mono (e₁'.hom ≫ u₁)]
  simp only [Category.assoc, Iso.inv_hom_id_assoc, h₁, ← hu, ← hv, reassoc_of% h]

/-- The case of a single morphism on the other side. -/
theorem conj_comm' {V : Type*} [Category* V] {x y p q x₁ y₁ p₁ q₁ : V} {f : x ⟶ y} {e : x ≅ p}
    {e' : y ≅ q} {v : p ⟶ q} {f₁ : x₁ ⟶ y₁} {e₁ : x₁ ≅ p₁} {e₁' : y₁ ≅ q₁} {v₁ : p₁ ⟶ q₁}
    {τ : p ⟶ p₁} {τ' : q ⟶ q₁} (h : f ≫ e'.hom = e.hom ≫ v) (h₁ : f₁ ≫ e₁'.hom = e₁.hom ≫ v₁)
    (hv : v ≫ τ' = τ ≫ v₁) : f ≫ e'.hom ≫ τ' ≫ e₁'.inv = (e.hom ≫ τ ≫ e₁.inv) ≫ f₁ :=
  conj_comm (u := 𝟙 q) (u₁ := 𝟙 q₁) (by rwa [Category.comp_id]) (by rwa [Category.comp_id])
    ((Category.id_comp _).trans (Category.comp_id _).symm) hv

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
  {F F₁ : BimoduleFunctor k A B M M'} {G G₁ : BimoduleFunctor k B C N N'}
  {H H₁ : BimoduleFunctor k A C P P'}
  {e : ∀ (m : M) (n : N), H.toFunctor.obj ((b.functor.obj m).obj n) ≅
    (b'.functor.obj (F.toFunctor.obj m)).obj (G.toFunctor.obj n)}
  {e₁ : ∀ (m : M) (n : N), H₁.toFunctor.obj ((b.functor.obj m).obj n) ≅
    (b'.functor.obj (F₁.toFunctor.obj m)).obj (G₁.toFunctor.obj n)}

variable (b) in
/-- The identities induce the identity. -/
theorem isInducedFunctorIso_refl : IsInducedFunctorIso b b (BimoduleFunctor.id k A B M)
    (BimoduleFunctor.id k B C N) (BimoduleFunctor.id k A C P) fun _ _ => Iso.refl _ := by
  refine ⟨fun _ _ => by simp, fun _ _ _ => by simp, fun _ _ _ => ?_, fun _ _ _ => ?_⟩
  · simp
    rfl
  · simp
    rfl

variable [(b.postcompFunctor P').Full] [(b.postcompFunctor P').Faithful]
  (hPl : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P).obj a))
  (hPr : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P).obj c))
  (hPl' : ∀ a : A, IsRightExactLinear k ((MonoidalLeftAction.curriedAction A P').obj a))
  (hPr' : ∀ c : C, IsRightExactLinear k ((MonoidalRightAction.curriedAction C P').obj c))

include hPl hPr hPl' hPr'

/-- Bimodule transformations `F ⟶ F₁` and `G ⟶ G₁` induce one between the induced functors. -/
theorem IsInducedFunctorIso.exists_hom_of_universal (hb' : b'.IsBimoduleBalanced A C)
    (he : IsInducedFunctorIso b b' F G H e) (he₁ : IsInducedFunctorIso b b' F₁ G₁ H₁ e₁)
    (α : F ⟶ F₁) (β : G ⟶ G₁) :
    ∃ γ : H ⟶ H₁, ∀ (m : M) (n : N), γ.1.app ((b.functor.obj m).obj n) = (e m n).hom ≫
      ((b'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
        (b'.functor.obj (F₁.toFunctor.obj m)).map (β.1.app n)) ≫ (e₁ m n).inv := by
  obtain ⟨enat, eB, el, er⟩ := he
  obtain ⟨enat₁, eB₁, el₁, er₁⟩ := he₁
  let τ (m : M) (n : N) := (b'.functor.map (α.1.app m)).app (G.toFunctor.obj n) ≫
    (b'.functor.obj (F₁.toFunctor.obj m)).map (β.1.app n)
  obtain ⟨ψ, hψ⟩ := exists_natTrans (b := b) H.isRightExactLinear H₁.isRightExactLinear
    (fun m n => (e m n).hom ≫ τ m n ≫ (e₁ m n).inv)
    (fun f n => conj_comm' (by simpa using enat f (𝟙 n)) (by simpa using enat₁ f (𝟙 n)) (by
      simpa [τ] using curry_map_square b'.functor (α.1.naturality f) (β.1.naturality (𝟙 n))))
    (fun m _ _ g => conj_comm' (by simpa using enat (𝟙 m) g) (by simpa using enat₁ (𝟙 m) g) (by
      simpa [τ] using curry_map_square b'.functor (α.1.naturality (𝟙 m)) (β.1.naturality g)))
    (fun m c n => conj_comm (eB m c n) (eB₁ m c n)
      (σ := (b'.functor.map (α.1.app m)).app (c ⊙ₗ G.toFunctor.obj n) ≫
        (b'.functor.obj (F₁.toFunctor.obj m)).map (c ⊴ₗ β.1.app n)) (by
        rw [NatTrans.naturality_assoc, ← Functor.map_comp, β.2.1]
        simp [τ]) (by
        have h := b'.balancing_naturality (α.1.app m) (𝟙 c) (β.1.app n)
        rw [MonoidalRightAction.actionHom_id, MonoidalLeftAction.id_actionHom] at h
        rw [Category.assoc, ← h, ← NatTrans.comp_app_assoc, ← Functor.map_comp, α.2.2]
        simp [τ]))
  refine ⟨⟨ψ, fun a p => congrArg (fun t => t.app p) (natTrans_ext (b := b)
      (θ := leftLineatorNatTrans H.toFunctor a ≫
        Functor.whiskerRight ψ ((MonoidalLeftAction.curriedAction A P').obj a))
      (θ' := Functor.whiskerLeft ((MonoidalLeftAction.curriedAction A P).obj a) ψ ≫
        leftLineatorNatTrans H₁.toFunctor a) ((hPl a).comp H.isRightExactLinear)
      (H₁.isRightExactLinear.comp (hPl' a)) fun m n => law_of_isIso ψ
        (δₗ (b.functor.flip.obj n) a m) ?_),
    fun p c => congrArg (fun t => t.app p) (natTrans_ext (b := b)
      (θ := rightLineatorNatTrans H.toFunctor c ≫
        Functor.whiskerRight ψ ((MonoidalRightAction.curriedAction C P').obj c))
      (θ' := Functor.whiskerLeft ((MonoidalRightAction.curriedAction C P).obj c) ψ ≫
        rightLineatorNatTrans H₁.toFunctor c) ((hPr c).comp H.isRightExactLinear)
      (H₁.isRightExactLinear.comp (hPr' c)) fun m n => law_of_isIso ψ
        (δᵣ (b.functor.obj m) n c) ?_)⟩, hψ⟩
  · have h₁ : (b'.functor.map (a ⊴ₗ α.1.app m)).app (G.toFunctor.obj n) ≫ _ = _ ≫
        a ⊴ₗ (b'.functor.map (α.1.app m)).app (G.toFunctor.obj n) :=
      δₗ_naturality_right (b'.functor.flip.obj (G.toFunctor.obj n)) a (α.1.app m)
    have h₂ := hb'.1 a (F₁.toFunctor.obj m) (β.1.app n)
    have h₃ : (b'.functor.map (δₗ F.toFunctor a m)).app (G.toFunctor.obj n) ≫
        δₗ (b'.functor.flip.obj (G.toFunctor.obj n)) a (F.toFunctor.obj m) ≫ a ⊴ₗ τ m n =
        τ (a ⊙ₗ m) n ≫ (b'.functor.map (δₗ F₁.toFunctor a m)).app (G₁.toFunctor.obj n) ≫
          δₗ (b'.functor.flip.obj (G₁.toFunctor.obj n)) a (F₁.toFunctor.obj m) := by
      rw [MonoidalLeftAction.actionHomRight_comp, ← reassoc_of% h₁, ← h₂,
          ← NatTrans.comp_app_assoc, ← Functor.map_comp, α.2.1]
      simp [τ]
    have h₄ : H.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
        δₗ H.toFunctor a ((b.functor.obj m).obj n) ≫ a ⊴ₗ ψ.app ((b.functor.obj m).obj n) =
        ψ.app ((b.functor.obj (a ⊙ₗ m)).obj n) ≫ H₁.toFunctor.map (δₗ (b.functor.flip.obj n) a m) ≫
          δₗ H₁.toFunctor a ((b.functor.obj m).obj n) := by
      rw [hψ, hψ, ← cancel_mono (a ⊴ₗ (e₁ m n).hom)]
      simp only [Category.assoc, el₁, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
        ← MonoidalLeftAction.actionHomRight_comp]
      rw [MonoidalLeftAction.actionHomRight_comp, reassoc_of% el a m n, h₃]
    exact h₄
  · have h₁ := δᵣ_naturality_left (b'.functor.obj (F₁.toFunctor.obj m)) (β.1.app n) c
    have h₂ := hb'.2.1 (α.1.app m) (G.toFunctor.obj n) c
    have h₃ : (b'.functor.obj (F.toFunctor.obj m)).map (δᵣ G.toFunctor n c) ≫
        δᵣ (b'.functor.obj (F.toFunctor.obj m)) (G.toFunctor.obj n) c ≫ τ m n ⊵ᵣ c =
        τ m (n ⊙ᵣ c) ≫ (b'.functor.obj (F₁.toFunctor.obj m)).map (δᵣ G₁.toFunctor n c) ≫
          δᵣ (b'.functor.obj (F₁.toFunctor.obj m)) (G₁.toFunctor.obj n) c := by
      rw [MonoidalRightAction.comp_actionHomLeft, ← reassoc_of% h₂, ← h₁,
          NatTrans.naturality_assoc, ← Functor.map_comp_assoc, β.2.2]
      simp [τ]
    have h₄ : H.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
        δᵣ H.toFunctor ((b.functor.obj m).obj n) c ≫ ψ.app ((b.functor.obj m).obj n) ⊵ᵣ c =
        ψ.app ((b.functor.obj m).obj (n ⊙ᵣ c)) ≫ H₁.toFunctor.map (δᵣ (b.functor.obj m) n c) ≫
          δᵣ H₁.toFunctor ((b.functor.obj m).obj n) c := by
      rw [hψ, hψ, ← cancel_mono ((e₁ m n).hom ⊵ᵣ c)]
      simp only [Category.assoc, er₁, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id,
        ← MonoidalRightAction.comp_actionHomLeft]
      rw [MonoidalRightAction.comp_actionHomLeft, reassoc_of% er m n c, h₃]
    exact h₄

end TensorCat
