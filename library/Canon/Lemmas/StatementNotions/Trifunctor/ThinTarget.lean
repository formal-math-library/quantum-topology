/-
Trifunctors to tricategories with thin bicategories of morphisms.
-/
import Canon.Lemmas.StatementNotions.SegalTriequivalence.ThinFunctors
import Canon.Lemmas.StatementNotions.Trifunctor.Restriction

/-!
# Trifunctors to tricategories with thin bicategories of morphisms

In a thin bicategory parallel 1-morphisms are equal, and parallel 2-morphisms too. So pseudofunctors
to it are determined by their values on objects. A trifunctor to a tricategory whose bicategories of
morphisms are thin is determined by the values of objects and arrows. It exists when they respect
composites and identities up to equivalence.

## Main definitions and results

* `StatementNotions.IsThin.ext`: pseudofunctors to a thin bicategory that agree on objects are equal.
* `StatementNotions.Trifunctor.ofThinEquivalent`, `StatementNotions.Trifunctor.ofThin`: the trifunctor
  of given values.
-/

universe w v u w' v' u' u₀ uO

noncomputable section

open CategoryTheory Bicategory Opposite CobordismLurie AlgebraicTricategory
open scoped Pseudofunctor.StrongTrans

namespace StatementNotions

namespace IsThin

variable {X : Type u} [Bicategory.{w, v} X] {B : Type u'} [Bicategory.{w', v'} B] [IsThin B]
  {F G F' G' : X ⥤ᵖ B}

/-- Pseudofunctors that agree on objects are equal. -/
theorem ext (h : ∀ x, F.obj x = G.obj x) : F = G := by
  have h := funext h
  rcases F with ⟨⟨⟨⟨_, F₁⟩, F₂⟩, _, _⟩, F₃, F₄⟩
  rcases G with ⟨⟨⟨⟨_, G₁⟩, G₂⟩, _, _⟩, G₃, G₄⟩
  cases h
  obtain rfl : @F₁ = @G₁ := by
    funext
    exact hom_eq _ _
  obtain rfl : @F₂ = @G₂ := by
    funext
    exact hom₂_eq _ _
  obtain rfl : F₃ = G₃ := funext fun _ => Iso.ext (hom₂_eq _ _)
  obtain rfl : @F₄ = @G₄ := by
    funext
    exact Iso.ext (hom₂_eq _ _)
  rfl

/-- Transformations of equal pseudofunctors are equal. -/
theorem heq_trans (hF : F = F') (hG : G = G') (η : Pseudofunctor.StrongTrans F G)
    (θ : Pseudofunctor.StrongTrans F' G') : η ≍ θ := by
  subst hF
  subst hG
  rcases η with ⟨η₀, η₁⟩
  rcases θ with ⟨θ₀, θ₁⟩
  obtain rfl : η₀ = θ₀ := funext fun _ => hom_eq _ _
  obtain rfl : @η₁ = @θ₁ := by
    funext
    exact Iso.ext (hom₂_eq _ _)
  rfl

/-- Isomorphisms of 1-morphisms with equal ends are equal. -/
theorem heq_iso {x y x' y' : B} (hx : x = x') (hy : y = y') {f g : x ⟶ y} {f' g' : x' ⟶ y'}
    (e : f ≅ g) (e' : f' ≅ g') : e ≍ e' := by
  subst hx
  subst hy
  obtain rfl := hom_eq f f'
  obtain rfl := hom_eq g g'
  exact heq_of_eq (Iso.ext (hom₂_eq _ _))

/-- Adjoint equivalences of equal pseudofunctors are equal. -/
theorem heq_equivalence (hF : F = F') (hG : G = G') (e : Bicategory.Equivalence F G)
    (e' : Bicategory.Equivalence F' G') : e ≍ e' := by
  subst hF hG
  obtain ⟨f, g, _, _, _⟩ := e
  obtain ⟨f', g', _, _, _⟩ := e'
  obtain rfl : f = f' := eq_of_heq (heq_trans rfl rfl _ _)
  obtain rfl : g = g' := eq_of_heq (heq_trans rfl rfl _ _)
  exact Trifunctor.equivalence_heq rfl rfl .rfl .rfl (fun _ => heq_of_eq (hom₂_eq _ _))
    fun _ => heq_of_eq (hom₂_eq _ _)

/-- Pseudofunctors with 1-morphisms in both directions between their values are equivalent. -/
def equivalenceOfApp (app : ∀ x, F.obj x ⟶ G.obj x) (inv : ∀ x, G.obj x ⟶ F.obj x) :
    Bicategory.Equivalence F G where
  hom := transformation app
  inv := transformation inv
  unit := Pseudofunctor.StrongTrans.isoMk (fun _ => iso _ _) fun _ => hom₂_eq _ _
  counit := Pseudofunctor.StrongTrans.isoMk (fun _ => iso _ _) fun _ => hom₂_eq _ _
  left_triangle := Iso.ext (Pseudofunctor.StrongTrans.homCategory.ext fun _ => hom₂_eq _ _)

/-- Equal objects are equivalent. -/
theorem equivalent_of_eq {x y : B} (h : x = y) : Equivalent B x y :=
  ⟨eqToHom h, eqToHom h.symm, ⟨iso _ _⟩, ⟨iso _ _⟩⟩

end IsThin

namespace Trifunctor

open IsThin

variable {O : Type uO} {D : (LabelledSimplex O)ᵒᵖ ⥤ Bicat.{w, v, u}}
  {𝒯 : AlgebraicTricategory.{w', v', u', u₀}} [∀ a b, IsThin (𝒯.Hom a b)] (segal : IsSegal D)
  (obj : O → 𝒯.Obj)
  (value : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)}, i ≤ j → D.obj (op s) →
    𝒯.Hom (obj (s.vert i)) (obj (s.vert j)))
  (map : ∀ (s : LabelledSimplex O) {i j : Fin (s.len + 1)} (ij : i ≤ j) {τ τ' : D.obj (op s)},
    (τ ⟶ τ') → (value s ij τ ⟶ value s ij τ'))
  (value_restrict : ∀ (s : LabelledSimplex O) {m : ℕ} (θ : Fin (m + 1) →o Fin (s.len + 1))
    {i j : Fin (m + 1)} (ij : i ≤ j) (τ : D.obj (op s)),
    value ⟨m, s.vert ∘ θ⟩ ij ((restrict D s θ).obj τ) = value s (θ.monotone ij) τ)

/-- The trifunctor to a tricategory with thin bicategories of morphisms that has given values, which
respect composites and identities up to equivalence. -/
def ofThinEquivalent
    (comp : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (τ : D.obj (op s)), Equivalent _ (compObj 𝒯.comp (value s ij τ) (value s jk τ))
        (value s (ij.trans jk) τ))
    (unit : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)) (τ : D.obj (op s)),
      Equivalent _ (idObj 𝒯.id (obj (s.vert i))) (value s (le_refl i) τ)) : Trifunctor D 𝒯 where
  segal := segal
  obj := obj
  hom s _ _ ij := IsThin.pseudofunctor (value s ij) (map s ij)
  hom_restrict s _ θ _ _ ij := IsThin.ext (value_restrict s θ ij)
  χ s _ _ _ ij jk := equivalenceOfApp (fun τ => (comp s ij jk τ).choose)
    fun τ => (comp s ij jk τ).choose_spec.choose
  χ_restrict s _ θ _ _ _ ij jk := by
    refine heq_equivalence (IsThin.ext fun τ => ?_) (IsThin.ext (value_restrict s θ _)) _ _
    exact congrArg₂ (compObj 𝒯.comp) (value_restrict s θ ij τ) (value_restrict s θ jk τ)
  ι s i := equivalenceOfApp (fun τ => (unit s i τ).choose) fun τ => (unit s i τ).choose_spec.choose
  ι_restrict s _ θ i := by
    refine heq_equivalence ?_ ?_ _ _
    exacts [IsThin.ext fun _ => rfl, IsThin.ext (value_restrict s θ (le_refl i))]
  ω _ _ _ _ _ _ _ _ _ := iso _ _
  ω_naturality _ _ _ _ _ _ _ _ _ _ _ := hom₂_eq _ _
  ω_restrict s _ θ _ _ _ _ ij jk kl τ := heq_iso
    (congrArg₂ (compObj 𝒯.comp) (congrArg₂ (compObj 𝒯.comp) (value_restrict s θ ij τ)
      (value_restrict s θ jk τ)) (value_restrict s θ kl τ)) (value_restrict s θ _ τ) _ _
  γ _ _ _ _ _ := iso _ _
  γ_naturality _ _ _ _ _ _ _ := hom₂_eq _ _
  γ_restrict s _ θ _ _ ij τ := heq_iso (congrArg (compObj 𝒯.comp _) (value_restrict s θ ij τ))
    (value_restrict s θ ij τ) _ _
  δ _ _ _ _ _ := iso _ _
  δ_naturality _ _ _ _ _ _ _ := hom₂_eq _ _
  δ_restrict s _ θ _ _ ij τ := heq_iso (congrArg (compObj 𝒯.comp · _) (value_restrict s θ ij τ))
    (value_restrict s θ ij τ) _ _
  hta1 _ _ _ _ _ _ _ _ _ _ _ := hom₂_eq _ _
  hta2 _ _ _ _ _ _ _ := hom₂_eq _ _

/-- The trifunctor to a tricategory with thin bicategories of morphisms that has given values, which
respect composites and identities. -/
def ofThin
    (comp : ∀ (s : LabelledSimplex O) {i j k : Fin (s.len + 1)} (ij : i ≤ j) (jk : j ≤ k)
      (τ : D.obj (op s)), compObj 𝒯.comp (value s ij τ) (value s jk τ) = value s (ij.trans jk) τ)
    (unit : ∀ (s : LabelledSimplex O) (i : Fin (s.len + 1)) (τ : D.obj (op s)),
      idObj 𝒯.id (obj (s.vert i)) = value s (le_refl i) τ) : Trifunctor D 𝒯 :=
  ofThinEquivalent segal obj value map value_restrict
    (fun s _ _ _ ij jk τ => equivalent_of_eq (comp s ij jk τ))
    fun s i τ => equivalent_of_eq (unit s i τ)

end Trifunctor

end StatementNotions
