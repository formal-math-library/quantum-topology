/-
An adjunction between a slice of a relative Deligne tensor product and a functor out of it,
from an adjunction on the first factor.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.InducedTransformationExistence
import Canon.Lemmas.TensorCat.RightExactLinear

/-!
# Adjunctions out of a relative Deligne tensor product: the slice at an object of `N`

Let `b : N × M → P` be a relative Deligne tensor product over a monoidal category `A`, of a
right module category `N` and a left module category `M`. Let `H : N ⥤ A` be a functor that
commutes with the right actions and is right adjoint to `a ↦ n₀ ⊙ᵣ a`, for an object `n₀` of
`N`, with a counit `n₀ ⊙ᵣ H n ⟶ n` that commutes with the right lineators. Then a right exact
functor `Ψ : P ⥤ M` that is given on the objects `b (n, y)` by `H n ⊙ₗ y`, naturally and
compatibly with the balancing, is right adjoint to the slice `y ↦ b (n₀, y)`.

* `TensorCat.IsRelativeDeligneProduct.exists_adjunction_obj_of_counit`: the same statement
  with the counit `n₀ ⊙ᵣ H n ⟶ n` and the two triangle identities as hypotheses.
* `TensorCat.IsRelativeDeligneProduct.exists_adjunction_obj`: the adjunction, with its unit
  `y ≅ 𝟙 ⊙ₗ y ⟶ H n₀ ⊙ₗ y ≅ Ψ (b (n₀, y))`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxRightLinear Functor.OplaxRightLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

section Counit

variable {H : N ⥤ A} [H.RightLinear A] {n₀ : N} (ev : ∀ n : N, n₀ ⊙ᵣ H.obj n ⟶ n)

omit [Preadditive N] [H.RightLinear A] in
/-- Let `ev n : n₀ ⊙ᵣ H n ⟶ n` be natural in `n`, and let `u : 𝟙 ⟶ H (n₀ ⊙ᵣ 𝟙)` satisfy the
triangle identity `(n₀ ⊴ᵣ u) ≫ ev (n₀ ⊙ᵣ 𝟙) = 𝟙`. Then the composite `c` of `u` with the image
under `H` of the unitor `n₀ ⊙ᵣ 𝟙 ≅ n₀` satisfies `(n₀ ⊴ᵣ c) ≫ ev n₀ = ρ`: it is the transpose
of the unitor. -/
theorem actionHomRight_comp_map_rightUnitor_comp
    (hnat : ∀ {n n' : N} (f : n ⟶ n'), n₀ ⊴ᵣ H.map f ≫ ev n' = ev n ≫ f)
    (u : 𝟙_ A ⟶ H.obj (n₀ ⊙ᵣ 𝟙_ A)) (hu : n₀ ⊴ᵣ u ≫ ev (n₀ ⊙ᵣ 𝟙_ A) = 𝟙 _) :
    n₀ ⊴ᵣ (u ≫ H.map (ρᵣ n₀).hom) ≫ ev n₀ = (ρᵣ n₀).hom := by
  rw [MonoidalRightAction.actionHomRight_comp, Category.assoc, hnat, reassoc_of% hu]

omit [Preadditive N] in
/-- Let `H : N ⥤ A` commute with the right actions, let `ev n : n₀ ⊙ᵣ H n ⟶ n` be natural in
`n` and compatible with the lineators of `H`, and suppose that morphisms `a ⟶ H n` are
determined by their transposes along `ev`. If `c : 𝟙 ⟶ H n₀` is the transpose of the unitor
`n₀ ⊙ᵣ 𝟙 ≅ n₀`, then `H n ≅ 𝟙 ⊗ H n ⟶ H n₀ ⊗ H n ≅ H (n₀ ⊙ᵣ H n) ⟶ H n` is the identity:
this is the second triangle identity, whiskered with `H n` on the right. -/
theorem whiskerRight_comp_μᵣ_comp_map
    (hnat : ∀ {n n' : N} (f : n ⟶ n'), n₀ ⊴ᵣ H.map f ≫ ev n' = ev n ≫ f)
    (hev : ∀ (n : N) (a : A),
      (n₀ ⊴ᵣ δᵣ H n a) ≫ (αᵣ n₀ (H.obj n) a).hom ≫ (ev n ⊵ᵣ a) = ev (n ⊙ᵣ a))
    (hinj : ∀ {a : A} {n : N} (f g : a ⟶ H.obj n), n₀ ⊴ᵣ f ≫ ev n = n₀ ⊴ᵣ g ≫ ev n → f = g)
    (c : 𝟙_ A ⟶ H.obj n₀) (hc : (n₀ ⊴ᵣ c) ≫ ev n₀ = (ρᵣ n₀).hom) (n : N) :
    (λ_ (H.obj n)).inv ≫ (c ▷ H.obj n) ≫ μᵣ H n₀ (H.obj n) ≫ H.map (ev n) = 𝟙 (H.obj n) := by
  apply hinj
  have hμ : n₀ ⊴ᵣ μᵣ H n₀ (H.obj n) ≫ ev (n₀ ⊙ᵣ H.obj n) =
      (αᵣ n₀ (H.obj n₀) (H.obj n)).hom ≫ (ev n₀ ⊵ᵣ H.obj n) := by
    rw [← hev n₀ (H.obj n), ← MonoidalRightAction.actionHomRight_comp_assoc,
      Functor.RightLinear.μᵣ_comp_δᵣ, MonoidalRightAction.actionHomRight_id, Category.id_comp]
  simp only [MonoidalRightAction.actionHomRight_comp, Category.assoc, hnat]
  rw [reassoc_of% hμ, MonoidalRightAction.actionHomRight_whiskerRight, Category.assoc,
    Category.assoc, Iso.inv_hom_id_assoc, ← MonoidalRightAction.comp_actionHomLeft_assoc, hc,
    ← MonoidalRightAction.actionHom_leftUnitor_assoc,
    ← MonoidalRightAction.actionHomRight_comp_assoc, Iso.inv_hom_id,
    MonoidalRightAction.actionHomRight_id, Category.id_comp]

end Counit

/-- Let `b : N × M → P` be a relative Deligne tensor product over `A`, let `H : N ⥤ A`
commute with the right actions, and let `ev n : n₀ ⊙ᵣ H n ⟶ n` be natural in `n` and
compatible with the lineators of `H`. Let `c : 𝟙 ⟶ H n₀` satisfy the two triangle identities
`hc` and `hc'` with `ev`. Then a right exact linear functor `Ψ : P ⥤ M` with isomorphisms
`ζ n y : Ψ (b (n, y)) ≅ H n ⊙ₗ y`, natural in `n` and `y` and compatible with the balancing
of `b`, is right adjoint to `y ↦ b (n₀, y)`, with unit
`y ≅ 𝟙 ⊙ₗ y ⟶ H n₀ ⊙ₗ y ≅ Ψ (b (n₀, y))`. The counit is the transformation that is
`b (n₀, Ψ (b (n, y))) ≅ b (n₀, H n ⊙ₗ y) ≅ b (n₀ ⊙ᵣ H n, y) ⟶ b (n, y)` on the generators;
the second triangle identity is checked on the generators. -/
theorem IsRelativeDeligneProduct.exists_adjunction_obj_of_counit
    {b : BalancedFunctor k A N M P} (hb : IsRelativeDeligneProduct k b)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    {Ψ : P ⥤ M} (hΨ : IsRightExactLinear k Ψ)
    {H : N ⥤ A} [H.RightLinear A] {n₀ : N} (ev : ∀ n : N, n₀ ⊙ᵣ H.obj n ⟶ n)
    (hnat : ∀ {n n' : N} (f : n ⟶ n'), n₀ ⊴ᵣ H.map f ≫ ev n' = ev n ≫ f)
    (hev : ∀ (n : N) (a : A),
      (n₀ ⊴ᵣ δᵣ H n a) ≫ (αᵣ n₀ (H.obj n) a).hom ≫ (ev n ⊵ᵣ a) = ev (n ⊙ᵣ a))
    (c : 𝟙_ A ⟶ H.obj n₀) (hc : (n₀ ⊴ᵣ c) ≫ ev n₀ = (ρᵣ n₀).hom)
    (hc' : ∀ n : N,
      (λ_ (H.obj n)).inv ≫ (c ▷ H.obj n) ≫ μᵣ H n₀ (H.obj n) ≫ H.map (ev n) = 𝟙 (H.obj n))
    (ζ : ∀ (n : N) (y : M), Ψ.obj ((b.functor.obj n).obj y) ≅ H.obj n ⊙ₗ y)
    (hζ : ∀ {n n' : N} {y y' : M} (f : n ⟶ n') (v : y ⟶ y'),
      Ψ.map ((b.functor.map f).app y ≫ (b.functor.obj n').map v) ≫ (ζ n' y').hom =
        (ζ n y).hom ≫ (H.map f ⊵ₗ y) ≫ (H.obj n' ⊴ₗ v))
    (hζb : ∀ (n : N) (a : A) (y : M),
      Ψ.map (b.balancing n a y).hom ≫ (ζ n (a ⊙ₗ y)).hom =
        (ζ (n ⊙ᵣ a) y).hom ≫ (δᵣ H n a ⊵ₗ y) ≫ (αₗ (H.obj n) a y).hom) :
    ∃ adj : b.functor.obj n₀ ⊣ Ψ, ∀ y : M,
      adj.unit.app y = (λₗ y).inv ≫ (c ⊵ₗ y) ≫ (ζ n₀ y).inv := by
  -- naturality of `ζ` in each variable
  have hζ₁ : ∀ {n n' : N} (f : n ⟶ n') (y : M),
      Ψ.map ((b.functor.map f).app y) ≫ (ζ n' y).hom = (ζ n y).hom ≫ (H.map f ⊵ₗ y) := by
    intro n n' f y
    simpa using hζ f (𝟙 y)
  have hζ₂ : ∀ (n : N) {y y' : M} (v : y ⟶ y'),
      Ψ.map ((b.functor.obj n).map v) ≫ (ζ n y').hom = (ζ n y).hom ≫ (H.obj n ⊴ₗ v) := by
    intro n y y' v
    simpa using hζ (𝟙 n) v
  have hζ₁' : ∀ {n n' : N} (f : n ⟶ n') (y : M),
      (ζ n y).inv ≫ Ψ.map ((b.functor.map f).app y) = (H.map f ⊵ₗ y) ≫ (ζ n' y).inv := by
    intro n n' f y
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hζ₁]
  have hζ₂' : ∀ (n : N) {y y' : M} (v : y ⟶ y'),
      (ζ n y).inv ≫ Ψ.map ((b.functor.obj n).map v) = (H.obj n ⊴ₗ v) ≫ (ζ n y').inv := by
    intro n y y' v
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, hζ₂]
  -- naturality of the balancing in each variable
  have hb₁ : ∀ {n n' : N} (f : n ⟶ n') (a : A) (y : M),
      (b.functor.map (f ⊵ᵣ a)).app y ≫ (b.balancing n' a y).hom =
        (b.balancing n a y).hom ≫ (b.functor.map f).app (a ⊙ₗ y) := by
    intro n n' f a y
    simpa using b.balancing_naturality f (𝟙 a) (𝟙 y)
  have hb₂ : ∀ (n : N) {a a' : A} (g : a ⟶ a') (y : M),
      (b.functor.map (n ⊴ᵣ g)).app y ≫ (b.balancing n a' y).hom =
        (b.balancing n a y).hom ≫ (b.functor.obj n).map (g ⊵ₗ y) := by
    intro n a a' g y
    simpa using b.balancing_naturality (𝟙 n) g (𝟙 y)
  have hb₃ : ∀ (n : N) (a : A) {y y' : M} (v : y ⟶ y'),
      (b.functor.obj (n ⊙ᵣ a)).map v ≫ (b.balancing n a y').hom =
        (b.balancing n a y).hom ≫ (b.functor.obj n).map (a ⊴ₗ v) := by
    intro n a y y' v
    simpa using b.balancing_naturality (𝟙 n) (𝟙 a) v
  -- the unit
  obtain ⟨u, hu⟩ : ∃ u : 𝟭 M ⟶ b.functor.obj n₀ ⋙ Ψ, ∀ y : M,
      u.app y = (λₗ y).inv ≫ (c ⊵ₗ y) ≫ (ζ n₀ y).inv :=
    ⟨{ app := fun y => (λₗ y).inv ≫ (c ⊵ₗ y) ≫ (ζ n₀ y).inv
       naturality := fun y y' v => by
        change v ≫ (λₗ y').inv ≫ (c ⊵ₗ y') ≫ (ζ n₀ y').inv =
          ((λₗ y).inv ≫ (c ⊵ₗ y) ≫ (ζ n₀ y).inv) ≫ Ψ.map ((b.functor.obj n₀).map v)
        rw [Category.assoc, Category.assoc, hζ₂', ← MonoidalLeftAction.action_exchange_assoc,
          MonoidalLeftAction.actionUnitIso_inv_naturality_assoc] }, fun _ => rfl⟩
  -- the counit
  have hb₂' : ∀ (n : N) {a a' : A} (g : a ⟶ a') (y : M),
      (b.functor.obj n).map (g ⊵ₗ y) ≫ (b.balancing n a' y).inv =
        (b.balancing n a y).inv ≫ (b.functor.map (n ⊴ᵣ g)).app y := by
    intro n a a' g y
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hb₂]
  have hb₃' : ∀ (n : N) (a : A) {y y' : M} (v : y ⟶ y'),
      (b.functor.obj n).map (a ⊴ₗ v) ≫ (b.balancing n a y').inv =
        (b.balancing n a y).inv ≫ (b.functor.obj (n ⊙ᵣ a)).map v := by
    intro n a y y' v
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hb₃]
  have hF : IsRightExactLinear k (Ψ ⋙ b.functor.obj n₀) :=
    hΨ.comp (b.isRightExactBilinear.1 n₀)
  obtain ⟨ε, hε⟩ := hb.exists_natTrans hP hF (isRightExactLinear_id (k := k))
    (fun n y => (b.functor.obj n₀).map (ζ n y).hom ≫ (b.balancing n₀ (H.obj n) y).inv ≫
      (b.functor.map (ev n)).app y) (by
      intro n n' y y' f v
      change (b.functor.obj n₀).map (Ψ.map ((b.functor.map f).app y ≫
          (b.functor.obj n').map v)) ≫ (b.functor.obj n₀).map (ζ n' y').hom ≫
            (b.balancing n₀ (H.obj n') y').inv ≫ (b.functor.map (ev n')).app y' =
        ((b.functor.obj n₀).map (ζ n y).hom ≫ (b.balancing n₀ (H.obj n) y).inv ≫
          (b.functor.map (ev n)).app y) ≫ (b.functor.map f).app y ≫ (b.functor.obj n').map v
      rw [← Functor.map_comp_assoc, hζ f v, Functor.map_comp_assoc, Functor.map_comp_assoc,
        reassoc_of% hb₃' n₀ (H.obj n') v, reassoc_of% hb₂' n₀ (H.map f) y,
        (b.functor.map (ev n')).naturality v, ← NatTrans.comp_app_assoc, ← Functor.map_comp,
        hnat f, Functor.map_comp, NatTrans.comp_app]
      simp only [Category.assoc]) (by
      intro n a y
      change (b.functor.obj n₀).map (Ψ.map (b.balancing n a y).hom) ≫
          (b.functor.obj n₀).map (ζ n (a ⊙ₗ y)).hom ≫
            (b.balancing n₀ (H.obj n) (a ⊙ₗ y)).inv ≫ (b.functor.map (ev n)).app (a ⊙ₗ y) =
        ((b.functor.obj n₀).map (ζ (n ⊙ᵣ a) y).hom ≫ (b.balancing n₀ (H.obj (n ⊙ᵣ a)) y).inv ≫
          (b.functor.map (ev (n ⊙ᵣ a))).app y) ≫ (b.balancing n a y).hom
      have hpent : (b.functor.obj n₀).map (αₗ (H.obj n) a y).hom ≫
            (b.balancing n₀ (H.obj n) (a ⊙ₗ y)).inv =
          (b.balancing n₀ (H.obj n ⊗ a) y).inv ≫
            (b.functor.map (αᵣ n₀ (H.obj n) a).hom).app y ≫
              (b.balancing (n₀ ⊙ᵣ H.obj n) a y).hom := by
        rw [Iso.comp_inv_eq, Category.assoc, Category.assoc, Iso.eq_inv_comp, b.pentagon]
      rw [← Functor.map_comp_assoc, hζb, Functor.map_comp_assoc, Functor.map_comp_assoc,
        reassoc_of% hpent, ← hev n a, Functor.map_comp, Functor.map_comp, NatTrans.comp_app,
        NatTrans.comp_app]
      have hδ : (b.functor.obj n₀).map (δᵣ H n a ⊵ₗ y) ≫ (b.balancing n₀ (H.obj n ⊗ a) y).inv =
          (b.balancing n₀ (H.obj (n ⊙ᵣ a)) y).inv ≫ (b.functor.map (n₀ ⊴ᵣ δᵣ H n a)).app y :=
        hb₂' n₀ (δᵣ H n a) y
      simp only [Category.assoc]
      rw [hb₁ (ev n) a y, reassoc_of% hδ])
  -- the left triangle
  have hleft : ∀ y : M,
      (b.functor.obj n₀).map (u.app y) ≫ ε.app ((b.functor.obj n₀).obj y) = 𝟙 _ := by
    intro y
    rw [hu, hε, Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc,
      ← Functor.map_comp_assoc (b.functor.obj n₀) (ζ n₀ y).inv, Iso.inv_hom_id,
      CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% hb₂' n₀ c y,
      ← NatTrans.comp_app, ← Functor.map_comp, hc, ← b.triangle, Iso.inv_hom_id_assoc,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
  -- the right triangle, checked on the generators
  let τ : Ψ ⟶ Ψ :=
    { app := fun p => u.app (Ψ.obj p) ≫ Ψ.map (ε.app p)
      naturality := fun p p' f => by
        have h₁ : Ψ.map f ≫ u.app (Ψ.obj p') =
            u.app (Ψ.obj p) ≫ Ψ.map ((b.functor.obj n₀).map (Ψ.map f)) := u.naturality (Ψ.map f)
        have h₂ : (b.functor.obj n₀).map (Ψ.map f) ≫ ε.app p' = ε.app p ≫ f := ε.naturality f
        rw [reassoc_of% h₁, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, h₂] }
  have hτ : τ = 𝟙 Ψ := by
    refine hb.natTrans_ext hM hΨ hΨ (fun n y => ?_)
    change u.app (Ψ.obj ((b.functor.obj n).obj y)) ≫ Ψ.map (ε.app ((b.functor.obj n).obj y)) =
      𝟙 _
    have h₁ : u.app (Ψ.obj ((b.functor.obj n).obj y)) ≫
          Ψ.map ((b.functor.obj n₀).map (ζ n y).hom) =
        (ζ n y).hom ≫ (λₗ (H.obj n ⊙ₗ y)).inv ≫ (c ⊵ₗ (H.obj n ⊙ₗ y)) ≫
          (ζ n₀ (H.obj n ⊙ₗ y)).inv := by
      rw [← hu]
      exact (u.naturality (ζ n y).hom).symm
    have h₂ : (ζ n₀ (H.obj n ⊙ₗ y)).inv ≫ Ψ.map (b.balancing n₀ (H.obj n) y).inv =
        (αₗ (H.obj n₀) (H.obj n) y).inv ≫ (μᵣ H n₀ (H.obj n) ⊵ₗ y) ≫
          (ζ (n₀ ⊙ᵣ H.obj n) y).inv := by
      have h := hζb n₀ (H.obj n) y
      rw [Iso.inv_comp_eq, ← cancel_epi (Ψ.map (b.balancing n₀ (H.obj n) y).hom),
        reassoc_of% h, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
        Iso.hom_inv_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
        Functor.RightLinear.δᵣ_comp_μᵣ, MonoidalLeftAction.id_actionHomLeft, Category.id_comp,
        Iso.hom_inv_id]
    have hlu : (λₗ (H.obj n ⊙ₗ y)).inv ≫ (αₗ (𝟙_ A) (H.obj n) y).inv =
        (λ_ (H.obj n)).inv ⊵ₗ y := by
      rw [← cancel_mono ((λ_ (H.obj n)).hom ⊵ₗ y), MonoidalLeftAction.inv_hom_actionHomLeft,
        MonoidalLeftAction.leftUnitor_actionHom, Category.assoc, Iso.inv_hom_id_assoc,
        Iso.inv_hom_id]
    have h₃ : (λₗ (H.obj n ⊙ₗ y)).inv ≫ (c ⊵ₗ (H.obj n ⊙ₗ y)) ≫
        (αₗ (H.obj n₀) (H.obj n) y).inv ≫ (μᵣ H n₀ (H.obj n) ⊵ₗ y) ≫ (H.map (ev n) ⊵ₗ y) =
          𝟙 (H.obj n ⊙ₗ y) := by
      rw [MonoidalLeftAction.actionHomLeft_action, Category.assoc, Category.assoc,
        Iso.hom_inv_id_assoc, reassoc_of% hlu, ← MonoidalLeftAction.comp_actionHomLeft,
        ← MonoidalLeftAction.comp_actionHomLeft, ← MonoidalLeftAction.comp_actionHomLeft,
        hc' n, MonoidalLeftAction.id_actionHomLeft]
    rw [hε, Functor.map_comp, Functor.map_comp, reassoc_of% h₁, reassoc_of% h₂, hζ₁' (ev n) y,
      reassoc_of% h₃, Iso.hom_inv_id]
    rfl
  have hright : ∀ p : P, u.app (Ψ.obj p) ≫ Ψ.map (ε.app p) = 𝟙 (Ψ.obj p) := fun p =>
    congrArg (fun t => t.app p) hτ
  exact ⟨{ unit := u, counit := ε, left_triangle_components := hleft,
           right_triangle_components := hright }, hu⟩

/-- Let `b : N × M → P` be a relative Deligne tensor product over `A`, and let `H : N ⥤ A`
commute with the right actions and be right adjoint to `a ↦ n₀ ⊙ᵣ a`, with a counit that is
compatible with the lineators of `H`. Then a right exact linear functor `Ψ : P ⥤ M` with
isomorphisms `ζ n y : Ψ (b (n, y)) ≅ H n ⊙ₗ y`, natural in `n` and `y` and compatible with
the balancing of `b`, is right adjoint to `y ↦ b (n₀, y)`; the unit at `y` is
`y ≅ 𝟙 ⊙ₗ y ⟶ H n₀ ⊙ₗ y ≅ Ψ (b (n₀, y))`, where `𝟙 ⟶ H n₀` is the transpose of the unitor
`n₀ ⊙ᵣ 𝟙 ≅ n₀`. -/
theorem IsRelativeDeligneProduct.exists_adjunction_obj
    {b : BalancedFunctor k A N M P} (hb : IsRelativeDeligneProduct k b)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hM : ∃ a : Abelian M, a.toPreadditive = ‹Preadditive M›)
    {Ψ : P ⥤ M} (hΨ : IsRightExactLinear k Ψ)
    {H : N ⥤ A} [H.RightLinear A] {n₀ : N}
    (adj₀ : (MonoidalRightAction.curriedAction A N).flip.obj n₀ ⊣ H)
    (hadj₀ : ∀ (n : N) (a : A),
      (n₀ ⊴ᵣ δᵣ H n a) ≫ (αᵣ n₀ (H.obj n) a).hom ≫ (adj₀.counit.app n ⊵ᵣ a) =
        adj₀.counit.app (n ⊙ᵣ a))
    (ζ : ∀ (n : N) (y : M), Ψ.obj ((b.functor.obj n).obj y) ≅ H.obj n ⊙ₗ y)
    (hζ : ∀ {n n' : N} {y y' : M} (f : n ⟶ n') (v : y ⟶ y'),
      Ψ.map ((b.functor.map f).app y ≫ (b.functor.obj n').map v) ≫ (ζ n' y').hom =
        (ζ n y).hom ≫ (H.map f ⊵ₗ y) ≫ (H.obj n' ⊴ₗ v))
    (hζb : ∀ (n : N) (a : A) (y : M),
      Ψ.map (b.balancing n a y).hom ≫ (ζ n (a ⊙ₗ y)).hom =
        (ζ (n ⊙ᵣ a) y).hom ≫ (δᵣ H n a ⊵ₗ y) ≫ (αₗ (H.obj n) a y).hom) :
    ∃ adj : b.functor.obj n₀ ⊣ Ψ, ∀ y : M,
      adj.unit.app y =
        (λₗ y).inv ≫ ((adj₀.unit.app (𝟙_ A) ≫ H.map (ρᵣ n₀).hom) ⊵ₗ y) ≫ (ζ n₀ y).inv := by
  have hnat : ∀ {n n' : N} (f : n ⟶ n'),
      n₀ ⊴ᵣ H.map f ≫ adj₀.counit.app n' = adj₀.counit.app n ≫ f :=
    fun f => adj₀.counit.naturality f
  have hinj : ∀ {a : A} {n : N} (f g : a ⟶ H.obj n),
      n₀ ⊴ᵣ f ≫ adj₀.counit.app n = n₀ ⊴ᵣ g ≫ adj₀.counit.app n → f = g := by
    intro a n f g h
    apply (adj₀.homEquiv a n).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact h
  have hc : n₀ ⊴ᵣ (adj₀.unit.app (𝟙_ A) ≫ H.map (ρᵣ[A] n₀).hom) ≫ adj₀.counit.app n₀ =
      (ρᵣ[A] n₀).hom :=
    actionHomRight_comp_map_rightUnitor_comp (fun n => adj₀.counit.app n) hnat
      (adj₀.unit.app (𝟙_ A)) (adj₀.left_triangle_components (𝟙_ A))
  exact hb.exists_adjunction_obj_of_counit hP hM hΨ (fun n => adj₀.counit.app n) hnat hadj₀
    (adj₀.unit.app (𝟙_ A) ≫ H.map (ρᵣ[A] n₀).hom) hc
    (whiskerRight_comp_μᵣ_comp_map (fun n => adj₀.counit.app n) hnat hadj₀ hinj _ hc) ζ hζ hζb

end TensorCat
