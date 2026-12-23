/-
The adjunction between tensoring with an object and a right exact functor that is given, at
the generators of a relative Deligne tensor product, by an action.
-/
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.InducedTransformationExistence

/-!
# An adjunction out of a relative Deligne tensor product

Let `A` act on `N` from the right and on `M` from the left, let `b : N × M → P` be a relative
Deligne tensor product over `A`, and fix an object `x₀` of `M`. Suppose that the functor
`a ↦ a ⊙ₗ x₀` from `A` to `M` has a right adjoint `H` that is left `A`-linear, with a counit
compatible with the lineator of `H`. Let `Ψ : P ⥤ N` be a right exact linear functor with
isomorphisms `ζ n y : Ψ (b (n, y)) ≅ n ⊙ᵣ H y` that are natural in `n` and `y` and compatible
with the balancing. Then the functor `n ↦ b (n, x₀)` is left adjoint to `Ψ`.

* `TensorCat.leftAction_coev_comp_ev`, `TensorCat.coev_comp_map_ev`: the two zigzag
  identities of the pairing `H y ⊙ₗ x₀ ⟶ y` and the copairing `𝟙_ A ⟶ H x₀` that the
  adjunction `(- ⊙ₗ x₀) ⊣ H` gives.
* `TensorCat.IsRelativeDeligneProduct.exists_adjunction_of_pairing`: the adjunction, from a
  pairing and a copairing that satisfy the two zigzag identities: the unit is the copairing
  carried across `ζ`, and the counit is prescribed at the objects `b (n, y)`, where it moves
  `H y` across the balancing and evaluates.
* `TensorCat.IsRelativeDeligneProduct.exists_adjunction_flip_obj`: the adjunction, from the
  adjunction `(- ⊙ₗ x₀) ⊣ H`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open Functor.LaxLeftLinear Functor.OplaxLeftLinear

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]
variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction A M]
variable {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalRightAction A N]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P]

section Pairing

variable {H : M ⥤ A} {x₀ : M}

omit [Preadditive M] in
/-- The first zigzag identity of a pairing `ev y : H y ⊙ₗ x₀ ⟶ y`, natural in `y`, with a
morphism `u : 𝟙_ A ⟶ H (𝟙_ A ⊙ₗ x₀)` such that `(u ⊵ₗ x₀) ≫ ev (𝟙_ A ⊙ₗ x₀)` is the identity
(a unit and a counit of an adjunction `(- ⊙ₗ x₀) ⊣ H`): the copairing `𝟙_ A ⟶ H x₀`, which is
`u` followed by the image of the unitor `𝟙_ A ⊙ₗ x₀ ≅ x₀`, acts on `x₀` and is then evaluated
to the unitor of the action. -/
theorem leftAction_coev_comp_ev {u : 𝟙_ A ⟶ H.obj (𝟙_ A ⊙ₗ x₀)}
    {ev : ∀ y : M, H.obj y ⊙ₗ x₀ ⟶ y}
    (hev : ∀ {y y' : M} (f : y ⟶ y'), (H.map f ⊵ₗ x₀) ≫ ev y' = ev y ≫ f)
    (hu : (u ⊵ₗ x₀) ≫ ev (𝟙_ A ⊙ₗ x₀) = 𝟙 (𝟙_ A ⊙ₗ x₀)) :
    ((u ≫ H.map (λₗ x₀).hom) ⊵ₗ x₀) ≫ ev x₀ = (λₗ x₀).hom := by
  rw [MonoidalLeftAction.comp_actionHomLeft, Category.assoc, hev, reassoc_of% hu]

variable [H.LeftLinear A]

omit [Preadditive M] in
/-- The second zigzag identity of a pairing `ev y : H y ⊙ₗ x₀ ⟶ y` and a copairing
`η : 𝟙_ A ⟶ H x₀`, for a left `A`-linear functor `H : M ⥤ A`: the composite
`H y ≅ H y ⊗ 𝟙_ A ⟶ H y ⊗ H x₀ ≅ H (H y ⊙ₗ x₀) ⟶ H y` of `η`, the lineator of `H` and the
image of `ev y` is the identity. It holds when `ev` is natural and compatible with the
lineator of `H`, the first zigzag identity `(η ⊵ₗ x₀) ≫ ev x₀ = λₗ x₀` holds, and a morphism
`g` into `H y` is determined by `(g ⊵ₗ x₀) ≫ ev y`. -/
theorem coev_comp_map_ev {η : 𝟙_ A ⟶ H.obj x₀} {ev : ∀ y : M, H.obj y ⊙ₗ x₀ ⟶ y}
    (hev : ∀ {y y' : M} (f : y ⟶ y'), (H.map f ⊵ₗ x₀) ≫ ev y' = ev y ≫ f)
    (hadj : ∀ (a : A) (y : M),
      (δₗ H a y ⊵ₗ x₀) ≫ (αₗ a (H.obj y) x₀).hom ≫ (a ⊴ₗ ev y) = ev (a ⊙ₗ y))
    (hη : (η ⊵ₗ x₀) ≫ ev x₀ = (λₗ x₀).hom)
    (hinj : ∀ {a : A} {y : M} {g g' : a ⟶ H.obj y},
      (g ⊵ₗ x₀) ≫ ev y = (g' ⊵ₗ x₀) ≫ ev y → g = g') (y : M) :
    (ρ_ (H.obj y)).inv ≫ (H.obj y ◁ η) ≫ μₗ H (H.obj y) x₀ ≫ H.map (ev y) = 𝟙 (H.obj y) := by
  have h2 : (μₗ H (H.obj y) x₀ ⊵ₗ x₀) ≫ ev (H.obj y ⊙ₗ x₀) =
      (αₗ (H.obj y) (H.obj x₀) x₀).hom ≫ (H.obj y ⊴ₗ ev x₀) := by
    rw [← hadj (H.obj y) x₀, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
      Functor.LeftLinear.μₗ_comp_δₗ, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  have h3 : ((H.obj y ◁ η) ⊵ₗ x₀) ≫ (αₗ (H.obj y) (H.obj x₀) x₀).hom =
      (αₗ (H.obj y) (𝟙_ A) x₀).hom ≫ (H.obj y ⊴ₗ (η ⊵ₗ x₀)) := by
    rw [MonoidalLeftAction.whiskerLeft_actionHomLeft, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  have h4 : (H.obj y ⊴ₗ (η ⊵ₗ x₀)) ≫ (H.obj y ⊴ₗ ev x₀) = H.obj y ⊴ₗ (λₗ x₀).hom := by
    rw [← MonoidalLeftAction.actionHomRight_comp, hη]
  have h5 : ((ρ_ (H.obj y)).inv ⊵ₗ x₀) ≫ (αₗ (H.obj y) (𝟙_ A) x₀).hom ≫
      (H.obj y ⊴ₗ (λₗ x₀).hom) = 𝟙 _ := by
    rw [← MonoidalLeftAction.rightUnitor_actionHom, ← MonoidalLeftAction.comp_actionHomLeft,
      Iso.inv_hom_id, MonoidalLeftAction.id_actionHomLeft]
  apply hinj
  simp only [MonoidalLeftAction.comp_actionHomLeft, Category.assoc,
    MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
  rw [hev, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, reassoc_of% h5]

end Pairing

/-- Let `b : N × M → P` be a relative Deligne tensor product over `A`, let `H : M ⥤ A` be a
left `A`-linear functor and `x₀` an object of `M`, with a pairing `ev y : H y ⊙ₗ x₀ ⟶ y`,
natural in `y` and compatible with the lineator of `H`, and a copairing `η : 𝟙_ A ⟶ H x₀`
that satisfy the two zigzag identities. Let `Ψ : P ⥤ N` be a right exact linear functor with
isomorphisms `ζ n y : Ψ (b (n, y)) ≅ n ⊙ᵣ H y`, natural in `n` and `y` and compatible with the
balancing of `b` and the lineator of `H`. Then `n ↦ b (n, x₀)` is left adjoint to `Ψ`, with
the unit `n ≅ n ⊙ᵣ 𝟙_ A ⟶ n ⊙ᵣ H x₀ ≅ Ψ (b (n, x₀))`.

The counit is the natural transformation with the components
`b (Ψ (b (n, y)), x₀) ≅ b (n ⊙ᵣ H y, x₀) ≅ b (n, H y ⊙ₗ x₀) ⟶ b (n, y)` at the objects
`b (n, y)`; the first triangle identity is the first zigzag identity, and the second one is
checked at the objects `b (n, y)`, where it is the second zigzag identity. -/
theorem IsRelativeDeligneProduct.exists_adjunction_of_pairing
    {b : BalancedFunctor k A N M P} (hb : IsRelativeDeligneProduct k b)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hN : ∃ a : Abelian N, a.toPreadditive = ‹Preadditive N›)
    {Ψ : P ⥤ N} (hΨ : IsRightExactLinear k Ψ)
    {H : M ⥤ A} [H.LeftLinear A] {x₀ : M}
    (η : 𝟙_ A ⟶ H.obj x₀) (ev : ∀ y : M, H.obj y ⊙ₗ x₀ ⟶ y)
    (hev : ∀ {y y' : M} (f : y ⟶ y'), (H.map f ⊵ₗ x₀) ≫ ev y' = ev y ≫ f)
    (hadj : ∀ (a : A) (y : M),
      (δₗ H a y ⊵ₗ x₀) ≫ (αₗ a (H.obj y) x₀).hom ≫ (a ⊴ₗ ev y) = ev (a ⊙ₗ y))
    (hη : (η ⊵ₗ x₀) ≫ ev x₀ = (λₗ x₀).hom)
    (hη' : ∀ y : M,
      (ρ_ (H.obj y)).inv ≫ (H.obj y ◁ η) ≫ μₗ H (H.obj y) x₀ ≫ H.map (ev y) = 𝟙 (H.obj y))
    (ζ : ∀ (n : N) (y : M), Ψ.obj ((b.functor.obj n).obj y) ≅ n ⊙ᵣ H.obj y)
    (hζ : ∀ {n n' : N} {y y' : M} (f : n ⟶ n') (v : y ⟶ y'),
      Ψ.map ((b.functor.map f).app y ≫ (b.functor.obj n').map v) ≫ (ζ n' y').hom =
        (ζ n y).hom ≫ (f ⊵ᵣ H.obj y) ≫ (n' ⊴ᵣ H.map v))
    (hζb : ∀ (n : N) (a : A) (y : M),
      Ψ.map (b.balancing n a y).hom ≫ (ζ n (a ⊙ₗ y)).hom ≫ (n ⊴ᵣ δₗ H a y) =
        (ζ (n ⊙ᵣ a) y).hom ≫ (αᵣ n a (H.obj y)).inv) :
    ∃ adj : b.functor.flip.obj x₀ ⊣ Ψ, ∀ n : N,
      adj.unit.app n = (ρᵣ n).inv ≫ (n ⊴ᵣ η) ≫ (ζ n x₀).inv := by
  have hζ₁ : ∀ {n n' : N} (f : n ⟶ n') (y : M),
      Ψ.map ((b.functor.map f).app y) ≫ (ζ n' y).hom = (ζ n y).hom ≫ (f ⊵ᵣ H.obj y) := by
    intro n n' f y
    simpa using hζ f (𝟙 y)
  have hζ₂ : ∀ (n : N) {y y' : M} (v : y ⟶ y'),
      Ψ.map ((b.functor.obj n).map v) ≫ (ζ n y').hom = (ζ n y).hom ≫ (n ⊴ᵣ H.map v) := by
    intro n y y' v
    simpa using hζ (𝟙 n) v
  -- the balancing moves a morphism of `A` from one variable to the other
  have hbal₁ : ∀ (n : N) {a a' : A} (g : a ⟶ a') (y : M),
      (b.functor.map (n ⊴ᵣ g)).app y ≫ (b.balancing n a' y).hom =
        (b.balancing n a y).hom ≫ (b.functor.obj n).map (g ⊵ₗ y) := by
    intro n a a' g y
    simpa using b.balancing_naturality (𝟙 n) g (𝟙 y)
  have hbal₂ : ∀ (n : N) (a : A) {y y' : M} (v : y ⟶ y'),
      (b.functor.obj (n ⊙ᵣ a)).map v ≫ (b.balancing n a y').hom =
        (b.balancing n a y).hom ≫ (b.functor.obj n).map (a ⊴ₗ v) := by
    intro n a y y' v
    simpa using b.balancing_naturality (𝟙 n) (𝟙 a) v
  have hbal₃ : ∀ {n n' : N} (f : n ⟶ n') (a : A) (y : M),
      (b.functor.map (f ⊵ᵣ a)).app y ≫ (b.balancing n' a y).hom =
        (b.balancing n a y).hom ≫ (b.functor.map f).app (a ⊙ₗ y) := by
    intro n n' f a y
    simpa using b.balancing_naturality f (𝟙 a) (𝟙 y)
  have hζb' : ∀ (n : N) (a : A) (y : M),
      Ψ.map (b.balancing n a y).hom ≫ (ζ n (a ⊙ₗ y)).hom =
        (ζ (n ⊙ᵣ a) y).hom ≫ (αᵣ n a (H.obj y)).inv ≫ (n ⊴ᵣ μₗ H a y) := by
    intro n a y
    rw [← reassoc_of% (hζb n a y), ← MonoidalRightAction.actionHomRight_comp,
      Functor.LeftLinear.δₗ_comp_μₗ, MonoidalRightAction.actionHomRight_id, Category.comp_id]
  -- the unit
  obtain ⟨u, hu⟩ : ∃ u : 𝟭 N ⟶ b.functor.flip.obj x₀ ⋙ Ψ,
      ∀ n : N, u.app n = (ρᵣ n).inv ≫ (n ⊴ᵣ η) ≫ (ζ n x₀).inv :=
    ⟨{ app := fun n => (ρᵣ n).inv ≫ (n ⊴ᵣ η) ≫ (ζ n x₀).inv
       naturality := fun n n' f => by
         change f ≫ (ρᵣ n').inv ≫ (n' ⊴ᵣ η) ≫ (ζ n' x₀).inv =
           ((ρᵣ n).inv ≫ (n ⊴ᵣ η) ≫ (ζ n x₀).inv) ≫ Ψ.map ((b.functor.map f).app x₀)
         have h1 : (ζ n x₀).inv ≫ Ψ.map ((b.functor.map f).app x₀) =
             (f ⊵ᵣ H.obj x₀) ≫ (ζ n' x₀).inv := by
           rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
           exact hζ₁ f x₀
         have h2 : (n ⊴ᵣ η) ≫ (f ⊵ᵣ H.obj x₀) = (f ⊵ᵣ 𝟙_ A) ≫ (n' ⊴ᵣ η) :=
           MonoidalRightAction.action_exchange f η
         have h3 : f ≫ (ρᵣ n').inv = (ρᵣ n).inv ≫ (f ⊵ᵣ 𝟙_ A) :=
           (MonoidalRightAction.actionUnitIso_inv_naturality f).symm
         simp only [Category.assoc]
         rw [h1, reassoc_of% h2, reassoc_of% h3] }, fun _ => rfl⟩
  have hu' : ∀ {n n' : N} (f : n ⟶ n'),
      f ≫ u.app n' = u.app n ≫ Ψ.map ((b.functor.map f).app x₀) := fun f => u.naturality f
  -- the counit at the objects `b (n, y)`
  let θ : ∀ (n : N) (y : M), (Ψ ⋙ b.functor.flip.obj x₀).obj ((b.functor.obj n).obj y) ⟶
      (𝟭 P).obj ((b.functor.obj n).obj y) := fun n y =>
    (b.functor.map (ζ n y).hom).app x₀ ≫ (b.balancing n (H.obj y) x₀).hom ≫
      (b.functor.obj n).map (ev y)
  obtain ⟨ε, hε⟩ := hb.exists_natTrans hP (H := Ψ ⋙ b.functor.flip.obj x₀) (H' := 𝟭 P)
    (hΨ.comp (b.isRightExactBilinear.2 x₀)) isRightExactLinear_id θ
    (by
      intro n n' y y' f v
      change (b.functor.map (Ψ.map ((b.functor.map f).app y ≫ (b.functor.obj n').map v))).app x₀ ≫
          (b.functor.map (ζ n' y').hom).app x₀ ≫ (b.balancing n' (H.obj y') x₀).hom ≫
            (b.functor.obj n').map (ev y') =
        ((b.functor.map (ζ n y).hom).app x₀ ≫ (b.balancing n (H.obj y) x₀).hom ≫
          (b.functor.obj n).map (ev y)) ≫ (b.functor.map f).app y ≫ (b.functor.obj n').map v
      have h1 : (b.functor.map
            (Ψ.map ((b.functor.map f).app y ≫ (b.functor.obj n').map v))).app x₀ ≫
          (b.functor.map (ζ n' y').hom).app x₀ =
          (b.functor.map (ζ n y).hom).app x₀ ≫ (b.functor.map (f ⊵ᵣ H.obj y)).app x₀ ≫
            (b.functor.map (n' ⊴ᵣ H.map v)).app x₀ := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, hζ f v]
        simp only [Functor.map_comp, NatTrans.comp_app]
      have h2 : (b.functor.obj n').map (H.map v ⊵ₗ x₀) ≫ (b.functor.obj n').map (ev y') =
          (b.functor.obj n').map (ev y) ≫ (b.functor.obj n').map v := by
        rw [← Functor.map_comp, ← Functor.map_comp, hev v]
      have h3 : (b.functor.map f).app (H.obj y ⊙ₗ x₀) ≫ (b.functor.obj n').map (ev y) =
          (b.functor.obj n).map (ev y) ≫ (b.functor.map f).app y :=
        ((b.functor.map f).naturality (ev y)).symm
      simp only [Category.assoc]
      rw [reassoc_of% h1, reassoc_of% (hbal₁ n' (H.map v) x₀), h2,
        reassoc_of% (hbal₃ f (H.obj y) x₀), reassoc_of% h3])
    (by
      intro n a y
      change (b.functor.map (Ψ.map (b.balancing n a y).hom)).app x₀ ≫
          (b.functor.map (ζ n (a ⊙ₗ y)).hom).app x₀ ≫ (b.balancing n (H.obj (a ⊙ₗ y)) x₀).hom ≫
            (b.functor.obj n).map (ev (a ⊙ₗ y)) =
        ((b.functor.map (ζ (n ⊙ᵣ a) y).hom).app x₀ ≫ (b.balancing (n ⊙ᵣ a) (H.obj y) x₀).hom ≫
          (b.functor.obj (n ⊙ᵣ a)).map (ev y)) ≫ (b.balancing n a y).hom
      have k1' : (b.functor.map (Ψ.map (b.balancing n a y).hom)).app x₀ ≫
          (b.functor.map (ζ n (a ⊙ₗ y)).hom).app x₀ =
          (b.functor.map (ζ (n ⊙ᵣ a) y).hom).app x₀ ≫
            (b.functor.map (αᵣ n a (H.obj y)).inv).app x₀ ≫
              (b.functor.map (n ⊴ᵣ μₗ H a y)).app x₀ := by
        rw [← NatTrans.comp_app, ← Functor.map_comp, hζb' n a y]
        simp only [Functor.map_comp, NatTrans.comp_app]
      have k3 : (b.functor.obj n).map (μₗ H a y ⊵ₗ x₀) ≫ (b.functor.obj n).map (ev (a ⊙ₗ y)) =
          (b.functor.obj n).map (αₗ a (H.obj y) x₀).hom ≫ (b.functor.obj n).map (a ⊴ₗ ev y) := by
        rw [← Functor.map_comp, ← Functor.map_comp, ← hadj a y,
          ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.LeftLinear.μₗ_comp_δₗ,
          MonoidalLeftAction.id_actionHomLeft, Category.id_comp]
      have k4 : (b.functor.map (αᵣ n a (H.obj y)).inv).app x₀ ≫
          (b.balancing n (a ⊙ₗ H.obj y) x₀).hom ≫ (b.functor.obj n).map (αₗ a (H.obj y) x₀).hom =
          (b.balancing (n ⊙ᵣ a) (H.obj y) x₀).hom ≫ (b.balancing n a (H.obj y ⊙ₗ x₀)).hom := by
        have h : (b.balancing n (a ⊙ₗ H.obj y) x₀).hom ≫
            (b.functor.obj n).map (αₗ a (H.obj y) x₀).hom =
            (b.functor.map (αᵣ n a (H.obj y)).hom).app x₀ ≫
              (b.balancing (n ⊙ᵣ a) (H.obj y) x₀).hom ≫ (b.balancing n a (H.obj y ⊙ₗ x₀)).hom :=
          (b.pentagon n a (H.obj y) x₀).symm
        rw [h, ← NatTrans.comp_app_assoc, ← Functor.map_comp, Iso.inv_hom_id,
          CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp]
      simp only [Category.assoc]
      rw [reassoc_of% k1', reassoc_of% (hbal₁ n (μₗ H a y) x₀), k3, reassoc_of% k4,
        ← hbal₂ n a (ev y)])
  -- the left triangle
  have hleft : ∀ n : N,
      (b.functor.map (u.app n)).app x₀ ≫ ε.app ((b.functor.obj n).obj x₀) =
        𝟙 ((b.functor.obj n).obj x₀) := by
    intro n
    rw [hε n x₀, hu n]
    change (b.functor.map ((ρᵣ n).inv ≫ (n ⊴ᵣ η) ≫ (ζ n x₀).inv)).app x₀ ≫
      (b.functor.map (ζ n x₀).hom).app x₀ ≫ (b.balancing n (H.obj x₀) x₀).hom ≫
        (b.functor.obj n).map (ev x₀) = 𝟙 _
    have h1 : (b.functor.map ((ρᵣ n).inv ≫ (n ⊴ᵣ η) ≫ (ζ n x₀).inv)).app x₀ ≫
        (b.functor.map (ζ n x₀).hom).app x₀ =
        (b.functor.map (ρᵣ n).inv).app x₀ ≫ (b.functor.map (n ⊴ᵣ η)).app x₀ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Functor.map_comp,
        NatTrans.comp_app]
    have h2 : (b.functor.obj n).map (η ⊵ₗ x₀) ≫ (b.functor.obj n).map (ev x₀) =
        (b.functor.obj n).map (λₗ x₀).hom := by
      rw [← Functor.map_comp, hη]
    rw [reassoc_of% h1, reassoc_of% (hbal₁ n η x₀), h2, b.triangle n x₀, ← NatTrans.comp_app,
      ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id, NatTrans.id_app]
  -- the right triangle, checked at the objects `b (n, y)`
  have hright : ∀ p : P, u.app (Ψ.obj p) ≫ Ψ.map (ε.app p) = 𝟙 (Ψ.obj p) := by
    let τ : Ψ ⟶ Ψ :=
      { app := fun p => u.app (Ψ.obj p) ≫ Ψ.map (ε.app p)
        naturality := fun p p' f => by
          have h2 : (b.functor.map (Ψ.map f)).app x₀ ≫ ε.app p' = ε.app p ≫ f :=
            ε.naturality f
          rw [reassoc_of% (hu' (Ψ.map f)), Category.assoc, ← Functor.map_comp,
            ← Functor.map_comp, h2] }
    have hτ : τ = 𝟙 Ψ := by
      refine hb.natTrans_ext hN hΨ hΨ (fun n y => ?_)
      change u.app (Ψ.obj ((b.functor.obj n).obj y)) ≫
        Ψ.map (ε.app ((b.functor.obj n).obj y)) = 𝟙 _
      rw [hε n y]
      change u.app (Ψ.obj ((b.functor.obj n).obj y)) ≫
        Ψ.map ((b.functor.map (ζ n y).hom).app x₀ ≫ (b.balancing n (H.obj y) x₀).hom ≫
          (b.functor.obj n).map (ev y)) = 𝟙 (Ψ.obj ((b.functor.obj n).obj y))
      have h0 : u.app (Ψ.obj ((b.functor.obj n).obj y)) ≫
          Ψ.map ((b.functor.map (ζ n y).hom).app x₀) =
          (ζ n y).hom ≫ (ρᵣ (n ⊙ᵣ H.obj y)).inv ≫ ((n ⊙ᵣ H.obj y) ⊴ᵣ η) ≫
            (ζ (n ⊙ᵣ H.obj y) x₀).inv := by
        rw [← hu' (ζ n y).hom, hu]
      have m1 : (ζ (n ⊙ᵣ H.obj y) x₀).inv ≫ Ψ.map (b.balancing n (H.obj y) x₀).hom =
          (αᵣ n (H.obj y) (H.obj x₀)).inv ≫ (n ⊴ᵣ μₗ H (H.obj y) x₀) ≫
            (ζ n (H.obj y ⊙ₗ x₀)).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, ← Category.assoc, Iso.eq_comp_inv, Category.assoc]
        exact hζb' n (H.obj y) x₀
      have m2 : (ζ n (H.obj y ⊙ₗ x₀)).inv ≫ Ψ.map ((b.functor.obj n).map (ev y)) =
          (n ⊴ᵣ H.map (ev y)) ≫ (ζ n y).inv := by
        rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv]
        exact hζ₂ n (ev y)
      have m3 : (ρᵣ (n ⊙ᵣ H.obj y)).inv ≫ ((n ⊙ᵣ H.obj y) ⊴ᵣ η) ≫
          (αᵣ n (H.obj y) (H.obj x₀)).inv = n ⊴ᵣ ((ρ_ (H.obj y)).inv ≫ (H.obj y ◁ η)) := by
        have e1 : n ⊴ᵣ (ρ_ (H.obj y)).inv =
            (ρᵣ (n ⊙ᵣ H.obj y)).inv ≫ (αᵣ n (H.obj y) (𝟙_ A)).inv := by
          rw [← cancel_mono (n ⊴ᵣ (ρ_ (H.obj y)).hom), ← MonoidalRightAction.actionHomRight_comp,
            Iso.inv_hom_id, MonoidalRightAction.actionHomRight_id,
            MonoidalRightAction.actionHom_rightUnitor]
          simp
        rw [MonoidalRightAction.actionHomRight_comp, e1,
          MonoidalRightAction.whiskerRight_actionHomLeft]
        simp
      simp only [Functor.map_comp]
      rw [reassoc_of% h0, reassoc_of% m1, m2, reassoc_of% m3,
        ← MonoidalRightAction.actionHomRight_comp_assoc,
        ← MonoidalRightAction.actionHomRight_comp_assoc]
      simp only [Category.assoc]
      rw [hη' y, MonoidalRightAction.actionHomRight_id, Category.id_comp, Iso.hom_inv_id]
    intro p
    exact congrArg (fun t : Ψ ⟶ Ψ => t.app p) hτ
  refine ⟨Adjunction.mkOfUnitCounit
    { unit := u
      counit := ε
      left_triangle := by
        ext n
        simpa using hleft n
      right_triangle := by
        ext p
        simpa using hright p }, hu⟩

/-- Let `b : N × M → P` be a relative Deligne tensor product over `A` and `x₀` an object of
`M` such that `a ↦ a ⊙ₗ x₀` has a right adjoint `H : M ⥤ A` that is left `A`-linear, the
counit `H y ⊙ₗ x₀ ⟶ y` being compatible with the lineator of `H`. Let `Ψ : P ⥤ N` be a right
exact linear functor with isomorphisms `ζ n y : Ψ (b (n, y)) ≅ n ⊙ᵣ H y`, natural in `n` and
`y` and compatible with the balancing of `b` and the lineator of `H`. Then `n ↦ b (n, x₀)` is
left adjoint to `Ψ`, with the unit `n ≅ n ⊙ᵣ 𝟙_ A ⟶ n ⊙ᵣ H x₀ ≅ Ψ (b (n, x₀))` given by the
copairing `𝟙_ A ⟶ H (𝟙_ A ⊙ₗ x₀) ≅ H x₀` of the adjunction. -/
theorem IsRelativeDeligneProduct.exists_adjunction_flip_obj
    {b : BalancedFunctor k A N M P} (hb : IsRelativeDeligneProduct k b)
    (hP : ∃ a : Abelian P, a.toPreadditive = ‹Preadditive P›)
    (hN : ∃ a : Abelian N, a.toPreadditive = ‹Preadditive N›)
    {Ψ : P ⥤ N} (hΨ : IsRightExactLinear k Ψ)
    {H : M ⥤ A} [H.LeftLinear A] {x₀ : M}
    (adj₀ : (MonoidalLeftAction.curriedAction A M).flip.obj x₀ ⊣ H)
    (hadj₀ : ∀ (a : A) (y : M),
      (δₗ H a y ⊵ₗ x₀) ≫ (αₗ a (H.obj y) x₀).hom ≫ (a ⊴ₗ adj₀.counit.app y) =
        adj₀.counit.app (a ⊙ₗ y))
    (ζ : ∀ (n : N) (y : M), Ψ.obj ((b.functor.obj n).obj y) ≅ n ⊙ᵣ H.obj y)
    (hζ : ∀ {n n' : N} {y y' : M} (f : n ⟶ n') (v : y ⟶ y'),
      Ψ.map ((b.functor.map f).app y ≫ (b.functor.obj n').map v) ≫ (ζ n' y').hom =
        (ζ n y).hom ≫ (f ⊵ᵣ H.obj y) ≫ (n' ⊴ᵣ H.map v))
    (hζb : ∀ (n : N) (a : A) (y : M),
      Ψ.map (b.balancing n a y).hom ≫ (ζ n (a ⊙ₗ y)).hom ≫ (n ⊴ᵣ δₗ H a y) =
        (ζ (n ⊙ᵣ a) y).hom ≫ (αᵣ n a (H.obj y)).inv) :
    ∃ adj : b.functor.flip.obj x₀ ⊣ Ψ, ∀ n : N,
      adj.unit.app n =
        (ρᵣ n).inv ≫ (n ⊴ᵣ (adj₀.unit.app (𝟙_ A) ≫ H.map (λₗ x₀).hom)) ≫ (ζ n x₀).inv := by
  have hev : ∀ {y y' : M} (f : y ⟶ y'),
      (H.map f ⊵ₗ x₀) ≫ adj₀.counit.app y' = adj₀.counit.app y ≫ f :=
    fun f => adj₀.counit.naturality f
  have hu : (adj₀.unit.app (𝟙_ A) ⊵ₗ x₀) ≫ adj₀.counit.app (𝟙_ A ⊙ₗ x₀) = 𝟙 (𝟙_ A ⊙ₗ x₀) :=
    adj₀.left_triangle_components (𝟙_ A)
  have hη := leftAction_coev_comp_ev (ev := fun y => adj₀.counit.app y) hev hu
  have hinj : ∀ {a : A} {y : M} {g g' : a ⟶ H.obj y},
      (g ⊵ₗ x₀) ≫ adj₀.counit.app y = (g' ⊵ₗ x₀) ≫ adj₀.counit.app y → g = g' := by
    intro a y g g' h
    apply (adj₀.homEquiv a y).symm.injective
    rw [Adjunction.homEquiv_counit, Adjunction.homEquiv_counit]
    exact h
  exact hb.exists_adjunction_of_pairing hP hN hΨ _ (fun y => adj₀.counit.app y) hev hadj₀ hη
    (coev_comp_map_ev hev hadj₀ hη hinj) ζ hζ hζb

end TensorCat
