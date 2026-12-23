/-
The half-braiding of the central structure of a central action functor.
-/
import Canon.Lemmas.PrTensor.CenterComposite

/-!
# The half-braiding of a central action functor

Let `L : A₁ ⥤ Center M` and `Ρ : A ⥤ Center M` be functors to the Drinfeld centre of a
monoidal category `M`, the second one monoidal, and `e : L a₁ ⊗ Ρ a ≅ T (a₁, a)` a natural
isomorphism in the centre. Under `PrTensorLemmas.centerCentralIso`, the half-braiding of
`T (a₁, a)` with `c ⊙ᵣ d = c ⊗ Ρ d` is the pair of the half-braiding of `L a₁` with `c` and
of an isomorphism `a ⊗ d ≅ d ⊗ a` that `Ρ` carries to the braiding of the centre, when the
images of `L` and `Ρ` centralize each other:
`PrTensorLemmas.centerCentralIso_halfBraiding`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalRightAction

universe v₁ v₂ v₃ u₁ u₂ u₃

section

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]

/-- Four crossings of two strands `l`, `x` over two strands `c`, `y` in a monoidal category.
On the left `x` crosses `c` and `y`, then `l` crosses `c` and `y`. On the right `x` crosses
`c`, and the crossing of `l` over `c` is moved before the last two factors of the crossing
`m ≫ r ≫ n` of `x` over `y`, which lies on disjoint strands; then `l` crosses `y`. The right
side is bracketed as the composite of the tensor constraints of the action of the Drinfeld
centre to which it is applied. -/
theorem four_crossings {l x c y z z' t : M} (lc : l ⊗ c ⟶ c ⊗ l) (xc : x ⊗ c ⟶ c ⊗ x)
    (ly : l ⊗ y ⟶ y ⊗ l) (m : x ⊗ y ⟶ z) (r : z ⟶ z') (n : z' ⟶ y ⊗ x)
    (f : (c ⊗ y) ⊗ (l ⊗ x) ⟶ t) :
    ((α_ l x (c ⊗ y)).hom ≫
        (l ◁ ((α_ x c y).inv ≫ (xc ▷ y) ≫ (α_ c x y).hom ≫ (c ◁ (m ≫ r ≫ n)) ≫
          (α_ c y x).inv)) ≫
        (α_ l (c ⊗ y) x).inv ≫
        (((α_ l c y).inv ≫ (lc ▷ y) ≫ (α_ c l y).hom ≫ (c ◁ ly) ≫ (α_ c y l).inv) ▷ x) ≫
        (α_ (c ⊗ y) l x).hom) ≫ f =
      (((α_ l x (c ⊗ y)).hom ≫ (l ◁ (α_ x c y).inv) ≫ (l ◁ xc ▷ y) ≫ (l ◁ (α_ c x y).hom) ≫
          (α_ l c (x ⊗ y)).inv) ≫ ((l ⊗ c) ◁ m)) ≫
        ((lc ▷ z) ≫ ((c ⊗ l) ◁ r)) ≫
        (((c ⊗ l) ◁ n) ≫ (α_ c l (y ⊗ x)).hom ≫ (c ◁ (α_ l y x).inv) ≫ (c ◁ ly ▷ x) ≫
          (c ◁ (α_ y l x).hom) ≫ (α_ c y (l ⊗ x)).inv) ≫ f := by
  calc _ = 𝟙 _ ⊗≫ (l ◁ xc ▷ y) ⊗≫
        ((l ⊗ c) ◁ m ≫ (l ⊗ c) ◁ r ≫ (l ⊗ c) ◁ n ≫ lc ▷ (y ⊗ x)) ⊗≫ (c ◁ ly ▷ x) ⊗≫ f := by
        monoidal
    _ = 𝟙 _ ⊗≫ (l ◁ xc ▷ y) ⊗≫
        ((l ⊗ c) ◁ m ≫ lc ▷ z ≫ (c ⊗ l) ◁ r ≫ (c ⊗ l) ◁ n) ⊗≫ (c ◁ ly ▷ x) ⊗≫ f := by
        rw [whisker_exchange, whisker_exchange_assoc]
    _ = _ := by monoidal

/-- Let `g : X ⊗ Y ⟶ Z` be a morphism of the Drinfeld centre of `M`, let `c` be an object
of `M` and `W` an object of the centre such that the half-braidings of `X` and `W` with each
other are mutually inverse. The half-braiding of `Z` with `c ⊗ W`, carried along `g`, is
the composite of the constraint `actCenterμ` (`Y` crosses `c`), the half-braiding of `X`
with `c`, the half-braiding of `Y` with `W`, here factored as `m ≫ r ≫ n`, and the
constraint `actCenterδ` (`X` crosses `W`). -/
theorem centerHom_whiskerRight_comp_halfBraiding {X Y Z W : Center M} (g : X ⊗ Y ⟶ Z) (c : M)
    (hXW : (X.2.β W.1).hom ≫ (W.2.β X.1).hom = 𝟙 (X.1 ⊗ W.1)) {z z' : M}
    (m : Y.1 ⊗ W.1 ⟶ z) (r : z ⟶ z') (n : z' ⟶ W.1 ⊗ Y.1)
    (hmrn : m ≫ r ≫ n = (Y.2.β W.1).hom) :
    (g.f ▷ (c ⊗ W.1)) ≫ (Z.2.β (c ⊗ W.1)).hom =
      (actCenterμ X.1 Y c W ≫ ((X.1 ⊗ c) ◁ m)) ≫ (((X.2.β c).hom ▷ z) ≫ ((c ⊗ X.1) ◁ r)) ≫
        (((c ⊗ X.1) ◁ n) ≫ actCenterδ c W X.1 Y) ≫ ((c ⊗ W.1) ◁ g.f) := by
  have hinv : (W.2.β X.1).inv = (X.2.β W.1).hom := ((Iso.comp_hom_eq_id _).mp hXW).symm
  have h := four_crossings (X.2.β c).hom (Y.2.β c).hom (X.2.β W.1).hom m r n
    ((c ⊗ W.1) ◁ g.f)
  rw [hmrn, ← HalfBraiding.monoidal, ← HalfBraiding.monoidal, ← hinv] at h
  exact (g.comm _).trans h

end

section

variable {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  (Ρ : A ⥤ Center M) [Ρ.Monoidal] (Ψ : A ⥤ A) (ψ : Ψ ≅ 𝟭 A)

/-- If `Ρ` carries `s⁻¹ : a ⊗ d ⟶ d ⊗ a` to the braiding of `Ρ a` and `Ρ d` in the Drinfeld
centre, then it carries the conjugate of `s⁻¹` by `ψ : Ψ ≅ 𝟭 A` to the braiding of `Ρ (Ψ a)`
and `Ρ d`. -/
theorem map_conj_eq_braiding (a d : A) (s : d ⊗ a ≅ a ⊗ d)
    (hs : μ Ρ a d ≫ Ρ.map s.inv = (β_ (Ρ.obj a) (Ρ.obj d)).hom ≫ μ Ρ d a) :
    μ Ρ (Ψ.obj a) d ≫ Ρ.map ((ψ.hom.app a ▷ d) ≫ s.inv ≫ (d ◁ ψ.inv.app a)) ≫
      δ Ρ d (Ψ.obj a) = (β_ (Ρ.obj (Ψ.obj a)) (Ρ.obj d)).hom := by
  have h1 : μ Ρ (Ψ.obj a) d ≫ Ρ.map (ψ.hom.app a ▷ d) =
      (Ρ.map (ψ.hom.app a) ▷ Ρ.obj d) ≫ μ Ρ a d := (μ_natural_left Ρ _ _).symm
  have h2 : μ Ρ d a ≫ Ρ.map (d ◁ ψ.inv.app a) =
      (Ρ.obj d ◁ Ρ.map (ψ.inv.app a)) ≫ μ Ρ d (Ψ.obj a) := (μ_natural_right Ρ _ _).symm
  have h3 : Ρ.map (ψ.hom.app a) ≫ Ρ.map (ψ.inv.app a) = 𝟙 _ := by
    rw [← Functor.map_comp, Iso.hom_inv_id_app, Functor.map_id]
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, reassoc_of% h1,
    reassoc_of% hs, reassoc_of% h2, Functor.Monoidal.μ_δ, Category.comp_id,
    BraidedCategory.braiding_naturality_left_assoc, ← MonoidalCategory.whiskerLeft_comp, h3,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

end

section

variable {A₁ : Type u₃} [Category.{v₃} A₁]
  {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]
  (L : A₁ ⥤ Center M) (Ρ : A ⥤ Center M) [Ρ.Monoidal] (T : A₁ × A ⥤ Center M)
  (e : L.prod Ρ ⋙ tensor (Center M) ≅ T) (Ψ : A ⥤ A) (ψ : Ψ ≅ 𝟭 A)

/-- Under `centerCentralIso` the half-braiding of `T (a₁, a)` with `c ⊙ᵣ d` is the pair of
the half-braiding of `L a₁` with `c` and of `b`, the conjugate by `ψ` of the inverse of an
isomorphism `s : d ⊗ a ≅ a ⊗ d` that `Ρ` carries to the braiding of `Ρ a` and `Ρ d` in the
Drinfeld centre; here the half-braidings of `L a₁` and `Ρ d` with each other are mutually
inverse. -/
theorem centerCentralIso_halfBraiding
    (hcent : ∀ (a₁ : A₁) (a : A), ((L.obj a₁).2.β (Ρ.obj a).1).hom ≫
      ((Ρ.obj a).2.β (L.obj a₁).1).hom = 𝟙 ((L.obj a₁).1 ⊗ (Ρ.obj a).1))
    (p : A₁ × A) (c : M) (d : A) (s : d ⊗ p.2 ≅ p.2 ⊗ d)
    (hs : μ Ρ p.2 d ≫ Ρ.map s.inv = (β_ (Ρ.obj p.2) (Ρ.obj d)).hom ≫ μ Ρ d p.2)
    (b : Ψ.obj p.2 ⊗ d ⟶ d ⊗ Ψ.obj p.2)
    (hb : b = (ψ.hom.app p.2 ▷ d) ≫ s.inv ≫ (d ◁ ψ.inv.app p.2)) :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    ((centerCentralIso L Ρ T e Ψ ψ).hom.app p ▷ (c ⊙ᵣ d)) ≫
        ((T.obj p).2.β (c ⊙ᵣ d)).hom =
      μ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip)
          ((L.obj p.1).1, Ψ.obj p.2) (c, d) ≫
        (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
          (Prod.mkHom ((L.obj p.1).2.β c).hom b) ≫
          δ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip) (c, d)
            ((L.obj p.1).1, Ψ.obj p.2) ≫
            ((c ⊙ᵣ d) ◁ (centerCentralIso L Ρ T e Ψ ψ).hom.app p) := by
  let := centralRightAction Ρ
  let := actFunctorMonoidal Ρ
  have hmap : (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
      (Prod.mkHom ((L.obj p.1).2.β c).hom b) =
      (((L.obj p.1).2.β c).hom ▷ (Ρ.obj (Ψ.obj p.2 ⊗ d)).1) ≫
        ((c ⊗ (L.obj p.1).1) ◁ (Ρ.map b).f) := rfl
  have hmid : (μ Ρ (Ψ.obj p.2) d).f ≫ (Ρ.map b).f ≫ (δ Ρ d (Ψ.obj p.2)).f =
      ((Ρ.obj (Ψ.obj p.2)).2.β (Ρ.obj d).1).hom := by
    rw [hb]
    exact congrArg Center.Hom.f (map_conj_eq_braiding Ρ Ψ ψ p.2 d s hs)
  rw [actFunctorMonoidal_μ, actFunctorMonoidal_δ, hmap]
  -- the isomorphism `centerCentralIso` underlies a morphism of the centre
  exact centerHom_whiskerRight_comp_halfBraiding
    ((L.obj p.1 ◁ Ρ.map (ψ.hom.app p.2)) ≫ e.hom.app p) c (hcent p.1 d) _ _ _ hmid

end

end PrTensorLemmas
