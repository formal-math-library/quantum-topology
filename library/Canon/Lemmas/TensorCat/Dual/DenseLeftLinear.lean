/-
A left linear structure on a right exact functor from its values on generators.
-/
import Canon.Lemmas.TensorCat.Dual.BalancedData
import Canon.Lemmas.TensorCat.Dual.DenseBimodule
import Canon.Lemmas.TensorCat.Dual.RexDense

/-!
# Left linear structures on right exact functors, determined on generators

Let a linear monoidal category `A` act on linear categories `P` and `Q`, right exactly and
linearly in each variable. Let `U : X ⥤ A` be a monoidal functor and `V : Y ⥤ P` a functor
that commutes with the actions of `X` on `Y` and of `A` on `P` through `U`, both dense for
right exact functors, and let `Φ : P ⥤ Q` be a right exact linear functor. If the composite
`V ⋙ Φ` commutes with the actions through `U`, then `Φ` commutes with the actions of `A`
(`IsRexDense.exists_leftLinear`): the lineator `a ⊙ₗ Φ p ≅ Φ (a ⊙ₗ p)` is the extension of
the one prescribed on the objects `U x` and `V y`, and its laws hold on these objects
because they hold for `V` and for `V ⋙ Φ`, and on all objects because both sides are natural
and the objects `U x` and `V y` generate.

* `lineator_associativity_of_epi₁`, `lineator_associativity_of_epi₂`,
  `lineator_associativity_of_epi₃`, `lineator_unitality_of_epi`: the laws of a lineator pass
  to quotients of the objects.
* `generatorLineator`: the lineator on the objects `U x` and `V y`.
* `lineator_associativity_app`, `lineator_unitality_app`: the laws hold on these objects.
* `IsRexDense.exists_leftLinear`: the left linear structure on `Φ`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction

open Functor.LaxMonoidal Functor.OplaxMonoidal Functor.LaxLeftLinear Functor.OplaxLeftLinear

universe w v v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ u

section Quotient

variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {P : Type u₁} [Category.{v₁} P] [MonoidalLeftAction A P]
variable {Q : Type u₂} [Category.{v₂} Q] [MonoidalLeftAction A Q]
variable {Φ : P ⥤ Q} {m : ∀ (a : A) (p : P), a ⊙ₗ Φ.obj p ⟶ Φ.obj (a ⊙ₗ p)}

/-- The associativity law of a lineator `m` of a functor `Φ`, natural in the acting object,
passes to a quotient of the first acting object. -/
theorem lineator_associativity_of_epi₁
    (hl : ∀ {a a' : A} (f : a ⟶ a') (p : P), f ⊵ₗ Φ.obj p ≫ m a' p = m a p ≫ Φ.map (f ⊵ₗ p))
    {a a₁ : A} (π : a ⟶ a₁) (a' : A) (p : P) [Epi ((π ▷ a') ⊵ₗ Φ.obj p)]
    (h : m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom =
      (αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) :
    m (a₁ ⊗ a') p ≫ Φ.map (αₗ a₁ a' p).hom =
      (αₗ a₁ a' (Φ.obj p)).hom ≫ a₁ ⊴ₗ m a' p ≫ m a₁ (a' ⊙ₗ p) := by
  rw [← cancel_epi ((π ▷ a') ⊵ₗ Φ.obj p)]
  calc (π ▷ a') ⊵ₗ Φ.obj p ≫ m (a₁ ⊗ a') p ≫ Φ.map (αₗ a₁ a' p).hom
      = (m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom) ≫ Φ.map (π ⊵ₗ (a' ⊙ₗ p)) := by
        rw [reassoc_of% (hl (π ▷ a') p), ← Φ.map_comp, leftActionAssoc_naturality₁,
          Φ.map_comp, Category.assoc]
    _ = ((αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) ≫
          Φ.map (π ⊵ₗ (a' ⊙ₗ p)) := by rw [h]
    _ = (π ▷ a') ⊵ₗ Φ.obj p ≫ (αₗ a₁ a' (Φ.obj p)).hom ≫ a₁ ⊴ₗ m a' p ≫
          m a₁ (a' ⊙ₗ p) := by
        rw [leftActionAssoc_naturality₁_assoc, ← MonoidalLeftAction.action_exchange_assoc, hl,
          Category.assoc, Category.assoc]

/-- The associativity law of a lineator `m` of a functor `Φ`, natural in each variable,
passes to a quotient of the second acting object. -/
theorem lineator_associativity_of_epi₂
    (hl : ∀ {a a' : A} (f : a ⟶ a') (p : P), f ⊵ₗ Φ.obj p ≫ m a' p = m a p ≫ Φ.map (f ⊵ₗ p))
    (hr : ∀ (a : A) {p p' : P} (g : p ⟶ p'), a ⊴ₗ Φ.map g ≫ m a p' = m a p ≫ Φ.map (a ⊴ₗ g))
    (a : A) {a' a₁' : A} (π : a' ⟶ a₁') (p : P) [Epi ((a ◁ π) ⊵ₗ Φ.obj p)]
    (h : m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom =
      (αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) :
    m (a ⊗ a₁') p ≫ Φ.map (αₗ a a₁' p).hom =
      (αₗ a a₁' (Φ.obj p)).hom ≫ a ⊴ₗ m a₁' p ≫ m a (a₁' ⊙ₗ p) := by
  rw [← cancel_epi ((a ◁ π) ⊵ₗ Φ.obj p)]
  calc (a ◁ π) ⊵ₗ Φ.obj p ≫ m (a ⊗ a₁') p ≫ Φ.map (αₗ a a₁' p).hom
      = (m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom) ≫ Φ.map (a ⊴ₗ (π ⊵ₗ p)) := by
        rw [reassoc_of% (hl (a ◁ π) p), ← Φ.map_comp, leftActionAssoc_naturality₂,
          Φ.map_comp, Category.assoc]
    _ = ((αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) ≫
          Φ.map (a ⊴ₗ (π ⊵ₗ p)) := by rw [h]
    _ = (a ◁ π) ⊵ₗ Φ.obj p ≫ (αₗ a a₁' (Φ.obj p)).hom ≫ a ⊴ₗ m a₁' p ≫
          m a (a₁' ⊙ₗ p) := by
        rw [leftActionAssoc_naturality₂_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
          hl, MonoidalLeftAction.actionHomRight_comp_assoc, hr, Category.assoc, Category.assoc]

/-- The associativity law of a lineator `m` of a functor `Φ`, natural in the object acted
on, passes to a quotient of that object. -/
theorem lineator_associativity_of_epi₃
    (hr : ∀ (a : A) {p p' : P} (g : p ⟶ p'), a ⊴ₗ Φ.map g ≫ m a p' = m a p ≫ Φ.map (a ⊴ₗ g))
    (a a' : A) {p p₁ : P} (π : p ⟶ p₁) [Epi ((a ⊗ a') ⊴ₗ Φ.map π)]
    (h : m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom =
      (αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) :
    m (a ⊗ a') p₁ ≫ Φ.map (αₗ a a' p₁).hom =
      (αₗ a a' (Φ.obj p₁)).hom ≫ a ⊴ₗ m a' p₁ ≫ m a (a' ⊙ₗ p₁) := by
  rw [← cancel_epi ((a ⊗ a') ⊴ₗ Φ.map π)]
  calc (a ⊗ a') ⊴ₗ Φ.map π ≫ m (a ⊗ a') p₁ ≫ Φ.map (αₗ a a' p₁).hom
      = (m (a ⊗ a') p ≫ Φ.map (αₗ a a' p).hom) ≫ Φ.map (a ⊴ₗ (a' ⊴ₗ π)) := by
        rw [reassoc_of% (hr (a ⊗ a') π), ← Φ.map_comp, leftActionAssoc_naturality₃,
          Φ.map_comp, Category.assoc]
    _ = ((αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ m a' p ≫ m a (a' ⊙ₗ p)) ≫
          Φ.map (a ⊴ₗ (a' ⊴ₗ π)) := by rw [h]
    _ = (a ⊗ a') ⊴ₗ Φ.map π ≫ (αₗ a a' (Φ.obj p₁)).hom ≫ a ⊴ₗ m a' p₁ ≫
          m a (a' ⊙ₗ p₁) := by
        rw [leftActionAssoc_naturality₃_assoc, ← MonoidalLeftAction.actionHomRight_comp_assoc,
          hr, MonoidalLeftAction.actionHomRight_comp_assoc, hr, Category.assoc, Category.assoc]

/-- The unit law of a lineator `m` of a functor `Φ`, natural in the object acted on, passes
to a quotient of that object. -/
theorem lineator_unitality_of_epi
    (hr : ∀ (a : A) {p p' : P} (g : p ⟶ p'), a ⊴ₗ Φ.map g ≫ m a p' = m a p ≫ Φ.map (a ⊴ₗ g))
    {p p₁ : P} (π : p ⟶ p₁) [Epi (𝟙_ A ⊴ₗ Φ.map π)]
    (h : (λₗ (Φ.obj p)).hom = m (𝟙_ A) p ≫ Φ.map (λₗ p).hom) :
    (λₗ (Φ.obj p₁)).hom = m (𝟙_ A) p₁ ≫ Φ.map (λₗ p₁).hom := by
  rw [← cancel_epi (𝟙_ A ⊴ₗ Φ.map π), leftActionUnit_naturality, h,
    reassoc_of% (hr (𝟙_ A) π), ← Φ.map_comp, leftActionUnit_naturality, Φ.map_comp,
    Category.assoc]

end Quotient

section Generators

variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
variable {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction X Y]
variable {A : Type u} [Category.{v} A] [MonoidalCategory A]
variable {P : Type u₃} [Category.{v₃} P] [MonoidalLeftAction A P]
variable {Q : Type u₄} [Category.{v₄} Q] [MonoidalLeftAction A Q]
variable {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ Q}
variable {m : ∀ (a : A) (p : P), a ⊙ₗ Φ.obj p ⟶ Φ.obj (a ⊙ₗ p)}

/-- The lineator of `Φ` on the objects `U x` and `V y`, for functors `V` and `V ⋙ Φ` that
commute with the actions through the monoidal functor `U`:
`U x ⊙ₗ Φ (V y) ≅ Φ (V (x ⊙ₗ y)) ≅ Φ (U x ⊙ₗ V y)`. -/
def generatorLineator (l : LeftLinearOver U V) (g : LeftLinearOver U (V ⋙ Φ)) (x : X)
    (y : Y) : U.obj x ⊙ₗ Φ.obj (V.obj y) ≅ Φ.obj (U.obj x ⊙ₗ V.obj y) :=
  (g.iso x y).symm ≪≫ Φ.mapIso (l.iso x y)

/-- The inverse of the lineator on the objects `U x` and `V y` composes with the comparison
isomorphism of `V` to that of `V ⋙ Φ`. -/
theorem map_iso_hom_comp_generatorLineator_inv (l : LeftLinearOver U V)
    (g : LeftLinearOver U (V ⋙ Φ)) (x : X) (y : Y) :
    Φ.map (l.iso x y).hom ≫ (generatorLineator l g x y).inv = (g.iso x y).hom := by
  have h : Φ.map (l.iso x y).hom ≫ Φ.map (l.iso x y).inv = 𝟙 _ := by
    rw [← Φ.map_comp, Iso.hom_inv_id, Φ.map_id]
  exact ((Category.assoc _ _ _).symm.trans (congrArg (fun t => t ≫ (g.iso x y).hom) h)).trans
    (Category.id_comp _)

/-- The lineator on the objects `U x` and `V y` is natural in `x`. -/
theorem generatorLineator_natural_left (l : LeftLinearOver U V)
    (g : LeftLinearOver U (V ⋙ Φ)) {x x' : X} (f : x ⟶ x') (y : Y) :
    U.map f ⊵ₗ Φ.obj (V.obj y) ≫ (generatorLineator l g x' y).hom =
      (generatorLineator l g x y).hom ≫ Φ.map (U.map f ⊵ₗ V.obj y) := by
  have h₁ : Φ.map (V.map (f ⊵ₗ y)) ≫ (g.iso x' y).hom =
      (g.iso x y).hom ≫ U.map f ⊵ₗ Φ.obj (V.obj y) := g.naturality_left f y
  have h₂ : V.map (f ⊵ₗ y) ≫ (l.iso x' y).hom = (l.iso x y).hom ≫ U.map f ⊵ₗ V.obj y :=
    l.naturality_left f y
  have h₃ : U.map f ⊵ₗ Φ.obj (V.obj y) ≫ (g.iso x' y).inv =
      (g.iso x y).inv ≫ Φ.map (V.map (f ⊵ₗ y)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  change U.map f ⊵ₗ Φ.obj (V.obj y) ≫ (g.iso x' y).inv ≫ Φ.map (l.iso x' y).hom =
    ((g.iso x y).inv ≫ Φ.map (l.iso x y).hom) ≫ Φ.map (U.map f ⊵ₗ V.obj y)
  rw [reassoc_of% h₃, Category.assoc, ← Φ.map_comp, ← Φ.map_comp, h₂]

/-- The lineator on the objects `U x` and `V y` is natural in `y`. -/
theorem generatorLineator_natural_right (l : LeftLinearOver U V)
    (g : LeftLinearOver U (V ⋙ Φ)) (x : X) {y y' : Y} (h : y ⟶ y') :
    U.obj x ⊴ₗ Φ.map (V.map h) ≫ (generatorLineator l g x y').hom =
      (generatorLineator l g x y).hom ≫ Φ.map (U.obj x ⊴ₗ V.map h) := by
  have h₁ : Φ.map (V.map (x ⊴ₗ h)) ≫ (g.iso x y').hom =
      (g.iso x y).hom ≫ U.obj x ⊴ₗ Φ.map (V.map h) := g.naturality_right x h
  have h₂ : V.map (x ⊴ₗ h) ≫ (l.iso x y').hom = (l.iso x y).hom ≫ U.obj x ⊴ₗ V.map h :=
    l.naturality_right x h
  have h₃ : U.obj x ⊴ₗ Φ.map (V.map h) ≫ (g.iso x y').inv =
      (g.iso x y).inv ≫ Φ.map (V.map (x ⊴ₗ h)) := by
    rw [Iso.comp_inv_eq, Category.assoc, h₁, Iso.inv_hom_id_assoc]
  change U.obj x ⊴ₗ Φ.map (V.map h) ≫ (g.iso x y').inv ≫ Φ.map (l.iso x y').hom =
    ((g.iso x y).inv ≫ Φ.map (l.iso x y).hom) ≫ Φ.map (U.obj x ⊴ₗ V.map h)
  rw [reassoc_of% h₃, Category.assoc, ← Φ.map_comp, ← Φ.map_comp, h₂]

/-- The associativity law of a lineator `m` of `Φ`, natural in each variable and given on
the objects `U x` and `V y` by the linear structures of `V` and of `V ⋙ Φ` over `U`, holds on
these objects, as the image of the associativity laws of the two structures. -/
theorem lineator_associativity_app (l : LeftLinearOver U V) (g : LeftLinearOver U (V ⋙ Φ))
    (hl : ∀ {a a' : A} (f : a ⟶ a') (p : P), f ⊵ₗ Φ.obj p ≫ m a' p = m a p ≫ Φ.map (f ⊵ₗ p))
    (hr : ∀ (a : A) {p p' : P} (g : p ⟶ p'), a ⊴ₗ Φ.map g ≫ m a p' = m a p ≫ Φ.map (a ⊴ₗ g))
    (hm : ∀ x y, m (U.obj x) (V.obj y) = (g.iso x y).inv ≫ Φ.map (l.iso x y).hom)
    (x x' : X) (y : Y) :
    m (U.obj x ⊗ U.obj x') (V.obj y) ≫ Φ.map (αₗ (U.obj x) (U.obj x') (V.obj y)).hom =
      (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom ≫ U.obj x ⊴ₗ m (U.obj x') (V.obj y) ≫
        m (U.obj x) (U.obj x' ⊙ₗ V.obj y) := by
  have h₁ : m (U.obj x ⊗ U.obj x') (V.obj y) =
      μ U x x' ⊵ₗ Φ.obj (V.obj y) ≫ m (U.obj (x ⊗ x')) (V.obj y) ≫
        Φ.map (δ U x x' ⊵ₗ V.obj y) := by
    rw [reassoc_of% (hl (μ U x x') (V.obj y)), ← Φ.map_comp,
      ← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.μ_δ,
      MonoidalLeftAction.id_actionHomLeft, Φ.map_id, Category.comp_id]
  have hg₀ : (g.iso (x ⊗ x') y).hom ≫ δ U x x' ⊵ₗ Φ.obj (V.obj y) ≫
      (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom =
      Φ.map (V.map (αₗ x x' y).hom) ≫ (g.iso x (x' ⊙ₗ y)).hom ≫
        U.obj x ⊴ₗ (g.iso x' y).hom := g.associativity x x' y
  have hg : (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom ≫ U.obj x ⊴ₗ (g.iso x' y).inv ≫
      (g.iso x (x' ⊙ₗ y)).inv =
      μ U x x' ⊵ₗ Φ.obj (V.obj y) ≫ (g.iso (x ⊗ x') y).inv ≫
        Φ.map (V.map (αₗ x x' y).hom) := by
    rw [← cancel_epi (δ U x x' ⊵ₗ Φ.obj (V.obj y)), ← cancel_epi (g.iso (x ⊗ x') y).hom,
      reassoc_of% hg₀, MonoidalLeftAction.actionHomRight_hom_inv_assoc, Iso.hom_inv_id,
      Category.comp_id, ← MonoidalLeftAction.comp_actionHomLeft_assoc, Functor.Monoidal.δ_μ,
      MonoidalLeftAction.id_actionHomLeft, Category.id_comp, Iso.hom_inv_id_assoc]
  have hl₀ : (l.iso (x ⊗ x') y).hom ≫ δ U x x' ⊵ₗ V.obj y ≫
      (αₗ (U.obj x) (U.obj x') (V.obj y)).hom =
      V.map (αₗ x x' y).hom ≫ (l.iso x (x' ⊙ₗ y)).hom ≫ U.obj x ⊴ₗ (l.iso x' y).hom :=
    l.associativity x x' y
  calc m (U.obj x ⊗ U.obj x') (V.obj y) ≫ Φ.map (αₗ (U.obj x) (U.obj x') (V.obj y)).hom
      = μ U x x' ⊵ₗ Φ.obj (V.obj y) ≫ (g.iso (x ⊗ x') y).inv ≫
          Φ.map ((l.iso (x ⊗ x') y).hom ≫ δ U x x' ⊵ₗ V.obj y ≫
            (αₗ (U.obj x) (U.obj x') (V.obj y)).hom) := by
        rw [h₁, hm]
        simp only [Functor.map_comp, Category.assoc]
    _ = (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom ≫ U.obj x ⊴ₗ (g.iso x' y).inv ≫
          (g.iso x (x' ⊙ₗ y)).inv ≫ Φ.map (l.iso x (x' ⊙ₗ y)).hom ≫
            Φ.map (U.obj x ⊴ₗ (l.iso x' y).hom) := by
        rw [hl₀, reassoc_of% hg]
        simp only [Functor.map_comp]
    _ = (αₗ (U.obj x) (U.obj x') (Φ.obj (V.obj y))).hom ≫
          U.obj x ⊴ₗ m (U.obj x') (V.obj y) ≫ m (U.obj x) (U.obj x' ⊙ₗ V.obj y) := by
        rw [hm x' y, MonoidalLeftAction.actionHomRight_comp_assoc,
          hr (U.obj x) (l.iso x' y).hom, hm x (x' ⊙ₗ y), Category.assoc]

/-- The unit law of a lineator `m` of `Φ`, natural in the acting object and given on the
objects `U x` and `V y` by the linear structures of `V` and of `V ⋙ Φ` over `U`, holds on the
objects `V y`, as the image of the unit laws of the two structures. -/
theorem lineator_unitality_app (l : LeftLinearOver U V) (g : LeftLinearOver U (V ⋙ Φ))
    (hl : ∀ {a a' : A} (f : a ⟶ a') (p : P), f ⊵ₗ Φ.obj p ≫ m a' p = m a p ≫ Φ.map (f ⊵ₗ p))
    (hm : ∀ x y, m (U.obj x) (V.obj y) = (g.iso x y).inv ≫ Φ.map (l.iso x y).hom) (y : Y) :
    (λₗ (Φ.obj (V.obj y))).hom = m (𝟙_ A) (V.obj y) ≫ Φ.map (λₗ (V.obj y)).hom := by
  have h₁ : m (𝟙_ A) (V.obj y) =
      ε U ⊵ₗ Φ.obj (V.obj y) ≫ m (U.obj (𝟙_ X)) (V.obj y) ≫ Φ.map (η U ⊵ₗ V.obj y) := by
    rw [reassoc_of% (hl (ε U) (V.obj y)), ← Φ.map_comp,
      ← MonoidalLeftAction.comp_actionHomLeft, Functor.Monoidal.ε_η,
      MonoidalLeftAction.id_actionHomLeft, Φ.map_id, Category.comp_id]
  have hg₀ : (g.iso (𝟙_ X) y).hom ≫ η U ⊵ₗ Φ.obj (V.obj y) ≫ (λₗ (Φ.obj (V.obj y))).hom =
      Φ.map (V.map (λₗ y).hom) := g.unitality y
  have hl₀ : (l.iso (𝟙_ X) y).hom ≫ η U ⊵ₗ V.obj y ≫ (λₗ (V.obj y)).hom =
      V.map (λₗ y).hom := l.unitality y
  rw [h₁, hm, Category.assoc, Category.assoc, Category.assoc, ← Φ.map_comp, ← Φ.map_comp, hl₀,
    ← hg₀, Iso.inv_hom_id_assoc, ← MonoidalLeftAction.comp_actionHomLeft_assoc,
    Functor.Monoidal.ε_η, MonoidalLeftAction.id_actionHomLeft, Category.id_comp]

end Generators

section Existence

variable {k : Type w} [Field k]
variable {X : Type u₁} [Category.{v₁} X] [MonoidalCategory X]
variable {Y : Type u₂} [Category.{v₂} Y] [MonoidalLeftAction X Y]
variable {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A] [MonoidalCategory A]
variable {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction A P]
variable {Q : Type u} [Category.{v} Q] [Preadditive Q] [Linear k Q] [MonoidalLeftAction A Q]
variable {U : X ⥤ A} [U.Monoidal] {V : Y ⥤ P} {Φ : P ⥤ Q}

/-- Let the linear monoidal category `A` act on `P` and on `Q`, right exactly and linearly
in each variable, let `U : X ⥤ A` be a monoidal functor and `V : Y ⥤ P` a functor that
commutes with the actions through `U`, both dense for right exact functors, and let
`Φ : P ⥤ Q` be a right exact linear functor such that `V ⋙ Φ` commutes with the actions
through `U`. Then `Φ` commutes with the actions of `A`, by lineators that compose with those
of `V` to those of `V ⋙ Φ`. -/
theorem IsRexDense.exists_leftLinear (hU : IsRexDense k U) (hV : IsRexDense k V)
    (hQ : ∃ a : Abelian Q, a.toPreadditive = ‹Preadditive Q›)
    (hP : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A P))
    (hQa : IsRightExactBilinear k (MonoidalLeftAction.curriedAction A Q))
    (hΦ : IsRightExactLinear k Φ) (l : LeftLinearOver U V) (g : LeftLinearOver U (V ⋙ Φ)) :
    ∃ _ : Φ.LeftLinear A, ∀ (x : X) (y : Y),
      Φ.map (l.iso x y).hom ≫ δₗ Φ (U.obj x) (V.obj y) = (g.iso x y).hom := by
  let F₁ : A ⥤ P ⥤ Q :=
    MonoidalLeftAction.curriedAction A Q ⋙ (Functor.whiskeringLeft P Q Q).obj Φ
  let F₂ : A ⥤ P ⥤ Q :=
    MonoidalLeftAction.curriedAction A P ⋙ (Functor.whiskeringRight P P Q).obj Φ
  have hF₁ : IsRightExactBilinear k F₁ :=
    ⟨fun a => hΦ.comp (hQa.1 a), fun p => hQa.2 (Φ.obj p)⟩
  have hF₂ : IsRightExactBilinear k F₂ := hP.postcomp hΦ
  obtain ⟨γ, hγ⟩ := hU.exists_natIso₂ hV hQ hF₁ hF₂ (generatorLineator l g)
    (fun f y => generatorLineator_natural_left l g f y)
    (fun x _ _ h => generatorLineator_natural_right l g x h)
  let e : ∀ (a : A) (p : P), a ⊙ₗ Φ.obj p ≅ Φ.obj (a ⊙ₗ p) := fun a p => (γ.app a).app p
  let m : ∀ (a : A) (p : P), a ⊙ₗ Φ.obj p ⟶ Φ.obj (a ⊙ₗ p) := fun a p => (e a p).hom
  have hl : ∀ {a a' : A} (f : a ⟶ a') (p : P),
      f ⊵ₗ Φ.obj p ≫ m a' p = m a p ≫ Φ.map (f ⊵ₗ p) :=
    fun f p => congrArg (fun t => t.app p) (γ.hom.naturality f)
  have hr : ∀ (a : A) {p p' : P} (h : p ⟶ p'),
      a ⊴ₗ Φ.map h ≫ m a p' = m a p ≫ Φ.map (a ⊴ₗ h) :=
    fun a _ _ h => (γ.hom.app a).naturality h
  have he : ∀ x y, e (U.obj x) (V.obj y) = generatorLineator l g x y :=
    fun x y => Iso.ext (hγ x y)
  have hm : ∀ x y, m (U.obj x) (V.obj y) = (g.iso x y).inv ≫ Φ.map (l.iso x y).hom :=
    fun x y => hγ x y
  have hΦe := hΦ.preservesEpimorphisms
  have epiR : ∀ (a : A) {q q' : Q} (f : q ⟶ q'), Epi f → Epi (a ⊴ₗ f) := fun a _ _ f hf => by
    have := (hQa.1 a).preservesEpimorphisms
    exact ((MonoidalLeftAction.curriedAction A Q).obj a).map_epi f
  have epiL : ∀ {a a' : A} (f : a ⟶ a'), Epi f → ∀ q : Q, Epi (f ⊵ₗ q) := fun f hf q => by
    have := (hQa.2 q).preservesEpimorphisms
    exact ((MonoidalLeftAction.curriedAction A Q).flip.obj q).map_epi f
  have assoc : ∀ (a a' : A) (p : P), (e (a ⊗ a') p).hom ≫ Φ.map (αₗ a a' p).hom =
      (αₗ a a' (Φ.obj p)).hom ≫ a ⊴ₗ (e a' p).hom ≫ (e a (a' ⊙ₗ p)).hom := fun a a' p => by
    obtain ⟨x, π₁, h₁⟩ := hU.1 a
    obtain ⟨x', π₂, h₂⟩ := hU.1 a'
    obtain ⟨y, π₃, h₃⟩ := hV.1 p
    have e₁ : Epi ((π₁ ▷ U.obj x') ⊵ₗ Φ.obj (V.obj y)) := by
      have := epiL π₁ h₁ (U.obj x' ⊙ₗ Φ.obj (V.obj y))
      rw [MonoidalLeftAction.whiskerRight_actionHomLeft]
      infer_instance
    have e₂ : Epi ((a ◁ π₂) ⊵ₗ Φ.obj (V.obj y)) := by
      have := epiR a _ (epiL π₂ h₂ (Φ.obj (V.obj y)))
      rw [MonoidalLeftAction.whiskerLeft_actionHomLeft]
      infer_instance
    have e₃ : Epi ((a ⊗ a') ⊴ₗ Φ.map π₃) := epiR _ _ (Φ.map_epi π₃)
    exact lineator_associativity_of_epi₃ hr a a' π₃
      (lineator_associativity_of_epi₂ hl hr a π₂ (V.obj y)
        (lineator_associativity_of_epi₁ hl π₁ (U.obj x') (V.obj y)
          (lineator_associativity_app l g hl hr hm x x' y)))
  have unit : ∀ p : P, (λₗ (Φ.obj p)).hom = (e (𝟙_ A) p).hom ≫ Φ.map (λₗ p).hom := fun p => by
    obtain ⟨y, π, h⟩ := hV.1 p
    have e₁ : Epi (𝟙_ A ⊴ₗ Φ.map π) := epiR _ _ (Φ.map_epi π)
    exact lineator_unitality_of_epi hr π (lineator_unitality_app l g hl hm y)
  refine ⟨leftLinearOfLineator Φ (fun a p => (e a p).symm) (fun {a a'} f p => ?_)
    (fun a {p p'} h => ?_) (fun a a' p => ?_) (fun p => ?_), fun x y => ?_⟩
  · change Φ.map (f ⊵ₗ p) ≫ (e a' p).inv = (e a p).inv ≫ f ⊵ₗ Φ.obj p
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hl f p).symm
  · change Φ.map (a ⊴ₗ h) ≫ (e a p').inv = (e a p).inv ≫ a ⊴ₗ Φ.map h
    rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
    exact (hr a h).symm
  · change (e (a ⊗ a') p).inv ≫ (αₗ a a' (Φ.obj p)).hom =
      Φ.map (αₗ a a' p).hom ≫ (e a (a' ⊙ₗ p)).inv ≫ a ⊴ₗ (e a' p).inv
    rw [Iso.inv_comp_eq, reassoc_of% assoc a a' p, Iso.hom_inv_id_assoc,
      MonoidalLeftAction.actionHomRight_hom_inv, Category.comp_id]
  · change (e (𝟙_ A) p).inv ≫ (λₗ (Φ.obj p)).hom = Φ.map (λₗ p).hom
    rw [Iso.inv_comp_eq]
    exact unit p
  · have h : (e (U.obj x) (V.obj y)).inv = (generatorLineator l g x y).inv :=
      congrArg Iso.inv (he x y)
    exact (congrArg (fun t => Φ.map (l.iso x y).hom ≫ t) h).trans
      (map_iso_hom_comp_generatorLineator_inv l g x y)

end Existence

end TensorCat
