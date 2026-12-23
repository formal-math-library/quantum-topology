/-
The balancing of the action functor of a central right action is compatible with its
monoidal structure.
-/
import Canon.Lemmas.PrTensor.CenterAction
import Canon.Lemmas.PrTensor.TwistedAction

/-!
# The balancing of a central action and the tensor product

Let `Ρ : A ⥤ Center M` be a monoidal functor to the Drinfeld centre of a monoidal category
`M`, so that `A` acts on `M` from the right by `m ⊙ᵣ a = m ⊗ Ρ a` and the action functor
`(m, a) ↦ m ⊙ᵣ a` is monoidal (`PrTensorLemmas.actFunctorMonoidal`). Let `A` act on itself
from the left through an endofunctor `Φ ≅ 𝟭 A`. The balancing
`(m ⊙ᵣ a) ⊙ᵣ d ≅ m ⊙ᵣ (Φ a ⊗ d)` (`PrTensorLemmas.twistedBalancing`) is compatible with
the tensor products of `M` and `A` in the first pair of variables, through the
half-braiding of `Ρ a`: `PrTensorLemmas.twistedBalancing_tensor_left`.

The proof has two parts. `PrTensorLemmas.actCenterμ_balancing` is the statement in `M`
alone, for objects of the centre and a morphism out of a tensor product of two of them that
commutes with the half-braidings. The lemmas `centralRightAction_actionAssocIso_inv`,
`centralRightAction_twistedBalancing_hom`, `actFunctor_map_fst` and `actFunctor_map_snd`
express the associator of the action, the balancing and the action functor through the
tensor product of `M`, and `tensorμ_twist_associativity` is the associativity of the tensor
constraint of `Ρ` twisted by `Φ ≅ 𝟭 A`.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalRightAction

universe v₁ v₂ u₁ u₂

section Center

variable {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M]

/-- Let `X`, `Y`, `Z`, `T` be objects of the Drinfeld centre of `M` and `g : X ⊗ Y ⟶ T` a
morphism of `M` that commutes with the half-braidings with `c₂` (`hg`). If `g` followed by
`h : T ⊗ Z ⟶ Q` is `k : Y ⊗ Z ⟶ R` followed by `l : X ⊗ R ⟶ S` and `p : S ⟶ Q`, up to the
associator (`w`), then applying `g` and `h` around the tensor constraint
`(c₁ ⊗ T) ⊗ (c₂ ⊗ Z) ⟶ (c₁ ⊗ c₂) ⊗ (T ⊗ Z)` of the action of the centre is applying `k`, `l`
and `p` around the tensor constraint `((c₁ ⊗ X) ⊗ Y) ⊗ (c₂ ⊗ Z) ⟶ ((c₁ ⊗ X) ⊗ c₂) ⊗ (Y ⊗ Z)`
and the half-braiding of `X` with `c₂`. -/
theorem actCenterμ_balancing (c₁ c₂ : M) (X Y Z T : Center M) {Q R S : M}
    (g : X.1 ⊗ Y.1 ⟶ T.1) (h : T.1 ⊗ Z.1 ⟶ Q) (k : Y.1 ⊗ Z.1 ⟶ R) (l : X.1 ⊗ R ⟶ S)
    (p : S ⟶ Q)
    (hg : g ▷ c₂ ≫ (T.2.β c₂).hom =
      (α_ X.1 Y.1 c₂).hom ≫ X.1 ◁ (Y.2.β c₂).hom ≫ (α_ X.1 c₂ Y.1).inv ≫
        (X.2.β c₂).hom ▷ Y.1 ≫ (α_ c₂ X.1 Y.1).hom ≫ c₂ ◁ g)
    (w : X.1 ◁ k ≫ l ≫ p = (α_ X.1 Y.1 Z.1).inv ≫ g ▷ Z.1 ≫ h) :
    ((α_ c₁ X.1 Y.1).hom ≫ c₁ ◁ g) ▷ (c₂ ⊗ Z.1) ≫ actCenterμ c₁ T c₂ Z ≫ (c₁ ⊗ c₂) ◁ h =
      (actCenterμ (c₁ ⊗ X.1) Y c₂ Z ≫ ((c₁ ⊗ X.1) ⊗ c₂) ◁ k) ≫
        ((α_ c₁ X.1 c₂).hom ≫ c₁ ◁ (X.2.β c₂).hom ≫ (α_ c₁ c₂ X.1).inv) ▷ R ≫
          ((α_ (c₁ ⊗ c₂) X.1 R).hom ≫ (c₁ ⊗ c₂) ◁ l) ≫ (c₁ ⊗ c₂) ◁ p := by
  simp only [actCenterμ]
  calc
    _ = 𝟙 _ ⊗≫ c₁ ◁ (g ▷ c₂ ≫ (T.2.β c₂).hom) ▷ Z.1 ⊗≫ (c₁ ⊗ c₂) ◁ h := by monoidal
    _ = 𝟙 _ ⊗≫ c₁ ◁ X.1 ◁ (Y.2.β c₂).hom ▷ Z.1 ⊗≫ c₁ ◁ (X.2.β c₂).hom ▷ Y.1 ▷ Z.1 ⊗≫
          (c₁ ⊗ c₂) ◁ ((α_ X.1 Y.1 Z.1).inv ≫ g ▷ Z.1 ≫ h) := by rw [hg]; monoidal
    _ = 𝟙 _ ⊗≫ c₁ ◁ X.1 ◁ (Y.2.β c₂).hom ▷ Z.1 ⊗≫
          ((c₁ ◁ (X.2.β c₂).hom) ▷ (Y.1 ⊗ Z.1) ≫ (c₁ ⊗ (c₂ ⊗ X.1)) ◁ k) ⊗≫
            (c₁ ⊗ c₂) ◁ (l ≫ p) := by rw [← w]; monoidal
    _ = _ := by rw [← whisker_exchange]; monoidal

end Center

section

variable {A : Type u₂} [Category.{v₂} A] [MonoidalCategory A]
  {M : Type u₁} [Category.{v₁} M] [MonoidalCategory M] (Ρ : A ⥤ Center M) [Ρ.Monoidal]
  (Φ : A ⥤ A) (φ : Φ ≅ 𝟭 A)

/-- The associator of the right action `m ⊙ᵣ a = m ⊗ Ρ a`: its inverse
`(m ⊙ᵣ a) ⊙ᵣ a' ⟶ m ⊙ᵣ (a ⊗ a')` is the associator of `M` followed by the tensor
constraint of `Ρ`. -/
theorem centralRightAction_actionAssocIso_inv (m : M) (a a' : A) :
    letI := centralRightAction Ρ
    (αᵣ m a a').inv = (α_ m (Ρ.obj a).1 (Ρ.obj a').1).hom ≫ m ◁ (μ Ρ a a').f :=
  congrArg (fun t => (α_ m (Ρ.obj a).1 (Ρ.obj a').1).hom ≫ m ◁ t)
    (Category.id_comp (μ Ρ a a').f)

/-- The balancing `(m ⊙ᵣ a) ⊙ᵣ d ⟶ m ⊙ᵣ (Φ a ⊗ d)` of the right action `m ⊙ᵣ a = m ⊗ Ρ a`
is the associator of `M` followed by the morphism `Ρ a ⊗ Ρ d ⟶ Ρ (Φ a ⊗ d)` of the centre
made of the tensor constraint of `Ρ` and the isomorphism `φ : Φ ≅ 𝟭 A`. -/
theorem centralRightAction_twistedBalancing_hom (m : M) (a d : A) :
    letI := centralRightAction Ρ
    (twistedBalancing Φ φ m a d).hom =
      (α_ m (Ρ.obj a).1 (Ρ.obj d).1).hom ≫ m ◁ (μ Ρ a d ≫ Ρ.map (φ.inv.app a ▷ d)).f :=
  (congrArg (· ≫ m ◁ (Ρ.map (φ.inv.app a ▷ d)).f)
    (centralRightAction_actionAssocIso_inv Ρ m a d)).trans <| (Category.assoc _ _ _).trans <|
      congrArg ((α_ m (Ρ.obj a).1 (Ρ.obj d).1).hom ≫ ·)
        (MonoidalCategory.whiskerLeft_comp m _ _).symm

/-- The action functor `(m, a) ↦ m ⊗ Ρ a` on a morphism of the first variable. -/
theorem actFunctor_map_fst {m m' : M} (f : m ⟶ m') (a : A) :
    letI := centralRightAction Ρ
    (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
      (Prod.mkHom f (𝟙 a)) = f ▷ (Ρ.obj a).1 := by
  change f ▷ (Ρ.obj a).1 ≫ m' ◁ (Ρ.map (𝟙 a)).f = _
  rw [Ρ.map_id, Center.id_f, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- The action functor `(m, a) ↦ m ⊗ Ρ a` on a morphism of the second variable. -/
theorem actFunctor_map_snd (m : M) {a a' : A} (g : a ⟶ a') :
    letI := centralRightAction Ρ
    (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
      (Prod.mkHom (𝟙 m) g) = m ◁ (Ρ.map g).f := by
  change 𝟙 m ▷ (Ρ.obj a).1 ≫ m ◁ (Ρ.map g).f = _
  rw [id_whiskerRight, Category.id_comp]

/-- Associativity of the tensor constraint of `Ρ` twisted by `φ : Φ ≅ 𝟭 A`: the morphisms
`Ρ a ⊗ Ρ d ⟶ Ρ (Φ a ⊗ d)` made of the tensor constraint of `Ρ` and `φ` are compatible with
the associators. -/
theorem tensorμ_twist_associativity (a d₁ d₂ : A) :
    Ρ.obj a ◁ μ Ρ d₁ d₂ ≫ (μ Ρ a (d₁ ⊗ d₂) ≫ Ρ.map (φ.inv.app a ▷ (d₁ ⊗ d₂))) ≫
        Ρ.map (α_ (Φ.obj a) d₁ d₂).inv =
      (α_ (Ρ.obj a) (Ρ.obj d₁) (Ρ.obj d₂)).inv ≫
        (μ Ρ a d₁ ≫ Ρ.map (φ.inv.app a ▷ d₁)) ▷ Ρ.obj d₂ ≫ μ Ρ (Φ.obj a ⊗ d₁) d₂ := by
  have h : Ρ.map (φ.inv.app a ▷ (d₁ ⊗ d₂)) ≫ Ρ.map (α_ (Φ.obj a) d₁ d₂).inv =
      Ρ.map (α_ a d₁ d₂).inv ≫ Ρ.map ((φ.inv.app a ▷ d₁) ▷ d₂) := by
    rw [← Ρ.map_comp, ← Ρ.map_comp, associator_inv_naturality_left]
    rfl
  rw [Category.assoc, h, Functor.LaxMonoidal.associativity_inv_assoc, comp_whiskerRight,
    Category.assoc, μ_natural_left]

/-- The balancing of the action functor `(m, a) ↦ m ⊗ Ρ a` is compatible with the tensor
product in the first pair of variables: moving `a` from `c₁` to `d₁` inside
`(c₁ ⊙ᵣ d₁) ⊗ (c₂ ⊙ᵣ d₂)` is moving it inside `(c₁ ⊗ c₂) ⊙ᵣ (d₁ ⊗ d₂)` after passing it
across `c₂` with the half-braiding of `Ρ a`. -/
theorem twistedBalancing_tensor_left (c₁ c₂ : M) (a d₁ d₂ : A) :
    letI := centralRightAction Ρ
    letI := actFunctorMonoidal Ρ
    ((twistedBalancing Φ φ c₁ a d₁).hom ▷ (c₂ ⊙ᵣ d₂)) ≫
        μ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip)
          (c₁, Φ.obj a ⊗ d₁) (c₂, d₂) =
      μ (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip)
          (c₁ ⊙ᵣ a, d₁) (c₂, d₂) ≫
        (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
          (Prod.mkHom ((α_ c₁ (Ρ.obj a).1 c₂).hom ≫
            (c₁ ◁ ((Ρ.obj a).2.β c₂).hom) ≫ (α_ c₁ c₂ (Ρ.obj a).1).inv)
            (𝟙 (d₁ ⊗ d₂))) ≫
          (twistedBalancing Φ φ (c₁ ⊗ c₂) a (d₁ ⊗ d₂)).hom ≫
            (Functor.uncurry.obj (MonoidalRightAction.curriedAction A M).flip).map
              (Prod.mkHom (𝟙 (c₁ ⊗ c₂)) (α_ (Φ.obj a) d₁ d₂).inv) := by
  have hg := (μ Ρ a d₁ ≫ Ρ.map (φ.inv.app a ▷ d₁)).comm c₂
  have w := (congrArg Center.Hom.f (tensorμ_twist_associativity Ρ Φ φ a d₁ d₂)).trans
    (congrArg (· ≫ (μ Ρ a d₁ ≫ Ρ.map (φ.inv.app a ▷ d₁)).f ▷ (Ρ.obj d₂).1 ≫
      (μ Ρ (Φ.obj a ⊗ d₁) d₂).f) (Center.associator_inv_f _ _ _))
  rw [actFunctorMonoidal_μ, actFunctorMonoidal_μ, centralRightAction_twistedBalancing_hom,
    centralRightAction_twistedBalancing_hom, actFunctor_map_fst, actFunctor_map_snd]
  exact actCenterμ_balancing c₁ c₂ (Ρ.obj a) (Ρ.obj d₁) (Ρ.obj d₂) (Ρ.obj (Φ.obj a ⊗ d₁))
    (μ Ρ a d₁ ≫ Ρ.map (φ.inv.app a ▷ d₁)).f (μ Ρ (Φ.obj a ⊗ d₁) d₂).f (μ Ρ d₁ d₂).f
    (μ Ρ a (d₁ ⊗ d₂) ≫ Ρ.map (φ.inv.app a ▷ (d₁ ⊗ d₂))).f (Ρ.map (α_ (Φ.obj a) d₁ d₂).inv).f
    (by simpa only [Functor.id_obj, Center.comp_f, Center.tensor_fst, Center.tensor_β,
      Iso.trans_hom, whiskerLeftIso_hom, Iso.symm_hom, whiskerRightIso_hom, Category.assoc]
      using hg) w

end

end PrTensorLemmas
