/-
Central functors twisted by automorphisms of the identity functor.
-/
import Canon.CategoryTheory.Monoidal.Fusion.DeEquivariantization
import Canon.Lemmas.PrTensor.Rebraid
import Canon.Lemmas.Published5.TwistedHalfBraiding
import Canon.Lemmas.TensorCat.Equivariantization
import Canon.TensorCat.Gauging.RepEmbedding

/-!
# Twisted central functors

Let `κ` and `θ` be monoidal automorphisms of order two of the identity functor of a rational
monoidal category `D`. They give every half-braiding of an object `X` a twisted one, in which the
part of `X` where `κ` is `-1` passes an object `Y` with the automorphism `θ` of `Y`. So a central
functor to `D` has a twisted one with the same underlying functor, provided that `θ` is the identity
on its values.

* `Published5.involutionBraiding`: the twisted half-braiding.
* `Published5.twistCentralFunctor`: the twisted central functor.
-/

noncomputable section
namespace Published5
open CategoryTheory MonoidalCategory
open Functor.LaxMonoidal

universe v u v₁ u₁

section Parts

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℚ D] {κ : ∀ Y : D, Y ⟶ Y}

/-- The part on which an involution is the identity. -/
def evenPart (κ : ∀ Y : D, Y ⟶ Y) (Y : D) : Y ⟶ Y := (1 / 2 : ℚ) • 𝟙 Y + (1 / 2 : ℚ) • κ Y

/-- The part on which an involution is minus the identity. -/
def oddPart (κ : ∀ Y : D, Y ⟶ Y) (Y : D) : Y ⟶ Y := (1 / 2 : ℚ) • 𝟙 Y + (-1 / 2 : ℚ) • κ Y

theorem evenPart_add_oddPart (Y : D) : evenPart κ Y + oddPart κ Y = 𝟙 Y := by
  rw [evenPart, oddPart]
  module

section
variable (h : ∀ Y, κ Y ≫ κ Y = 𝟙 Y)
include h

theorem evenPart_comp_self (Y : D) : evenPart κ Y ≫ evenPart κ Y = evenPart κ Y := by
  simp only [evenPart, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, h]
  module

theorem oddPart_comp_self (Y : D) : oddPart κ Y ≫ oddPart κ Y = oddPart κ Y := by
  simp only [oddPart, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, h]
  module

theorem evenPart_comp_oddPart (Y : D) : evenPart κ Y ≫ oddPart κ Y = 0 := by
  simp only [evenPart, oddPart, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, h]
  module

theorem oddPart_comp_evenPart (Y : D) : oddPart κ Y ≫ evenPart κ Y = 0 := by
  simp only [evenPart, oddPart, Linear.smul_comp, Linear.comp_smul, Preadditive.add_comp,
    Preadditive.comp_add, Category.id_comp, Category.comp_id, h]
  module
end

section
variable (h : ∀ {Y Z : D} (f : Y ⟶ Z), f ≫ κ Z = κ Y ≫ f)
include h

theorem comp_evenPart {Y Z : D} (f : Y ⟶ Z) : f ≫ evenPart κ Z = evenPart κ Y ≫ f := by
  simp [evenPart, h]

theorem comp_oddPart {Y Z : D} (f : Y ⟶ Z) : f ≫ oddPart κ Z = oddPart κ Y ≫ f := by
  simp [oddPart, h]
end

variable [MonoidalCategory D] [MonoidalPreadditive D] [MonoidalLinear ℚ D]

section
variable (h : ∀ Y Z, κ (Y ⊗ Z) = κ Y ⊗ₘ κ Z)
include h

theorem evenPart_tensor (Y Z : D) : evenPart κ (Y ⊗ Z) =
    (evenPart κ Y ⊗ₘ evenPart κ Z) + (oddPart κ Y ⊗ₘ oddPart κ Z) := by
  simp [evenPart, oddPart, h, MonoidalCategory.tensorHom_def]
  module

theorem oddPart_tensor (Y Z : D) : oddPart κ (Y ⊗ Z) =
    (evenPart κ Y ⊗ₘ oddPart κ Z) + (oddPart κ Y ⊗ₘ evenPart κ Z) := by
  simp [evenPart, oddPart, h, MonoidalCategory.tensorHom_def]
  module

end

omit [Preadditive D] [Linear ℚ D] [MonoidalPreadditive D] [MonoidalLinear ℚ D] in
/-- A monoidal involution of the identity functor commutes with all half-braidings. -/
theorem involution_halfBraiding (h : ∀ {Y Z : D} (f : Y ⟶ Z), f ≫ κ Z = κ Y ≫ f)
    (h' : ∀ Y Z, κ (Y ⊗ Z) = κ Y ⊗ₘ κ Z) (h2 : ∀ Y, κ Y ≫ κ Y = 𝟙 Y) {X : D} (b : HalfBraiding X)
    (Y : D) : κ X ▷ Y ≫ (b.β Y).hom = (b.β Y).hom ≫ Y ◁ κ X := by
  have : Mono (κ Y ▷ X) := ⟨fun f g e => by
    have := congrArg (· ≫ κ Y ▷ X) e
    simpa [← comp_whiskerRight, h2] using this⟩
  have h3 := h (b.β Y).hom
  rw [h', h', MonoidalCategory.tensorHom_def', MonoidalCategory.tensorHom_def, Category.assoc,
    b.naturality, ← Category.assoc, ← Category.assoc] at h3
  exact ((cancel_mono (κ Y ▷ X)).1 h3).symm

end Parts

section Functor

variable {D : Type u} [Category.{v} D] [Preadditive D] [Linear ℚ D] [MonoidalCategory D]
  [MonoidalPreadditive D] [MonoidalLinear ℚ D]
  {κ θ : ∀ Y : D, Y ⟶ Y} (hκ : ∀ {Y Z : D} (f : Y ⟶ Z), f ≫ κ Z = κ Y ≫ f)
  (hκt : ∀ Y Z, κ (Y ⊗ Z) = κ Y ⊗ₘ κ Z) (hκ2 : ∀ Y, κ Y ≫ κ Y = 𝟙 Y) (hκu : κ (𝟙_ D) = 𝟙 _)
  (hθ : ∀ {Y Z : D} (f : Y ⟶ Z), f ≫ θ Z = θ Y ≫ f)
  (hθt : ∀ Y Z, θ (Y ⊗ Z) = θ Y ⊗ₘ θ Z) (hθ2 : ∀ Y, θ Y ≫ θ Y = 𝟙 Y)

/-- The half-braiding of `X` in which the odd part for `κ` passes `Y` with `θ`. -/
def involutionBraiding (X : Center D) : HalfBraiding X.1 :=
  twistedHalfBraiding (evenPart_comp_self hκ2 X.1) (evenPart_comp_oddPart hκ2 X.1)
    (oddPart_comp_evenPart hκ2 X.1) (oddPart_comp_self hκ2 X.1) (evenPart_add_oddPart X.1) X.2
    (fun Y => by simp [evenPart, involution_halfBraiding hκ hκt hκ2 X.2 Y])
    (fun Y => by simp [oddPart, involution_halfBraiding hκ hκt hκ2 X.2 Y]) hθ hθ2 hθt

include hκ in
omit [MonoidalPreadditive D] [MonoidalLinear ℚ D] in
theorem whiskerRight_twist {X X' : D} (f : X ⟶ X') (U : D) :
    f ▷ U ≫ twist (evenPart κ X') (oddPart κ X') θ U =
      twist (evenPart κ X) (oddPart κ X) θ U ≫ f ▷ U := by
  rw [twist, twist, Preadditive.comp_add, Preadditive.add_comp, ← comp_whiskerRight,
    comp_evenPart hκ, comp_whiskerRight, whiskerRight_comp_tensorHom, comp_oddPart hκ,
    tensorHom_comp_whiskerRight]

theorem whiskerRight_involutionBraiding {X X' : Center D} (f : X ⟶ X') (U : D) :
    f.f ▷ U ≫ ((involutionBraiding hκ hκt hκ2 hθ hθt hθ2 X').β U).hom =
      ((involutionBraiding hκ hκt hκ2 hθ hθt hθ2 X).β U).hom ≫ U ◁ f.f := by
  change f.f ▷ U ≫ twist _ _ θ U ≫ _ = (twist _ _ θ U ≫ _) ≫ _
  rw [reassoc_of% whiskerRight_twist hκ, f.comm, Category.assoc]

include hκt hθ2 in
theorem twist_tensor (X X' U : D) :
    twist (evenPart κ (X ⊗ X')) (oddPart κ (X ⊗ X')) θ U ≫ (α_ X X' U).hom =
      (α_ X X' U).hom ≫ X ◁ twist (evenPart κ X') (oddPart κ X') θ U ≫
        (evenPart κ X ▷ (X' ⊗ U) + (oddPart κ X ⊗ₘ X' ◁ θ U)) := by
  have h1 : X ◁ twist (evenPart κ X') (oddPart κ X') θ U ≫
      (evenPart κ X ▷ (X' ⊗ U) + (oddPart κ X ⊗ₘ X' ◁ θ U)) =
      (evenPart κ X ⊗ₘ evenPart κ X' ▷ U) + (evenPart κ X ⊗ₘ (oddPart κ X' ⊗ₘ θ U)) +
        (oddPart κ X ⊗ₘ (evenPart κ X' ⊗ₘ θ U)) + (oddPart κ X ⊗ₘ oddPart κ X' ▷ U) := by
    have h2 (r : X ⟶ X) (s : X' ⊗ U ⟶ X' ⊗ U) : X ◁ s ≫ r ▷ (X' ⊗ U) = r ⊗ₘ s :=
      (MonoidalCategory.tensorHom_def' r s).symm
    have h3 : (oddPart κ X' ⊗ₘ θ U) ≫ X' ◁ θ U = oddPart κ X' ▷ U := by
      rw [tensorHom_comp_whiskerLeft, hθ2, MonoidalCategory.tensorHom_id]
    rw [twist, MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.comp_add, h2, h2, whiskerLeft_comp_tensorHom, whiskerLeft_comp_tensorHom, h3,
      ← MonoidalCategory.tensorHom_def (evenPart κ X')]
    abel
  have h4 (r : X ⟶ X) (s : X' ⟶ X') (f : U ⟶ U) :
      ((r ⊗ₘ s) ⊗ₘ f) ≫ (α_ X X' U).hom = (α_ X X' U).hom ≫ (r ⊗ₘ s ⊗ₘ f) :=
    associator_naturality r s f
  have h5 (r : X ⟶ X) (s : X' ⟶ X') :
      (r ⊗ₘ s) ▷ U ≫ (α_ X X' U).hom = (α_ X X' U).hom ≫ (r ⊗ₘ s ▷ U) := by
    simpa using h4 r s (𝟙 U)
  have h6 (a b : X ⊗ X' ⟶ X ⊗ X') : (a + b) ⊗ₘ θ U = (a ⊗ₘ θ U) + (b ⊗ₘ θ U) := by
    simp [MonoidalCategory.tensorHom_def]
  rw [h1, twist, evenPart_tensor hκt, oddPart_tensor hκt, MonoidalPreadditive.add_whiskerRight, h6,
    Preadditive.add_comp, Preadditive.add_comp, Preadditive.add_comp, h4, h4, h5, h5]
  simp only [Preadditive.comp_add]
  abel

theorem involutionBraiding_tensor (X X' : Center D) (U : D) :
    ((involutionBraiding hκ hκt hκ2 hθ hθt hθ2 (X ⊗ X')).β U).hom =
      (α_ X.1 X'.1 U).hom ≫
        X.1 ◁ ((involutionBraiding hκ hκt hκ2 hθ hθt hθ2 X').β U).hom ≫ (α_ X.1 U X'.1).inv ≫
          ((involutionBraiding hκ hκt hκ2 hθ hθt hθ2 X).β U).hom ▷ X'.1 ≫ (α_ U X.1 X'.1).hom := by
  have h1 : X.1 ◁ (X'.2.β U).hom ≫ (α_ X.1 U X'.1).inv ≫
      twist (evenPart κ X.1) (oddPart κ X.1) θ U ▷ X'.1 =
      (evenPart κ X.1 ▷ (X'.1 ⊗ U) + (oddPart κ X.1 ⊗ₘ X'.1 ◁ θ U)) ≫ X.1 ◁ (X'.2.β U).hom ≫
        (α_ X.1 U X'.1).inv := by
    have h2 := associator_inv_naturality (oddPart κ X.1) (θ U) (𝟙 X'.1)
    rw [MonoidalCategory.tensorHom_id, MonoidalCategory.tensorHom_id] at h2
    rw [twist, MonoidalPreadditive.add_whiskerRight, Preadditive.add_comp, Preadditive.comp_add,
      Preadditive.comp_add, ← associator_inv_naturality_left, whisker_exchange_assoc, ← h2,
      whiskerLeft_comp_tensorHom_assoc, tensorHom_comp_whiskerLeft_assoc, X'.2.naturality]
  change twist (evenPart κ (X.1 ⊗ X'.1)) (oddPart κ (X.1 ⊗ X'.1)) θ U ≫ (α_ X.1 X'.1 U).hom ≫
      X.1 ◁ (X'.2.β U).hom ≫ (α_ X.1 U X'.1).inv ≫ (X.2.β U).hom ▷ X'.1 ≫ (α_ U X.1 X'.1).hom =
    (α_ X.1 X'.1 U).hom ≫ X.1 ◁ (twist _ _ θ U ≫ (X'.2.β U).hom) ≫ (α_ X.1 U X'.1).inv ≫
      (twist _ _ θ U ≫ (X.2.β U).hom) ▷ X'.1 ≫ (α_ U X.1 X'.1).hom
  rw [reassoc_of% twist_tensor hκt hθ2, comp_whiskerRight, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc]
  rw [reassoc_of% h1]

omit [MonoidalLinear ℚ D] in
theorem twist_of_eq_id (X : D) {U : D} (h : θ U = 𝟙 U) :
    twist (evenPart κ X) (oddPart κ X) θ U = 𝟙 _ := by
  rw [twist, h, MonoidalCategory.tensorHom_id, ← MonoidalPreadditive.add_whiskerRight,
    evenPart_add_oddPart, id_whiskerRight]

include hκu in
omit [MonoidalLinear ℚ D] in
theorem twist_unit (U : D) : twist (evenPart κ (𝟙_ D)) (oddPart κ (𝟙_ D)) θ U = 𝟙 _ := by
  have h1 : evenPart κ (𝟙_ D) = 𝟙 _ := by
    rw [evenPart, hκu]
    module
  have h2 : oddPart κ (𝟙_ D) = 0 := by
    rw [oddPart, hκu]
    module
  rw [twist, h1, h2, zero_tensorHom, add_zero, id_whiskerRight]

variable {A : Type u₁} [Category.{v₁} A] [MonoidalCategory A]

/-- The functor to the centre with the twisted half-braidings. -/
def twistCenter (F : A ⥤ Center D) : A ⥤ Center D :=
  PrTensorLemmas.rebraid F (fun V => involutionBraiding hκ hκt hκ2 hθ hθt hθ2 (F.obj V))
    fun f U => whiskerRight_involutionBraiding hκ hκt hκ2 hθ hθt hθ2 (F.map f) U

/-- The functor to the centre with the twisted half-braidings is monoidal. -/
@[instance_reducible]
def twistCenterMonoidal (F : A ⥤ Center D) [F.Monoidal] :
    (twistCenter hκ hκt hκ2 hθ hθt hθ2 F).Monoidal :=
  PrTensorLemmas.rebraidMonoidal F _
    (fun f U => whiskerRight_involutionBraiding hκ hκt hκ2 hθ hθt hθ2 (F.map f) U)
    (fun U => by
      refine (whiskerRight_involutionBraiding hκ hκt hκ2 hθ hθt hθ2 (ε F) U).trans ?_
      exact congrArg (· ≫ U ◁ (ε F).f) ((congrArg (· ≫ ((𝟙_ (Center D)).2.β U).hom)
        (twist_unit hκu U)).trans (Category.id_comp _)))
    fun p q U => by
      refine (whiskerRight_involutionBraiding hκ hκt hκ2 hθ hθt hθ2 (μ F p q) U).trans ?_
      exact congrArg (· ≫ U ◁ (μ F p q).f)
        (involutionBraiding_tensor hκ hκt hκ2 hθ hθt hθ2 (F.obj p) (F.obj q) U)

/-- The twisted half-braidings are compatible with the braiding when `θ` is trivial on the image. -/
theorem twistCenter_braided {G : Type} [Group G] (Φ : CentralFunctor (Rep.FinDim ℚ G) D)
    (h : ∀ V, θ (Φ.toFunctor.obj V).1 = 𝟙 _) (V W : Rep.FinDim ℚ G) :
    letI := twistCenterMonoidal hκ hκt hκ2 hκu hθ hθt hθ2 Φ.toFunctor
    μ (twistCenter hκ hκt hκ2 hθ hθt hθ2 Φ.toFunctor) V W ≫
        (twistCenter hκ hκt hκ2 hθ hθt hθ2 Φ.toFunctor).map (β_ V W).hom =
      (β_ ((twistCenter hκ hκt hκ2 hθ hθt hθ2 Φ.toFunctor).obj W)
          ((twistCenter hκ hκt hκ2 hθ hθt hθ2 Φ.toFunctor).obj V)).inv ≫
        μ (twistCenter hκ hκt hκ2 hθ hθt hθ2 Φ.toFunctor) W V := by
  have h1 : (β_ (Φ.toFunctor.obj W) (Φ.toFunctor.obj V)).hom ≫ μ Φ.toFunctor V W ≫
      Φ.toFunctor.map (β_ V W).hom = μ Φ.toFunctor W V :=
    (Iso.eq_inv_comp _).1 (letI : BraidedCategory (Center D) := reverseBraiding (Center D)
      letI := Φ.braided
      Functor.Braided.braided (F := Φ.toFunctor) V W)
  refine (Iso.eq_inv_comp _).2 (Center.ext _ _ ?_)
  have h2 := twist_of_eq_id (κ := κ) (Φ.toFunctor.obj W).1 (h V)
  exact (congrArg (· ≫ (μ Φ.toFunctor V W ≫ Φ.toFunctor.map (β_ V W).hom).f)
    ((congrArg (· ≫ ((Φ.toFunctor.obj W).2.β (Φ.toFunctor.obj V).1).hom) h2).trans
      (Category.id_comp _))).trans (congrArg Center.Hom.f h1)

/-- The central functor with the twisted half-braidings. -/
def twistCentralFunctor {G : Type} [Group G] (Φ : CentralFunctor (Rep.FinDim ℚ G) D)
    (h : ∀ V, θ (Φ.toFunctor.obj V).1 = 𝟙 _) : CentralFunctor (Rep.FinDim ℚ G) D where
  toFunctor := twistCenter hκ hκt hκ2 hθ hθt hθ2 Φ.toFunctor
  braided :=
    letI : BraidedCategory (Center D) := reverseBraiding (Center D)
    { toMonoidal := twistCenterMonoidal hκ hκt hκ2 hκu hθ hθt hθ2 Φ.toFunctor
      braided := twistCenter_braided hκ hκt hκ2 hκu hθ hθt hθ2 Φ h }

variable {G : Type} [Group G] (Φ : CentralFunctor (Rep.FinDim ℚ G) D)
  (h : ∀ V, θ (Φ.toFunctor.obj V).1 = 𝟙 _)

theorem ε_twistCentralFunctor :
    ε ((twistCentralFunctor hκ hκt hκ2 hκu hθ hθt hθ2 Φ h).toFunctor ⋙ Center.forget D) =
      ε (Φ.toFunctor ⋙ Center.forget D) :=
  rfl

theorem μ_twistCentralFunctor (V W : Rep.FinDim ℚ G) :
    μ ((twistCentralFunctor hκ hκt hκ2 hκu hθ hθt hθ2 Φ h).toFunctor ⋙ Center.forget D) V W =
      μ (Φ.toFunctor ⋙ Center.forget D) V W :=
  rfl

/-- Where both automorphisms are minus the identity, the twisted half-braiding is minus the given
one. -/
theorem halfBraiding_twistCentralFunctor {V : Rep.FinDim ℚ G} {Y : D}
    (hV : κ (Φ.toFunctor.obj V).1 = -𝟙 _) (hY : θ Y = -𝟙 Y) :
    (((twistCentralFunctor hκ hκt hκ2 hκu hθ hθt hθ2 Φ h).toFunctor.obj V).2.β Y).hom =
      -((Φ.toFunctor.obj V).2.β Y).hom := by
  have h1 : evenPart κ (Φ.toFunctor.obj V).1 = 0 := by
    rw [evenPart, hV]
    module
  have h2 : oddPart κ (Φ.toFunctor.obj V).1 = 𝟙 _ := by
    rw [oddPart, hV]
    module
  change twist (evenPart κ _) (oddPart κ _) θ Y ≫ ((Φ.toFunctor.obj V).2.β Y).hom = _
  rw [twist, h1, h2, hY, MonoidalPreadditive.zero_whiskerRight, zero_add,
    MonoidalCategory.id_tensorHom]
  exact (congrArg (· ≫ _) (((tensoringLeft D).obj _).map_neg.trans
    (congrArg Neg.neg (whiskerLeft_id _ Y)))).trans ((Preadditive.neg_comp _ _).trans
      (congrArg Neg.neg (Category.id_comp _)))

end Functor

section Equivariant

open TensorCat

variable {G : Type} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear ℚ C] {T : GroupAction G C}
  [∀ g, (T.F g).Additive] [∀ g, Functor.Linear ℚ (T.F g)] {κ θ : ∀ Y : Equivariant T, Y ⟶ Y}

/-- The twisted central functor has the same vectors. -/
theorem isRepEmbeddingVia_twistCentralFunctor
    (hκ : ∀ {Y Z : Equivariant T} (f : Y ⟶ Z), f ≫ κ Z = κ Y ≫ f)
    (hκt : ∀ Y Z, κ (Y ⊗ Z) = κ Y ⊗ₘ κ Z) (hκ2 : ∀ Y, κ Y ≫ κ Y = 𝟙 Y)
    (hκu : κ (𝟙_ (Equivariant T)) = 𝟙 _)
    (hθ : ∀ {Y Z : Equivariant T} (f : Y ⟶ Z), f ≫ θ Z = θ Y ≫ f)
    (hθt : ∀ Y Z, θ (Y ⊗ Z) = θ Y ⊗ₘ θ Z) (hθ2 : ∀ Y, θ Y ≫ θ Y = 𝟙 Y)
    (Φ : CentralFunctor (Rep.FinDim ℚ G) (Equivariant T)) (h : ∀ V, θ (Φ.toFunctor.obj V).1 = 𝟙 _)
    {e : ∀ V : Rep.FinDim ℚ G, V.obj.V →ₗ[ℚ]
      (𝟙_ C ⟶ ((Φ.toFunctor ⋙ Center.forget (Equivariant T)).obj V).obj)}
    (he : Equivariant.IsRepEmbeddingVia (Φ.toFunctor ⋙ Center.forget (Equivariant T)) e) :
    Equivariant.IsRepEmbeddingVia ((twistCentralFunctor hκ hκt hκ2 hκu hθ hθt hθ2 Φ h).toFunctor ⋙
      Center.forget (Equivariant T)) e :=
  ⟨he.1, he.2.1, he.2.2.1, he.2.2.2.1.trans
      (congrArg Subtype.val (ε_twistCentralFunctor hκ hκt hκ2 hκu hθ hθt hθ2 Φ h).symm),
    fun V W x y => (he.2.2.2.2 V W x y).trans
      (congrArg (fun t => (λ_ (𝟙_ C)).inv ≫ (e V x ⊗ₘ e W y) ≫ Subtype.val t)
        (μ_twistCentralFunctor hκ hκt hκ2 hκu hθ hθt hθ2 Φ h V W).symm)⟩

end Equivariant

end Published5
