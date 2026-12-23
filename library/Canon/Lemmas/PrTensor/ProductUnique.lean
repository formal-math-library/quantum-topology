/-
Uniqueness of the tensor structure and of the braiding of a Deligne–Kelly product of tensor
categories: natural transformations are determined by the pure tensors.
-/
import Canon.Lemmas.PrTensor.Tensor
import Canon.PrTensor.Basic
import Canon.PrTensor.DeligneKelly
import Canon.TensorCat.ProdBraided
import Mathlib.CategoryTheory.Functor.Currying
import Mathlib.CategoryTheory.Monoidal.Functor
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Products.Basic

/-!
# The tensor structure of a Deligne–Kelly product is determined by the pure tensors

Let `T : M × N ⥤ P` exhibit `P` as a Deligne–Kelly product. By the universal property,
composition with `T` is fully faithful on cocontinuous linear functors out of `P`.

* `PrTensorLemmas.natTrans_ext_of_isDeligneKellyProduct`,
  `PrTensorLemmas.exists_natTrans_of_isDeligneKellyProduct`,
  `PrTensorLemmas.eq_of_eq_on_pureTensors`: natural transformations between cocontinuous
  linear functors out of `P` are determined by, and can be defined on, the pure tensors.
* `PrTensorLemmas.natTrans_ext_of_isDeligneKellyProduct₂`,
  `PrTensorLemmas.exists_natTrans_of_isDeligneKellyProduct₂`,
  `PrTensorLemmas.exists_natIso_of_isDeligneKellyProduct₂`: the same for functors of two
  variables, each in a Deligne–Kelly product, that are cocontinuous and linear in each.

Now let `T : C × D ⥤ E` and `T' : C × D ⥤ E'` be monoidal functors of two variables into
tensor categories in the presentable setting, of which `T` exhibits a Deligne–Kelly product,
and let `e : E ⥤ E'` be a cocontinuous linear functor with an isomorphism `i : T ⋙ e ≅ T'`.

* `PrTensorLemmas.pureTensorIso`, `PrTensorLemmas.pureUnitIso`: the comparisons
  `e (T p) ⊗ e (T q) ≅ e (T p ⊗ T q)` and `𝟙 ≅ e 𝟙` built from the tensorators and the unit
  morphisms of `T` and `T'`.
* `PrTensorLemmas.exists_tensorator`: the first extends to an isomorphism
  `e x ⊗ e y ≅ e (x ⊗ y)` natural in `x` and `y`.
* `PrTensorLemmas.monoidalOfTensorator`, `PrTensorLemmas.isMonoidal_of_tensorator`,
  `PrTensorLemmas.exists_monoidal_isMonoidal`: this makes `e` a monoidal functor for which
  `i` is a monoidal isomorphism.
* `PrTensorLemmas.tensorator_braiding`, `PrTensorLemmas.braidedOfTensorator`,
  `PrTensorLemmas.exists_braided_isMonoidal`: when `T` and `T'` are braided for the
  componentwise braiding, `e` is braided.

Conversely, `PrTensorLemmas.isDeligneKellyProduct_comp_equivalence`: the composite of `T`
with an additive linear equivalence of its target exhibits a Deligne–Kelly product.
-/

namespace PrTensorLemmas

open CategoryTheory CategoryTheory.Limits PrTensor

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

section OneVariable

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]

/-- Two natural transformations between cocontinuous linear functors out of a Deligne–Kelly
product that agree on the pure tensors are equal. -/
theorem natTrans_ext_of_isDeligneKellyProduct {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {G G' : P ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G') {α β : G ⟶ G'}
    (h : ∀ p : M × N, α.app (T.obj p) = β.app (T.obj p)) : α = β := by
  have := hT.isEquivalence L
  let Φ := postcompBilinear k L (Functor.curry.obj T) hT.isCocontinuousBilinear
  have e : (ObjectProperty.homMk α : (⟨G, hG⟩ : (cocontinuousLinear k P L).FullSubcategory) ⟶
      ⟨G', hG'⟩) = ObjectProperty.homMk β := by
    refine Φ.map_injective (InducedCategory.hom_ext ?_)
    ext m n
    exact h (m, n)
  exact congrArg InducedCategory.Hom.hom e

/-- A family of morphisms between the values on the pure tensors of two cocontinuous linear
functors out of a Deligne–Kelly product, natural in the pair, extends to a natural
transformation. -/
theorem exists_natTrans_of_isDeligneKellyProduct {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {G G' : P ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (θ : ∀ p : M × N, G.obj (T.obj p) ⟶ G'.obj (T.obj p))
    (hθ : ∀ {p q : M × N} (f : p ⟶ q), G.map (T.map f) ≫ θ q = θ p ≫ G'.map (T.map f)) :
    ∃ α : G ⟶ G', ∀ p : M × N, α.app (T.obj p) = θ p := by
  have := hT.isEquivalence L
  let Φ := postcompBilinear k L (Functor.curry.obj T) hT.isCocontinuousBilinear
  let τ : Φ.obj ⟨G, hG⟩ ⟶ Φ.obj ⟨G', hG'⟩ := ObjectProperty.homMk
    { app := fun m =>
        { app := fun n => θ (m, n)
          naturality := fun n n' g => hθ (Prod.mkHom (𝟙 m) g) }
      naturality := fun m m' f => by
        ext n
        exact hθ (Prod.mkHom f (𝟙 n)) }
  refine ⟨(Φ.preimage τ).hom, fun p => ?_⟩
  have h := congrArg (fun σ => (NatTrans.app (NatTrans.app σ.hom p.1) p.2)) (Φ.map_preimage τ)
  exact h

/-- Two natural families of morphisms between the values of two cocontinuous linear functors
out of a Deligne–Kelly product that agree on the pure tensors are equal. -/
theorem eq_of_eq_on_pureTensors {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {G G' : P ⥤ L}
    (hG : IsCocontinuousLinear k G) (hG' : IsCocontinuousLinear k G')
    (a b : ∀ x : P, G.obj x ⟶ G'.obj x)
    (ha : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ a y = a x ≫ G'.map f)
    (hb : ∀ {x y : P} (f : x ⟶ y), G.map f ≫ b y = b x ≫ G'.map f)
    (h : ∀ p : M × N, a (T.obj p) = b (T.obj p)) (x : P) : a x = b x :=
  congrArg (fun σ => NatTrans.app σ x) (natTrans_ext_of_isDeligneKellyProduct k hT hG hG'
    (α := ⟨a, fun _ _ f => ha f⟩) (β := ⟨b, fun _ _ f => hb f⟩) h)

end OneVariable

section TwoVariables

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {M' : Type (u + 1)} [Category.{u} M'] [Preadditive M'] [Linear k M']
variable {N' : Type (u + 1)} [Category.{u} N'] [Preadditive N'] [Linear k N']
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']
variable {L : Type (u + 1)} [Category.{u} L] [Preadditive L] [Linear k L]
  [IsLocallyPresentable.{u} L]

/-- Two natural transformations between cocontinuous bilinear functors of two variables, each
in a Deligne–Kelly product, that agree on the pairs of pure tensors are equal. -/
theorem natTrans_ext_of_isDeligneKellyProduct₂ {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {T' : M' × N' ⥤ P'}
    (hT' : IsDeligneKellyProduct k (Functor.curry.obj T')) {F₁ F₂ : P ⥤ P' ⥤ L}
    (h₁ : IsCocontinuousBilinear k F₁) (h₂ : IsCocontinuousBilinear k F₂) {α β : F₁ ⟶ F₂}
    (h : ∀ (p : M × N) (q : M' × N'),
      (α.app (T.obj p)).app (T'.obj q) = (β.app (T.obj p)).app (T'.obj q)) : α = β := by
  have hA : ∀ p : M × N, α.app (T.obj p) = β.app (T.obj p) := fun p =>
    natTrans_ext_of_isDeligneKellyProduct k hT' (h₁.1 _) (h₂.1 _) (h p)
  ext x y
  have hB : ((flipFunctor P P' L).map α).app y = ((flipFunctor P P' L).map β).app y :=
    natTrans_ext_of_isDeligneKellyProduct k hT (h₁.2 y) (h₂.2 y)
      fun p => congrArg (fun σ => NatTrans.app σ y) (hA p)
  exact congrArg (fun σ => NatTrans.app σ x) hB

/-- A family of morphisms between the values on the pairs of pure tensors of two cocontinuous
bilinear functors of two variables, each in a Deligne–Kelly product, natural in each pair,
extends to a natural transformation. -/
theorem exists_natTrans_of_isDeligneKellyProduct₂ {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {T' : M' × N' ⥤ P'}
    (hT' : IsDeligneKellyProduct k (Functor.curry.obj T')) {F₁ F₂ : P ⥤ P' ⥤ L}
    (h₁ : IsCocontinuousBilinear k F₁) (h₂ : IsCocontinuousBilinear k F₂)
    (θ : ∀ (p : M × N) (q : M' × N'),
      (F₁.obj (T.obj p)).obj (T'.obj q) ⟶ (F₂.obj (T.obj p)).obj (T'.obj q))
    (hθ₁ : ∀ {p p' : M × N} (f : p ⟶ p') (q : M' × N'),
      (F₁.map (T.map f)).app (T'.obj q) ≫ θ p' q = θ p q ≫ (F₂.map (T.map f)).app (T'.obj q))
    (hθ₂ : ∀ (p : M × N) {q q' : M' × N'} (g : q ⟶ q'),
      (F₁.obj (T.obj p)).map (T'.map g) ≫ θ p q' = θ p q ≫ (F₂.obj (T.obj p)).map (T'.map g)) :
    ∃ α : F₁ ⟶ F₂, ∀ (p : M × N) (q : M' × N'), (α.app (T.obj p)).app (T'.obj q) = θ p q := by
  have h1 : ∀ p : M × N, ∃ a : F₁.obj (T.obj p) ⟶ F₂.obj (T.obj p),
      ∀ q : M' × N', a.app (T'.obj q) = θ p q := fun p =>
    exists_natTrans_of_isDeligneKellyProduct k hT' (h₁.1 _) (h₂.1 _) (θ p) (hθ₂ p)
  choose a ha using h1
  have h1b : ∀ {p p' : M × N} (f : p ⟶ p'),
      F₁.map (T.map f) ≫ a p' = a p ≫ F₂.map (T.map f) := fun {p p'} f =>
    natTrans_ext_of_isDeligneKellyProduct k hT' (h₁.1 _) (h₂.1 _) fun q => by
      rw [NatTrans.comp_app, NatTrans.comp_app, ha, ha]
      exact hθ₁ f q
  have h2 : ∀ y : P', ∃ b : F₁.flip.obj y ⟶ F₂.flip.obj y,
      ∀ p : M × N, b.app (T.obj p) = (a p).app y := fun y =>
    exists_natTrans_of_isDeligneKellyProduct k hT (h₁.2 y) (h₂.2 y) (fun p => (a p).app y)
      fun f => congrArg (fun σ => NatTrans.app σ y) (h1b f)
  choose b hb using h2
  have h2b : ∀ {y y' : P'} (g : y ⟶ y'),
      F₁.flip.map g ≫ b y' = b y ≫ F₂.flip.map g := fun {y y'} g =>
    natTrans_ext_of_isDeligneKellyProduct k hT (h₁.2 y) (h₂.2 y') fun p => by
      rw [NatTrans.comp_app, NatTrans.comp_app, hb, hb]
      exact (a p).naturality g
  refine ⟨{ app := fun x =>
              { app := fun y => (b y).app x
                naturality := fun y y' g => congrArg (fun σ => NatTrans.app σ x) (h2b g) }
            naturality := fun x x' f => by
              ext y
              exact (b y).naturality f }, fun p q => ?_⟩
  exact (hb (T'.obj q) p).trans (ha p q)

/-- A family of isomorphisms between the values on the pairs of pure tensors of two
cocontinuous bilinear functors of two variables, each in a Deligne–Kelly product, natural in
each pair, extends to a natural isomorphism. -/
theorem exists_natIso_of_isDeligneKellyProduct₂ {T : M × N ⥤ P}
    (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) {T' : M' × N' ⥤ P'}
    (hT' : IsDeligneKellyProduct k (Functor.curry.obj T')) {F₁ F₂ : P ⥤ P' ⥤ L}
    (h₁ : IsCocontinuousBilinear k F₁) (h₂ : IsCocontinuousBilinear k F₂)
    (θ : ∀ (p : M × N) (q : M' × N'),
      (F₁.obj (T.obj p)).obj (T'.obj q) ≅ (F₂.obj (T.obj p)).obj (T'.obj q))
    (hθ₁ : ∀ {p p' : M × N} (f : p ⟶ p') (q : M' × N'),
      (F₁.map (T.map f)).app (T'.obj q) ≫ (θ p' q).hom =
        (θ p q).hom ≫ (F₂.map (T.map f)).app (T'.obj q))
    (hθ₂ : ∀ (p : M × N) {q q' : M' × N'} (g : q ⟶ q'),
      (F₁.obj (T.obj p)).map (T'.map g) ≫ (θ p q').hom =
        (θ p q).hom ≫ (F₂.obj (T.obj p)).map (T'.map g)) :
    ∃ φ : F₁ ≅ F₂, ∀ (p : M × N) (q : M' × N'),
      (φ.hom.app (T.obj p)).app (T'.obj q) = (θ p q).hom := by
  obtain ⟨α, hα⟩ := exists_natTrans_of_isDeligneKellyProduct₂ k hT hT' h₁ h₂
    (fun p q => (θ p q).hom) hθ₁ hθ₂
  obtain ⟨β, hβ⟩ := exists_natTrans_of_isDeligneKellyProduct₂ k hT hT' h₂ h₁
    (fun p q => (θ p q).inv)
    (fun f q => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₁])
    (fun p _ _ g => by rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hθ₂])
  refine ⟨⟨α, β, ?_, ?_⟩, hα⟩
  · refine natTrans_ext_of_isDeligneKellyProduct₂ k hT hT' h₁ h₁ fun p q => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.hom_inv_id]
    rfl
  · refine natTrans_ext_of_isDeligneKellyProduct₂ k hT hT' h₂ h₂ fun p q => ?_
    rw [NatTrans.comp_app, NatTrans.comp_app, hα, hβ, Iso.inv_hom_id]
    rfl

end TwoVariables

section PureTensor

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
variable {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E']

/-- The comparison of the tensor products on pure tensors: for monoidal functors of two
variables `T` and `T'` and an isomorphism `i : T ⋙ e ≅ T'`, the isomorphism
`e (T p) ⊗ e (T q) ≅ e (T p ⊗ T q)` built from the tensorators of `T` and `T'`. -/
noncomputable def pureTensorIso (T : C × D ⥤ E) [T.Monoidal] (T' : C × D ⥤ E') [T'.Monoidal]
    {e : E ⥤ E'} (i : T ⋙ e ≅ T') (p q : C × D) :
    e.obj (T.obj p) ⊗ e.obj (T.obj q) ≅ e.obj (T.obj p ⊗ T.obj q) :=
  (i.app p ⊗ᵢ i.app q) ≪≫ Functor.Monoidal.μIso T' p q ≪≫ (i.app (p ⊗ q)).symm ≪≫
    e.mapIso (Functor.Monoidal.μIso T p q).symm

variable (T : C × D ⥤ E) [T.Monoidal] (T' : C × D ⥤ E') [T'.Monoidal] {e : E ⥤ E'}
  (i : T ⋙ e ≅ T')

/-- The comparison on pure tensors, written out. -/
theorem pureTensorIso_hom (p q : C × D) :
    (pureTensorIso T T' i p q).hom =
      (i.hom.app p ⊗ₘ i.hom.app q) ≫ μ T' p q ≫ i.inv.app (p ⊗ q) ≫ e.map (δ T p q) :=
  rfl

/-- The comparison on pure tensors is natural in the first pure tensor. -/
theorem pureTensorIso_natural_left {p p' : C × D} (f : p ⟶ p') (q : C × D) :
    e.map (T.map f) ▷ e.obj (T.obj q) ≫ (pureTensorIso T T' i p' q).hom =
      (pureTensorIso T T' i p q).hom ≫ e.map (T.map f ▷ T.obj q) := by
  have h₁ : e.map (T.map f) ≫ i.hom.app p' = i.hom.app p ≫ T'.map f := i.hom.naturality f
  have h₂ : T'.map (f ▷ q) ≫ i.inv.app (p' ⊗ q) = i.inv.app (p ⊗ q) ≫ e.map (T.map (f ▷ q)) :=
    i.inv.naturality (f ▷ q)
  have h₃ : e.map (T.map (f ▷ q)) ≫ e.map (δ T p' q) =
      e.map (δ T p q) ≫ e.map (T.map f ▷ T.obj q) := by
    rw [← e.map_comp, ← e.map_comp, δ_natural_left]
  rw [pureTensorIso_hom, pureTensorIso_hom, whiskerRight_comp_tensorHom_assoc, h₁,
    ← tensorHom_comp_whiskerRight_assoc, μ_natural_left_assoc, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- The comparison on pure tensors is natural in the second pure tensor. -/
theorem pureTensorIso_natural_right (p : C × D) {q q' : C × D} (g : q ⟶ q') :
    e.obj (T.obj p) ◁ e.map (T.map g) ≫ (pureTensorIso T T' i p q').hom =
      (pureTensorIso T T' i p q).hom ≫ e.map (T.obj p ◁ T.map g) := by
  have h₁ : e.map (T.map g) ≫ i.hom.app q' = i.hom.app q ≫ T'.map g := i.hom.naturality g
  have h₂ : T'.map (p ◁ g) ≫ i.inv.app (p ⊗ q') = i.inv.app (p ⊗ q) ≫ e.map (T.map (p ◁ g)) :=
    i.inv.naturality (p ◁ g)
  have h₃ : e.map (T.map (p ◁ g)) ≫ e.map (δ T p q') =
      e.map (δ T p q) ≫ e.map (T.obj p ◁ T.map g) := by
    rw [← e.map_comp, ← e.map_comp, δ_natural_right]
  rw [pureTensorIso_hom, pureTensorIso_hom, whiskerLeft_comp_tensorHom_assoc, h₁,
    ← tensorHom_comp_whiskerLeft_assoc, μ_natural_right_assoc, reassoc_of% h₂, h₃]
  simp only [Category.assoc]

/-- When `T` and `T'` are braided for the componentwise braiding, the comparison on pure
tensors intertwines the braidings. -/
theorem pureTensorIso_braiding [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    [BraidedCategory E'] (hT : TensorCat.IsProdBraided T) (hT' : TensorCat.IsProdBraided T')
    (p q : C × D) :
    (β_ (e.obj (T.obj p)) (e.obj (T.obj q))).hom ≫ (pureTensorIso T T' i q p).hom =
      (pureTensorIso T T' i p q).hom ≫ e.map (β_ (T.obj p) (T.obj q)).hom := by
  let b : p ⊗ q ⟶ q ⊗ p := Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom
  have h₁ : μ T p q ≫ T.map b = (β_ (T.obj p) (T.obj q)).hom ≫ μ T q p := hT p.1 q.1 p.2 q.2
  have h₁' : μ T' p q ≫ T'.map b = (β_ (T'.obj p) (T'.obj q)).hom ≫ μ T' q p :=
    hT' p.1 q.1 p.2 q.2
  have h₂ : T.map b ≫ δ T q p = δ T p q ≫ (β_ (T.obj p) (T.obj q)).hom := by
    have h := congrArg (fun t => δ T p q ≫ t ≫ δ T q p) h₁
    simpa using h
  have h₃ : T'.map b ≫ i.inv.app (q ⊗ p) = i.inv.app (p ⊗ q) ≫ e.map (T.map b) :=
    i.inv.naturality b
  have h₄ : e.map (T.map b) ≫ e.map (δ T q p) =
      e.map (δ T p q) ≫ e.map (β_ (T.obj p) (T.obj q)).hom := by
    rw [← e.map_comp, ← e.map_comp, h₂]
  rw [pureTensorIso_hom, pureTensorIso_hom, ← BraidedCategory.braiding_naturality_assoc]
  rw [← reassoc_of% h₁', reassoc_of% h₃, h₄]
  simp only [Category.assoc]

end PureTensor


section Tensorator

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable (k : Type u) [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
variable {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
variable {E' : Type (u + 1)} [Category.{u} E'] [Preadditive E'] [Linear k E']
  [MonoidalCategory E']

/-- The functor of two variables `(x, y) ↦ e (x ⊗ y)`. -/
abbrev tensorThen (e : E ⥤ E') : E ⥤ E ⥤ E' :=
  curriedTensor E ⋙ (Functor.whiskeringRight E E E').obj e

/-- The functor of two variables `(x, y) ↦ e x ⊗ e y`. -/
abbrev thenTensor (e : E ⥤ E') : E ⥤ E ⥤ E' :=
  e ⋙ curriedTensor E' ⋙ (Functor.whiskeringLeft E E' E').obj e

omit [MonoidalCategory E'] in
/-- For a cocontinuous linear functor `e` out of a tensor category in the presentable
setting, `(x, y) ↦ e (x ⊗ y)` is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_tensorThen (hE : IsPrTensor k E) {e : E ⥤ E'}
    (he : IsCocontinuousLinear k e) : IsCocontinuousBilinear k (tensorThen e) :=
  ⟨fun x => (hE.isCocontinuousBilinear_curriedTensor.1 x).comp k he,
    fun y => (hE.isCocontinuousBilinear_curriedTensor.2 y).comp k he⟩

omit [MonoidalCategory E] in
/-- For a cocontinuous linear functor `e` into a tensor category in the presentable setting,
`(x, y) ↦ e x ⊗ e y` is cocontinuous and linear in each variable. -/
theorem isCocontinuousBilinear_thenTensor (hE' : IsPrTensor k E') {e : E ⥤ E'}
    (he : IsCocontinuousLinear k e) : IsCocontinuousBilinear k (thenTensor e) :=
  ⟨fun x => he.comp k (hE'.isCocontinuousBilinear_curriedTensor.1 (e.obj x)),
    fun y => he.comp k (hE'.isCocontinuousBilinear_curriedTensor.2 (e.obj y))⟩

variable (T : C × D ⥤ E) [T.Monoidal] (T' : C × D ⥤ E') [T'.Monoidal]

/-- The tensor product of a product of tensor categories is determined by the pure tensors:
a cocontinuous linear functor `e` with `T ⋙ e ≅ T'`, for monoidal functors of two variables
`T` and `T'` of which `T` exhibits a Deligne–Kelly product, carries the tensor product to the
tensor product, by an isomorphism `e x ⊗ e y ≅ e (x ⊗ y)` natural in `x` and `y` that is the
comparison of the tensorators of `T` and `T'` on pure tensors. -/
theorem exists_tensorator (hT : IsDeligneKellyProduct k (Functor.curry.obj T))
    (hE : IsPrTensor k E) (hE' : IsPrTensor k E') {e : E ⥤ E'} (he : IsCocontinuousLinear k e)
    (i : T ⋙ e ≅ T') :
    ∃ φ : thenTensor e ≅ tensorThen e, ∀ p q : C × D,
      (φ.hom.app (T.obj p)).app (T.obj q) = (pureTensorIso T T' i p q).hom := by
  have := hE'.locallyPresentable
  exact exists_natIso_of_isDeligneKellyProduct₂ k hT hT
    (isCocontinuousBilinear_thenTensor k hE' he) (isCocontinuousBilinear_tensorThen k hE he)
    (pureTensorIso T T' i) (fun f q => pureTensorIso_natural_left T T' i f q)
    (fun p _ _ g => pureTensorIso_natural_right T T' i p g)

/-- The braiding of a product of braided tensor categories is determined by the pure tensors:
when `T` and `T'` are braided for the componentwise braiding, an isomorphism
`e x ⊗ e y ≅ e (x ⊗ y)`, natural in `x` and `y`, that is the comparison of the tensorators on
pure tensors intertwines the braidings. -/
theorem tensorator_braiding [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    [BraidedCategory E'] (hT : IsDeligneKellyProduct k (Functor.curry.obj T))
    (hE : IsPrTensor k E) (hE' : IsPrTensor k E') {e : E ⥤ E'} (he : IsCocontinuousLinear k e)
    (i : T ⋙ e ≅ T') (hb : TensorCat.IsProdBraided T) (hb' : TensorCat.IsProdBraided T')
    (φ : thenTensor e ≅ tensorThen e)
    (hφ : ∀ p q : C × D, (φ.hom.app (T.obj p)).app (T.obj q) = (pureTensorIso T T' i p q).hom)
    (x y : E) :
    (β_ (e.obj x) (e.obj y)).hom ≫ (φ.hom.app y).app x =
      (φ.hom.app x).app y ≫ e.map (β_ x y).hom := by
  have := hE'.locallyPresentable
  have hφl : ∀ {x x' : E} (f : x ⟶ x') (y : E),
      e.map f ▷ e.obj y ≫ (φ.hom.app x').app y = (φ.hom.app x).app y ≫ e.map (f ▷ y) :=
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hφr : ∀ (x : E) {y y' : E} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' = (φ.hom.app x).app y ≫ e.map (x ◁ g) :=
    fun x _ _ g => (φ.hom.app x).naturality g
  let l : thenTensor e ⟶ (tensorThen e).flip :=
    { app := fun x =>
        { app := fun y => (β_ (e.obj x) (e.obj y)).hom ≫ (φ.hom.app y).app x
          naturality := fun y y' g => by
            change e.obj x ◁ e.map g ≫ (β_ (e.obj x) (e.obj y')).hom ≫ (φ.hom.app y').app x =
              ((β_ (e.obj x) (e.obj y)).hom ≫ (φ.hom.app y).app x) ≫ e.map (g ▷ x)
            rw [BraidedCategory.braiding_naturality_right_assoc, hφl, Category.assoc] }
      naturality := fun x x' f => by
        ext y
        change e.map f ▷ e.obj y ≫ (β_ (e.obj x') (e.obj y)).hom ≫ (φ.hom.app y).app x' =
          ((β_ (e.obj x) (e.obj y)).hom ≫ (φ.hom.app y).app x) ≫ e.map (y ◁ f)
        rw [BraidedCategory.braiding_naturality_left_assoc, hφr, Category.assoc] }
  let r : thenTensor e ⟶ (tensorThen e).flip :=
    { app := fun x =>
        { app := fun y => (φ.hom.app x).app y ≫ e.map (β_ x y).hom
          naturality := fun y y' g => by
            change e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' ≫ e.map (β_ x y').hom =
              ((φ.hom.app x).app y ≫ e.map (β_ x y).hom) ≫ e.map (g ▷ x)
            rw [reassoc_of% hφr, ← e.map_comp, BraidedCategory.braiding_naturality_right,
              e.map_comp, Category.assoc] }
      naturality := fun x x' f => by
        ext y
        change e.map f ▷ e.obj y ≫ (φ.hom.app x').app y ≫ e.map (β_ x' y).hom =
          ((φ.hom.app x).app y ≫ e.map (β_ x y).hom) ≫ e.map (y ◁ f)
        rw [reassoc_of% hφl, ← e.map_comp, BraidedCategory.braiding_naturality_left,
          e.map_comp, Category.assoc] }
  have hflip : IsCocontinuousBilinear k (tensorThen e).flip :=
    ⟨(isCocontinuousBilinear_tensorThen k hE he).2, (isCocontinuousBilinear_tensorThen k hE he).1⟩
  have hlr : l = r := natTrans_ext_of_isDeligneKellyProduct₂ k hT hT
    (isCocontinuousBilinear_thenTensor k hE' he) hflip fun p q => by
      change (β_ (e.obj (T.obj p)) (e.obj (T.obj q))).hom ≫ (φ.hom.app (T.obj q)).app (T.obj p) =
        (φ.hom.app (T.obj p)).app (T.obj q) ≫ e.map (β_ (T.obj p) (T.obj q)).hom
      rw [hφ, hφ]
      exact pureTensorIso_braiding T T' i hb hb' p q
  exact congrArg (fun σ => NatTrans.app (NatTrans.app σ x) y) hlr

end Tensorator

section Coherence

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D]
variable {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E]
variable {E' : Type u₄} [Category.{v₄} E'] [MonoidalCategory E']
variable (T : C × D ⥤ E) [T.Monoidal] (T' : C × D ⥤ E') [T'.Monoidal] {e : E ⥤ E'}
  (i : T ⋙ e ≅ T')
variable (m : ∀ x y : E, e.obj x ⊗ e.obj y ⟶ e.obj (x ⊗ y))

/-- On pure tensors, a comparison `e x ⊗ e y ⟶ e (x ⊗ y)` that restricts to the comparison of
the tensorators of `T` and `T'` is, after the tensorator of `T`, the tensorator of `T ⋙ e`
transported from `T'`. -/
theorem comp_map_μ_of_pureTensorIso
    (hm : ∀ p q : C × D, m (T.obj p) (T.obj q) = (pureTensorIso T T' i p q).hom) (p q : C × D) :
    m (T.obj p) (T.obj q) ≫ e.map (μ T p q) =
      (i.hom.app p ⊗ₘ i.hom.app q) ≫ μ T' p q ≫ i.inv.app (p ⊗ q) := by
  rw [hm, pureTensorIso_hom, Category.assoc, Category.assoc, Category.assoc,
    Functor.Monoidal.map_δ_μ]
  exact congrArg (fun t => (i.hom.app p ⊗ₘ i.hom.app q) ≫ μ T' p q ≫ t) (Category.comp_id _)

/-- Associativity of the comparison on pure tensors. -/
theorem associativity_of_pureTensorIso
    (hm : ∀ p q : C × D, m (T.obj p) (T.obj q) = (pureTensorIso T T' i p q).hom)
    (hl : ∀ {x x' : E} (f : x ⟶ x') (y : E),
      e.map f ▷ e.obj y ≫ m x' y = m x y ≫ e.map (f ▷ y))
    (hr : ∀ (x : E) {y y' : E} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ m x y' = m x y ≫ e.map (x ◁ g))
    (p q r : C × D) :
    m (T.obj p) (T.obj q) ▷ e.obj (T.obj r) ≫ m (T.obj p ⊗ T.obj q) (T.obj r) ≫
        e.map (α_ (T.obj p) (T.obj q) (T.obj r)).hom =
      (α_ (e.obj (T.obj p)) (e.obj (T.obj q)) (e.obj (T.obj r))).hom ≫
        e.obj (T.obj p) ◁ m (T.obj q) (T.obj r) ≫ m (T.obj p) (T.obj q ⊗ T.obj r) := by
  let tr : (T ⋙ e).Monoidal := Functor.Monoidal.transport i.symm
  have hκ : ∀ p q : C × D, μ (T ⋙ e) p q = m (T.obj p) (T.obj q) ≫ e.map (μ T p q) :=
    fun p q => (comp_map_μ_of_pureTensorIso T T' i m hm p q).symm
  have key := Functor.LaxMonoidal.associativity (T ⋙ e) p q r
  rw [hκ, hκ, hκ, hκ] at key
  have hT' : e.map (μ T p q ▷ T.obj r) ≫ e.map (μ T (p ⊗ q) r) ≫
      e.map (T.map (α_ p q r).hom) = e.map (α_ (T.obj p) (T.obj q) (T.obj r)).hom ≫
        e.map (T.obj p ◁ μ T q r) ≫ e.map (μ T p (q ⊗ r)) := by
    simp only [← e.map_comp, Functor.LaxMonoidal.associativity]
  simp only [Functor.comp_obj, Functor.comp_map, comp_whiskerRight,
    MonoidalCategory.whiskerLeft_comp, Category.assoc] at key
  rw [reassoc_of% (hl (μ T p q) (T.obj r)), reassoc_of% (hr (T.obj p) (μ T q r)), hT'] at key
  rw [← cancel_mono (e.map (T.obj p ◁ μ T q r) ≫ e.map (μ T p (q ⊗ r)))]
  simpa only [Category.assoc] using key

/-- The comparison of the unit objects: the morphism `𝟙 ⟶ e 𝟙` built from the unit morphisms
of `T` and `T'`. -/
noncomputable def pureUnitIso : 𝟙_ E' ≅ e.obj (𝟙_ E) :=
  Functor.Monoidal.εIso T' ≪≫ (i.app (𝟙_ (C × D))).symm ≪≫
    e.mapIso (Functor.Monoidal.εIso T).symm

/-- The comparison of the unit objects, written out. -/
theorem pureUnitIso_hom :
    (pureUnitIso T T' i).hom = ε T' ≫ i.inv.app (𝟙_ (C × D)) ≫ e.map (η T) :=
  rfl

/-- Left unitality of the comparison on pure tensors. -/
theorem left_unitality_of_pureTensorIso
    (hm : ∀ p q : C × D, m (T.obj p) (T.obj q) = (pureTensorIso T T' i p q).hom)
    (hl : ∀ {x x' : E} (f : x ⟶ x') (y : E),
      e.map f ▷ e.obj y ≫ m x' y = m x y ≫ e.map (f ▷ y))
    (p : C × D) :
    (λ_ (e.obj (T.obj p))).hom =
      (pureUnitIso T T' i).hom ▷ e.obj (T.obj p) ≫ m (𝟙_ E) (T.obj p) ≫
        e.map (λ_ (T.obj p)).hom := by
  let tr : (T ⋙ e).Monoidal := Functor.Monoidal.transport i.symm
  have hκ : μ (T ⋙ e) (𝟙_ (C × D)) p =
      m (T.obj (𝟙_ (C × D))) (T.obj p) ≫ e.map (μ T (𝟙_ (C × D)) p) :=
    (comp_map_μ_of_pureTensorIso T T' i m hm _ p).symm
  have hε : ε (T ⋙ e) = ε T' ≫ i.inv.app (𝟙_ (C × D)) := rfl
  have key := Functor.LaxMonoidal.left_unitality (T ⋙ e) p
  rw [hκ, hε] at key
  have hT : e.map (η T ▷ T.obj p) ≫ e.map (λ_ (T.obj p)).hom =
      e.map (μ T (𝟙_ (C × D)) p) ≫ e.map (T.map (λ_ p).hom) := by
    rw [← e.map_comp, ← e.map_comp, Functor.LaxMonoidal.left_unitality T p,
      ← comp_whiskerRight_assoc, Functor.Monoidal.η_ε, id_whiskerRight, Category.id_comp]
  rw [pureUnitIso_hom]
  simp only [Functor.comp_obj, Functor.comp_map, comp_whiskerRight, Category.assoc] at key ⊢
  rw [reassoc_of% (hl (η T) (T.obj p)), hT]
  exact key

/-- Right unitality of the comparison on pure tensors. -/
theorem right_unitality_of_pureTensorIso
    (hm : ∀ p q : C × D, m (T.obj p) (T.obj q) = (pureTensorIso T T' i p q).hom)
    (hr : ∀ (x : E) {y y' : E} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ m x y' = m x y ≫ e.map (x ◁ g))
    (p : C × D) :
    (ρ_ (e.obj (T.obj p))).hom =
      e.obj (T.obj p) ◁ (pureUnitIso T T' i).hom ≫ m (T.obj p) (𝟙_ E) ≫
        e.map (ρ_ (T.obj p)).hom := by
  let tr : (T ⋙ e).Monoidal := Functor.Monoidal.transport i.symm
  have hκ : μ (T ⋙ e) p (𝟙_ (C × D)) =
      m (T.obj p) (T.obj (𝟙_ (C × D))) ≫ e.map (μ T p (𝟙_ (C × D))) :=
    (comp_map_μ_of_pureTensorIso T T' i m hm p _).symm
  have hε : ε (T ⋙ e) = ε T' ≫ i.inv.app (𝟙_ (C × D)) := rfl
  have key := Functor.LaxMonoidal.right_unitality (T ⋙ e) p
  rw [hκ, hε] at key
  have hT : e.map (T.obj p ◁ η T) ≫ e.map (ρ_ (T.obj p)).hom =
      e.map (μ T p (𝟙_ (C × D))) ≫ e.map (T.map (ρ_ p).hom) := by
    rw [← e.map_comp, ← e.map_comp, Functor.LaxMonoidal.right_unitality T p,
      ← MonoidalCategory.whiskerLeft_comp_assoc, Functor.Monoidal.η_ε,
      MonoidalCategory.whiskerLeft_id, Category.id_comp]
  rw [pureUnitIso_hom]
  simp only [Functor.comp_obj, Functor.comp_map, MonoidalCategory.whiskerLeft_comp,
    Category.assoc] at key ⊢
  rw [reassoc_of% (hr (T.obj p) (η T)), hT]
  exact key

section Naturality

variable {m}
variable (hl : ∀ {x x' : E} (f : x ⟶ x') (y : E),
    e.map f ▷ e.obj y ≫ m x' y = m x y ≫ e.map (f ▷ y))
  (hr : ∀ (x : E) {y y' : E} (g : y ⟶ y'),
    e.obj x ◁ e.map g ≫ m x y' = m x y ≫ e.map (x ◁ g))

include hl in
/-- The left side of the associativity law is natural in the first variable. -/
theorem assoc_left_natural₁ {x x' : E} (f : x ⟶ x') (y z : E) :
    e.map f ▷ e.obj y ▷ e.obj z ≫ m x' y ▷ e.obj z ≫ m (x' ⊗ y) z ≫ e.map (α_ x' y z).hom =
      (m x y ▷ e.obj z ≫ m (x ⊗ y) z ≫ e.map (α_ x y z).hom) ≫ e.map (f ▷ (y ⊗ z)) := by
  rw [← comp_whiskerRight_assoc, hl, comp_whiskerRight_assoc, reassoc_of% (hl (f ▷ y) z),
    ← e.map_comp, associator_naturality_left, e.map_comp]
  simp only [Category.assoc]

include hl in
/-- The right side of the associativity law is natural in the first variable. -/
theorem assoc_right_natural₁ {x x' : E} (f : x ⟶ x') (y z : E) :
    e.map f ▷ e.obj y ▷ e.obj z ≫ (α_ (e.obj x') (e.obj y) (e.obj z)).hom ≫
        e.obj x' ◁ m y z ≫ m x' (y ⊗ z) =
      ((α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ m y z ≫ m x (y ⊗ z)) ≫
        e.map (f ▷ (y ⊗ z)) := by
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, hl]
  simp only [Category.assoc]

include hl hr in
/-- The left side of the associativity law is natural in the second variable. -/
theorem assoc_left_natural₂ (x : E) {y y' : E} (g : y ⟶ y') (z : E) :
    (e.obj x ◁ e.map g) ▷ e.obj z ≫ m x y' ▷ e.obj z ≫ m (x ⊗ y') z ≫ e.map (α_ x y' z).hom =
      (m x y ▷ e.obj z ≫ m (x ⊗ y) z ≫ e.map (α_ x y z).hom) ≫ e.map (x ◁ g ▷ z) := by
  rw [← comp_whiskerRight_assoc, hr, comp_whiskerRight_assoc, reassoc_of% (hl (x ◁ g) z),
    ← e.map_comp, associator_naturality_middle, e.map_comp]
  simp only [Category.assoc]

include hl hr in
/-- The right side of the associativity law is natural in the second variable. -/
theorem assoc_right_natural₂ (x : E) {y y' : E} (g : y ⟶ y') (z : E) :
    (e.obj x ◁ e.map g) ▷ e.obj z ≫ (α_ (e.obj x) (e.obj y') (e.obj z)).hom ≫
        e.obj x ◁ m y' z ≫ m x (y' ⊗ z) =
      ((α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ m y z ≫ m x (y ⊗ z)) ≫
        e.map (x ◁ g ▷ z) := by
  rw [associator_naturality_middle_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hl,
    MonoidalCategory.whiskerLeft_comp_assoc, hr]
  simp only [Category.assoc]

include hr in
/-- The left side of the associativity law is natural in the third variable. -/
theorem assoc_left_natural₃ (x y : E) {z z' : E} (h : z ⟶ z') :
    (e.obj x ⊗ e.obj y) ◁ e.map h ≫ m x y ▷ e.obj z' ≫ m (x ⊗ y) z' ≫ e.map (α_ x y z').hom =
      (m x y ▷ e.obj z ≫ m (x ⊗ y) z ≫ e.map (α_ x y z).hom) ≫ e.map (x ◁ y ◁ h) := by
  rw [whisker_exchange_assoc, reassoc_of% (hr (x ⊗ y) h), ← e.map_comp,
    associator_naturality_right, e.map_comp]
  simp only [Category.assoc]

include hr in
/-- The right side of the associativity law is natural in the third variable. -/
theorem assoc_right_natural₃ (x y : E) {z z' : E} (h : z ⟶ z') :
    (e.obj x ⊗ e.obj y) ◁ e.map h ≫ (α_ (e.obj x) (e.obj y) (e.obj z')).hom ≫
        e.obj x ◁ m y z' ≫ m x (y ⊗ z') =
      ((α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ m y z ≫ m x (y ⊗ z)) ≫
        e.map (x ◁ y ◁ h) := by
  rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hr,
    MonoidalCategory.whiskerLeft_comp_assoc, hr]
  simp only [Category.assoc]

end Naturality

end Coherence

section Monoidal

open MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

variable (k : Type u) [Field k]
variable {C : Type (u + 1)} [Category.{u} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
variable {D : Type (u + 1)} [Category.{u} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
variable {E : Type (u + 1)} [Category.{u} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
variable {E' : Type (u + 1)} [Category.{u} E'] [Preadditive E'] [Linear k E']
  [MonoidalCategory E']
variable (T : C × D ⥤ E) [T.Monoidal] (T' : C × D ⥤ E') [T'.Monoidal]
  (hT : IsDeligneKellyProduct k (Functor.curry.obj T)) (hE : IsPrTensor k E)
  (hE' : IsPrTensor k E') {e : E ⥤ E'} (he : IsCocontinuousLinear k e) (i : T ⋙ e ≅ T')
  (φ : thenTensor e ≅ tensorThen e)
  (hφ : ∀ p q : C × D, (φ.hom.app (T.obj p)).app (T.obj q) = (pureTensorIso T T' i p q).hom)

include hT hE hE' he hφ in
/-- The comparison `e x ⊗ e y ≅ e (x ⊗ y)` that restricts to the comparison of the
tensorators on pure tensors is associative. -/
theorem tensorator_associativity (x y z : E) :
    (φ.hom.app x).app y ▷ e.obj z ≫ (φ.hom.app (x ⊗ y)).app z ≫ e.map (α_ x y z).hom =
      (α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ (φ.hom.app y).app z ≫
        (φ.hom.app x).app (y ⊗ z) := by
  have := hE'.locallyPresentable
  have hl : ∀ {x x' : E} (f : x ⟶ x') (y : E),
      e.map f ▷ e.obj y ≫ (φ.hom.app x').app y = (φ.hom.app x).app y ≫ e.map (f ▷ y) :=
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hr : ∀ (x : E) {y y' : E} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' = (φ.hom.app x).app y ≫ e.map (x ◁ g) :=
    fun x _ _ g => (φ.hom.app x).naturality g
  have hL : ∀ a : E, IsCocontinuousLinear k (tensorLeft a) :=
    hE.isCocontinuousBilinear_curriedTensor.1
  have hR : ∀ a : E, IsCocontinuousLinear k (tensorRight a) :=
    hE.isCocontinuousBilinear_curriedTensor.2
  have hL' : ∀ a : E', IsCocontinuousLinear k (tensorLeft a) :=
    hE'.isCocontinuousBilinear_curriedTensor.1
  have hR' : ∀ a : E', IsCocontinuousLinear k (tensorRight a) :=
    hE'.isCocontinuousBilinear_curriedTensor.2
  have h₃ : ∀ (p q : C × D) (z : E),
      (φ.hom.app (T.obj p)).app (T.obj q) ▷ e.obj z ≫ (φ.hom.app (T.obj p ⊗ T.obj q)).app z ≫
          e.map (α_ (T.obj p) (T.obj q) z).hom =
        (α_ (e.obj (T.obj p)) (e.obj (T.obj q)) (e.obj z)).hom ≫
          e.obj (T.obj p) ◁ (φ.hom.app (T.obj q)).app z ≫
            (φ.hom.app (T.obj p)).app (T.obj q ⊗ z) := fun p q =>
    eq_of_eq_on_pureTensors k hT
      (G := e ⋙ tensorLeft (e.obj (T.obj p) ⊗ e.obj (T.obj q)))
      (G' := tensorLeft (T.obj q) ⋙ tensorLeft (T.obj p) ⋙ e)
      (he.comp k (hL' _)) ((hL _).comp k ((hL _).comp k he)) _ _
      (fun h => assoc_left_natural₃ hr _ _ h) (fun h => assoc_right_natural₃ hr _ _ h)
      (fun r => associativity_of_pureTensorIso T T' i (fun x y => (φ.hom.app x).app y) hφ hl hr
        p q r)
  have h₂ : ∀ (p : C × D) (y z : E),
      (φ.hom.app (T.obj p)).app y ▷ e.obj z ≫ (φ.hom.app (T.obj p ⊗ y)).app z ≫
          e.map (α_ (T.obj p) y z).hom =
        (α_ (e.obj (T.obj p)) (e.obj y) (e.obj z)).hom ≫
          e.obj (T.obj p) ◁ (φ.hom.app y).app z ≫ (φ.hom.app (T.obj p)).app (y ⊗ z) :=
    fun p y z => eq_of_eq_on_pureTensors k hT
      (G := e ⋙ tensorLeft (e.obj (T.obj p)) ⋙ tensorRight (e.obj z))
      (G' := tensorRight z ⋙ tensorLeft (T.obj p) ⋙ e)
      (he.comp k ((hL' _).comp k (hR' _))) ((hR _).comp k ((hL _).comp k he))
      (fun y => (φ.hom.app (T.obj p)).app y ▷ e.obj z ≫ (φ.hom.app (T.obj p ⊗ y)).app z ≫
        e.map (α_ (T.obj p) y z).hom)
      (fun y => (α_ (e.obj (T.obj p)) (e.obj y) (e.obj z)).hom ≫
        e.obj (T.obj p) ◁ (φ.hom.app y).app z ≫ (φ.hom.app (T.obj p)).app (y ⊗ z))
      (fun g => assoc_left_natural₂ hl hr _ g _) (fun g => assoc_right_natural₂ hl hr _ g _)
      (fun q => h₃ p q z) y
  exact eq_of_eq_on_pureTensors k hT
    (G := e ⋙ tensorRight (e.obj y) ⋙ tensorRight (e.obj z))
    (G' := tensorRight (y ⊗ z) ⋙ e)
    (he.comp k ((hR' _).comp k (hR' _))) ((hR _).comp k he)
    (fun x => (φ.hom.app x).app y ▷ e.obj z ≫ (φ.hom.app (x ⊗ y)).app z ≫
      e.map (α_ x y z).hom)
    (fun x => (α_ (e.obj x) (e.obj y) (e.obj z)).hom ≫ e.obj x ◁ (φ.hom.app y).app z ≫
      (φ.hom.app x).app (y ⊗ z))
    (fun f => assoc_left_natural₁ hl f _ _) (fun f => assoc_right_natural₁ hl f _ _)
    (fun p => h₂ p y z) x

include hT hE' he hφ in
/-- The comparison `e x ⊗ e y ≅ e (x ⊗ y)` is left unital for the comparison of the unit
objects. -/
theorem tensorator_left_unitality (x : E) :
    (λ_ (e.obj x)).hom =
      (pureUnitIso T T' i).hom ▷ e.obj x ≫ (φ.hom.app (𝟙_ E)).app x ≫ e.map (λ_ x).hom := by
  have := hE'.locallyPresentable
  have hl : ∀ {x x' : E} (f : x ⟶ x') (y : E),
      e.map f ▷ e.obj y ≫ (φ.hom.app x').app y = (φ.hom.app x).app y ≫ e.map (f ▷ y) :=
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hr : ∀ (x : E) {y y' : E} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' = (φ.hom.app x).app y ≫ e.map (x ◁ g) :=
    fun x _ _ g => (φ.hom.app x).naturality g
  exact eq_of_eq_on_pureTensors k hT (G := e ⋙ tensorLeft (𝟙_ E')) (G' := e)
    (he.comp k (hE'.isCocontinuousBilinear_curriedTensor.1 _)) he
    (fun x => (λ_ (e.obj x)).hom)
    (fun x => (pureUnitIso T T' i).hom ▷ e.obj x ≫ (φ.hom.app (𝟙_ E)).app x ≫
      e.map (λ_ x).hom)
    (fun f => leftUnitor_naturality (e.map f))
    (fun {x y} f => by
      change 𝟙_ E' ◁ e.map f ≫ (pureUnitIso T T' i).hom ▷ e.obj y ≫ (φ.hom.app (𝟙_ E)).app y ≫
        e.map (λ_ y).hom = ((pureUnitIso T T' i).hom ▷ e.obj x ≫ (φ.hom.app (𝟙_ E)).app x ≫
          e.map (λ_ x).hom) ≫ e.map f
      rw [whisker_exchange_assoc, reassoc_of% (hr (𝟙_ E) f), ← e.map_comp,
        leftUnitor_naturality, e.map_comp]
      simp only [Category.assoc])
    (fun p => left_unitality_of_pureTensorIso T T' i (fun x y => (φ.hom.app x).app y) hφ hl p)
    x

include hT hE' he hφ in
/-- The comparison `e x ⊗ e y ≅ e (x ⊗ y)` is right unital for the comparison of the unit
objects. -/
theorem tensorator_right_unitality (x : E) :
    (ρ_ (e.obj x)).hom =
      e.obj x ◁ (pureUnitIso T T' i).hom ≫ (φ.hom.app x).app (𝟙_ E) ≫ e.map (ρ_ x).hom := by
  have := hE'.locallyPresentable
  have hl : ∀ {x x' : E} (f : x ⟶ x') (y : E),
      e.map f ▷ e.obj y ≫ (φ.hom.app x').app y = (φ.hom.app x).app y ≫ e.map (f ▷ y) :=
    fun f y => congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
  have hr : ∀ (x : E) {y y' : E} (g : y ⟶ y'),
      e.obj x ◁ e.map g ≫ (φ.hom.app x).app y' = (φ.hom.app x).app y ≫ e.map (x ◁ g) :=
    fun x _ _ g => (φ.hom.app x).naturality g
  exact eq_of_eq_on_pureTensors k hT (G := e ⋙ tensorRight (𝟙_ E')) (G' := e)
    (he.comp k (hE'.isCocontinuousBilinear_curriedTensor.2 _)) he
    (fun x => (ρ_ (e.obj x)).hom)
    (fun x => e.obj x ◁ (pureUnitIso T T' i).hom ≫ (φ.hom.app x).app (𝟙_ E) ≫
      e.map (ρ_ x).hom)
    (fun f => rightUnitor_naturality (e.map f))
    (fun {x y} f => by
      change e.map f ▷ 𝟙_ E' ≫ e.obj y ◁ (pureUnitIso T T' i).hom ≫ (φ.hom.app y).app (𝟙_ E) ≫
        e.map (ρ_ y).hom = (e.obj x ◁ (pureUnitIso T T' i).hom ≫ (φ.hom.app x).app (𝟙_ E) ≫
          e.map (ρ_ x).hom) ≫ e.map f
      rw [← whisker_exchange_assoc, reassoc_of% (hl f (𝟙_ E)), ← e.map_comp,
        rightUnitor_naturality, e.map_comp]
      simp only [Category.assoc])
    (fun p => right_unitality_of_pureTensorIso T T' i (fun x y => (φ.hom.app x).app y) hφ hr p)
    x

/-- The monoidal structure on a cocontinuous linear functor `e` out of a product of tensor
categories given by a comparison `e x ⊗ e y ≅ e (x ⊗ y)`, natural in `x` and `y`, that
restricts to the comparison of the tensorators on pure tensors. -/
@[instance_reducible]
noncomputable def monoidalOfTensorator : e.Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := pureUnitIso T T' i
      μIso := fun x y => (φ.app x).app y
      μIso_hom_natural_left := fun f y =>
        congrArg (fun σ => NatTrans.app σ y) (φ.hom.naturality f)
      μIso_hom_natural_right := fun x g => (φ.hom.app x).naturality g
      associativity := tensorator_associativity k T T' hT hE hE' he i φ hφ
      left_unitality := tensorator_left_unitality k T T' hT hE' he i φ hφ
      right_unitality := tensorator_right_unitality k T T' hT hE' he i φ hφ }

/-- For the monoidal structure on `e` given by the comparison of the tensorators, the
isomorphism `T ⋙ e ≅ T'` is monoidal. -/
theorem isMonoidal_of_tensorator :
    letI := monoidalOfTensorator k T T' hT hE hE' he i φ hφ
    NatTrans.IsMonoidal i.hom := by
  let _ := monoidalOfTensorator k T T' hT hE hE' he i φ hφ
  refine ⟨?_, fun p q => ?_⟩
  · change ((pureUnitIso T T' i).hom ≫ e.map (ε T)) ≫ i.hom.app (𝟙_ (C × D)) = ε T'
    rw [pureUnitIso_hom]
    simp only [Category.assoc, Functor.Monoidal.map_η_ε_assoc, Iso.inv_hom_id_app,
      Category.comp_id]
  · change ((φ.hom.app (T.obj p)).app (T.obj q) ≫ e.map (μ T p q)) ≫ i.hom.app (p ⊗ q) =
      (i.hom.app p ⊗ₘ i.hom.app q) ≫ μ T' p q
    rw [comp_map_μ_of_pureTensorIso T T' i (fun x y => (φ.hom.app x).app y) hφ p q]
    simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

/-- For braided tensor categories and functors of two variables that are braided for the
componentwise braiding, the monoidal structure on `e` given by the comparison of the
tensorators is braided. -/
@[instance_reducible]
noncomputable def braidedOfTensorator [BraidedCategory C] [BraidedCategory D]
    [BraidedCategory E] [BraidedCategory E'] (hb : TensorCat.IsProdBraided T)
    (hb' : TensorCat.IsProdBraided T') : e.Braided :=
  { monoidalOfTensorator k T T' hT hE hE' he i φ hφ with
    braided := fun x y => (tensorator_braiding k T T' hT hE hE' he i hb hb' φ hφ x y).symm }

include hT hE hE' he in
/-- The tensor structure of a product of tensor categories is unique: for monoidal functors
of two variables `T` and `T'` of which `T` exhibits a Deligne–Kelly product, a cocontinuous
linear functor `e` with an isomorphism `i : T ⋙ e ≅ T'` has a monoidal structure for which
`i` is monoidal. -/
theorem exists_monoidal_isMonoidal : ∃ _ : e.Monoidal, NatTrans.IsMonoidal i.hom := by
  obtain ⟨φ, hφ⟩ := exists_tensorator k T T' hT hE hE' he i
  exact ⟨monoidalOfTensorator k T T' hT hE hE' he i φ hφ,
    isMonoidal_of_tensorator k T T' hT hE hE' he i φ hφ⟩

include hT hE hE' he in
/-- The braided tensor structure of a product of braided tensor categories is unique: when
moreover `T` and `T'` are braided for the componentwise braiding, `e` has a braided monoidal
structure for which `i` is monoidal. -/
theorem exists_braided_isMonoidal [BraidedCategory C] [BraidedCategory D] [BraidedCategory E]
    [BraidedCategory E'] (hb : TensorCat.IsProdBraided T) (hb' : TensorCat.IsProdBraided T') :
    ∃ _ : e.Braided, NatTrans.IsMonoidal i.hom := by
  obtain ⟨φ, hφ⟩ := exists_tensorator k T T' hT hE hE' he i
  exact ⟨braidedOfTensorator k T T' hT hE hE' he i φ hφ hb hb',
    isMonoidal_of_tensorator k T T' hT hE hE' he i φ hφ⟩

end Monoidal

section Equivalence

variable (k : Type u) [Field k]
variable {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M]
variable {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N]
variable {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P]
variable {P' : Type (u + 1)} [Category.{u} P'] [Preadditive P'] [Linear k P']

/-- A Deligne–Kelly product stays one when its target is replaced by an equivalent category:
the composite of a functor of two variables that exhibits a Deligne–Kelly product with an
additive linear equivalence onto a locally presentable category exhibits a Deligne–Kelly
product. -/
theorem isDeligneKellyProduct_comp_equivalence {T : M ⥤ N ⥤ P}
    (h : IsDeligneKellyProduct k T) (e : P ≌ P') [e.functor.Additive] [e.functor.Linear k]
    [IsLocallyPresentable.{u} P'] :
    IsDeligneKellyProduct k (T ⋙ (Functor.whiskeringRight N P P').obj e.functor) := by
  have he : IsCocontinuousLinear k e.functor := ⟨inferInstance, inferInstance, inferInstance⟩
  have hT' : IsCocontinuousBilinear k (T ⋙ (Functor.whiskeringRight N P P').obj e.functor) :=
    ((postcompBilinear k P' T h.isCocontinuousBilinear).obj ⟨e.functor, he⟩).property
  refine ⟨inferInstance, hT', fun L _ _ _ _ => ?_⟩
  have hQ := h.isEquivalence L
  let W : (P' ⥤ L) ⥤ (P ⥤ L) := (Functor.whiskeringLeft P P' L).obj e.functor
  have hW : W.IsEquivalence := (e.symm.congrLeft (E := L)).isEquivalence_functor
  let Φ : (cocontinuousLinear k P' L).FullSubcategory ⥤
      (cocontinuousLinear k P L).FullSubcategory :=
    (cocontinuousLinear k P L).lift ((cocontinuousLinear k P' L).ι ⋙ W) fun H => by
      obtain ⟨h₁, h₂, h₃⟩ := H.property
      exact (⟨inferInstance, inferInstance, inferInstance⟩ :
        IsCocontinuousLinear k (e.functor ⋙ H.obj))
  have hΦ₁ : Φ.Faithful :=
    Functor.Faithful.of_comp_iso ((cocontinuousLinear k P L).liftCompιIso _ _)
  have hΦ₂ : Φ.Full :=
    Functor.Full.of_comp_faithful_iso ((cocontinuousLinear k P L).liftCompιIso _ _)
  have hΦ₃ : Φ.EssSurj := ⟨fun K => by
    obtain ⟨h₁, h₂, h₃⟩ := K.property
    exact ⟨⟨e.inverse ⋙ K.obj, (⟨inferInstance, inferInstance, inferInstance⟩ :
      IsCocontinuousLinear k (e.inverse ⋙ K.obj))⟩,
      ⟨ObjectProperty.isoMk _ (e.funInvIdAssoc K.obj)⟩⟩⟩
  have hΦ : Φ.IsEquivalence := { }
  let i : Φ ⋙ postcompBilinear k L T h.isCocontinuousBilinear ≅
      postcompBilinear k L (T ⋙ (Functor.whiskeringRight N P P').obj e.functor) hT' :=
    NatIso.ofComponents (fun H => ObjectProperty.isoMk _ (Iso.refl _))
      (fun {H H'} φ => InducedCategory.hom_ext (by
        ext m n
        simp [Φ, W, postcompBilinear]))
  exact Functor.isEquivalence_of_iso i

end Equivalence

end PrTensorLemmas
