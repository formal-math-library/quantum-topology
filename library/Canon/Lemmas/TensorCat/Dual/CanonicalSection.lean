import Canon.CategoryTheory.Monoidal.Fusion.CanonicalAlgebra
import Canon.Lemmas.CategoryTheory.MonoidalDual
import Canon.Lemmas.InternalEnd.Basic
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.Dual.CenterCoendProd
import Canon.Lemmas.Center.LaxHalfBraiding
import Mathlib.Tactic.CategoryTheory.Monoidal.Basic

/-!
# Central sections from a separable canonical algebra

Let the enveloping category `P` of `T` act on `T` by tensoring on the two sides and let `A` be an
algebra of internal endomorphisms of the unit object. An object `M` of `T` with a half-braiding
has a natural family of morphisms `p ⊙ₗ (M ⊗ V) ⟶ M ⊗ (p ⊙ₗ V)`, so `A` acts on `M`. If `A` is
separable and a morphism `g : M ⟶ 𝟙` of the Drinfeld centre has a section in `T`, then it has a
section in the centre.

## Main results

* `CategoryTheory.EnvelopingCategory.exists_section_commutes_halfBraiding`.
-/

universe w v u

namespace CategoryTheory

open MonoidalCategory MonoidalLeftAction MonoidalOpposite Limits
open _root_.CategoryTheory.MonObj

variable {T : Type u} [Category.{v} T] [MonoidalCategory T]

namespace HalfBraiding

variable {M : T} (b : HalfBraiding M)

/-- Moving `M` to the left out of `(X ⊗ (M ⊗ V)) ⊗ Y`, by the inverse of the half-braiding. -/
def slideLeft (X Y V : T) : (X ⊗ (M ⊗ V)) ⊗ Y ⟶ M ⊗ ((X ⊗ V) ⊗ Y) :=
  ((α_ X M V).inv ≫ (b.β X).inv ▷ V ≫ (α_ M X V).hom) ▷ Y ≫ (α_ M (X ⊗ V) Y).hom

/-- The inverse of a half-braiding at a tensor product. -/
theorem β_tensor_inv (X X' : T) :
    (b.β (X ⊗ X')).inv = (α_ X X' M).hom ≫ X ◁ (b.β X').inv ≫ (α_ X M X').inv ≫
      (b.β X).inv ▷ X' ≫ (α_ M X X').hom := by
  rw [← cancel_epi (b.β (X ⊗ X')).hom, Iso.hom_inv_id, b.monoidal]
  simp

/-- Moving `M` out in two steps. -/
theorem slideLeft_tensor (X Y X' Y' V : T) :
    b.slideLeft (X ⊗ X') (Y' ⊗ Y) V ≫ M ◁ ((α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫
        ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y) =
      ((α_ ((X ⊗ X') ⊗ (M ⊗ V)) Y' Y).inv ≫
        ((α_ X X' (M ⊗ V)).hom ▷ Y' ≫ (α_ X (X' ⊗ (M ⊗ V)) Y').hom) ▷ Y) ≫
        (X ◁ b.slideLeft X' Y' V) ▷ Y ≫ b.slideLeft X Y ((X' ⊗ V) ⊗ Y') := by
  simp only [slideLeft, β_tensor_inv]
  monoidal

/-- Moving `M` out is natural in the left outer object. -/
theorem slideLeft_natural_left {X X' : T} (f : X ⟶ X') (Y V : T) :
    f ▷ (M ⊗ V) ▷ Y ≫ b.slideLeft X' Y V = b.slideLeft X Y V ≫ M ◁ (f ▷ V ▷ Y) := by
  have h : f ▷ M ≫ (b.β X').inv = (b.β X).inv ≫ M ◁ f := by
    rw [Iso.eq_inv_comp, ← Category.assoc, ← b.naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  simp only [slideLeft, ← comp_whiskerRight, ← Category.assoc]
  rw [associator_inv_naturality_left, Category.assoc _ (f ▷ M ▷ V), ← comp_whiskerRight, h]
  simp

/-- Moving `M` out is natural in the right outer object. -/
theorem slideLeft_natural_right (X : T) {Y Y' : T} (f : Y ⟶ Y') (V : T) :
    (X ⊗ (M ⊗ V)) ◁ f ≫ b.slideLeft X Y' V = b.slideLeft X Y V ≫ M ◁ ((X ⊗ V) ◁ f) := by
  simp only [slideLeft, whisker_exchange_assoc, Category.assoc, associator_naturality_right]

/-- Moving `M` out is natural in the middle object. -/
theorem slideLeft_natural_middle (X Y : T) {V V' : T} (f : V ⟶ V') :
    (X ◁ M ◁ f) ▷ Y ≫ b.slideLeft X Y V' = b.slideLeft X Y V ≫ M ◁ (X ◁ f) ▷ Y := by
  simp only [slideLeft, ← comp_whiskerRight_assoc, Category.assoc,
    ← associator_naturality_middle]
  simp only [associator_inv_naturality_right_assoc, whisker_exchange_assoc,
    associator_naturality_right, comp_whiskerRight, Category.assoc]

/-- A morphism to the unit object that commutes with the half-braidings kills the move. -/
theorem slideLeft_counit (g : M ⟶ 𝟙_ T)
    (hg : ∀ U, g ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = (b.β U).hom ≫ U ◁ g) (X Y : T) :
    (X ◁ (ρ_ M).inv) ▷ Y ≫ b.slideLeft X Y (𝟙_ T) ≫ g ▷ ((X ⊗ 𝟙_ T) ⊗ Y) ≫ (λ_ _).hom =
      (X ◁ g) ▷ Y := by
  have h : (b.β X).inv ≫ g ▷ X = X ◁ g ≫ (ρ_ X).hom ≫ (λ_ X).inv := by
    rw [Iso.inv_comp_eq, ← reassoc_of% hg X]
    simp
  calc (X ◁ (ρ_ M).inv) ▷ Y ≫ b.slideLeft X Y (𝟙_ T) ≫ g ▷ ((X ⊗ 𝟙_ T) ⊗ Y) ≫ (λ_ _).hom
      = 𝟙 _ ⊗≫ ((b.β X).inv ≫ g ▷ X) ▷ Y ⊗≫ 𝟙 _ := by
        simp only [slideLeft]; monoidal
    _ = 𝟙 _ ⊗≫ (X ◁ g ≫ (ρ_ X).hom ≫ (λ_ X).inv) ▷ Y ⊗≫ 𝟙 _ := by rw [h]
    _ = (X ◁ g) ▷ Y := by monoidal

end HalfBraiding

namespace EnvelopingCategory

variable {k : Type w} [Field k] [Abelian T] [Linear k T] [MonoidalPreadditive T]
  [MonoidalLinear k T] [RigidCategory T] {P : Type u} [Category.{v} P] [Abelian P] [Linear k P]
  [MonoidalCategory P] [MonoidalPreadditive P] [MonoidalLinear k P] [MonoidalLeftAction P T]
  (E : EnvelopingCategory k T P)

omit [RigidCategory T] [MonoidalLeftAction P T] in
/-- Natural families between right exact linear functors out of `P` that agree on the generators
agree. -/
theorem app_eq_of_generators {G G' : P ⥤ T} (hG : G.IsRightExactLinear k)
    (hG' : G'.IsRightExactLinear k) (a a' : ∀ p, G.obj p ⟶ G'.obj p)
    (ha : ∀ {p p'} (f : p ⟶ p'), G.map f ≫ a p' = a p ≫ G'.map f)
    (ha' : ∀ {p p'} (f : p ⟶ p'), G.map f ≫ a' p' = a' p ≫ G'.map f)
    (h : ∀ Y Z, a ((E.tensor.obj Y).obj Z) = a' ((E.tensor.obj Y).obj Z)) (p : P) : a p = a' p :=
  NatTrans.congr_app
    ((E.fullyFaithful T G G' hG hG').1
      (a₁ := ⟨a, fun _ _ f => ha f⟩) (a₂ := ⟨a', fun _ _ f => ha' f⟩)
      (NatTrans.ext (funext fun Y => NatTrans.ext (funext fun Z => h Y Z)))) p

/-- Tensoring on the left in a rigid category is right exact linear. -/
theorem isRightExactLinear_tensorLeft (X : T) :
    (MonoidalCategory.tensorLeft X).IsRightExactLinear k :=
  ⟨inferInstance, inferInstance,
    have := (tensorLeftAdjunction (ᘁX : T) X).leftAdjoint_preservesColimits
    inferInstance⟩

omit [MonoidalCategory T] [RigidCategory T] [MonoidalPreadditive T] [MonoidalLinear k T]
  [MonoidalLeftAction P T] in
/-- Composites of right exact linear functors are right exact linear. -/
theorem isRightExactLinear_comp {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
    {B : Type u} [Category.{v} B] [Preadditive B] [Linear k B] {G : A ⥤ B} {H : B ⥤ T}
    (hG : G.IsRightExactLinear k) (hH : H.IsRightExactLinear k) :
    (G ⋙ H).IsRightExactLinear k := by
  obtain ⟨_, _, _⟩ := hG
  obtain ⟨_, _, _⟩ := hH
  exact ⟨inferInstance, inferInstance, comp_preservesFiniteColimits G H⟩

/-- **Central sections from separability.** If the unit object has, for the action by tensoring
on the two sides, a section of the evaluation of its internal endomorphisms that commutes with
their action, then a morphism to the unit object in the Drinfeld centre that has a section in `T`
has one in the centre. -/
theorem exists_section_commutes_halfBraiding (hE : E.IsNaturalAction)
    (H : TensorCat.InternalEnd P (𝟙_ T)) (q : 𝟙_ T ⟶ H.obj ⊙ₗ 𝟙_ T) (hq : q ≫ H.ev = 𝟙 _)
    (hqA : H.ev ≫ q = H.obj ⊴ₗ q ≫ (αₗ H.obj H.obj (𝟙_ T)).inv ≫ μ[H.obj] ⊵ₗ 𝟙_ T)
    {M : T} (b : HalfBraiding M) (g : M ⟶ 𝟙_ T)
    (hg : ∀ U, g ▷ U ≫ (λ_ U).hom ≫ (ρ_ U).inv = (b.β U).hom ≫ U ◁ g)
    (h : 𝟙_ T ⟶ M) (hh : h ≫ g = 𝟙 _) :
    ∃ s : 𝟙_ T ⟶ M, s ≫ g = 𝟙 _ ∧
      ∀ U, s ▷ U ≫ (b.β U).hom = (λ_ U).hom ≫ (ρ_ U).inv ≫ U ◁ s := by
  let := E.tensorMonoidal
  obtain ⟨hlin, φ, hφ, -⟩ := hE
  obtain ⟨f, hfV, hfX, hfY, hφ'⟩ :
      ∃ f : ∀ Y Z V : T, (E.tensor.obj Y).obj Z ⊙ₗ V ≅ (Y ⊗ V) ⊗ Z,
      (∀ (Y Z : T) {V V' : T} (a : V ⟶ V'),
        ((E.tensor.obj Y).obj Z) ⊴ₗ a ≫ (f Y Z V').hom = (f Y Z V).hom ≫ (Y ◁ a) ▷ Z) ∧
      (∀ {Y Y' : T} (a : Y ⟶ Y') (Z V : T),
        (E.tensor.map a).app Z ⊵ₗ V ≫ (f Y' Z V).hom = (f Y Z V).hom ≫ a ▷ V ▷ Z) ∧
      (∀ (Y : T) {Z Z' : T} (a : Z ⟶ Z') (V : T),
        (E.tensor.obj Y).map a ⊵ₗ V ≫ (f Y Z' V).hom = (f Y Z V).hom ≫ (Y ⊗ V) ◁ a) ∧
      ∀ X Y X' Y' V : T, Functor.LaxMonoidal.μ
            (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
              (X, mop Y) (X', mop Y') ⊵ₗ V ≫
            (f (X ⊗ X') (Y' ⊗ Y) V).hom ≫ (α_ ((X ⊗ X') ⊗ V) Y' Y).inv ≫
              ((α_ X X' V).hom ▷ Y' ≫ (α_ X (X' ⊗ V) Y').hom) ▷ Y =
          (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom ≫
            (E.tensor.obj X).obj Y ⊴ₗ (f X' Y' V).hom ≫
            (f X Y ((X' ⊗ V) ⊗ Y')).hom :=
    ⟨fun Y Z V => ((φ.app Y).app Z).app V, fun Y Z _ _ a => ((φ.hom.app Y).app Z).naturality a,
      fun a Z V => congrArg (fun t => (t.app Z).app V) (φ.hom.naturality a),
      fun Y _ _ a V => congrArg (fun t => t.app V) ((φ.hom.app Y).naturality a), hφ⟩
  -- the natural family `p ⊙ (M ⊗ V) ⟶ M ⊗ (p ⊙ V)`
  have hB : ∀ V, (actionRight P V ⋙ MonoidalCategory.tensorLeft M).IsRightExactLinear k :=
    fun V => isRightExactLinear_comp (hlin V) (isRightExactLinear_tensorLeft M)
  have nX : ∀ {Y Y' : T} (a : Y ⟶ Y') (Z V : T),
      (E.tensor.map a).app Z ⊵ₗ (M ⊗ V) ≫
          (f Y' Z (M ⊗ V)).hom ≫ b.slideLeft Y' Z V ≫ M ◁ (f Y' Z V).inv =
        ((f Y Z (M ⊗ V)).hom ≫ b.slideLeft Y Z V ≫ M ◁ (f Y Z V).inv) ≫
          M ◁ (E.tensor.map a).app Z ⊵ₗ V := fun {Y Y'} a Z V => by
    rw [reassoc_of% (hfX a Z (M ⊗ V)), reassoc_of% (b.slideLeft_natural_left a Z V),
      Category.assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]
    congr 3
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hfX a Z V]
  have nY : ∀ (Y : T) {Z Z' : T} (a : Z ⟶ Z') (V : T),
      (E.tensor.obj Y).map a ⊵ₗ (M ⊗ V) ≫
          (f Y Z' (M ⊗ V)).hom ≫ b.slideLeft Y Z' V ≫ M ◁ (f Y Z' V).inv =
        ((f Y Z (M ⊗ V)).hom ≫ b.slideLeft Y Z V ≫ M ◁ (f Y Z V).inv) ≫
          M ◁ (E.tensor.obj Y).map a ⊵ₗ V := fun Y {Z Z'} a V => by
    rw [reassoc_of% (hfY Y a (M ⊗ V)), reassoc_of% (b.slideLeft_natural_right Y a V),
      Category.assoc, Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp]
    congr 3
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hfY Y a V]
  obtain ⟨ζ, ζnat, ζgen⟩ : ∃ ζ : ∀ (p : P) (V : T), p ⊙ₗ (M ⊗ V) ⟶ M ⊗ (p ⊙ₗ V),
      (∀ {p p' : P} (a : p ⟶ p') (V : T), a ⊵ₗ (M ⊗ V) ≫ ζ p' V = ζ p V ≫ M ◁ (a ⊵ₗ V)) ∧
      ∀ Y Z V, ζ ((E.tensor.obj Y).obj Z) V =
        (f Y Z (M ⊗ V)).hom ≫ b.slideLeft Y Z V ≫ M ◁ (f Y Z V).inv := by
    have := fun V : T => (E.fullyFaithful T (actionRight P (M ⊗ V)) _ (hlin _) (hB V)).2
      { app := fun Y =>
          { app := fun Z => (f Y Z (M ⊗ V)).hom ≫ b.slideLeft Y Z V ≫ M ◁ (f Y Z V).inv
            naturality := fun _ _ a => nY Y a V }
        naturality := fun _ _ a => NatTrans.ext (funext fun Z => nX a Z V) }
    choose Δ hΔ using this
    exact ⟨fun p V => (Δ V).app p, fun a V => (Δ V).naturality a,
      fun Y Z V => congrArg (fun t => (t.app Y).app Z) (hΔ V)⟩
  -- it is natural in `V`
  have ζV : ∀ (p : P) {V V' : T} (a : V ⟶ V'),
      p ⊴ₗ (M ◁ a) ≫ ζ p V' = ζ p V ≫ M ◁ (p ⊴ₗ a) := fun p {V V'} a =>
    E.app_eq_of_generators (G := actionRight P (M ⊗ V))
      (G' := actionRight P V' ⋙ MonoidalCategory.tensorLeft M) (hlin _) (hB V')
      (fun p => p ⊴ₗ (M ◁ a) ≫ ζ p V') (fun p => ζ p V ≫ M ◁ (p ⊴ₗ a))
      (fun {p₀ p₁} e => show e ⊵ₗ (M ⊗ V) ≫ p₁ ⊴ₗ (M ◁ a) ≫ ζ p₁ V' =
          (p₀ ⊴ₗ (M ◁ a) ≫ ζ p₀ V') ≫ M ◁ (e ⊵ₗ V') by
        rw [← action_exchange_assoc, ζnat, Category.assoc])
      (fun {p₀ p₁} e => show e ⊵ₗ (M ⊗ V) ≫ ζ p₁ V ≫ M ◁ (p₁ ⊴ₗ a) =
          (ζ p₀ V ≫ M ◁ (p₀ ⊴ₗ a)) ≫ M ◁ (e ⊵ₗ V') by
        rw [reassoc_of% (ζnat e V), Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
          action_exchange])
      (fun Y Z => show (E.tensor.obj Y).obj Z ⊴ₗ (M ◁ a) ≫ ζ ((E.tensor.obj Y).obj Z) V' =
          ζ ((E.tensor.obj Y).obj Z) V ≫ M ◁ ((E.tensor.obj Y).obj Z ⊴ₗ a) by
        rw [ζgen, ζgen, reassoc_of% (hfV Y Z (M ◁ a)),
          reassoc_of% (b.slideLeft_natural_middle Y Z a), Category.assoc, Category.assoc,
          ← whiskerLeft_comp, ← whiskerLeft_comp]
        congr 3
        rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq, hfV Y Z a]) p
  -- it is compatible with the associativity constraint
  have ζassoc : ∀ p p' : P, ∀ V : T, (αₗ p p' (M ⊗ V)).hom ≫ p ⊴ₗ ζ p' V ≫ ζ p (p' ⊙ₗ V) =
      ζ (p ⊗ p') V ≫ M ◁ (αₗ p p' V).hom := by
    intro p p' V
    have hR : ∀ (r : P) (W : T),
        (MonoidalCategory.tensorRight r ⋙ actionRight P W).IsRightExactLinear k :=
      fun r W => isRightExactLinear_comp (E.tensorRight_rightExact r) (hlin W)
    have hL : ∀ (r : P) (W : T),
        (MonoidalCategory.tensorLeft r ⋙ actionRight P W).IsRightExactLinear k :=
      fun r W => isRightExactLinear_comp (E.tensorLeft_rightExact r) (hlin W)
    -- first both on generators, then one variable at a time
    have base : ∀ X Y X' Y' : T,
        (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') (M ⊗ V)).hom ≫
          (E.tensor.obj X).obj Y ⊴ₗ ζ ((E.tensor.obj X').obj Y') V ≫
          ζ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y' ⊙ₗ V) =
        ζ ((E.tensor.obj X).obj Y ⊗ (E.tensor.obj X').obj Y') V ≫
          M ◁ (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).hom := by
      intro X Y X' Y'
      obtain ⟨ν, hν, hν'⟩ : ∃ ν : (E.tensor.obj X).obj Y ⊗ (E.tensor.obj X').obj Y' ⟶
          (E.tensor.obj (X ⊗ X')).obj (Y' ⊗ Y), IsIso ν ∧ ν = Functor.LaxMonoidal.μ
            (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor)
              (X, mop Y) (X', mop Y') :=
        ⟨_, inferInstanceAs (IsIso (Functor.LaxMonoidal.μ _ _ _)), rfl⟩
      have e : ∀ W : T, ν ⊵ₗ W ≫ (f (X ⊗ X') (Y' ⊗ Y) W).hom ≫
          ((α_ ((X ⊗ X') ⊗ W) Y' Y).inv ≫
            ((α_ X X' W).hom ▷ Y' ≫ (α_ X (X' ⊗ W) Y').hom) ▷ Y) =
          (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') W).hom ≫
            (E.tensor.obj X).obj Y ⊴ₗ (f X' Y' W).hom ≫ (f X Y ((X' ⊗ W) ⊗ Y')).hom := by
        intro W; rw [hν']; exact hφ' X Y X' Y' W
      rw [← cancel_mono (M ◁ ((E.tensor.obj X).obj Y ⊴ₗ (f X' Y' V).hom ≫
        (f X Y ((X' ⊗ V) ⊗ Y')).hom)), Category.assoc, Category.assoc, Category.assoc,
        ← whiskerLeft_comp M (αₗ _ _ V).hom, ← e, whiskerLeft_comp M (ν ⊵ₗ V),
        ← reassoc_of% (ζnat ν V), ζgen (X ⊗ X') (Y' ⊗ Y),
        Category.assoc, Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id_assoc,
        b.slideLeft_tensor, Category.assoc _ _ ((X ◁ b.slideLeft X' Y' V) ▷ Y ≫ _),
        reassoc_of% (e (M ⊗ V))]
      congr 1
      rw [whiskerLeft_comp, ← reassoc_of% (ζV _ (f X' Y' V).hom), ← actionHomRight_comp_assoc,
        ζgen X' Y', ζgen X Y]
      simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
        Category.comp_id, actionHomRight_comp, reassoc_of% (hfV X Y)]
    refine E.app_eq_of_generators (G := MonoidalCategory.tensorRight p' ⋙ actionRight P (M ⊗ V))
      (G' := actionRight P (p' ⊙ₗ V) ⋙ MonoidalCategory.tensorLeft M) (hR _ _) (hB _)
      (fun r => (αₗ r p' (M ⊗ V)).hom ≫ r ⊴ₗ ζ p' V ≫ ζ r (p' ⊙ₗ V))
      (fun r => ζ (r ⊗ p') V ≫ M ◁ (αₗ r p' V).hom)
      (fun e => ?_) (fun e => ?_) (fun X Y => ?_) p
    · rename_i r₀ r₁
      change (e ▷ p') ⊵ₗ (M ⊗ V) ≫ (αₗ r₁ p' (M ⊗ V)).hom ≫ r₁ ⊴ₗ ζ p' V ≫ ζ r₁ (p' ⊙ₗ V) =
        ((αₗ r₀ p' (M ⊗ V)).hom ≫ r₀ ⊴ₗ ζ p' V ≫ ζ r₀ (p' ⊙ₗ V)) ≫ M ◁ (e ⊵ₗ (p' ⊙ₗ V))
      rw [whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← action_exchange_assoc, ζnat]
      simp
    · rename_i r₀ r₁
      change (e ▷ p') ⊵ₗ (M ⊗ V) ≫ ζ (r₁ ⊗ p') V ≫ M ◁ (αₗ r₁ p' V).hom =
        (ζ (r₀ ⊗ p') V ≫ M ◁ (αₗ r₀ p' V).hom) ≫ M ◁ (e ⊵ₗ (p' ⊙ₗ V))
      rw [reassoc_of% (ζnat (e ▷ p') V), Category.assoc, ← whiskerLeft_comp, ← whiskerLeft_comp,
        whiskerRight_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id]
    change (αₗ ((E.tensor.obj X).obj Y) p' (M ⊗ V)).hom ≫ (E.tensor.obj X).obj Y ⊴ₗ ζ p' V ≫
        ζ ((E.tensor.obj X).obj Y) (p' ⊙ₗ V) =
      ζ ((E.tensor.obj X).obj Y ⊗ p') V ≫ M ◁ (αₗ ((E.tensor.obj X).obj Y) p' V).hom
    have h := E.app_eq_of_generators
      (G := MonoidalCategory.tensorLeft ((E.tensor.obj X).obj Y) ⋙ actionRight P (M ⊗ V))
      (G' := (MonoidalCategory.tensorLeft ((E.tensor.obj X).obj Y) ⋙ actionRight P V) ⋙
        MonoidalCategory.tensorLeft M) (hL _ _)
      (isRightExactLinear_comp (hL _ _) (isRightExactLinear_tensorLeft M))
      (fun r => (αₗ _ r (M ⊗ V)).hom ≫ (E.tensor.obj X).obj Y ⊴ₗ ζ r V ≫ ζ _ (r ⊙ₗ V) ≫
        M ◁ (αₗ ((E.tensor.obj X).obj Y) r V).inv)
      (fun r => ζ ((E.tensor.obj X).obj Y ⊗ r) V)
      (fun {r₀ r₁} e => show (_ ◁ e) ⊵ₗ (M ⊗ V) ≫ (αₗ ((E.tensor.obj X).obj Y) r₁ (M ⊗ V)).hom ≫
            (E.tensor.obj X).obj Y ⊴ₗ ζ r₁ V ≫ ζ _ (r₁ ⊙ₗ V) ≫
              M ◁ (αₗ ((E.tensor.obj X).obj Y) r₁ V).inv =
          ((αₗ _ r₀ (M ⊗ V)).hom ≫ (E.tensor.obj X).obj Y ⊴ₗ ζ r₀ V ≫ ζ _ (r₀ ⊙ₗ V) ≫
              M ◁ (αₗ ((E.tensor.obj X).obj Y) r₀ V).inv) ≫ M ◁ ((_ ◁ e) ⊵ₗ V) by
        rw [whiskerLeft_actionHomLeft, Category.assoc, Category.assoc, Iso.inv_hom_id_assoc,
        ← actionHomRight_comp_assoc, ζnat, actionHomRight_comp, Category.assoc,
        reassoc_of% (ζV _ (e ⊵ₗ V))]
        simp) (fun e => ζnat _ V)
      (fun X' Y' => show (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') (M ⊗ V)).hom ≫
            (E.tensor.obj X).obj Y ⊴ₗ ζ _ V ≫ ζ _ ((E.tensor.obj X').obj Y' ⊙ₗ V) ≫
              M ◁ (αₗ ((E.tensor.obj X).obj Y) ((E.tensor.obj X').obj Y') V).inv =
          ζ ((E.tensor.obj X).obj Y ⊗ (E.tensor.obj X').obj Y') V by
        rw [reassoc_of% (base X Y X' Y')]
        simp) p'
    have h' : (αₗ ((E.tensor.obj X).obj Y) p' (M ⊗ V)).hom ≫ (E.tensor.obj X).obj Y ⊴ₗ ζ p' V ≫
        ζ ((E.tensor.obj X).obj Y) (p' ⊙ₗ V) ≫ M ◁ (αₗ ((E.tensor.obj X).obj Y) p' V).inv =
      ζ ((E.tensor.obj X).obj Y ⊗ p') V := h
    rw [← h']
    simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id, whiskerLeft_id,
      Category.comp_id]
  -- `A` acts on `M`
  obtain ⟨σ, hσ⟩ : ∃ σ : ∀ p : P, p ⊙ₗ M ⟶ M ⊗ (p ⊙ₗ 𝟙_ T),
      ∀ p, σ p = p ⊴ₗ (ρ_ M).inv ≫ ζ p (𝟙_ T) := ⟨_, fun _ => rfl⟩
  have σnat : ∀ {p p' : P} (a : p ⟶ p'), a ⊵ₗ M ≫ σ p' = σ p ≫ M ◁ (a ⊵ₗ 𝟙_ T) := fun a => by
    rw [hσ, hσ, ← action_exchange_assoc, ζnat, Category.assoc]
  have σassoc : ∀ p p' : P, σ (p ⊗ p') ≫ M ◁ (αₗ p p' (𝟙_ T)).hom =
      (αₗ p p' M).hom ≫ p ⊴ₗ σ p' ≫ ζ p (p' ⊙ₗ 𝟙_ T) := fun p p' => by
    rw [hσ, hσ, Category.assoc, ← ζassoc, tensor_actionHomRight, actionHomRight_comp]
    simp
  obtain ⟨act, hact⟩ : ∃ act : H.obj ⊙ₗ M ⟶ M,
      act = σ H.obj ≫ M ◁ H.ev ≫ (ρ_ M).hom := ⟨_, rfl⟩
  have key : ∀ p : P, (αₗ p H.obj M).hom ≫ p ⊴ₗ act ≫ σ p =
      σ (p ⊗ H.obj) ≫ M ◁ ((αₗ p H.obj (𝟙_ T)).hom ≫ p ⊴ₗ H.ev) := fun p => by
    rw [whiskerLeft_comp, reassoc_of% (σassoc p H.obj), ← ζV, hact, hσ p]
    simp only [actionHomRight_comp, Category.assoc]
    rw [← actionHomRight_comp_assoc p (ρ_ M).hom, Iso.hom_inv_id, actionHomRight_id,
      Category.id_comp]
  have act_assoc : (αₗ H.obj H.obj M).hom ≫ H.obj ⊴ₗ act ≫ act = μ[H.obj] ⊵ₗ M ≫ act := by
    rw [show act = σ H.obj ≫ M ◁ H.ev ≫ (ρ_ M).hom from hact] at key ⊢
    rw [reassoc_of% (key H.obj), reassoc_of% (σnat μ[H.obj]), ← whiskerLeft_comp_assoc,
      ← whiskerLeft_comp_assoc]
    simp [H.mul_ev]
  have σg : ∀ p : P, σ p ≫ g ▷ (p ⊙ₗ 𝟙_ T) ≫ (λ_ _).hom = p ⊴ₗ g := fun p =>
    E.app_eq_of_generators (G := actionRight P M) (G' := actionRight P (𝟙_ T)) (hlin _) (hlin _)
      (fun p => σ p ≫ g ▷ (p ⊙ₗ 𝟙_ T) ≫ (λ_ _).hom) (fun p => p ⊴ₗ g)
      (fun {p₀ p₁} e => show e ⊵ₗ M ≫ σ p₁ ≫ g ▷ (p₁ ⊙ₗ 𝟙_ T) ≫ (λ_ _).hom =
          (σ p₀ ≫ g ▷ (p₀ ⊙ₗ 𝟙_ T) ≫ (λ_ _).hom) ≫ e ⊵ₗ 𝟙_ T by
        rw [reassoc_of% (σnat e), whisker_exchange_assoc]
        simp)
      (fun e => (action_exchange e g).symm)
      (fun Y Z => show σ ((E.tensor.obj Y).obj Z) ≫ g ▷ _ ≫ (λ_ _).hom =
          (E.tensor.obj Y).obj Z ⊴ₗ g by
        rw [hσ, ζgen, ← cancel_mono (f Y Z (𝟙_ T)).hom, hfV Y Z g]
        simp only [Category.assoc, reassoc_of% (hfV Y Z (ρ_ M).inv)]
        congr 1
        rw [← leftUnitor_naturality, whisker_exchange_assoc, ← whiskerLeft_comp_assoc,
          Iso.inv_hom_id, whiskerLeft_id, Category.id_comp, b.slideLeft_counit g hg]) p
  refine ⟨q ≫ H.obj ⊴ₗ h ≫ act, ?_, fun U => ?_⟩
  · have e : act ≫ g = H.obj ⊴ₗ g ≫ H.ev := by
      rw [← σg, hact]
      simp only [Category.assoc]
      rw [← rightUnitor_naturality, ← unitors_equal, whisker_exchange_assoc,
        leftUnitor_naturality]
    rw [Category.assoc, Category.assoc, e, ← actionHomRight_comp_assoc, hh, actionHomRight_id,
      Category.id_comp, hq]
  -- `X ⊠ 𝟙` has a dual, so the morphisms `(𝟙 ⊠ U) ⊙ 𝟙 ⟶ (U ⊠ 𝟙) ⊙ 𝟙` come from `A`
  let _ : ExactPairing (U, 𝟙_ Tᴹᵒᵖ) (Uᘁ, 𝟙_ Tᴹᵒᵖ) := TensorCat.exactPairingProd U Uᘁ _ _
  let _ : ExactPairing ((E.tensor.obj U).obj (𝟙_ T)) ((E.tensor.obj Uᘁ).obj (𝟙_ T)) :=
    Functor.Monoidal.mapExactPairing
      (Functor.prod (𝟭 T) (unmopFunctor T) ⋙ Functor.uncurry.obj E.tensor) (U, 𝟙_ Tᴹᵒᵖ)
      (Uᘁ, 𝟙_ Tᴹᵒᵖ)
  obtain ⟨e, he⟩ : ∃ e : (𝟙_ T ⊗ 𝟙_ T) ⊗ U ⟶ (U ⊗ 𝟙_ T) ⊗ 𝟙_ T,
      e = ((λ_ (𝟙_ T)).hom ▷ U) ≫ (λ_ U).hom ≫ (ρ_ U).inv ≫ (ρ_ (U ⊗ 𝟙_ T)).inv := ⟨_, rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (E.tensor.obj (𝟙_ T)).obj U ⊙ₗ 𝟙_ T ⟶
      (E.tensor.obj U).obj (𝟙_ T) ⊙ₗ 𝟙_ T,
      r = (f (𝟙_ T) U (𝟙_ T)).hom ≫ e ≫ (f U (𝟙_ T) (𝟙_ T)).inv := ⟨_, rfl⟩
  obtain ⟨c, hc⟩ : ∃ c : (E.tensor.obj (𝟙_ T)).obj U ⟶ (E.tensor.obj U).obj (𝟙_ T) ⊗ H.obj,
      c ⊵ₗ 𝟙_ T ≫ (αₗ _ H.obj (𝟙_ T)).hom ≫ (E.tensor.obj U).obj (𝟙_ T) ⊴ₗ H.ev = r := by
    let hL := H.toInternalHom.tensorLeft ((E.tensor.obj U).obj (𝟙_ T))
      ((E.tensor.obj Uᘁ).obj (𝟙_ T))
    refine ⟨hL.homEquiv _ r, ?_⟩
    exact ((congrArg (hL.homEquiv _ r ⊵ₗ 𝟙_ T ≫ ·)
      (TensorCat.InternalHom.tensorLeft_ev H.toInternalHom _ _)).symm.trans
        (hL.homEquiv_actionHomLeft_comp_ev r))
  have main : (E.tensor.obj (𝟙_ T)).obj U ⊴ₗ (q ≫ H.obj ⊴ₗ h ≫ act) ≫
      σ ((E.tensor.obj (𝟙_ T)).obj U) ≫ M ◁ r =
      r ≫ (E.tensor.obj U).obj (𝟙_ T) ⊴ₗ (q ≫ H.obj ⊴ₗ h ≫ act) ≫
        σ ((E.tensor.obj U).obj (𝟙_ T)) := by
    conv_lhs => rw [← hc, whiskerLeft_comp, ← reassoc_of% (σnat c), ← key,
      action_exchange_assoc]
    rw [tensor_actionHomRight, ← hc]
    simp only [Category.assoc, Iso.inv_hom_id_assoc, ← actionHomRight_comp_assoc,
      reassoc_of% hqA]
    congr 3
    have e₃ : H.obj ⊴ₗ act ≫ act =
        (αₗ H.obj H.obj M).inv ≫ μ[H.obj] ⊵ₗ M ≫ act := by
      rw [← act_assoc, Iso.inv_hom_id_assoc]
    congr 1
    simp only [actionHomRight_comp, Category.assoc]
    rw [e₃, ← action_exchange_assoc, tensor_actionHomRight]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  -- unfold the action on the two generators
  have hgen : ∀ Y Z : T, (E.tensor.obj Y).obj Z ⊴ₗ (q ≫ H.obj ⊴ₗ h ≫ act) ≫
      σ ((E.tensor.obj Y).obj Z) = (f Y Z (𝟙_ T)).hom ≫
        ((Y ◁ ((q ≫ H.obj ⊴ₗ h ≫ act) ≫ (ρ_ M).inv)) ▷ Z ≫ b.slideLeft Y Z (𝟙_ T)) ≫
          M ◁ (f Y Z (𝟙_ T)).inv := fun Y Z => by
    rw [hσ, ← actionHomRight_comp_assoc, ζgen, reassoc_of% (hfV Y Z _)]
    simp
  generalize q ≫ H.obj ⊴ₗ h ≫ act = s at main hgen ⊢
  rw [reassoc_of% (hgen (𝟙_ T) U), hgen U (𝟙_ T), hr] at main
  simp only [Category.assoc, ← whiskerLeft_comp, Iso.inv_hom_id_assoc, cancel_epi] at main
  simp only [whiskerLeft_comp, ← Category.assoc, cancel_mono] at main
  have hb : (b.β (𝟙_ T)).inv = (λ_ M).hom ≫ (ρ_ M).inv := by
    rw [← cancel_epi (b.β (𝟙_ T)).hom, Iso.hom_inv_id, b.β_unit_hom]
    simp
  rw [← cancel_mono (b.β U).inv, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  calc s ▷ U
      = 𝟙 _ ⊗≫ ((𝟙_ T ◁ s) ≫ 𝟙_ T ◁ (ρ_ M).inv) ▷ U ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (((𝟙_ T ◁ (s ≫ (ρ_ M).inv)) ▷ U ≫ b.slideLeft (𝟙_ T) U (𝟙_ T)) ≫ M ◁ e) ⊗≫
        𝟙 _ := by rw [he, HalfBraiding.slideLeft, hb]; monoidal
    _ = 𝟙 _ ⊗≫ ((e ≫ (U ◁ (s ≫ (ρ_ M).inv)) ▷ 𝟙_ T) ≫ b.slideLeft U (𝟙_ T) (𝟙_ T)) ⊗≫
        𝟙 _ := by simp only [whiskerLeft_comp] at main ⊢; rw [main]
    _ = _ := by rw [he, HalfBraiding.slideLeft]; monoidal

end EnvelopingCategory

end CategoryTheory
