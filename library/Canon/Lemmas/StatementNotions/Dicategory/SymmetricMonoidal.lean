/-
Source, target and composition of cells as symmetric monoidal functors.
-/
import Canon.Lemmas.StatementNotions.Dicategory.IsomorphicOver
import Canon.FieldTheoryResults.ConcreteTwoCategory.SymmetricMonoidal

/-!
# Tensor products of cells

In a dicategory object in symmetric monoidal categories, source, target, identities and composition
are symmetric monoidal functors. Their comparisons of tensor products are compatible, since the
functors satisfy the equations of sources and targets strictly.

## Main results

* `StatementNotions.Smc.isomorphicOver_comp_tensor`: composites have tensor products.
* `StatementNotions.Smc.isomorphicOver_id_tensor`: identities have tensor products.
-/

universe u v

noncomputable section

open CategoryTheory MonoidalCategory Functor.Monoidal FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory
  FieldTheoryResults.Dicategory

namespace StatementNotions

section

variable {A : Type*} [Category A] {x x' y z w : A}

/-- The inverse of the second factor of an identity is the first. -/
theorem isEqUpTo_inv {f : x ⟶ y} {g : y ≅ z} (h : IsEqUpTo (f ≫ g.hom) (𝟙 w)) :
    IsEqUpTo g.inv f := by
  obtain ⟨rfl, rfl, h⟩ := h
  refine ⟨rfl, rfl, ?_⟩
  simp only [eqToHom_refl, Category.comp_id, Category.id_comp] at h ⊢
  rw [← cancel_mono g.hom, g.inv_hom_id, h]

/-- An equality of objects on the right does not change a morphism. -/
theorem isEqUpTo_comp_isEqToHom (f : x ⟶ y) {g : y ⟶ z} (hg : IsEqToHom g) :
    IsEqUpTo (f ≫ g) f := by
  obtain ⟨rfl, rfl⟩ := hg
  exact isEqUpTo_of_eq (by simp)

/-- An isomorphism followed by the inverse of an equal one is an equality of objects. -/
theorem isEqToHom_comp_inv {f : x ≅ y} {g : x' ≅ y} (h : IsEqUpTo f.hom g.hom) :
    IsEqToHom (f.hom ≫ g.inv) := by
  obtain ⟨rfl, _, h⟩ := h
  exact ⟨rfl, by simp [h]⟩

/-- Composites of three morphisms are equal when the first and the rest are. -/
theorem isEqUpTo_assoc {x₁ x₂ x₃ x₄ y₁ y₂ y₃ y₄ : A} {f : x₁ ⟶ x₂} {g : x₂ ⟶ x₃} {h : x₃ ⟶ x₄}
    {f' : y₁ ⟶ y₂} {g' : y₂ ⟶ y₃} {h' : y₃ ⟶ y₄} (e : IsEqUpTo f f')
    (e' : IsEqUpTo (g ≫ h) (g' ≫ h')) : IsEqUpTo ((f ≫ g) ≫ h) ((f' ≫ g') ≫ h') := by
  rw [Category.assoc, Category.assoc]
  exact isEqUpTo_comp e e'

/-- Equalities of objects have a tensor product. -/
theorem isEqToHom_tensorHom [MonoidalCategory A] {y' : A} {f : x ⟶ y} {g : x' ⟶ y'}
    (hf : IsEqToHom f) (hg : IsEqToHom g) : IsEqToHom (f ⊗ₘ g) := by
  obtain ⟨rfl, rfl⟩ := hf
  obtain ⟨rfl, rfl⟩ := hg
  exact ⟨rfl, by simp⟩

end

namespace Smc

variable {X Y Z : smc.{u, v}.Obj}

/-- The monoidal structure of a category with symmetric monoidal structure. -/
abbrev monoidal (X : smc.{u, v}.Obj) : MonoidalCategory X.carrier :=
  SymMonStr.monoidal X.str

/-- The symmetry of a category with symmetric monoidal structure. -/
abbrev symmetric (X : smc.{u, v}.Obj) : @SymmetricCategory X.carrier _ (monoidal X) :=
  SymMonStr.symmetric X.str

attribute [local instance] monoidal symmetric

/-- The structure of a symmetric monoidal functor. -/
abbrev braided (f : X ⟶ Y) : f.toFunctor.Braided := f.str

attribute [local instance] braided

/-- The comparison of tensor products of a symmetric monoidal functor. -/
def tensorator (f : X ⟶ Y) (x y : X.carrier) :
    f.toFunctor.obj x ⊗ f.toFunctor.obj y ≅ f.toFunctor.obj (x ⊗ y) :=
  μIso f.toFunctor x y

/-- The comparison of units of a symmetric monoidal functor. -/
def unitComparison (f : X ⟶ Y) : 𝟙_ Y.carrier ≅ f.toFunctor.obj (𝟙_ X.carrier) :=
  εIso f.toFunctor

/-- The comparison of tensor products is natural. -/
theorem tensorator_naturality (f : X ⟶ Y) {x x' y y' : X.carrier} (p : x ⟶ x') (q : y ⟶ y') :
    (f.toFunctor.map p ⊗ₘ f.toFunctor.map q) ≫ (tensorator f x' y').hom =
      (tensorator f x y).hom ≫ f.toFunctor.map (p ⊗ₘ q) :=
  Functor.LaxMonoidal.μ_natural ..

/-- The comparisons of tensor products are compatible with the associators. -/
theorem tensorator_associator (f : X ⟶ Y) (x y z : X.carrier) :
    ((tensorator f x y).hom ⊗ₘ 𝟙 (f.toFunctor.obj z)) ≫ (tensorator f (x ⊗ y) z).hom ≫
      f.toFunctor.map (α_ x y z).hom ≫ (tensorator f x (y ⊗ z)).inv ≫
        (𝟙 (f.toFunctor.obj x) ⊗ₘ (tensorator f y z).inv) =
      (α_ (f.toFunctor.obj x) (f.toFunctor.obj y) (f.toFunctor.obj z)).hom := by
  have := Functor.LaxMonoidal.associativity f.toFunctor x y z
  rw [← cancel_mono (f.toFunctor.obj x ◁ (tensorator f y z).hom ≫ (tensorator f x (y ⊗ z)).hom)]
  refine Eq.trans ?_ this
  simp only [Category.assoc, tensorHom_id, id_tensorHom]
  rw [← whiskerLeft_comp_assoc, Iso.inv_hom_id]
  simp [tensorator]

/-- Equal functors have equal comparisons of tensor products. -/
theorem isEqUpTo_tensorator {f g : X ⟶ Y} (h : f = g) (x y : X.carrier) :
    IsEqUpTo (tensorator f x y).hom (tensorator g x y).hom := by
  subst h
  exact isEqUpTo_refl _

/-- Composites that are equal functors have equal comparisons of tensor products. -/
theorem isEqUpTo_tensorator_comp {W : smc.{u, v}.Obj} {f : X ⟶ Y} {g : Y ⟶ Z} {f' : X ⟶ W}
    {g' : W ⟶ Z} (h : f ≫ g = f' ≫ g') (x y : X.carrier) :
    IsEqUpTo
      ((tensorator g (f.toFunctor.obj x) (f.toFunctor.obj y)).hom ≫
        g.toFunctor.map (tensorator f x y).hom)
      ((tensorator g' (f'.toFunctor.obj x) (f'.toFunctor.obj y)).hom ≫
        g'.toFunctor.map (tensorator f' x y).hom) :=
  isEqUpTo_tensorator h x y

/-- Equal functors have equal comparisons of units. -/
theorem isEqUpTo_unitComparison {f g : X ⟶ Y} (h : f = g) :
    IsEqUpTo (unitComparison f).hom (unitComparison g).hom := by
  subst h
  exact isEqUpTo_refl _

/-- The comparison of tensor products along a common section of source and target. -/
theorem isomorphicOver_id_tensor {s t : Y ⟶ X} {i : X ⟶ Y} (hs : i ≫ s = 𝟙 X) (ht : i ≫ t = 𝟙 X)
    (a b : X.carrier) : IsomorphicOver s.toFunctor t.toFunctor
      (tensorator s (i.toFunctor.obj a) (i.toFunctor.obj b)).hom
      (tensorator t (i.toFunctor.obj a) (i.toFunctor.obj b)).hom (i.toFunctor.obj (a ⊗ b))
      (i.toFunctor.obj a ⊗ i.toFunctor.obj b) :=
  ⟨(tensorator i a b).symm,
    isEqUpTo_inv (g := s.toFunctor.mapIso (tensorator i a b)) (isEqUpTo_tensorator hs a b),
    isEqUpTo_inv (g := t.toFunctor.mapIso (tensorator i a b)) (isEqUpTo_tensorator ht a b)⟩

/-- An isomorphism `e` with a tensor product has one value along composites that are equal
functors, up to the comparisons of tensor products. -/
theorem isEqUpTo_map_tensorator_inv {W Y' : smc.{u, v}.Obj} {m : W ⟶ Y} {s : Y ⟶ X} {p : W ⟶ Y'}
    {s' : Y' ⟶ X} (h : m ≫ s = p ≫ s') {x a b : W.carrier} (e : x ⟶ a ⊗ b)
    {i : p.toFunctor.obj x ⟶ p.toFunctor.obj a ⊗ p.toFunctor.obj b}
    (hi : p.toFunctor.map e = i ≫ (tensorator p a b).hom) {A A' : X.carrier}
    {φ : A ⟶ s'.toFunctor.obj (p.toFunctor.obj a) ⊗ s'.toFunctor.obj (p.toFunctor.obj b)}
    (hφ : IsEqUpTo (s'.toFunctor.map i)
      (φ ≫ (tensorator s' (p.toFunctor.obj a) (p.toFunctor.obj b)).hom))
    {φ' : A' ⟶ s.toFunctor.obj (m.toFunctor.obj a) ⊗ s.toFunctor.obj (m.toFunctor.obj b)}
    (h' : IsEqUpTo φ φ') :
    IsEqUpTo (s.toFunctor.map (m.toFunctor.map e ≫ (tensorator m a b).inv))
      (φ' ≫ (tensorator s (m.toFunctor.obj a) (m.toFunctor.obj b)).hom) := by
  have w : IsEqUpTo (s.toFunctor.map (m.toFunctor.map e))
      ((φ' ≫ (tensorator s (m.toFunctor.obj a) (m.toFunctor.obj b)).hom) ≫
        s.toFunctor.map (tensorator m a b).hom) := by
    refine (isEqUpTo_map (congrArg Hom.toFunctor h) e).trans ?_
    refine (isEqUpTo_of_eq ((congrArg s'.toFunctor.map hi).trans (s'.toFunctor.map_comp _ _))).trans
      ((isEqUpTo_comp hφ (isEqUpTo_refl _)).trans
        (isEqUpTo_assoc h' (isEqUpTo_tensorator_comp h.symm a b)))
  rw [s.toFunctor.map_comp]
  refine (isEqUpTo_comp w (isEqUpTo_refl _)).trans (isEqUpTo_of_eq ?_)
  rw [Category.assoc, ← s.toFunctor.map_comp, Iso.hom_inv_id, s.toFunctor.map_id, Category.comp_id]

/-- The comparison of tensor products along a composition `m` of cells with source `s` and target
`t`: cells isomorphic to tensor products have a composite isomorphic to the tensor product of the
composites. -/
theorem isomorphicOver_comp_tensor {s t : Y ⟶ X} [IsIsofibration s.toFunctor]
    {m : pullback t s ⟶ Y} (hs : m ≫ s = fst t s ≫ s) (ht : m ≫ t = snd t s ≫ t)
    (x a b : (pullback t s).carrier) {A A' B B' E E' : X.carrier}
    {φ : A ⟶ s.toFunctor.obj a.fst ⊗ s.toFunctor.obj b.fst}
    {ψ : B ⟶ t.toFunctor.obj a.fst ⊗ t.toFunctor.obj b.fst}
    {ψ' : B' ⟶ s.toFunctor.obj a.snd ⊗ s.toFunctor.obj b.snd}
    {χ : E ⟶ t.toFunctor.obj a.snd ⊗ t.toFunctor.obj b.snd}
    (h₁ : IsomorphicOver s.toFunctor t.toFunctor (φ ≫ (tensorator s a.fst b.fst).hom)
      (ψ ≫ (tensorator t a.fst b.fst).hom) x.fst (a.fst ⊗ b.fst))
    (h₂ : IsomorphicOver s.toFunctor t.toFunctor (ψ' ≫ (tensorator s a.snd b.snd).hom)
      (χ ≫ (tensorator t a.snd b.snd).hom) x.snd (a.snd ⊗ b.snd))
    (hψ : IsEqUpTo ψ ψ')
    {φ' : A' ⟶ s.toFunctor.obj (m.toFunctor.obj a) ⊗ s.toFunctor.obj (m.toFunctor.obj b)}
    {χ' : E' ⟶ t.toFunctor.obj (m.toFunctor.obj a) ⊗ t.toFunctor.obj (m.toFunctor.obj b)}
    (hφ : IsEqUpTo φ φ') (hχ : IsEqUpTo χ χ') :
    IsomorphicOver s.toFunctor t.toFunctor
      (φ' ≫ (tensorator s (m.toFunctor.obj a) (m.toFunctor.obj b)).hom)
      (χ' ≫ (tensorator t (m.toFunctor.obj a) (m.toFunctor.obj b)).hom)
      (m.toFunctor.obj x) (m.toFunctor.obj a ⊗ m.toFunctor.obj b) := by
  obtain ⟨e₁, es₁, et₁⟩ := h₁
  obtain ⟨e₂, es₂, et₂⟩ := h₂
  have w : IsEqUpTo (t.toFunctor.map (e₁ ≪≫ tensorator (fst t s) a b).hom)
      (s.toFunctor.map (e₂ ≪≫ tensorator (snd t s) a b).hom) :=
    (isEqUpTo_of_eq (t.toFunctor.map_comp _ _)).trans
      (((isEqUpTo_comp et₁ (isEqUpTo_refl _)).trans ((isEqUpTo_assoc hψ
        (isEqUpTo_tensorator_comp (pullback_square t s) a b)).trans
          (isEqUpTo_comp es₂ (isEqUpTo_refl _)).symm)).trans
        (isEqUpTo_of_eq (s.toFunctor.map_comp _ _).symm))
  let e : x ≅ a ⊗ b := StrictPullback.isoMk (e₁ ≪≫ tensorator (fst t s) a b)
    (e₂ ≪≫ tensorator (snd t s) a b) (w.comm _ _)
  exact ⟨m.toFunctor.mapIso e ≪≫ (tensorator m a b).symm,
    isEqUpTo_map_tensorator_inv hs e.hom rfl es₁ hφ,
    isEqUpTo_map_tensorator_inv ht e.hom rfl et₂ hχ⟩

end Smc

end StatementNotions
