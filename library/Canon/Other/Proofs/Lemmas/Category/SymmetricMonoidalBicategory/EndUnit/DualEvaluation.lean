import Canon.Other.Proofs.Lemmas.Category.AdjunctionFrobenius
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.DualEquivalence
import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.EndUnit.Central

/-!
# Lifting along the evaluation of a dual pair

For a dual pair, a 2-cell from an action on the evaluation to the evaluation is the whiskering of
a 2-cell into the identity of the product of the two objects, also after tensoring with the unit.
So actions of endomorphisms of the unit object on an evaluation commute, and the monoid of an
evaluation with a left adjoint is commutative.
-/

namespace Canon

open CategoryTheory Bicategory CategoryTheory.Prod SymmetricMonoidalBicategoryData
  SymmetricMonoidalBicategory BicatSquare

universe w v u

variable {B : Type u} [Bicategory.{w, v} B]

namespace WeakInverse

/-- Lifting along a 1-morphism is carried along squares with invertible sides. -/
theorem exists_lift {x x' y y' : B} {g : x ⟶ x} {g' : x' ⟶ x'} {ρ : x ⟶ x'} {ρ' : x' ⟶ x}
    {r : y ⟶ y'} {r' : y' ⟶ y} (i : WeakInverse ρ ρ') (j : WeakInverse r r')
    (k : g ≫ ρ ≅ ρ ≫ g') {e : x ⟶ y} {e' : x' ⟶ y'} (σ : e ≫ r ≅ ρ ≫ e')
    (he : ∀ h : g ≫ e ⟶ e, ∃ b : g ⟶ 𝟙 x, b ▷ e ≫ (λ_ e).hom = h) (h : g' ≫ e' ⟶ e') :
    ∃ b : g' ⟶ 𝟙 x', b ▷ e' ≫ (λ_ e').hom = h := by
  have := HomFunctor.isEquivalence_postcomp x j
  obtain ⟨h₀, hh₀⟩ := (postcomp x r).map_surjective
    ((α_ g e r).hom ≫ g ◁ σ.hom ≫ (α_ g ρ e').inv ≫ k.hom ▷ e' ≫ (α_ ρ g' e').hom ≫
      ρ ◁ h ≫ σ.inv)
  obtain ⟨b₀, rfl⟩ := he h₀
  obtain ⟨b, hb⟩ := i.exists_whiskerLeft_eq (h := g') (k := 𝟙 x')
    (k.inv ≫ b₀ ▷ ρ ≫ (λ_ ρ).hom ≫ (ρ_ ρ).inv)
  refine ⟨b, whiskerLeft_injective_of_iso i.counit ?_⟩
  replace hh₀ : (b₀ ▷ e ≫ (λ_ e).hom) ▷ r = (α_ g e r).hom ≫ g ◁ σ.hom ≫ (α_ g ρ e').inv ≫
      k.hom ▷ e' ≫ (α_ ρ g' e').hom ≫ ρ ◁ h ≫ σ.inv := hh₀
  calc ρ ◁ (b ▷ e' ≫ (λ_ e').hom)
      = (α_ ρ g' e').inv ≫ (ρ ◁ b) ▷ e' ≫ (α_ ρ (𝟙 x') e').hom ≫ ρ ◁ (λ_ e').hom := by simp
    _ = (α_ ρ g' e').inv ≫ k.inv ▷ e' ≫ (α_ g ρ e').hom ≫
          (b₀ ▷ (ρ ≫ e') ≫ (λ_ (ρ ≫ e')).hom) := by rw [hb]; bicategory
    _ = (α_ ρ g' e').inv ≫ k.inv ▷ e' ≫ (α_ g ρ e').hom ≫
          g ◁ σ.inv ≫ (g ◁ σ.hom ≫ b₀ ▷ (ρ ≫ e')) ≫ (λ_ (ρ ≫ e')).hom := by simp
    _ = (α_ ρ g' e').inv ≫ k.inv ▷ e' ≫ (α_ g ρ e').hom ≫
          g ◁ σ.inv ≫ (α_ g e r).inv ≫ ((b₀ ▷ e ≫ (λ_ e).hom) ▷ r) ≫ σ.hom := by
        rw [whisker_exchange]; simp
    _ = ρ ◁ h := by rw [hh₀]; simp

end WeakInverse

namespace DualData

variable [SymmetricMonoidalBicategory B] {a : B} (d : DualData a)

/-- A 2-cell into the evaluation from an endomorphism of the dual factor lifts along it. -/
theorem exists_lift_tensorHom (q : d.dual ⟶ d.dual) (h : tensorHom (𝟙 a) q ≫ d.ev ⟶ d.ev) :
    ∃ b : tensorHom (𝟙 a) q ⟶ 𝟙 (tensorObj a d.dual), b ▷ d.ev ≫ (λ_ d.ev).hom = h := by
  have := d.isEquivalence_evFunctor d.dual
  obtain ⟨p, hp⟩ := (d.evFunctor d.dual).map_surjective (X := q) (Y := 𝟙 d.dual)
    (h ≫ (λ_ d.ev).inv ≫ (tensorId a d.dual).inv ▷ d.ev)
  refine ⟨tensorHom₂ (𝟙 (𝟙 a)) p ≫ (tensorId a d.dual).hom, ?_⟩
  replace hp : tensorHom₂ (𝟙 (𝟙 a)) p ▷ d.ev =
      h ≫ (λ_ d.ev).inv ≫ (tensorId a d.dual).inv ▷ d.ev := hp
  rw [comp_whiskerRight, hp]
  simp only [Category.assoc, inv_hom_whiskerRight_assoc, Iso.inv_hom_id, Category.comp_id]

/-- An action of an endomorphism of the unit object on `x` is conjugate to one on the second
factor. -/
theorem nonempty_actionIso (v : (unit : B) ⟶ unit) :
    Nonempty (Σ q : d.dual ⟶ d.dual,
      tensorHom (𝟙 a) q ≫ (rightUnitor (tensorObj a d.dual)).hom ≅
        (rightUnitor (tensorObj a d.dual)).hom ≫ tensorHom (𝟙 (tensorObj a d.dual)) v) :=
  let b := d.dual
  let R := (rightUnitor (tensorObj a b)).hom
  ⟨(rightUnitor b).hom ≫ tensorHom (𝟙 b) v ≫ (rightUnitor b).inv,
    whiskerRightIso (comp₃TensorLeft a (rightUnitor b).hom (tensorHom (𝟙 b) v)
        (rightUnitor b).inv).symm R ≪≫
      whiskerRightIso (whiskerRightIso (rightUnit a b) _) R ≪⊗≫
      whiskerLeftIso R (whiskerRightIso (associatorNatThird a b v).symm
        (tensorHom (𝟙 a) (rightUnitor b).inv ≫ R)) ≪⊗≫
      whiskerLeftIso (R ≫ tensorHom (𝟙 (tensorObj a b)) v)
        (whiskerRightIso (rightUnitorInvIso a b).symm R ≪≫
          (rightUnitor (tensorObj a b)).counit) ≪⊗≫
      Iso.refl (R ≫ tensorHom (𝟙 (tensorObj a b)) v)⟩

/-- Actions of endomorphisms of the unit object on an evaluation commute. -/
theorem comp_eq_braiding_comp {u v : (unit : B) ⟶ unit} (f : d.ev ≫ u ⟶ d.ev)
    (g : d.ev ≫ v ⟶ d.ev) :
    f ▷ v ≫ g = (α_ d.ev u v).hom ≫ d.ev ◁ (endUnitBraiding u v).hom ≫ (α_ d.ev v u).inv ≫
      g ▷ u ≫ f := by
  obtain ⟨q, k⟩ := d.nonempty_actionIso v
  exact SymmetricMonoidalBicategory.comp_eq_braiding_comp f g
    (WeakInverse.exists_lift (.ofEquivalence (rightUnitor (tensorObj a d.dual))) unitInverse k
      (rightUnitorNat d.ev) (d.exists_lift_tensorHom q))

/-- The monoid of an adjunction onto an evaluation is commutative. -/
theorem isCommMonObj {l : (unit : B) ⟶ tensorObj a d.dual} (adj : l ⊣ d.ev) :
    @IsCommMonObj ((unit : B) ⟶ unit) _ _ _ (l ≫ d.ev) adj.monObj := by
  let C := l ≫ d.ev
  let R := (α_ d.ev l d.ev).inv ≫ adj.counit ▷ d.ev ≫ (λ_ d.ev).hom
  let m := 𝟙 (C ≫ C) ⊗≫ l ◁ adj.counit ▷ d.ev ⊗≫ 𝟙 C
  have retr : ∀ k : C ≫ C ⟶ C,
      k = (λ_ (C ≫ C)).inv ≫ adj.unit ▷ (C ≫ C) ≫ (α_ l d.ev (C ≫ C)).hom ≫
        l ◁ (d.ev ◁ k ≫ R) := fun k => by
    symm
    calc _ = 𝟙 _ ⊗≫ (adj.unit ▷ (C ≫ C) ≫ (l ≫ d.ev) ◁ k) ⊗≫ l ◁ adj.counit ▷ d.ev ⊗≫ 𝟙 _ := by
          dsimp [R, C]; bicategory
      _ = k ⊗≫ leftZigzag adj.unit adj.counit ▷ d.ev ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; dsimp [R, C, leftZigzag]; bicategory
      _ = k := by rw [adj.left_triangle]; dsimp [C]; bicategory
  have hm : d.ev ◁ m ≫ R = (α_ d.ev C C).inv ≫ R ▷ C ≫ R := by
    calc _ = 𝟙 _ ⊗≫ ((d.ev ≫ l) ◁ adj.counit ≫ adj.counit ▷ 𝟙 _) ▷ d.ev ⊗≫ 𝟙 _ := by
          dsimp [R, m, C]; bicategory
      _ = _ := by rw [whisker_exchange]; dsimp [R, m, C]; bicategory
  refine @IsCommMonObj.mk ((unit : B) ⟶ unit) _ _ _ C adj.monObj ?_
  change (endUnitBraiding C C).hom ≫ m = m
  have e : d.ev ◁ ((endUnitBraiding C C).hom ≫ m) ≫ R = d.ev ◁ m ≫ R := by
    rw [Bicategory.whiskerLeft_comp, Category.assoc, hm]
    conv_rhs => rw [d.comp_eq_braiding_comp R R, Iso.inv_hom_id_assoc]
  rw [retr ((endUnitBraiding C C).hom ≫ m), e, ← retr m]

end DualData

end Canon
