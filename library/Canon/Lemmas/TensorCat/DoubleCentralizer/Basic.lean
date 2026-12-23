/-
The module endofunctors `Hom(m, -) ⊙ₗ n` of a module category, and the rigidity they give to
natural transformations between actions of objects.
-/
import Canon.Lemmas.TensorCat.VecGForgetAction
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.TensorCat.AlphaInduction

/-!
# Natural transformations that commute with every module endofunctor

Let a rigid linear monoidal category `C` act on a semisimple locally finite category `M` and
let `ih p` be an internal Hom from a fixed object `m` to `p`. For every `n` the functor
`p ↦ Hom(m, p) ⊙ₗ n` is a module endofunctor of `M`, `TensorCat.DoubleCentralizer.genEnd ih n`.
If the unit `𝟙_ C ⟶ Hom(m, m)` has a retraction, then

* two morphisms of `C` that act equally on every object of `M` are equal
  (`TensorCat.DoubleCentralizer.hom_ext`);
* a natural transformation `W ⊙ₗ - ⟶ Z ⊙ₗ -` that commutes with every module endofunctor is
  the action of a morphism `W ⟶ Z` (`TensorCat.DoubleCentralizer.exists_eq_actionHomLeft`):
  at `Hom(m, m) ⊙ₗ n` it is determined by its value at `m`, and `n` is a retract of that.

These are the faithfulness and the fullness in the double centralizer theorem.
-/

universe w v₁ u₁ v₂ u₂

open CategoryTheory CategoryTheory.Limits MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LeftLinear

noncomputable section

namespace TensorCat.DoubleCentralizer

variable {k : Type w} [Field k] {C : Type u₁} [Category.{v₁} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RigidCategory C] {M : Type u₂} [Category.{v₂} M] [Preadditive M]
  [Linear k M] [MonoidalLeftAction C M] [ActionLinear k C M] [IsLocallyFinite k M]
  [IsSemisimple M] {m : M} (ih : ∀ p : M, InternalHom C m p)

/-- The lineator of the internal Hom functor, as an isomorphism. -/
def tauIso (c : C) (p : M) : c ⊗ (ih p).obj ≅ (ih (c ⊙ₗ p)).obj :=
  haveI := Ostrik.isIso_tau ih c cᘁ p
  asIso (Ostrik.tau ih c p)

omit [Preadditive C] [Preadditive M] [IsSemisimple M] in
/-- The lineator isomorphism is the lineator. -/
@[simp]
theorem tauIso_hom (c : C) (p : M) : (tauIso ih c p).hom = Ostrik.tau ih c p := rfl

/-- The isomorphism `c ⊙ₗ Hom(m, p) ⊙ₗ n ≅ Hom(m, c ⊙ₗ p) ⊙ₗ n`. -/
def genIso (n : M) (c : C) (p : M) :
    c ⊙ₗ (ih p).obj ⊙ₗ n ≅ (ih (c ⊙ₗ p)).obj ⊙ₗ n where
  hom := (αₗ c (ih p).obj n).inv ≫ Ostrik.tau ih c p ⊵ₗ n
  inv := (tauIso ih c p).inv ⊵ₗ n ≫ (αₗ c (ih p).obj n).hom
  hom_inv_id := by
    rw [Category.assoc, ← comp_actionHomLeft_assoc, ← tauIso_hom, Iso.hom_inv_id]
    simp
  inv_hom_id := by
    rw [Category.assoc, Iso.hom_inv_id_assoc, ← comp_actionHomLeft, ← tauIso_hom, Iso.inv_hom_id]
    simp

omit [Preadditive C] [Preadditive M] [IsSemisimple M] in
/-- The isomorphism, unfolded. -/
theorem genIso_hom (n : M) (c : C) (p : M) :
    (genIso ih n c p).hom = (αₗ c (ih p).obj n).inv ≫ Ostrik.tau ih c p ⊵ₗ n := rfl

omit [Preadditive C] [Preadditive M] [IsSemisimple M] in
/-- The inverse isomorphism, unfolded. -/
theorem genIso_inv (n : M) (c : C) (p : M) :
    (genIso ih n c p).inv = (tauIso ih c p).inv ⊵ₗ n ≫ (αₗ c (ih p).obj n).hom := rfl

variable (k) in
/-- The module endofunctor `p ↦ Hom(m, p) ⊙ₗ n`. -/
def genEnd (n : M) : ModuleEnd k C M :=
  haveI hA : (Ostrik.ihom ih).Additive := Ostrik.ihom_additive (k := k) ih
  haveI hL : (Ostrik.ihom ih).Linear k := Ostrik.ihom_linear (k := k) ih
  haveI hA' : (actionRight C n).Additive :=
    ⟨fun {_ _ f g} => ActionLinear.add_actionHomLeft (k := k) f g n⟩
  haveI hL' : (actionRight C n).Linear k :=
    ⟨fun {_ _} f r => ActionLinear.smul_actionHomLeft (k := k) r f n⟩
  { toFunctor := Ostrik.ihom ih ⋙ actionRight C n
    additive := inferInstance
    linear := inferInstance
    preservesFiniteColimits := by
      obtain ⟨a, ha⟩ := IsLocallyFinite.abelian (k := k) (C := M)
      subst ha
      exact preservesFiniteColimits_of_isSemisimple k _
    leftLinear := leftLinearOfIso _ (genIso ih n)
      (fun {c c'} f p => by
        change f ⊵ₗ ((ih p).obj ⊙ₗ n) ≫ (genIso ih n c' p).hom =
          (genIso ih n c p).hom ≫ Ostrik.ihomMap ih (f ⊵ₗ p) ⊵ₗ n
        rw [genIso_hom, genIso_hom, Category.assoc, ← comp_actionHomLeft,
          ← Ostrik.tau_naturality_left, comp_actionHomLeft, whiskerRight_actionHomLeft]
        simp)
      (fun c {p p'} g => by
        change c ⊴ₗ (Ostrik.ihomMap ih g ⊵ₗ n) ≫ (genIso ih n c p').hom =
          (genIso ih n c p).hom ≫ Ostrik.ihomMap ih (c ⊴ₗ g) ⊵ₗ n
        rw [genIso_hom, genIso_hom, Category.assoc, ← comp_actionHomLeft,
          ← Ostrik.tau_naturality_right, comp_actionHomLeft, whiskerLeft_actionHomLeft]
        simp)
      (fun c c' p => by
        change (genIso ih n (c ⊗ c') p).hom ≫ Ostrik.ihomMap ih (αₗ c c' p).hom ⊵ₗ n =
          (αₗ c c' ((ih p).obj ⊙ₗ n)).hom ≫ c ⊴ₗ (genIso ih n c' p).hom ≫
            (genIso ih n c (c' ⊙ₗ p)).hom
        simp only [genIso_hom, Category.assoc, ← comp_actionHomLeft]
        rw [Ostrik.tau_associativity]
        simp [associator_hom_actionHomLeft])
      (fun p => by
        change (λₗ ((ih p).obj ⊙ₗ n)).hom =
          (genIso ih n (𝟙_ C) p).hom ≫ Ostrik.ihomMap ih (λₗ p).hom ⊵ₗ n
        rw [genIso_hom, Category.assoc, ← comp_actionHomLeft, ← Ostrik.tau_unitality,
          leftUnitor_actionHom]
        simp) }

/-- The morphism of module endofunctors given by a morphism `n ⟶ n'`. -/
def genMap {n n' : M} (f : n ⟶ n') : genEnd k ih n ⟶ genEnd k ih n' :=
  ⟨(⟨fun p => (ih p).obj ⊴ₗ f, fun p q g => by
      change Ostrik.ihomMap ih g ⊵ₗ n ≫ (ih q).obj ⊴ₗ f =
        (ih p).obj ⊴ₗ f ≫ Ostrik.ihomMap ih g ⊵ₗ n'
      exact (action_exchange _ _).symm⟩ :
        (genEnd k ih n).toFunctor ⟶ (genEnd k ih n').toFunctor), fun c p => by
    change (genIso ih n c p).inv ≫ c ⊴ₗ (ih p).obj ⊴ₗ f =
      (ih (c ⊙ₗ p)).obj ⊴ₗ f ≫ (genIso ih n' c p).inv
    rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, genIso_hom, genIso_hom]
    rw [reassoc_of% (show c ⊴ₗ (ih p).obj ⊴ₗ f ≫ (αₗ c (ih p).obj n').inv =
        (αₗ c (ih p).obj n).inv ≫ (c ⊗ (ih p).obj) ⊴ₗ f by simp), action_exchange]
    simp⟩

variable (k) in
/-- The composite of a module endofunctor `H` and `Hom(m, -) ⊙ₗ n` is `Hom(m, -) ⊙ₗ H n`. -/
def genCompIso (H : ModuleEnd k C M) (n : M) :
    H ⊗ genEnd k ih n ≅ genEnd k ih (H.toFunctor.obj n) :=
  ModuleEnd.isoMk (NatIso.ofComponents
    (fun p => ⟨δₗ H.toFunctor (ih p).obj n, μₗ H.toFunctor (ih p).obj n,
      δₗ_comp_μₗ _ _ _, μₗ_comp_δₗ _ _ _⟩)
    (fun {p q} g => by
      change H.toFunctor.map (Ostrik.ihomMap ih g ⊵ₗ n) ≫ δₗ H.toFunctor (ih q).obj n =
        δₗ H.toFunctor (ih p).obj n ≫ Ostrik.ihomMap ih g ⊵ₗ H.toFunctor.obj n
      exact δₗ_naturality_left H.toFunctor _ n))
    (fun c p => by
      change (H.toFunctor.map (genIso ih n c p).inv ≫ δₗ H.toFunctor c ((ih p).obj ⊙ₗ n)) ≫
          c ⊴ₗ δₗ H.toFunctor (ih p).obj n =
        δₗ H.toFunctor (ih (c ⊙ₗ p)).obj n ≫ (genIso ih (H.toFunctor.obj n) c p).inv
      simp only [genIso_inv, Category.assoc, Functor.map_comp]
      rw [← δₗ_associativity, δₗ_naturality_left_assoc])

variable {u' : (ih m).obj ⟶ 𝟙_ C}

section HomExt

variable (hu : (ih m).unit ≫ u' = 𝟙 _)

include hu in
omit [Preadditive C] [Preadditive M] [Linear k C] [Linear k M] [IsLocallyFinite k M]
  [IsSemisimple M] [ActionLinear k C M] in
/-- Morphisms of `C` that act equally on every object of `M` are equal, if the unit of the
internal endomorphisms of `m` has a retraction. -/
theorem hom_ext {X Y : C} {f g : X ⟶ Y} (h : ∀ n : M, f ⊵ₗ n = g ⊵ₗ n) : f = g := by
  have h' : f ▷ (ih m).obj = g ▷ (ih m).obj := by
    rw [← cancel_mono (tauIso ih Y m).hom, tauIso_hom, Ostrik.tau_naturality_left,
      Ostrik.tau_naturality_left, h]
  have key : ∀ e : X ⟶ Y,
      e = (ρ_ X).inv ≫ X ◁ (ih m).unit ≫ e ▷ (ih m).obj ≫ Y ◁ u' ≫ (ρ_ Y).hom := by
    intro e
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hu]
    simp
  rw [key f, key g, h']

end HomExt

variable (hu : (ih m).unit ≫ u' = 𝟙 _)

include hu in
/-- **Fullness.** A natural transformation `W ⊙ₗ - ⟶ Z ⊙ₗ -` that commutes with all module
endofunctors is the action of a morphism `W ⟶ Z`. -/
theorem exists_eq_actionHomLeft {W Z : C} (η : ∀ n : M, W ⊙ₗ n ⟶ Z ⊙ₗ n)
    (hnat : ∀ {n n' : M} (g : n ⟶ n'), W ⊴ₗ g ≫ η n' = η n ≫ Z ⊴ₗ g)
    (hη : ∀ (H : ModuleEnd k C M) (n : M), H.toFunctor.map (η n) ≫ δₗ H.toFunctor Z n =
      δₗ H.toFunctor W n ≫ η (H.toFunctor.obj n)) :
    ∃ φ : W ⟶ Z, ∀ n, φ ⊵ₗ n = η n := by
  refine ⟨(ρ_ W).inv ≫ W ◁ (ih m).unit ≫
    (tauIso ih W m).hom ≫ Ostrik.ihomMap ih (η m) ≫ (tauIso ih Z m).inv ≫
      Z ◁ u' ≫ (ρ_ Z).hom, fun n => ?_⟩
  have h1 : Ostrik.ihomMap ih (η m) ⊵ₗ n ≫ (genIso ih n Z m).inv =
      (genIso ih n W m).inv ≫ η ((ih m).obj ⊙ₗ n) := hη (genEnd k ih n) m
  rw [Iso.eq_inv_comp] at h1
  simp only [genIso_hom, genIso_inv, Category.assoc] at h1
  -- `n` is a retract of `Hom(m, m) ⊙ₗ n`
  have h2 : η n = W ⊴ₗ ((λₗ n).inv ≫ (ih m).unit ⊵ₗ n) ≫ η ((ih m).obj ⊙ₗ n) ≫
      Z ⊴ₗ (u' ⊵ₗ n ≫ (λₗ n).hom) := by
    rw [← hnat, ← actionHomRight_comp_assoc, Category.assoc, ← comp_actionHomLeft_assoc, hu,
      id_actionHomLeft, Category.id_comp, Iso.inv_hom_id, actionHomRight_id, Category.id_comp]
  rw [h2, ← h1]
  simp [rightUnitor_inv_actionHomLeft, whiskerLeft_actionHomLeft, rightUnitor_actionHom]

end TensorCat.DoubleCentralizer
