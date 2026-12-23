/-
The functor to the right modules of the algebra of internal endomorphisms of a generator is an
equivalence.
-/
import Canon.Lemmas.Ostrik.Lineator
import Canon.Lemmas.Bimod.FreeRetract
import Canon.Lemmas.Bimod.Trivial
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.TensorCat.SeparableAlgebra

/-!
# The functor to right modules is an equivalence

Let a monoidal category `C` act on `M`, with a choice `ih` of internal Homs out of an object
`m` that generates `M`: every object is a retract of some `X ⊙ₗ m`. Let `A = Hom(m, m)`.

* `TensorCat.Ostrik.coev`, `TensorCat.Ostrik.epi_ev`: the coevaluation `X ⟶ Hom(m, X ⊙ₗ m)` is
  a section of the evaluation, so that every evaluation is an epimorphism.
* `TensorCat.Ostrik.toRightMod_faithful`: the functor `n ↦ Hom(m, n)` to the right `A`-modules
  is faithful (the evaluations are epimorphisms).
* `TensorCat.Ostrik.tau_eq_coev_ract`, `TensorCat.Ostrik.ihomMap_coev_ev`: the lineator at `m`
  is the coevaluation followed by the right action, so that a morphism of right modules out of
  `Hom(m, X ⊙ₗ m)` is induced by a morphism of `M` when this lineator is an epimorphism.
* `TensorCat.Ostrik.toRightMod_full`: the functor is full when the lineators at `m` are
  epimorphisms (`Hom(m, X ⊙ₗ m)` is then a quotient of the free module `X ⊗ A`).
* `TensorCat.Ostrik.nonempty_free_iso_rightMod`: the free right module on `X` is
  `Hom(m, X ⊙ₗ m)` when the lineator of `X` at `m` is an isomorphism.
* `TensorCat.Ostrik.toRightMod_essSurj`: the functor is essentially surjective when moreover
  the lineators at `m` are isomorphisms, `A` is separable and idempotents split in `M` (a
  module is a retract of a free one, and the free module on `X` is `Hom(m, X ⊙ₗ m)`).
* `TensorCat.Ostrik.toRightMod_isEquivalence`: under these hypotheses it is an equivalence.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction

namespace TensorCat.Ostrik

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {M : Type u₂} [Category.{v₂} M]
  [MonoidalLeftAction C M] {m : M} (ih : ∀ n : M, InternalHom C m n)

/-- The coevaluation `X ⟶ Hom(m, X ⊙ₗ m)`: the morphism that the representing bijection matches
with the identity of `X ⊙ₗ m`. -/
def coev (X : C) : X ⟶ (ih (X ⊙ₗ m)).obj :=
  (ih (X ⊙ₗ m)).homEquiv X (𝟙 (X ⊙ₗ m))

/-- The coevaluation acting on `m`, followed by the evaluation, is the identity. -/
@[reassoc]
theorem coev_ev (X : C) : coev ih X ⊵ₗ m ≫ (ih (X ⊙ₗ m)).ev = 𝟙 (X ⊙ₗ m) :=
  InternalHom.homEquiv_actionHomLeft_comp_ev _ _

/-- The evaluation of `Hom(m, n)` is an epimorphism when `m` generates: it is a split
epimorphism for `n = X ⊙ₗ m`, and every object is a retract of such an object. -/
theorem epi_ev (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n)
    (n : M) : Epi (ih n).ev := by
  obtain ⟨X, i, r, hir⟩ := hgen n
  have key : (coev ih X ≫ ihomMap ih r) ⊵ₗ m ≫ (ih n).ev = r := by
    rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, coev_ev_assoc]
  refine ⟨fun {Z} f g h => ?_⟩
  have hr : r ≫ f = r ≫ g := by
    rw [← key, Category.assoc, Category.assoc, h]
  rw [← Category.id_comp f, ← Category.id_comp g, ← hir, Category.assoc, Category.assoc, hr]

/-- The functor to right modules is faithful when `m` generates. -/
theorem toRightMod_faithful
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    (toRightMod ih).Faithful := by
  refine ⟨fun {n n'} f g h => ?_⟩
  have h' : ihomMap ih f = ihomMap ih g := congrArg Bimod.Hom.hom h
  have := epi_ev ih hgen n
  rw [← cancel_epi (ih n).ev, ← ihomMap_ev, ← ihomMap_ev, h']

/-- The lineator at `m` is the coevaluation followed by the right action: `Hom(m, X ⊙ₗ m)` is
generated, as a right module, by the image of `X`. -/
theorem tau_eq_coev_ract (X : C) :
    tau ih X m = coev ih X ▷ (ih m).obj ≫ ract ih (X ⊙ₗ m) := by
  apply (ih (X ⊙ₗ m)).hom_ext_ev
  rw [tau_ev, comp_actionHomLeft, Category.assoc, ract_ev, whiskerRight_actionHomLeft,
    Category.assoc, Category.assoc, Iso.inv_hom_id_assoc, ← action_exchange_assoc, coev_ev,
    Category.comp_id]

/-- A morphism `g : Hom(m, X ⊙ₗ m) ⟶ Hom(m, n')` that commutes with the right actions is
induced by a morphism of `M`, when the lineator of `X` at `m` is an epimorphism. -/
theorem ihomMap_coev_ev (X : C) [Epi (tau ih X m)] {n' : M}
    (g : (ih (X ⊙ₗ m)).obj ⟶ (ih n').obj)
    (hg : ract ih (X ⊙ₗ m) ≫ g = g ▷ (ih m).obj ≫ ract ih n') :
    ihomMap ih (coev ih X ⊵ₗ m ≫ g ⊵ₗ m ≫ (ih n').ev) = g := by
  have h₁ : coev ih X ≫ ihomMap ih (coev ih X ⊵ₗ m ≫ g ⊵ₗ m ≫ (ih n').ev) = coev ih X ≫ g := by
    apply (ih n').hom_ext_ev
    rw [comp_actionHomLeft, Category.assoc, ihomMap_ev, coev_ev_assoc, comp_actionHomLeft,
      Category.assoc]
  rw [← cancel_epi (tau ih X m), tau_eq_coev_ract, Category.assoc, Category.assoc, ract_ihomMap,
    ← comp_whiskerRight_assoc, h₁, comp_whiskerRight_assoc, hg]

/-- The functor to right modules is full when `m` generates and the lineators at `m` are
epimorphisms. -/
theorem toRightMod_full (hepi : ∀ X : C, Epi (tau ih X m))
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n) :
    (toRightMod ih).Full := by
  refine ⟨fun {n n'} φ => ?_⟩
  obtain ⟨X, i, r, hir⟩ := hgen n
  have := hepi X
  obtain ⟨g, hφ, hφ'⟩ : ∃ g : (ih n).obj ⟶ (ih n').obj, g = φ.hom ∧
      ract ih n ≫ g = g ▷ (ih m).obj ≫ ract ih n' := ⟨φ.hom, rfl, φ.right_act_hom⟩
  have hg : ract ih (X ⊙ₗ m) ≫ ihomMap ih r ≫ g =
      (ihomMap ih r ≫ g) ▷ (ih m).obj ≫ ract ih n' := by
    rw [ract_ihomMap_assoc, hφ', comp_whiskerRight, Category.assoc]
  refine ⟨i ≫ coev ih X ⊵ₗ m ≫ (ihomMap ih r ≫ g) ⊵ₗ m ≫ (ih n').ev, ?_⟩
  apply Bimod.hom_ext
  refine Eq.trans ?_ hφ
  change ihomMap ih (i ≫ coev ih X ⊵ₗ m ≫ (ihomMap ih r ≫ g) ⊵ₗ m ≫ (ih n').ev) = g
  rw [ihomMap_comp, ihomMap_coev_ev ih X _ hg, ← Category.assoc, ← ihomMap_comp, hir, ihomMap_id,
    Category.id_comp]

/-- The free right module on an object `X` is the module `Hom(m, X ⊙ₗ m)` when the lineator
of `X` at `m` is an isomorphism. -/
theorem nonempty_free_iso_rightMod (X : C) [IsIso (tau ih X m)] :
    Nonempty (Bimod.free (Mon.trivial C) (endMon ih) X ≅ rightMod ih (X ⊙ₗ m)) := by
  refine ⟨Bimod.isoOfIso (show 𝟙_ C ⊗ (X ⊗ (ih m).obj) ≅ (ih (X ⊙ₗ m)).obj from
    λ_ (X ⊗ (ih m).obj) ≪≫ asIso (tau ih X m)) ?_ ?_⟩
  · change ((α_ (𝟙_ C) (𝟙_ C) (X ⊗ (ih m).obj)).inv ≫ (λ_ (𝟙_ C)).hom ▷ (X ⊗ (ih m).obj)) ≫
        (λ_ (X ⊗ (ih m).obj)).hom ≫ tau ih X m =
      𝟙_ C ◁ ((λ_ (X ⊗ (ih m).obj)).hom ≫ tau ih X m) ≫ (λ_ (ih (X ⊙ₗ m)).obj).hom
    have hc : (α_ (𝟙_ C) (𝟙_ C) (X ⊗ (ih m).obj)).inv ≫ (λ_ (𝟙_ C)).hom ▷ (X ⊗ (ih m).obj) =
        𝟙_ C ◁ (λ_ (X ⊗ (ih m).obj)).hom := by
      monoidal
    rw [hc, MonoidalCategory.whiskerLeft_comp, Category.assoc, leftUnitor_naturality]
  · change ((α_ (𝟙_ C) (X ⊗ (ih m).obj) (ih m).obj).hom ≫
        𝟙_ C ◁ ((α_ X (ih m).obj (ih m).obj).hom ≫ X ◁ ract ih m)) ≫
        (λ_ (X ⊗ (ih m).obj)).hom ≫ tau ih X m =
      ((λ_ (X ⊗ (ih m).obj)).hom ≫ tau ih X m) ▷ (ih m).obj ≫ ract ih (X ⊙ₗ m)
    have hc : (α_ (𝟙_ C) (X ⊗ (ih m).obj) (ih m).obj).hom ≫
        (λ_ ((X ⊗ (ih m).obj) ⊗ (ih m).obj)).hom = (λ_ (X ⊗ (ih m).obj)).hom ▷ (ih m).obj := by
      monoidal
    rw [comp_whiskerRight, Category.assoc, Category.assoc, tau_ract,
      leftUnitor_naturality_assoc, reassoc_of% hc, Category.assoc]

/-- The functor to right modules is essentially surjective when it is full and faithful, the
lineators at `m` are isomorphisms, the algebra of internal endomorphisms is separable and
idempotents split in `M`. -/
theorem toRightMod_essSurj [IsIdempotentComplete M] (hiso : ∀ X : C, IsIso (tau ih X m))
    (hsep : IsSeparableAlgebra (endMon ih).X) [(toRightMod ih).Full]
    [(toRightMod ih).Faithful] : (toRightMod ih).EssSurj := by
  refine ⟨fun N => ?_⟩
  obtain ⟨i, r, hir⟩ := Bimod.exists_retract_free isSeparableAlgebra_trivial hsep N
  have := hiso N.X
  obtain ⟨e⟩ := nonempty_free_iso_rightMod ih N.X
  have := isStableUnderRetracts_essImage (toRightMod ih)
  exact (toRightMod ih).essImage.prop_of_retract ⟨i, r, hir⟩
    ((toRightMod ih).essImage.prop_of_iso e.symm ((toRightMod ih).obj_mem_essImage (N.X ⊙ₗ m)))

/-- The functor to right modules is an equivalence when `m` generates, the lineators at `m`
are isomorphisms, the algebra of internal endomorphisms is separable and idempotents split in
`M`. -/
theorem toRightMod_isEquivalence [IsIdempotentComplete M] (hiso : ∀ X : C, IsIso (tau ih X m))
    (hgen : ∀ n : M, ∃ (X : C) (i : n ⟶ X ⊙ₗ m) (r : X ⊙ₗ m ⟶ n), i ≫ r = 𝟙 n)
    (hsep : IsSeparableAlgebra (endMon ih).X) : (toRightMod ih).IsEquivalence := by
  have h1 := toRightMod_faithful ih hgen
  have h2 := toRightMod_full ih (fun X => have := hiso X; inferInstance) hgen
  have h3 := toRightMod_essSurj ih hiso hsep
  exact { }

end TensorCat.Ostrik
