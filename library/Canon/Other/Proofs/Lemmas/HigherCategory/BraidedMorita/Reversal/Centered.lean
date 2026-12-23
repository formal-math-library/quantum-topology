import Canon.Other.Proofs.HigherCategory.BraidedMorita.Centered
import Canon.Other.Proofs.Lemmas.HigherCategory.BraidedMorita.CentralAlgebraOpposite
import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.ReverseBimodule

/-!
# Centred structures under reversal of both tensor products

A centred structure on a `C`-`D`-bimodule category gives, by its inverse isomorphisms, one on the
reversed `Dᴹᵒᵖ`-`Cᴹᵒᵖ`-bimodule category, and conversely. The two composites of comparisons at a
pair of objects differ by the half-braidings, which is what multiplicativity after reversal needs.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition 3.13.
-/

open CategoryTheory Limits MonoidalCategory MonoidalOpposite
open MonoidalLeftAction MonoidalRightAction
open Functor.LaxMonoidal Functor.OplaxMonoidal

namespace Canon

universe w v v₁ v₂ v₃ u u₁ u₂ u₃

attribute [local instance] monoidalOppositePreadditive monoidalOppositeLinear

variable {k : Type w} [CommRing k]
  {A : Type u} [Category.{v} A] [MonoidalCategory A]
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [Preadditive D] [Linear k D]
  {F : A ⥤ DrinfeldCenter C} [F.Monoidal] {G : A ⥤ DrinfeldCenter D} [G.Monoidal]
  {M : Type u₃} [Category.{v₃} M] [Preadditive M] [Linear k M]

/-- The inverse of a composite of five isomorphisms, two of them reversed. -/
theorem inv_comp_five {E : Type*} [Category E] {X Y X₁ X₂ X₃ X₄ : E} {e : X ≅ Y} {a : X₁ ≅ X}
    {b : X₁ ≅ X₂} {c : X₃ ≅ X₂} {d : X₃ ≅ X₄} {f : X₄ ≅ Y}
    (h : e.hom = a.inv ≫ b.hom ≫ c.inv ≫ d.hom ≫ f.hom) :
    e.inv = f.inv ≫ d.inv ≫ c.hom ≫ b.inv ≫ a.hom := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id, h]
  simp

/-- The inverse of a composite of five isomorphisms, the outer two reversed. -/
theorem inv_comp_five' {E : Type*} [Category E] {X Y X₁ X₂ X₃ X₄ : E} {e : X ≅ Y} {a : X₁ ≅ X}
    {b : X₁ ≅ X₂} {c : X₂ ≅ X₃} {d : X₃ ≅ X₄} {f : Y ≅ X₄}
    (h : e.hom = a.inv ≫ b.hom ≫ c.hom ≫ d.hom ≫ f.inv) :
    e.inv = f.hom ≫ d.inv ≫ c.inv ≫ b.inv ≫ a.hom := by
  rw [← cancel_epi e.hom, Iso.hom_inv_id, h]
  simp

/-- Reassociation of seven composable morphisms. -/
theorem assoc_five {E : Type*} [Category E] {X₀ X₁ X₂ X₃ X₄ X₅ X₆ X₇ : E} (f : X₀ ⟶ X₁)
    (a : X₁ ⟶ X₂) (b : X₂ ⟶ X₃) (c : X₃ ⟶ X₄) (d : X₄ ⟶ X₅) (e : X₅ ⟶ X₆) (g : X₆ ⟶ X₇) :
    f ≫ a ≫ b ≫ c ≫ d ≫ e ≫ g = f ≫ (a ≫ b ≫ c ≫ d ≫ e) ≫ g := by
  simp

/-- The inverse of a comparison, when a second one differs from its middle part by isomorphisms. -/
theorem inv_exchange {E : Type*} [Category E] {X Y X' Y' X'' Y'' Z₁ Z₂ Z₃ Z₄ : E} {e : X ≅ Y}
    {u : X' ≅ X} {v : Y' ≅ Y} {P : X' ⟶ Y'} {bF : X'' ≅ X'} {bG : Y'' ≅ Y'} {q₁ : X'' ≅ Z₁}
    {q₂ : Z₁ ≅ Z₂} {q₃ : Z₃ ≅ Z₂} {q₄ : Z₃ ≅ Z₄} {q₅ : Y'' ≅ Z₄}
    {p : Y ⟶ Y''} {q : X'' ⟶ X} (hp : p = v.inv ≫ bG.inv) (hq : q = bF.hom ≫ u.hom)
    (h : e.hom = u.inv ≫ P ≫ v.hom)
    (hP : bF.hom ≫ P = (q₁.hom ≫ q₂.hom ≫ q₃.inv ≫ q₄.hom ≫ q₅.inv) ≫ bG.hom) :
    e.inv = p ≫ q₅.hom ≫ q₄.inv ≫ q₃.hom ≫ q₂.inv ≫ q₁.inv ≫ q := by
  subst hp hq
  have hP' : P = bF.inv ≫ (q₁.hom ≫ q₂.hom ≫ q₃.inv ≫ q₄.hom ≫ q₅.inv) ≫ bG.hom := by
    rw [← hP, Iso.inv_hom_id_assoc]
  rw [← cancel_epi e.hom, Iso.hom_inv_id, h, hP']
  simp

/-- The converse of `inv_exchange`. -/
theorem inv_exchange' {E : Type*} [Category E] {X Y X' Y' X'' Y'' Z₁ Z₂ Z₃ Z₄ : E} {e : Y ≅ X}
    {u : X' ≅ X} {v : Y' ≅ Y} {P : X' ⟶ Y'} {bF : X'' ≅ X'} {bG : Y'' ≅ Y'} {q₁ : X'' ≅ Z₁}
    {q₂ : Z₁ ≅ Z₂} {q₃ : Z₃ ≅ Z₂} {q₄ : Z₃ ≅ Z₄} {q₅ : Y'' ≅ Z₄}
    {p : Y ⟶ Y''} {q : X'' ⟶ X} (hp : p = v.inv ≫ bG.inv) (hq : q = bF.hom ≫ u.hom)
    (h : e.hom = p ≫ q₅.hom ≫ q₄.inv ≫ q₃.hom ≫ q₂.inv ≫ q₁.inv ≫ q)
    (hP : bF.hom ≫ P = (q₁.hom ≫ q₂.hom ≫ q₃.inv ≫ q₄.hom ≫ q₅.inv) ≫ bG.hom) :
    e.inv = u.inv ≫ P ≫ v.hom := by
  subst hp hq
  have hP' : P = bF.inv ≫ (q₁.hom ≫ q₂.hom ≫ q₃.inv ≫ q₄.hom ≫ q₅.inv) ≫ bG.hom := by
    rw [← hP, Iso.inv_hom_id_assoc]
  rw [← cancel_mono e.hom, Iso.inv_hom_id, h, hP']
  simp

omit [MonoidalCategory A] [Preadditive C] [Linear k C] in
/-- The comparison of tensor products for the passage to the centre of the opposite, backwards,
is the inverse half-braiding. -/
theorem DrinfeldCenter.δ_mopFunctor_f (X Y : DrinfeldCenter C) :
    (δ (DrinfeldCenter.mopFunctor (C := C)) X Y).f = (Y.2.β X.1).inv.mop := by
  have h : (δ (DrinfeldCenter.mopFunctor (C := C)) X Y).f ≫ (Y.2.β X.1).hom.mop = 𝟙 _ :=
    congrArg Center.Hom.f (Functor.Monoidal.δ_μ (DrinfeldCenter.mopFunctor (C := C)) X Y)
  apply (cancel_mono (Y.2.β X.1).hom.mop).1
  exact h.trans (MonoidalOpposite.hom_ext (Y.2.β X.1).inv_hom_id).symm

omit [MonoidalCategory A] [Preadditive C] [Linear k C] in
/-- The comparison of tensor products by the inverse braiding, backwards, is the half-braiding. -/
theorem DrinfeldCenter.δ_mopFunctorInv_f (X Y : DrinfeldCenter C) :
    (δ (DrinfeldCenter.mopFunctorInv (C := C)) X Y).f = (X.2.β Y.1).hom.mop := by
  have h : (DrinfeldCenter.mopμInvIso X Y).hom.f.unmop ≫
      (δ (DrinfeldCenter.mopFunctorInv (C := C)) X Y).f.unmop = 𝟙 _ :=
    congrArg (fun f ↦ (Center.Hom.f f).unmop)
      (Functor.Monoidal.μ_δ (DrinfeldCenter.mopFunctorInv (C := C)) X Y)
  rw [DrinfeldCenter.mopμInvIso_hom] at h
  exact MonoidalOpposite.hom_ext (((Iso.inv_comp_eq (X.2.β Y.1)).1 h).trans (Category.comp_id _))

omit [MonoidalCategory A] [Preadditive C] [Linear k C] in
/-- The comparison of tensor products by the inverse braiding is the inverse half-braiding. -/
theorem DrinfeldCenter.μ_mopFunctorInv_f (X Y : DrinfeldCenter C) :
    (μ (DrinfeldCenter.mopFunctorInv (C := C)) X Y).f.unmop = (X.2.β Y.1).inv :=
  DrinfeldCenter.mopμInvIso_hom X Y

section

variable [MonoidalLeftAction C M] [MonoidalRightAction D M] [BimoduleCategory k C D M]

namespace CenteredStructure

/-- The comparison of the two actions of a pair of objects, one after the other. -/
def pairComparison (η : ∀ (a : A) (m : M), (F.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj a).1) (a b : A)
    (m : M) : ((F.obj a).1 ⊗ (F.obj b).1) ⊙ₗ m ⟶ m ⊙ᵣ ((G.obj a).1 ⊗ (G.obj b).1) :=
  (αₗ (F.obj a).1 (F.obj b).1 m).hom ≫ (F.obj a).1 ⊴ₗ (η b m).hom ≫
    (BimoduleCategory.middle k (F.obj a).1 m (G.obj b).1).inv ≫
      (η a m).hom ⊵ᵣ (G.obj b).1 ≫ (αᵣ m (G.obj a).1 (G.obj b).1).inv

omit [MonoidalCategory A] [F.Monoidal] [G.Monoidal] in
/-- The two orders of comparing a pair differ by the half-braidings. -/
theorem pairComparison_exchange {η : ∀ (a : A) (m : M), (F.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj a).1}
    (hnat : ∀ (a : A) {m m' : M} (g : m ⟶ m'),
      (F.obj a).1 ⊴ₗ g ≫ (η a m').hom = (η a m).hom ≫ g ⊵ᵣ (G.obj a).1)
    (hl : ∀ (a : A) (c : C) (m : M), (η a (c ⊙ₗ m)).hom =
      (αₗ (F.obj a).1 c m).inv ≫ ((F.obj a).2.β c).hom ⊵ₗ m ≫ (αₗ c (F.obj a).1 m).hom ≫
        c ⊴ₗ (η a m).hom ≫ (BimoduleCategory.middle k c m (G.obj a).1).inv)
    (hr : ∀ (a : A) (m : M) (d : D), (η a (m ⊙ᵣ d)).hom =
      (BimoduleCategory.middle k (F.obj a).1 m d).inv ≫ (η a m).hom ⊵ᵣ d ≫
        (αᵣ m (G.obj a).1 d).inv ≫ m ⊴ᵣ ((G.obj a).2.β d).hom ≫ (αᵣ m d (G.obj a).1).hom)
    (a b : A) (m : M) :
    ((F.obj a).2.β (F.obj b).1).hom ⊵ₗ m ≫ pairComparison (k := k) η b a m =
      pairComparison (k := k) η a b m ≫ m ⊴ᵣ ((G.obj a).2.β (G.obj b).1).hom := by
  have h := hnat a (η b m).hom
  rw [hl, hr] at h
  simp only [Category.assoc] at h
  rw [← cancel_epi (αₗ (F.obj a).1 (F.obj b).1 m).inv,
    ← cancel_mono (αᵣ m (G.obj b).1 (G.obj a).1).hom]
  simp only [pairComparison, Category.assoc, Iso.inv_hom_id, Category.comp_id,
    Iso.inv_hom_id_assoc]
  exact h.symm

/-- The reversed centred structure. -/
@[simps iso]
noncomputable def mop (η : CenteredStructure k F G M) :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction D M
    letI := MonoidalRightAction.monoidalOppositeRightAction C M
    letI := BimoduleCategory.mop k C D M
    CenteredStructure k (G ⋙ DrinfeldCenter.mopFunctor) (F ⋙ DrinfeldCenter.mopFunctor) M :=
  letI := MonoidalLeftAction.monoidalOppositeLeftAction D M
  letI := MonoidalRightAction.monoidalOppositeRightAction C M
  letI := BimoduleCategory.mop k C D M
  { iso := fun a m ↦ (η.iso a m).symm
    naturality_left := fun f m ↦ flip_square (η.naturality_left f m)
    naturality_right := fun a _ _ g ↦ flip_square (η.naturality_right a g)
    iso_left_action := fun a d m ↦
      inv_comp_five (a := BimoduleCategory.middle k (F.obj a).1 m d.unmop)
        (b := (MonoidalRightAction.actionRight M d.unmop).mapIso (η.iso a m))
        (c := αᵣ m (G.obj a).1 d.unmop)
        (d := (MonoidalRightAction.actionLeft D m).mapIso ((G.obj a).2.β d.unmop))
        (f := αᵣ m d.unmop (G.obj a).1) (η.iso_right_action a m d.unmop)
    iso_right_action := fun a m c ↦
      inv_comp_five' (a := αₗ (F.obj a).1 c.unmop m)
        (b := (MonoidalLeftAction.actionRight C m).mapIso ((F.obj a).2.β c.unmop))
        (c := αₗ c.unmop (F.obj a).1 m)
        (d := (MonoidalLeftAction.actionLeft M c.unmop).mapIso (η.iso a m))
        (f := BimoduleCategory.middle k c.unmop m (G.obj a).1) (η.iso_left_action a c.unmop m)
    iso_tensor := fun a b m ↦ by
      have hx := pairComparison_exchange η.naturality_right η.iso_left_action
        η.iso_right_action b a m
      have ht : (η.iso (a ⊗ b) m).hom = (δ F a b).f ⊵ₗ m ≫
          pairComparison (k := k) η.iso a b m ≫ m ⊴ᵣ (μ G a b).f := by
        exact (η.iso_tensor a b m).trans (assoc_five _ _ _ _ _ _ _)
      rw [comp_δ, comp_μ]
      change (η.iso (a ⊗ b) m).inv =
        m ⊴ᵣ ((δ G a b).f ≫ (δ DrinfeldCenter.mopFunctor (G.obj a) (G.obj b)).f.unmop) ≫
          (αᵣ m (G.obj b).1 (G.obj a).1).hom ≫ (η.iso b m).inv ⊵ᵣ (G.obj a).1 ≫
          (BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1).hom ≫
          (F.obj b).1 ⊴ₗ (η.iso a m).inv ≫ (αₗ (F.obj b).1 (F.obj a).1 m).inv ≫
          (((F.obj b).2.β (F.obj a).1).hom ≫ (μ F a b).f) ⊵ₗ m
      rw [DrinfeldCenter.δ_mopFunctor_f]
      exact inv_exchange (u := (MonoidalLeftAction.actionRight C m).mapIso
          ((DrinfeldCenter.forget C).mapIso (Functor.Monoidal.μIso F a b)))
        (v := (MonoidalRightAction.actionLeft D m).mapIso
          ((DrinfeldCenter.forget D).mapIso (Functor.Monoidal.μIso G a b)))
        (bF := (MonoidalLeftAction.actionRight C m).mapIso ((F.obj b).2.β (F.obj a).1))
        (bG := (MonoidalRightAction.actionLeft D m).mapIso ((G.obj b).2.β (G.obj a).1))
        (q₁ := αₗ (F.obj b).1 (F.obj a).1 m)
        (q₂ := (MonoidalLeftAction.actionLeft M (F.obj b).1).mapIso (η.iso a m))
        (q₃ := BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1)
        (q₄ := (MonoidalRightAction.actionRight M (G.obj a).1).mapIso (η.iso b m))
        (q₅ := αᵣ m (G.obj b).1 (G.obj a).1)
        (MonoidalRightAction.actionHomRight_comp _ _ _)
            (MonoidalLeftAction.comp_actionHomLeft _ _ _)
        ht hx }

/-- The reversed centred structure, the centres moved by the inverse braiding. -/
@[simps iso]
noncomputable def mopInv (η : CenteredStructure k F G M) :
    letI := MonoidalLeftAction.monoidalOppositeLeftAction D M
    letI := MonoidalRightAction.monoidalOppositeRightAction C M
    letI := BimoduleCategory.mop k C D M
    CenteredStructure k (G ⋙ DrinfeldCenter.mopFunctorInv) (F ⋙ DrinfeldCenter.mopFunctorInv) M :=
  letI := MonoidalLeftAction.monoidalOppositeLeftAction D M
  letI := MonoidalRightAction.monoidalOppositeRightAction C M
  letI := BimoduleCategory.mop k C D M
  { iso := fun a m ↦ (η.iso a m).symm
    naturality_left := η.mop.naturality_left
    naturality_right := η.mop.naturality_right
    iso_left_action := η.mop.iso_left_action
    iso_right_action := η.mop.iso_right_action
    iso_tensor := fun a b m ↦ by
      have hx := pairComparison_exchange η.naturality_right η.iso_left_action
        η.iso_right_action a b m
      have ht : (η.iso (a ⊗ b) m).hom = (δ F a b).f ⊵ₗ m ≫
          pairComparison (k := k) η.iso a b m ≫ m ⊴ᵣ (μ G a b).f := by
        exact (η.iso_tensor a b m).trans (assoc_five _ _ _ _ _ _ _)
      rw [comp_δ, comp_μ]
      change (η.iso (a ⊗ b) m).inv =
        m ⊴ᵣ ((δ G a b).f ≫ (δ DrinfeldCenter.mopFunctorInv (G.obj a) (G.obj b)).f.unmop) ≫
          (αᵣ m (G.obj b).1 (G.obj a).1).hom ≫ (η.iso b m).inv ⊵ᵣ (G.obj a).1 ≫
          (BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1).hom ≫
          (F.obj b).1 ⊴ₗ (η.iso a m).inv ≫ (αₗ (F.obj b).1 (F.obj a).1 m).inv ≫
          ((μ DrinfeldCenter.mopFunctorInv (F.obj a) (F.obj b)).f.unmop ≫ (μ F a b).f) ⊵ₗ m
      rw [DrinfeldCenter.δ_mopFunctorInv_f, DrinfeldCenter.μ_mopFunctorInv_f]
      exact inv_exchange (u := (MonoidalLeftAction.actionRight C m).mapIso
          ((DrinfeldCenter.forget C).mapIso (Functor.Monoidal.μIso F a b)))
        (v := (MonoidalRightAction.actionLeft D m).mapIso
          ((DrinfeldCenter.forget D).mapIso (Functor.Monoidal.μIso G a b)))
        (bF := ((MonoidalLeftAction.actionRight C m).mapIso ((F.obj a).2.β (F.obj b).1)).symm)
        (bG := ((MonoidalRightAction.actionLeft D m).mapIso ((G.obj a).2.β (G.obj b).1)).symm)
        (q₁ := αₗ (F.obj b).1 (F.obj a).1 m)
        (q₂ := (MonoidalLeftAction.actionLeft M (F.obj b).1).mapIso (η.iso a m))
        (q₃ := BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1)
        (q₄ := (MonoidalRightAction.actionRight M (G.obj a).1).mapIso (η.iso b m))
        (q₅ := αᵣ m (G.obj b).1 (G.obj a).1)
        (MonoidalRightAction.actionHomRight_comp _ _ _)
            (MonoidalLeftAction.comp_actionHomLeft _ _ _)
        ht (flip_square (e := (MonoidalLeftAction.actionRight C m).mapIso
            ((F.obj a).2.β (F.obj b).1))
          (e' := (MonoidalRightAction.actionLeft D m).mapIso
              ((G.obj a).2.β (G.obj b).1)) hx.symm).symm }

end CenteredStructure

end

/-- A centred structure on a reversed bimodule category, read on the original side. -/
@[simps iso]
noncomputable def CenteredStructure.unmop [MonoidalLeftAction Dᴹᵒᵖ M]
    [MonoidalRightAction Cᴹᵒᵖ M] [BimoduleCategory k Dᴹᵒᵖ Cᴹᵒᵖ M]
    (η : CenteredStructure k (G ⋙ DrinfeldCenter.mopFunctor) (F ⋙ DrinfeldCenter.mopFunctor) M) :
    letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C M
    letI := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M
    letI := BimoduleCategory.unmop k C D M
    CenteredStructure k F G M :=
  letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C M
  letI := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M
  letI := BimoduleCategory.unmop k C D M
  letI ψ : ∀ (a : A) (m : M), (F.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj a).1 :=
    fun a m ↦ (η.iso a m).symm
  have hl : ∀ (a : A) (c : C) (m : M), (ψ a (c ⊙ₗ m)).hom =
      (αₗ (F.obj a).1 c m).inv ≫ ((F.obj a).2.β c).hom ⊵ₗ m ≫ (αₗ c (F.obj a).1 m).hom ≫
        c ⊴ₗ (ψ a m).hom ≫ (BimoduleCategory.middle k c m (G.obj a).1).inv := fun a c m ↦
    inv_comp_five
      (a := BimoduleCategory.middle k (MonoidalOpposite.mop (G.obj a).1) m (MonoidalOpposite.mop c))
      (b := (MonoidalRightAction.actionRight M (MonoidalOpposite.mop c)).mapIso (η.iso a m))
      (c := αᵣ m (MonoidalOpposite.mop (F.obj a).1) (MonoidalOpposite.mop c))
      (d := (MonoidalRightAction.actionLeft Cᴹᵒᵖ m).mapIso (((F.obj a).2.β c).symm.mop))
      (f := αᵣ m (MonoidalOpposite.mop c) (MonoidalOpposite.mop (F.obj a).1))
      (η.iso_right_action a m (MonoidalOpposite.mop c))
  have hr : ∀ (a : A) (m : M) (d : D), (ψ a (m ⊙ᵣ d)).hom =
      (BimoduleCategory.middle k (F.obj a).1 m d).inv ≫ (ψ a m).hom ⊵ᵣ d ≫
        (αᵣ m (G.obj a).1 d).inv ≫ m ⊴ᵣ ((G.obj a).2.β d).hom ≫
          (αᵣ m d (G.obj a).1).hom := fun a m d ↦
    inv_comp_five'
      (a := αₗ (MonoidalOpposite.mop (G.obj a).1) (MonoidalOpposite.mop d) m)
      (b := (MonoidalLeftAction.actionRight Dᴹᵒᵖ m).mapIso (((G.obj a).2.β d).symm.mop))
      (c := αₗ (MonoidalOpposite.mop d) (MonoidalOpposite.mop (G.obj a).1) m)
      (d := (MonoidalLeftAction.actionLeft M (MonoidalOpposite.mop d)).mapIso (η.iso a m))
      (f := BimoduleCategory.middle k (MonoidalOpposite.mop d) m
        (MonoidalOpposite.mop (F.obj a).1))
      (η.iso_left_action a (MonoidalOpposite.mop d) m)
  { iso := ψ
    naturality_left := fun f m ↦ flip_square (η.naturality_left f m)
    naturality_right := fun a _ _ g ↦ flip_square (η.naturality_right a g)
    iso_left_action := hl
    iso_right_action := hr
    iso_tensor := fun a b m ↦ by
      have hx := CenteredStructure.pairComparison_exchange
        (fun a _ _ g ↦ flip_square (η.naturality_right a g)) hl hr b a m
      have ht := η.iso_tensor a b m
      rw [comp_δ, comp_μ] at ht
      change (η.iso (a ⊗ b) m).hom =
        m ⊴ᵣ ((δ G a b).f ≫ (δ DrinfeldCenter.mopFunctor (G.obj a) (G.obj b)).f.unmop) ≫
          (αᵣ m (G.obj b).1 (G.obj a).1).hom ≫ (ψ b m).inv ⊵ᵣ (G.obj a).1 ≫
          (BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1).hom ≫
          (F.obj b).1 ⊴ₗ (ψ a m).inv ≫ (αₗ (F.obj b).1 (F.obj a).1 m).inv ≫
          (((F.obj b).2.β (F.obj a).1).hom ≫ (μ F a b).f) ⊵ₗ m at ht
      rw [DrinfeldCenter.δ_mopFunctor_f] at ht
      refine (inv_exchange' (u := (MonoidalLeftAction.actionRight C m).mapIso
          ((DrinfeldCenter.forget C).mapIso (Functor.Monoidal.μIso F a b)))
        (v := (MonoidalRightAction.actionLeft D m).mapIso
          ((DrinfeldCenter.forget D).mapIso (Functor.Monoidal.μIso G a b)))
        (bF := (MonoidalLeftAction.actionRight C m).mapIso ((F.obj b).2.β (F.obj a).1))
        (bG := (MonoidalRightAction.actionLeft D m).mapIso ((G.obj b).2.β (G.obj a).1))
        (q₁ := αₗ (F.obj b).1 (F.obj a).1 m)
        (q₂ := (MonoidalLeftAction.actionLeft M (F.obj b).1).mapIso (ψ a m))
        (q₃ := BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1)
        (q₄ := (MonoidalRightAction.actionRight M (G.obj a).1).mapIso (ψ b m))
        (q₅ := αᵣ m (G.obj b).1 (G.obj a).1)
        (MonoidalRightAction.actionHomRight_comp _ _ _)
        (MonoidalLeftAction.comp_actionHomLeft _ _ _) ht hx).trans ?_
      exact (assoc_five _ _ _ _ _ _ _).symm }

/-- A centred structure on a reversed bimodule category, read on the original side, the centres
moved by the inverse braiding. -/
@[simps iso]
noncomputable def CenteredStructure.unmopInv [MonoidalLeftAction Dᴹᵒᵖ M]
    [MonoidalRightAction Cᴹᵒᵖ M] [BimoduleCategory k Dᴹᵒᵖ Cᴹᵒᵖ M]
    (η : CenteredStructure k (G ⋙ DrinfeldCenter.mopFunctorInv)
        (F ⋙ DrinfeldCenter.mopFunctorInv) M) :
    letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C M
    letI := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M
    letI := BimoduleCategory.unmop k C D M
    CenteredStructure k F G M :=
  letI := MonoidalLeftAction.leftActionOfMonoidalOppositeRightAction C M
  letI := MonoidalRightAction.rightActionOfMonoidalOppositeLeftAction D M
  letI := BimoduleCategory.unmop k C D M
  letI ψ : ∀ (a : A) (m : M), (F.obj a).1 ⊙ₗ m ≅ m ⊙ᵣ (G.obj a).1 :=
    fun a m ↦ (η.iso a m).symm
  have hl : ∀ (a : A) (c : C) (m : M), (ψ a (c ⊙ₗ m)).hom =
      (αₗ (F.obj a).1 c m).inv ≫ ((F.obj a).2.β c).hom ⊵ₗ m ≫ (αₗ c (F.obj a).1 m).hom ≫
        c ⊴ₗ (ψ a m).hom ≫ (BimoduleCategory.middle k c m (G.obj a).1).inv := fun a c m ↦
    inv_comp_five
      (a := BimoduleCategory.middle k (MonoidalOpposite.mop (G.obj a).1) m (MonoidalOpposite.mop c))
      (b := (MonoidalRightAction.actionRight M (MonoidalOpposite.mop c)).mapIso (η.iso a m))
      (c := αᵣ m (MonoidalOpposite.mop (F.obj a).1) (MonoidalOpposite.mop c))
      (d := (MonoidalRightAction.actionLeft Cᴹᵒᵖ m).mapIso (((F.obj a).2.β c).symm.mop))
      (f := αᵣ m (MonoidalOpposite.mop c) (MonoidalOpposite.mop (F.obj a).1))
      (η.iso_right_action a m (MonoidalOpposite.mop c))
  have hr : ∀ (a : A) (m : M) (d : D), (ψ a (m ⊙ᵣ d)).hom =
      (BimoduleCategory.middle k (F.obj a).1 m d).inv ≫ (ψ a m).hom ⊵ᵣ d ≫
        (αᵣ m (G.obj a).1 d).inv ≫ m ⊴ᵣ ((G.obj a).2.β d).hom ≫
          (αᵣ m d (G.obj a).1).hom := fun a m d ↦
    inv_comp_five'
      (a := αₗ (MonoidalOpposite.mop (G.obj a).1) (MonoidalOpposite.mop d) m)
      (b := (MonoidalLeftAction.actionRight Dᴹᵒᵖ m).mapIso (((G.obj a).2.β d).symm.mop))
      (c := αₗ (MonoidalOpposite.mop d) (MonoidalOpposite.mop (G.obj a).1) m)
      (d := (MonoidalLeftAction.actionLeft M (MonoidalOpposite.mop d)).mapIso (η.iso a m))
      (f := BimoduleCategory.middle k (MonoidalOpposite.mop d) m
        (MonoidalOpposite.mop (F.obj a).1))
      (η.iso_left_action a (MonoidalOpposite.mop d) m)
  { iso := ψ
    naturality_left := fun f m ↦ flip_square (η.naturality_left f m)
    naturality_right := fun a _ _ g ↦ flip_square (η.naturality_right a g)
    iso_left_action := hl
    iso_right_action := hr
    iso_tensor := fun a b m ↦ by
      have hx := CenteredStructure.pairComparison_exchange
        (fun a _ _ g ↦ flip_square (η.naturality_right a g)) hl hr a b m
      have ht := η.iso_tensor a b m
      rw [comp_δ, comp_μ] at ht
      change (η.iso (a ⊗ b) m).hom =
        m ⊴ᵣ ((δ G a b).f ≫ (δ DrinfeldCenter.mopFunctorInv (G.obj a) (G.obj b)).f.unmop) ≫
          (αᵣ m (G.obj b).1 (G.obj a).1).hom ≫ (ψ b m).inv ⊵ᵣ (G.obj a).1 ≫
          (BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1).hom ≫
          (F.obj b).1 ⊴ₗ (ψ a m).inv ≫ (αₗ (F.obj b).1 (F.obj a).1 m).inv ≫
          ((μ DrinfeldCenter.mopFunctorInv (F.obj a) (F.obj b)).f.unmop ≫ (μ F a b).f) ⊵ₗ m at ht
      rw [DrinfeldCenter.δ_mopFunctorInv_f, DrinfeldCenter.μ_mopFunctorInv_f] at ht
      refine (inv_exchange' (u := (MonoidalLeftAction.actionRight C m).mapIso
          ((DrinfeldCenter.forget C).mapIso (Functor.Monoidal.μIso F a b)))
        (v := (MonoidalRightAction.actionLeft D m).mapIso
          ((DrinfeldCenter.forget D).mapIso (Functor.Monoidal.μIso G a b)))
        (bF := ((MonoidalLeftAction.actionRight C m).mapIso ((F.obj a).2.β (F.obj b).1)).symm)
        (bG := ((MonoidalRightAction.actionLeft D m).mapIso ((G.obj a).2.β (G.obj b).1)).symm)
        (q₁ := αₗ (F.obj b).1 (F.obj a).1 m)
        (q₂ := (MonoidalLeftAction.actionLeft M (F.obj b).1).mapIso (ψ a m))
        (q₃ := BimoduleCategory.middle k (F.obj b).1 m (G.obj a).1)
        (q₄ := (MonoidalRightAction.actionRight M (G.obj a).1).mapIso (ψ b m))
        (q₅ := αᵣ m (G.obj b).1 (G.obj a).1)
        (MonoidalRightAction.actionHomRight_comp _ _ _)
        (MonoidalLeftAction.comp_actionHomLeft _ _ _) ht (flip_square
            (e := (MonoidalLeftAction.actionRight C m).mapIso ((F.obj a).2.β (F.obj b).1))
          (e' := (MonoidalRightAction.actionLeft D m).mapIso ((G.obj a).2.β (G.obj b).1))
              hx.symm).symm).trans ?_
      exact (assoc_five _ _ _ _ _ _ _).symm }

end Canon
