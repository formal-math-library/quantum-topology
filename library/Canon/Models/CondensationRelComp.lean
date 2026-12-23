import Canon.Models.CondensationBimodule
import Mathlib.CategoryTheory.Idempotents.Basic

universe w v u

namespace KarCondensation

open CategoryTheory Bicategory Idempotents

/-- A splitting of an idempotent `p : X ⟶ X`: an object `Y` with `π : X ⟶ Y` and `ι : Y ⟶ X`
such that `ι ≫ π = 𝟙 Y` and `π ≫ ι = p`. -/
structure IdemSplitting {C : Type*} [Category C] {X : C} (p : X ⟶ X) where
  /-- The image of the idempotent. -/
  Y : C
  /-- The projection onto the image. -/
  π : X ⟶ Y
  /-- The inclusion of the image. -/
  ι : Y ⟶ X
  /-- `ι` is a section of `π`. -/
  ι_π : ι ≫ π = 𝟙 Y
  /-- `π ≫ ι` is the idempotent. -/
  π_ι : π ≫ ι = p

variable (B : Type u) [Bicategory.{w, v} B] in
/-- A choice of splitting for every idempotent 2-morphism of `𝓑`. -/
class HomSplitting where
  /-- The chosen splitting of an idempotent 2-morphism. -/
  split : ∀ {a b : B} {X : a ⟶ b} (p : X ⟶ X), p ≫ p = p → IdemSplitting p

variable {B : Type u} [Bicategory.{w, v} B]

/-- If every hom category of `𝓑` is idempotent complete, splittings of idempotent 2-morphisms
can be chosen. -/
noncomputable instance (priority := 100) homSplittingOfIsIdempotentComplete
    [∀ a b : B, IsIdempotentComplete (a ⟶ b)] : HomSplitting B where
  split {_ _ X} p hp :=
    let h := IsIdempotentComplete.idempotents_split X p hp
    { Y := h.choose
      π := h.choose_spec.choose_spec.choose
      ι := h.choose_spec.choose
      ι_π := h.choose_spec.choose_spec.choose_spec.1
      π_ι := h.choose_spec.choose_spec.choose_spec.2 }

namespace CondBimod

variable {P Q R : KarObj B}

/-- The left action of `M` commutes with `relIdem M N`. -/
theorem relIdem_actL (M : CondBimod P Q) (N : CondBimod Q R) :
    P.e ◁ relIdem M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X =
      (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ relIdem M N := by
  symm
  calc (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ relIdem M N
      = (α_ P.e M.X N.X).inv ≫ (M.actL ≫ M.coactR) ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫
          M.X ◁ N.actL := by
        unfold relIdem
        bicategory
    _ = (α_ P.e M.X N.X).inv ≫
          (P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv ≫ M.actL ▷ Q.e) ▷ N.X ≫
          (α_ M.X Q.e N.X).hom ≫ M.X ◁ N.actL := by
        rw [actL_coactR]
    _ = P.e ◁ (M.coactR ▷ N.X) ≫ P.e ◁ (α_ M.X Q.e N.X).hom ≫
          (α_ P.e M.X (Q.e ≫ N.X)).inv ≫ (M.actL ▷ (Q.e ≫ N.X) ≫ M.X ◁ N.actL) := by
        bicategory
    _ = P.e ◁ (M.coactR ▷ N.X) ≫ P.e ◁ (α_ M.X Q.e N.X).hom ≫
          (α_ P.e M.X (Q.e ≫ N.X)).inv ≫ ((P.e ≫ M.X) ◁ N.actL ≫ M.actL ▷ N.X) := by
        rw [whisker_exchange]
    _ = P.e ◁ relIdem M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X := by
        unfold relIdem
        bicategory

/-- The left coaction of `M` commutes with `relIdem M N`. -/
theorem relIdem_coactL (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom =
      M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫ P.e ◁ relIdem M N := by
  calc relIdem M N ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom
      = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ (M.X ◁ N.actL ≫ M.coactL ▷ N.X) ≫
          (α_ P.e M.X N.X).hom := by
        unfold relIdem
        bicategory
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫
          (M.coactL ▷ (Q.e ≫ N.X) ≫ (P.e ≫ M.X) ◁ N.actL) ≫ (α_ P.e M.X N.X).hom := by
        rw [whisker_exchange]
    _ = (M.coactR ≫ M.coactL ▷ Q.e) ▷ N.X ≫ (α_ (P.e ≫ M.X) Q.e N.X).hom ≫
          (P.e ≫ M.X) ◁ N.actL ≫ (α_ P.e M.X N.X).hom := by
        bicategory
    _ = (M.coactL ≫ P.e ◁ M.coactR ≫ (α_ P.e M.X Q.e).inv) ▷ N.X ≫
          (α_ (P.e ≫ M.X) Q.e N.X).hom ≫ (P.e ≫ M.X) ◁ N.actL ≫ (α_ P.e M.X N.X).hom := by
        rw [coactL_coactR]
    _ = M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫ P.e ◁ relIdem M N := by
        unfold relIdem
        bicategory

/-- The right action of `N` commutes with `relIdem M N`. -/
theorem relIdem_actR (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR =
      (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫ relIdem M N := by
  symm
  calc (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫ relIdem M N
      = (α_ M.X N.X R.e).hom ≫ (M.X ◁ N.actR ≫ M.coactR ▷ N.X) ≫ (α_ M.X Q.e N.X).hom ≫
          M.X ◁ N.actL := by
        unfold relIdem
        bicategory
    _ = (α_ M.X N.X R.e).hom ≫ (M.coactR ▷ (N.X ≫ R.e) ≫ (M.X ≫ Q.e) ◁ N.actR) ≫
          (α_ M.X Q.e N.X).hom ≫ M.X ◁ N.actL := by
        rw [whisker_exchange]
    _ = (α_ M.X N.X R.e).hom ≫ M.coactR ▷ (N.X ≫ R.e) ≫ (α_ M.X Q.e (N.X ≫ R.e)).hom ≫
          M.X ◁ (α_ Q.e N.X R.e).inv ≫
          M.X ◁ ((α_ Q.e N.X R.e).hom ≫ Q.e ◁ N.actR ≫ N.actL) := by
        bicategory
    _ = (α_ M.X N.X R.e).hom ≫ M.coactR ▷ (N.X ≫ R.e) ≫ (α_ M.X Q.e (N.X ≫ R.e)).hom ≫
          M.X ◁ (α_ Q.e N.X R.e).inv ≫ M.X ◁ (N.actL ▷ R.e ≫ N.actR) := by
        rw [N.actL_actR]
    _ = relIdem M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR := by
        unfold relIdem
        bicategory

/-- The right coaction of `N` commutes with `relIdem M N`. -/
theorem relIdem_coactR (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv =
      M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ relIdem M N ▷ R.e := by
  calc relIdem M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv
      = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ (N.actL ≫ N.coactR) ≫
          (α_ M.X N.X R.e).inv := by
        unfold relIdem
        bicategory
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫
          M.X ◁ (Q.e ◁ N.coactR ≫ (α_ Q.e N.X R.e).inv ≫ N.actL ▷ R.e) ≫
          (α_ M.X N.X R.e).inv := by
        rw [actL_coactR]
    _ = (M.coactR ▷ N.X ≫ (M.X ≫ Q.e) ◁ N.coactR) ≫ (α_ (M.X ≫ Q.e) N.X R.e).inv ≫
          (α_ M.X Q.e N.X).hom ▷ R.e ≫ (M.X ◁ N.actL) ▷ R.e := by
        bicategory
    _ = (M.X ◁ N.coactR ≫ M.coactR ▷ (N.X ≫ R.e)) ≫ (α_ (M.X ≫ Q.e) N.X R.e).inv ≫
          (α_ M.X Q.e N.X).hom ▷ R.e ≫ (M.X ◁ N.actL) ▷ R.e := by
        rw [← whisker_exchange]
    _ = M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ relIdem M N ▷ R.e := by
        unfold relIdem
        bicategory

/-- `relIdem M N` is natural in `N`: it commutes with `M.X ◁ g` for a 2-cell `g`. -/
theorem relIdem_whiskerLeft (M : CondBimod P Q) {N N' : CondBimod Q R} (g : N ⟶ N') :
    relIdem M N ≫ M.X ◁ g.hom = M.X ◁ g.hom ≫ relIdem M N' := by
  calc relIdem M N ≫ M.X ◁ g.hom
      = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ (N.actL ≫ g.hom) := by
        unfold relIdem
        bicategory
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ M.X ◁ (Q.e ◁ g.hom ≫ N'.actL) := by
        rw [g.actL]
    _ = (M.coactR ▷ N.X ≫ (M.X ≫ Q.e) ◁ g.hom) ≫ (α_ M.X Q.e N'.X).hom ≫
          M.X ◁ N'.actL := by
        bicategory
    _ = (M.X ◁ g.hom ≫ M.coactR ▷ N'.X) ≫ (α_ M.X Q.e N'.X).hom ≫ M.X ◁ N'.actL := by
        rw [← whisker_exchange]
    _ = M.X ◁ g.hom ≫ relIdem M N' := by
        unfold relIdem
        bicategory

/-- `relIdem M N` is natural in `M`: it commutes with `f ▷ N.X` for a 2-cell `f`. -/
theorem relIdem_whiskerRight {M M' : CondBimod P Q} (f : M ⟶ M') (N : CondBimod Q R) :
    f.hom ▷ N.X ≫ relIdem M' N = relIdem M N ≫ f.hom ▷ N.X := by
  calc f.hom ▷ N.X ≫ relIdem M' N
      = (f.hom ≫ M'.coactR) ▷ N.X ≫ (α_ M'.X Q.e N.X).hom ≫ M'.X ◁ N.actL := by
        unfold relIdem
        bicategory
    _ = (M.coactR ≫ f.hom ▷ Q.e) ▷ N.X ≫ (α_ M'.X Q.e N.X).hom ≫ M'.X ◁ N.actL := by
        rw [f.coactR]
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫
          (f.hom ▷ (Q.e ≫ N.X) ≫ M'.X ◁ N.actL) := by
        bicategory
    _ = M.coactR ▷ N.X ≫ (α_ M.X Q.e N.X).hom ≫ (M.X ◁ N.actL ≫ f.hom ▷ N.X) := by
        rw [← whisker_exchange]
    _ = relIdem M N ≫ f.hom ▷ N.X := by
        unfold relIdem
        bicategory

variable [HomSplitting B]

/-- The chosen splitting of `relIdem M N`. -/
noncomputable def compSplitting (M : CondBimod P Q) (N : CondBimod Q R) :
    IdemSplitting (relIdem M N) :=
  HomSplitting.split (relIdem M N) (relIdem_idem M N)

/-- The underlying 1-morphism of the composite `M ∘ N`: the image of `relIdem M N`. -/
noncomputable def compX (M : CondBimod P Q) (N : CondBimod Q R) : P.obj ⟶ R.obj :=
  (compSplitting M N).Y

/-- The projection `M.X ≫ N.X ⟶ compX M N`. -/
noncomputable def compπ (M : CondBimod P Q) (N : CondBimod Q R) : M.X ≫ N.X ⟶ compX M N :=
  (compSplitting M N).π

/-- The inclusion `compX M N ⟶ M.X ≫ N.X`. -/
noncomputable def compι (M : CondBimod P Q) (N : CondBimod Q R) : compX M N ⟶ M.X ≫ N.X :=
  (compSplitting M N).ι

/-- The inclusion into `M.X ≫ N.X` is a section of the projection. -/
@[reassoc]
theorem compι_compπ (M : CondBimod P Q) (N : CondBimod Q R) :
    compι M N ≫ compπ M N = 𝟙 (compX M N) :=
  (compSplitting M N).ι_π

/-- Projection then inclusion is `relIdem M N`. -/
theorem compπ_compι (M : CondBimod P Q) (N : CondBimod Q R) :
    compπ M N ≫ compι M N = relIdem M N :=
  (compSplitting M N).π_ι

/-- `relIdem M N` fixes the inclusion of the composite. -/
theorem compι_relIdem (M : CondBimod P Q) (N : CondBimod Q R) :
    compι M N ≫ relIdem M N = compι M N := by
  rw [← compπ_compι, compι_compπ_assoc]

/-- The projection onto the composite absorbs `relIdem M N`. -/
theorem relIdem_compπ (M : CondBimod P Q) (N : CondBimod Q R) :
    relIdem M N ≫ compπ M N = compπ M N := by
  rw [← compπ_compι, Category.assoc, compι_compπ, Category.comp_id]

section Comp

variable (M : CondBimod P Q) (N : CondBimod Q R)

/-- The left action of the composite, induced by the left action of `M`. -/
noncomputable def compActL : P.e ≫ compX M N ⟶ compX M N :=
  P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ compπ M N

/-- The left coaction of the composite, induced by the left coaction of `M`. -/
noncomputable def compCoactL : compX M N ⟶ P.e ≫ compX M N :=
  compι M N ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫ P.e ◁ compπ M N

/-- The right action of the composite, induced by the right action of `N`. -/
noncomputable def compActR : compX M N ≫ R.e ⟶ compX M N :=
  compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫ compπ M N

/-- The right coaction of the composite, induced by the right coaction of `N`. -/
noncomputable def compCoactR : compX M N ⟶ compX M N ≫ R.e :=
  compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ compπ M N ▷ R.e

/-- The left coaction of the composite is a section of its left action. -/
theorem compCoactL_compActL : compCoactL M N ≫ compActL M N = 𝟙 (compX M N) := by
  calc compCoactL M N ≫ compActL M N
      = compι M N ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫
          (P.e ◁ relIdem M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ≫ compπ M N := by
        rw [← compπ_compι]
        unfold compCoactL compActL
        bicategory
    _ = compι M N ≫ (M.coactL ≫ M.actL) ▷ N.X ≫ relIdem M N ≫ compπ M N := by
        rw [relIdem_actL]
        bicategory
    _ = 𝟙 (compX M N) := by
        rw [M.coactL_actL, id_whiskerRight, Category.id_comp, relIdem_compπ, compι_compπ]

/-- The right coaction of the composite is a section of its right action. -/
theorem compCoactR_compActR : compCoactR M N ≫ compActR M N = 𝟙 (compX M N) := by
  calc compCoactR M N ≫ compActR M N
      = compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫
          (relIdem M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR) ≫ compπ M N := by
        rw [← compπ_compι]
        unfold compCoactR compActR
        bicategory
    _ = compι M N ≫ M.X ◁ (N.coactR ≫ N.actR) ≫ relIdem M N ≫ compπ M N := by
        rw [relIdem_actR]
        bicategory
    _ = 𝟙 (compX M N) := by
        rw [N.coactR_actR, whiskerLeft_id, Category.id_comp, relIdem_compπ, compι_compπ]

/-- The left action of the composite is associative. -/
theorem compMul_actL : P.m.mul ▷ compX M N ≫ compActL M N =
    (α_ P.e P.e (compX M N)).hom ≫ P.e ◁ compActL M N ≫ compActL M N := by
  calc P.m.mul ▷ compX M N ≫ compActL M N
      = (P.m.mul ▷ compX M N ≫ P.e ◁ compι M N) ≫ (α_ P.e M.X N.X).inv ≫
          M.actL ▷ N.X ≫ compπ M N := by
        unfold compActL
        bicategory
    _ = ((P.e ≫ P.e) ◁ compι M N ≫ P.m.mul ▷ (M.X ≫ N.X)) ≫ (α_ P.e M.X N.X).inv ≫
          M.actL ▷ N.X ≫ compπ M N := by
        rw [whisker_exchange]
    _ = (P.e ≫ P.e) ◁ compι M N ≫ (α_ (P.e ≫ P.e) M.X N.X).inv ≫
          (P.m.mul ▷ M.X ≫ M.actL) ▷ N.X ≫ compπ M N := by
        bicategory
    _ = (P.e ≫ P.e) ◁ compι M N ≫ (α_ (P.e ≫ P.e) M.X N.X).inv ≫
          ((α_ P.e P.e M.X).hom ≫ P.e ◁ M.actL ≫ M.actL) ▷ N.X ≫ compπ M N := by
        rw [M.mul_actL]
    _ = (α_ P.e P.e (compX M N)).hom ≫
          P.e ◁ (P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ≫
          (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ relIdem M N ≫ compπ M N := by
        rw [relIdem_compπ]
        bicategory
    _ = (α_ P.e P.e (compX M N)).hom ≫
          P.e ◁ (P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ≫
          (P.e ◁ relIdem M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ≫ compπ M N := by
        rw [relIdem_actL]
        bicategory
    _ = (α_ P.e P.e (compX M N)).hom ≫ P.e ◁ compActL M N ≫ compActL M N := by
        rw [← compπ_compι]
        unfold compActL
        bicategory

/-- The right action of the composite is associative. -/
theorem compActR_mul : compX M N ◁ R.m.mul ≫ compActR M N =
    (α_ (compX M N) R.e R.e).inv ≫ compActR M N ▷ R.e ≫ compActR M N := by
  calc compX M N ◁ R.m.mul ≫ compActR M N
      = (compX M N ◁ R.m.mul ≫ compι M N ▷ R.e) ≫ (α_ M.X N.X R.e).hom ≫
          M.X ◁ N.actR ≫ compπ M N := by
        unfold compActR
        bicategory
    _ = (compι M N ▷ (R.e ≫ R.e) ≫ (M.X ≫ N.X) ◁ R.m.mul) ≫ (α_ M.X N.X R.e).hom ≫
          M.X ◁ N.actR ≫ compπ M N := by
        rw [whisker_exchange]
    _ = compι M N ▷ (R.e ≫ R.e) ≫ (α_ M.X N.X (R.e ≫ R.e)).hom ≫
          M.X ◁ (N.X ◁ R.m.mul ≫ N.actR) ≫ compπ M N := by
        bicategory
    _ = compι M N ▷ (R.e ≫ R.e) ≫ (α_ M.X N.X (R.e ≫ R.e)).hom ≫
          M.X ◁ ((α_ N.X R.e R.e).inv ≫ N.actR ▷ R.e ≫ N.actR) ≫ compπ M N := by
        rw [N.actR_mul]
    _ = (α_ (compX M N) R.e R.e).inv ≫
          (compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR) ▷ R.e ≫
          (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫ relIdem M N ≫ compπ M N := by
        rw [relIdem_compπ]
        bicategory
    _ = (α_ (compX M N) R.e R.e).inv ≫
          (compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR) ▷ R.e ≫
          (relIdem M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR) ≫ compπ M N := by
        rw [relIdem_actR]
        bicategory
    _ = (α_ (compX M N) R.e R.e).inv ≫ compActR M N ▷ R.e ≫ compActR M N := by
        rw [← compπ_compι]
        unfold compActR
        bicategory

/-- The left coaction of the composite is coassociative. -/
theorem compCoactL_comul : compCoactL M N ≫ P.e ◁ compCoactL M N =
    compCoactL M N ≫ P.m.comul ▷ compX M N ≫ (α_ P.e P.e (compX M N)).hom := by
  calc compCoactL M N ≫ P.e ◁ compCoactL M N
      = compι M N ≫ (M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫ P.e ◁ relIdem M N) ≫
          P.e ◁ (M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫ P.e ◁ compπ M N) := by
        rw [← compπ_compι]
        unfold compCoactL
        bicategory
    _ = (compι M N ≫ relIdem M N) ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫
          P.e ◁ (M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫ P.e ◁ compπ M N) := by
        rw [← relIdem_coactL]
        bicategory
    _ = compι M N ≫ (M.coactL ≫ P.e ◁ M.coactL) ▷ N.X ≫ (α_ P.e (P.e ≫ M.X) N.X).hom ≫
          P.e ◁ (α_ P.e M.X N.X).hom ≫ P.e ◁ P.e ◁ compπ M N := by
        rw [compι_relIdem]
        bicategory
    _ = compι M N ≫ (M.coactL ≫ P.m.comul ▷ M.X ≫ (α_ P.e P.e M.X).hom) ▷ N.X ≫
          (α_ P.e (P.e ≫ M.X) N.X).hom ≫
          P.e ◁ (α_ P.e M.X N.X).hom ≫ P.e ◁ P.e ◁ compπ M N := by
        rw [M.coactL_comul]
    _ = compι M N ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫
          (P.m.comul ▷ (M.X ≫ N.X) ≫ (P.e ≫ P.e) ◁ compπ M N) ≫
          (α_ P.e P.e (compX M N)).hom := by
        bicategory
    _ = compι M N ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫
          (P.e ◁ compπ M N ≫ P.m.comul ▷ compX M N) ≫ (α_ P.e P.e (compX M N)).hom := by
        rw [← whisker_exchange]
    _ = compCoactL M N ≫ P.m.comul ▷ compX M N ≫ (α_ P.e P.e (compX M N)).hom := by
        unfold compCoactL
        bicategory

/-- The right coaction of the composite is coassociative. -/
theorem compCoactR_comul : compCoactR M N ≫ compCoactR M N ▷ R.e =
    compCoactR M N ≫ compX M N ◁ R.m.comul ≫ (α_ (compX M N) R.e R.e).inv := by
  calc compCoactR M N ≫ compCoactR M N ▷ R.e
      = compι M N ≫ (M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ relIdem M N ▷ R.e) ≫
          (M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ compπ M N ▷ R.e) ▷ R.e := by
        rw [← compπ_compι]
        unfold compCoactR
        bicategory
    _ = (compι M N ≫ relIdem M N) ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫
          (M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ compπ M N ▷ R.e) ▷ R.e := by
        rw [← relIdem_coactR]
        bicategory
    _ = compι M N ≫ M.X ◁ (N.coactR ≫ N.coactR ▷ R.e) ≫
          (α_ M.X (N.X ≫ R.e) R.e).inv ≫ (α_ M.X N.X R.e).inv ▷ R.e ≫
          compπ M N ▷ R.e ▷ R.e := by
        rw [compι_relIdem]
        bicategory
    _ = compι M N ≫ M.X ◁ (N.coactR ≫ N.X ◁ R.m.comul ≫ (α_ N.X R.e R.e).inv) ≫
          (α_ M.X (N.X ≫ R.e) R.e).inv ≫ (α_ M.X N.X R.e).inv ▷ R.e ≫
          compπ M N ▷ R.e ▷ R.e := by
        rw [N.coactR_comul]
    _ = compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫
          ((M.X ≫ N.X) ◁ R.m.comul ≫ compπ M N ▷ (R.e ≫ R.e)) ≫
          (α_ (compX M N) R.e R.e).inv := by
        bicategory
    _ = compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫
          (compπ M N ▷ R.e ≫ compX M N ◁ R.m.comul) ≫ (α_ (compX M N) R.e R.e).inv := by
        rw [whisker_exchange]
    _ = compCoactR M N ≫ compX M N ◁ R.m.comul ≫ (α_ (compX M N) R.e R.e).inv := by
        unfold compCoactR
        bicategory

/-- The left coaction of the composite is a map of left modules. -/
theorem compActL_coactL : compActL M N ≫ compCoactL M N =
    P.e ◁ compCoactL M N ≫ (α_ P.e P.e (compX M N)).inv ≫ P.m.mul ▷ compX M N := by
  calc compActL M N ≫ compCoactL M N
      = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫
          (relIdem M N ≫ M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom) ≫ P.e ◁ compπ M N := by
        rw [← compπ_compι]
        unfold compActL compCoactL
        bicategory
    _ = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫
          (M.coactL ▷ N.X ≫ (α_ P.e M.X N.X).hom ≫ P.e ◁ relIdem M N) ≫
          P.e ◁ compπ M N := by
        rw [relIdem_coactL]
    _ = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ (M.actL ≫ M.coactL) ▷ N.X ≫
          (α_ P.e M.X N.X).hom ≫ P.e ◁ compπ M N := by
        simp only [Category.assoc, ← whiskerLeft_comp, relIdem_compπ]
        bicategory
    _ = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫
          (P.e ◁ M.coactL ≫ (α_ P.e P.e M.X).inv ≫ P.m.mul ▷ M.X) ▷ N.X ≫
          (α_ P.e M.X N.X).hom ≫ P.e ◁ compπ M N := by
        rw [M.actL_coactL]
    _ = P.e ◁ compι M N ≫ P.e ◁ (M.coactL ▷ N.X) ≫ P.e ◁ (α_ P.e M.X N.X).hom ≫
          (α_ P.e P.e (M.X ≫ N.X)).inv ≫
          (P.m.mul ▷ (M.X ≫ N.X) ≫ P.e ◁ compπ M N) := by
        bicategory
    _ = P.e ◁ compι M N ≫ P.e ◁ (M.coactL ▷ N.X) ≫ P.e ◁ (α_ P.e M.X N.X).hom ≫
          (α_ P.e P.e (M.X ≫ N.X)).inv ≫
          ((P.e ≫ P.e) ◁ compπ M N ≫ P.m.mul ▷ compX M N) := by
        rw [whisker_exchange]
    _ = P.e ◁ compCoactL M N ≫ (α_ P.e P.e (compX M N)).inv ≫ P.m.mul ▷ compX M N := by
        unfold compCoactL
        bicategory

/-- The right coaction of the composite is a map of right modules. -/
theorem compActR_coactR : compActR M N ≫ compCoactR M N =
    compCoactR M N ▷ R.e ≫ (α_ (compX M N) R.e R.e).hom ≫ compX M N ◁ R.m.mul := by
  calc compActR M N ≫ compCoactR M N
      = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫
          (relIdem M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ≫ compπ M N ▷ R.e := by
        rw [← compπ_compι]
        unfold compActR compCoactR
        bicategory
    _ = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫
          (M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv ≫ relIdem M N ▷ R.e) ≫
          compπ M N ▷ R.e := by
        rw [relIdem_coactR]
    _ = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ (N.actR ≫ N.coactR) ≫
          (α_ M.X N.X R.e).inv ≫ compπ M N ▷ R.e := by
        simp only [Category.assoc, ← comp_whiskerRight, relIdem_compπ]
        bicategory
    _ = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫
          M.X ◁ (N.coactR ▷ R.e ≫ (α_ N.X R.e R.e).hom ≫ N.X ◁ R.m.mul) ≫
          (α_ M.X N.X R.e).inv ≫ compπ M N ▷ R.e := by
        rw [N.actR_coactR]
    _ = (compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ R.e ≫
          (α_ (M.X ≫ N.X) R.e R.e).hom ≫
          ((M.X ≫ N.X) ◁ R.m.mul ≫ compπ M N ▷ R.e) := by
        bicategory
    _ = (compι M N ≫ M.X ◁ N.coactR ≫ (α_ M.X N.X R.e).inv) ▷ R.e ≫
          (α_ (M.X ≫ N.X) R.e R.e).hom ≫
          (compπ M N ▷ (R.e ≫ R.e) ≫ compX M N ◁ R.m.mul) := by
        rw [whisker_exchange]
    _ = compCoactR M N ▷ R.e ≫ (α_ (compX M N) R.e R.e).hom ≫ compX M N ◁ R.m.mul := by
        unfold compCoactR
        bicategory

/-- The two actions of the composite commute. -/
theorem compActL_actR : (α_ P.e (compX M N) R.e).hom ≫ P.e ◁ compActR M N ≫
    compActL M N = compActL M N ▷ R.e ≫ compActR M N := by
  calc (α_ P.e (compX M N) R.e).hom ≫ P.e ◁ compActR M N ≫ compActL M N
      = (α_ P.e (compX M N) R.e).hom ≫
          P.e ◁ (compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR) ≫
          (P.e ◁ relIdem M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ≫ compπ M N := by
        rw [← compπ_compι]
        unfold compActR compActL
        bicategory
    _ = (α_ P.e (compX M N) R.e).hom ≫
          P.e ◁ (compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR) ≫
          ((α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫ relIdem M N) ≫ compπ M N := by
        rw [relIdem_actL]
    _ = (P.e ◁ compι M N) ▷ R.e ≫ (α_ P.e (M.X ≫ N.X) R.e).hom ≫
          P.e ◁ (α_ M.X N.X R.e).hom ≫ (α_ P.e M.X (N.X ≫ R.e)).inv ≫
          ((P.e ≫ M.X) ◁ N.actR ≫ M.actL ▷ N.X) ≫ compπ M N := by
        simp only [Category.assoc, relIdem_compπ]
        bicategory
    _ = (P.e ◁ compι M N) ▷ R.e ≫ (α_ P.e (M.X ≫ N.X) R.e).hom ≫
          P.e ◁ (α_ M.X N.X R.e).hom ≫ (α_ P.e M.X (N.X ≫ R.e)).inv ≫
          (M.actL ▷ (N.X ≫ R.e) ≫ M.X ◁ N.actR) ≫ compπ M N := by
        rw [whisker_exchange]
    _ = (P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ▷ R.e ≫
          (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫ relIdem M N ≫ compπ M N := by
        rw [relIdem_compπ]
        bicategory
    _ = (P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X) ▷ R.e ≫
          (relIdem M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR) ≫ compπ M N := by
        rw [relIdem_actR]
        bicategory
    _ = compActL M N ▷ R.e ≫ compActR M N := by
        rw [← compπ_compι]
        unfold compActL compActR
        bicategory

/-- The composite `M ∘ N : P → R` of condensation bimodules: the chosen image of
`relIdem M N`, with the left structure induced from `M` and the right structure from `N`. -/
noncomputable def comp : CondBimod P R where
  X := compX M N
  actL := compActL M N
  coactL := compCoactL M N
  actR := compActR M N
  coactR := compCoactR M N
  coactL_actL := compCoactL_compActL M N
  coactR_actR := compCoactR_compActR M N
  mul_actL := compMul_actL M N
  actR_mul := compActR_mul M N
  coactL_comul := compCoactL_comul M N
  coactR_comul := compCoactR_comul M N
  actL_coactL := compActL_coactL M N
  actR_coactR := compActR_coactR M N
  actL_actR := compActL_actR M N

end Comp

/-- The left whiskering `M ◁ g : M ∘ N ⟶ M ∘ N'` of a 2-cell `g : N ⟶ N'`:
`ι ≫ M.X ◁ g ≫ π`. -/
noncomputable def compWhiskerLeft (M : CondBimod P Q) {N N' : CondBimod Q R} (g : N ⟶ N') :
    comp M N ⟶ comp M N' where
  hom := compι M N ≫ M.X ◁ g.hom ≫ compπ M N'
  actL := by
    change compActL M N ≫ _ = _ ≫ compActL M N'
    calc compActL M N ≫ compι M N ≫ M.X ◁ g.hom ≫ compπ M N'
        = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫
            (relIdem M N ≫ M.X ◁ g.hom) ≫ compπ M N' := by
          rw [← compπ_compι]
          unfold compActL
          bicategory
      _ = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ (M.actL ▷ N.X ≫ M.X ◁ g.hom) ≫
            compπ M N' := by
          rw [relIdem_whiskerLeft]
          simp only [Category.assoc, relIdem_compπ]
      _ = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫
            ((P.e ≫ M.X) ◁ g.hom ≫ M.actL ▷ N'.X) ≫ compπ M N' := by
          rw [whisker_exchange]
      _ = P.e ◁ (compι M N ≫ M.X ◁ g.hom) ≫ (α_ P.e M.X N'.X).inv ≫ M.actL ▷ N'.X ≫
            relIdem M N' ≫ compπ M N' := by
          rw [relIdem_compπ]
          bicategory
      _ = P.e ◁ (compι M N ≫ M.X ◁ g.hom) ≫
            (P.e ◁ relIdem M N' ≫ (α_ P.e M.X N'.X).inv ≫ M.actL ▷ N'.X) ≫ compπ M N' := by
          rw [relIdem_actL]
          bicategory
      _ = P.e ◁ (compι M N ≫ M.X ◁ g.hom ≫ compπ M N') ≫ compActL M N' := by
          rw [← compπ_compι]
          unfold compActL
          bicategory
  actR := by
    change compActR M N ≫ _ = _ ≫ compActR M N'
    calc compActR M N ≫ compι M N ≫ M.X ◁ g.hom ≫ compπ M N'
        = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫
            (relIdem M N ≫ M.X ◁ g.hom) ≫ compπ M N' := by
          rw [← compπ_compι]
          unfold compActR
          bicategory
      _ = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ (N.actR ≫ g.hom) ≫
            compπ M N' := by
          rw [relIdem_whiskerLeft]
          simp only [Category.assoc, relIdem_compπ]
          bicategory
      _ = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ (g.hom ▷ R.e ≫ N'.actR) ≫
            compπ M N' := by
          rw [g.actR]
      _ = (compι M N ≫ M.X ◁ g.hom) ▷ R.e ≫ (α_ M.X N'.X R.e).hom ≫ M.X ◁ N'.actR ≫
            relIdem M N' ≫ compπ M N' := by
          rw [relIdem_compπ]
          bicategory
      _ = (compι M N ≫ M.X ◁ g.hom) ▷ R.e ≫
            (relIdem M N' ▷ R.e ≫ (α_ M.X N'.X R.e).hom ≫ M.X ◁ N'.actR) ≫ compπ M N' := by
          rw [relIdem_actR]
          bicategory
      _ = (compι M N ≫ M.X ◁ g.hom ≫ compπ M N') ▷ R.e ≫ compActR M N' := by
          rw [← compπ_compι]
          unfold compActR
          bicategory

/-- The right whiskering `f ▷ N : M ∘ N ⟶ M' ∘ N` of a 2-cell `f : M ⟶ M'`:
`ι ≫ f ▷ N.X ≫ π`. -/
noncomputable def compWhiskerRight {M M' : CondBimod P Q} (f : M ⟶ M') (N : CondBimod Q R) :
    comp M N ⟶ comp M' N where
  hom := compι M N ≫ f.hom ▷ N.X ≫ compπ M' N
  actL := by
    change compActL M N ≫ _ = _ ≫ compActL M' N
    calc compActL M N ≫ compι M N ≫ f.hom ▷ N.X ≫ compπ M' N
        = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ M.actL ▷ N.X ≫
            (relIdem M N ≫ f.hom ▷ N.X) ≫ compπ M' N := by
          rw [← compπ_compι]
          unfold compActL
          bicategory
      _ = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ (M.actL ≫ f.hom) ▷ N.X ≫
            compπ M' N := by
          rw [← relIdem_whiskerRight]
          simp only [Category.assoc, relIdem_compπ]
          bicategory
      _ = P.e ◁ compι M N ≫ (α_ P.e M.X N.X).inv ≫ (P.e ◁ f.hom ≫ M'.actL) ▷ N.X ≫
            compπ M' N := by
          rw [f.actL]
      _ = P.e ◁ (compι M N ≫ f.hom ▷ N.X) ≫ (α_ P.e M'.X N.X).inv ≫ M'.actL ▷ N.X ≫
            relIdem M' N ≫ compπ M' N := by
          rw [relIdem_compπ]
          bicategory
      _ = P.e ◁ (compι M N ≫ f.hom ▷ N.X) ≫
            (P.e ◁ relIdem M' N ≫ (α_ P.e M'.X N.X).inv ≫ M'.actL ▷ N.X) ≫ compπ M' N := by
          rw [relIdem_actL]
          bicategory
      _ = P.e ◁ (compι M N ≫ f.hom ▷ N.X ≫ compπ M' N) ≫ compActL M' N := by
          rw [← compπ_compι]
          unfold compActL
          bicategory
  actR := by
    change compActR M N ≫ _ = _ ≫ compActR M' N
    calc compActR M N ≫ compι M N ≫ f.hom ▷ N.X ≫ compπ M' N
        = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ M.X ◁ N.actR ≫
            (relIdem M N ≫ f.hom ▷ N.X) ≫ compπ M' N := by
          rw [← compπ_compι]
          unfold compActR
          bicategory
      _ = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫ (M.X ◁ N.actR ≫ f.hom ▷ N.X) ≫
            compπ M' N := by
          rw [← relIdem_whiskerRight]
          simp only [Category.assoc, relIdem_compπ]
      _ = compι M N ▷ R.e ≫ (α_ M.X N.X R.e).hom ≫
            (f.hom ▷ (N.X ≫ R.e) ≫ M'.X ◁ N.actR) ≫ compπ M' N := by
          rw [whisker_exchange]
      _ = (compι M N ≫ f.hom ▷ N.X) ▷ R.e ≫ (α_ M'.X N.X R.e).hom ≫ M'.X ◁ N.actR ≫
            relIdem M' N ≫ compπ M' N := by
          rw [relIdem_compπ]
          bicategory
      _ = (compι M N ≫ f.hom ▷ N.X) ▷ R.e ≫
            (relIdem M' N ▷ R.e ≫ (α_ M'.X N.X R.e).hom ≫ M'.X ◁ N.actR) ≫ compπ M' N := by
          rw [relIdem_actR]
          bicategory
      _ = (compι M N ≫ f.hom ▷ N.X ≫ compπ M' N) ▷ R.e ≫ compActR M' N := by
          rw [← compπ_compι]
          unfold compActR
          bicategory

end CondBimod

end KarCondensation
