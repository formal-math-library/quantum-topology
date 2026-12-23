import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.NerveReflection

/-!
# Cuts of a category

A cut of a category is a pair of cosieves, the two pieces, such that an object reflects into each
piece and into their intersection where it maps into it, every object outside both maps into the
intersection without its reflections falling into the other piece, and isomorphisms are
identities.

## Main definitions

* `Canon.IsReflectiveCut`, `Canon.IsReflectiveCut.IsUnit`, `Canon.IsReflectiveCut.refl`

## Main results

* `Canon.IsReflectiveCut.reflection_unique`, `Canon.IsReflectiveCut.exists_units`
-/

open CategoryTheory

namespace Canon

open NerveReflection (IsReflection)

variable {E : Type} [SmallCategory E]

/-- The common part of two pieces. -/
def cutMid (PL PR : E → Prop) (z : E) : Prop :=
  PL z ∧ PR z

/-- Two pieces cut a category. -/
structure IsReflectiveCut (PL PR : E → Prop) : Prop where
  mem_left {y z : E} : (y ⟶ z) → PL y → PL z
  mem_right {y z : E} : (y ⟶ z) → PR y → PR z
  exists_reflection_left {y z : E} : ¬PL y → PL z → (y ⟶ z) →
    ∃ (L : E) (η : y ⟶ L), IsReflection PL η
  exists_reflection_right {y z : E} : ¬PR y → PR z → (y ⟶ z) →
    ∃ (R : E) (η : y ⟶ R), IsReflection PR η
  exists_reflection_mid {y z : E} : ¬cutMid PL PR y → cutMid PL PR z → (y ⟶ z) →
    ∃ (M : E) (η : y ⟶ M), IsReflection (cutMid PL PR) η
  exists_hom_mid {y : E} : ¬PL y → ¬PR y → ∃ z, cutMid PL PR z ∧ Nonempty (y ⟶ z)
  left_notMem_right {y L : E} {η : y ⟶ L} : ¬PL y → ¬PR y → IsReflection PL η → ¬PR L
  right_notMem_left {y R : E} {η : y ⟶ R} : ¬PL y → ¬PR y → IsReflection PR η → ¬PL R
  eq_of_iso {y z : E} (e : y ≅ z) : ∃ h : y = z, e.hom = eqToHom h

namespace IsReflectiveCut

variable {PL PR : E → Prop}

/-- An arrow is a unit if it reflects an object outside a piece or their intersection into it. -/
def IsUnit (PL PR : E → Prop) (a : Arrow E) : Prop :=
  (¬PL a.left ∧ IsReflection PL a.hom) ∨ (¬PR a.left ∧ IsReflection PR a.hom) ∨
    (¬cutMid PL PR a.left ∧ IsReflection (cutMid PL PR) a.hom)

/-- A member of one of the three classes of a cut. -/
def IsPart (PL PR P : E → Prop) : Prop :=
  P = PL ∨ P = PR ∨ P = cutMid PL PR

theorem isUnit_of_isReflection {P : E → Prop} (hP : IsPart PL PR P) {y z : E} {η : y ⟶ z}
    (hy : ¬P y) (hη : IsReflection P η) : IsUnit PL PR (Arrow.mk η) := by
  rcases hP with rfl | rfl | rfl
  exacts [Or.inl ⟨hy, hη⟩, Or.inr (Or.inl ⟨hy, hη⟩), Or.inr (Or.inr ⟨hy, hη⟩)]

variable (h : IsReflectiveCut PL PR)
include h

theorem mem_of_hom {P : E → Prop} (hP : IsPart PL PR P) {y z : E} (f : y ⟶ z) (hy : P y) :
    P z := by
  rcases hP with rfl | rfl | rfl
  exacts [h.mem_left f hy, h.mem_right f hy, ⟨h.mem_left f hy.1, h.mem_right f hy.2⟩]

theorem exists_reflection {P : E → Prop} (hP : IsPart PL PR P) {y z : E} (hy : ¬P y) (hz : P z)
    (f : y ⟶ z) : ∃ (L : E) (η : y ⟶ L), IsReflection P η := by
  rcases hP with rfl | rfl | rfl
  exacts [h.exists_reflection_left hy hz f, h.exists_reflection_right hy hz f,
    h.exists_reflection_mid hy hz f]

/-- Reflections of an object are unique. -/
theorem reflection_unique {P : E → Prop} {y L L' : E} {η : y ⟶ L} {η' : y ⟶ L'}
    (hη : IsReflection P η) (hη' : IsReflection P η') : Arrow.mk η = Arrow.mk η' := by
  obtain ⟨f, hf⟩ := (hη.2 L' hη'.1).2 η'
  obtain ⟨g, hg⟩ := (hη'.2 L hη.1).2 η
  replace hf : η ≫ f = η' := hf
  replace hg : η' ≫ g = η := hg
  have e₁ : f ≫ g = 𝟙 L := (hη.2 L hη.1).1 (by
    show η ≫ f ≫ g = η ≫ 𝟙 L
    rw [← Category.assoc, hf, hg, Category.comp_id])
  have e₂ : g ≫ f = 𝟙 L' := (hη'.2 L' hη'.1).1 (by
    show η' ≫ g ≫ f = η' ≫ 𝟙 L'
    rw [← Category.assoc, hg, hf, Category.comp_id])
  obtain ⟨rfl, e⟩ := h.eq_of_iso ⟨f, g, e₁, e₂⟩
  obtain rfl : f = 𝟙 L := e
  rw [← hf, Category.comp_id]

omit h in
/-- An arrow factoring a reflection into the middle through one into a piece reflects. -/
theorem isReflection_mid_of_comp {P : E → Prop} (hP : ∀ z, cutMid PL PR z → P z) {y L M : E}
    {η : y ⟶ L} {g : L ⟶ M} (hη : IsReflection P η)
    (hM : IsReflection (cutMid PL PR) (η ≫ g)) : IsReflection (cutMid PL PR) g := by
  refine ⟨hM.1, fun z hz ↦ ⟨fun a b e ↦ (hM.2 z hz).1 ?_, fun t ↦ ?_⟩⟩
  · show (η ≫ g) ≫ a = (η ≫ g) ≫ b
    rw [Category.assoc, Category.assoc]
    exact congrArg (η ≫ ·) e
  · obtain ⟨a, ha⟩ := (hM.2 z hz).2 (η ≫ t)
    exact ⟨a, (hη.2 z (hP z hz)).1 (by simpa using ha)⟩

omit h in
/-- A reflection followed by one into a smaller class reflects into that class. -/
theorem isReflection_comp {P Q : E → Prop} (hQ : ∀ z, Q z → P z) {y L M : E}
    {η : y ⟶ L} {g : L ⟶ M} (hη : IsReflection P η) (hg : IsReflection Q g) :
    IsReflection Q (η ≫ g) := by
  refine ⟨hg.1, fun z hz ↦ ?_⟩
  have := (hη.2 z (hQ z hz)).comp (hg.2 z hz)
  convert this using 1
  exact funext fun a ↦ Category.assoc _ _ _

/-- An object outside both pieces has the units to them and to their intersection, which form a
commutative square. -/
theorem exists_units {y : E} (hl : ¬PL y) (hr : ¬PR y) :
    ∃ (L R M : E) (ηL : y ⟶ L) (ηR : y ⟶ R) (gL : L ⟶ M) (gR : R ⟶ M),
      IsReflection PL ηL ∧ IsReflection PR ηR ∧ IsReflection (cutMid PL PR) (ηL ≫ gL) ∧
        ηL ≫ gL = ηR ≫ gR := by
  obtain ⟨z, hz, ⟨f⟩⟩ := h.exists_hom_mid hl hr
  obtain ⟨L, ηL, hL⟩ := h.exists_reflection_left hl hz.1 f
  obtain ⟨R, ηR, hR⟩ := h.exists_reflection_right hr hz.2 f
  obtain ⟨M, ηM, hM⟩ := h.exists_reflection_mid (fun hy ↦ hl hy.1) hz f
  obtain ⟨gL, hgL⟩ := (hL.2 M hM.1.1).2 ηM
  obtain ⟨gR, hgR⟩ := (hR.2 M hM.1.2).2 ηM
  exact ⟨L, R, M, ηL, ηR, gL, gR, hL, hR, (show ηL ≫ gL = ηM from hgL).symm ▸ hM,
    (show ηL ≫ gL = ηM from hgL).trans (show ηR ≫ gR = ηM from hgR).symm⟩

omit h in
open Classical in
/-- The chosen reflection of an object into a class. -/
noncomputable def refl (P : E → Prop) (y : E) : Arrow E :=
  if hy : ∃ (L : E) (η : y ⟶ L), IsReflection P η then Arrow.mk hy.choose_spec.choose
  else Arrow.mk (𝟙 y)

omit h in
theorem exists_refl_eq {P : E → Prop} {y : E} (hy : ∃ (L : E) (η : y ⟶ L), IsReflection P η) :
    ∃ (L : E) (η : y ⟶ L), IsReflection P η ∧ refl P y = Arrow.mk η :=
  ⟨_, _, hy.choose_spec.choose_spec, dif_pos hy⟩

end IsReflectiveCut

end Canon
