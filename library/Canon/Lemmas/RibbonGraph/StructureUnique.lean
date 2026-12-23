/-
The conditions on the monoidal structure, the braiding, the duals and the twist of coloured ribbon
diagrams over the square determine them (Cooke, Excision of skein categories and factorisation
homology, Remark 1.7).
-/
import Canon.RibbonGraph.Monoidal
import Canon.Lemmas.RibbonGraph.StructureDiagrams
import Canon.Lemmas.RibbonGraph.TubeAlgebra

/-!
# Uniqueness of the ribbon structure of ribbon diagrams over the square

A monoidal structure on the category of coloured ribbon diagrams that is induced by juxtaposition
(`RibbonGraphB.RibbonCat.IsCrossingTwist.IsJuxtaposition`) is unique, and so is a structure of
crossings and twists (`RibbonGraphB.RibbonCat.IsCrossingTwist`): the tensor product of objects
and the unit object are prescribed, the tensor product of morphisms is bilinear and prescribed on
the morphisms of diagrams, which span all morphisms, and every structure morphism is the
morphism of a diagram with a prescribed figure.

## Main results

* `CategoryTheory.MonoidalCategory.ext_of_arrow_eq`: two monoidal structures with the same tensor
  product of objects, the same unit and, as arrows, the same tensor products of morphisms,
  associators and unitors are equal.
* `RibbonGraphB.RibbonCat.isJuxtaposition_eq`: two monoidal structures of juxtaposition are equal.
* `RibbonGraphB.RibbonCat.isCrossingTwist_eq`: two structures of crossings and twists are equal.
-/

open CategoryTheory MonoidalCategory Set

universe w v u

namespace CategoryTheory

/-- Two monoidal structures on a category are equal when they have the same tensor product of
objects and the same unit object and, as arrows, the same tensor products of morphisms, the same
associators and the same unitors. -/
theorem MonoidalCategory.ext_of_arrow_eq {D : Type u} [Category.{v} D]
    (M M' : MonoidalCategory D) (hobj : ∀ A B : D, M.tensorObj A B = M'.tensorObj A B)
    (hunit : M.tensorUnit = M'.tensorUnit)
    (hhom : ∀ {A B A' B' : D} (f : A ⟶ B) (g : A' ⟶ B'),
      Arrow.mk (M.tensorHom f g) = Arrow.mk (M'.tensorHom f g))
    (hassoc : ∀ A B E : D,
      Arrow.mk (M.associator A B E).hom = Arrow.mk (M'.associator A B E).hom)
    (hl : ∀ A : D, Arrow.mk (M.leftUnitor A).hom = Arrow.mk (M'.leftUnitor A).hom)
    (hr : ∀ A : D, Arrow.mk (M.rightUnitor A).hom = Arrow.mk (M'.rightUnitor A).hom) :
    M = M' := by
  have wl : ∀ (X : D) {Y₁ Y₂ : D} (f : Y₁ ⟶ Y₂),
      Arrow.mk (M.whiskerLeft X f) = Arrow.mk (M'.whiskerLeft X f) := by
    intro X Y₁ Y₂ f
    rw [← @id_tensorHom _ _ M, ← @id_tensorHom _ _ M']
    exact hhom _ _
  have wr : ∀ {X₁ X₂ : D} (f : X₁ ⟶ X₂) (Y : D),
      Arrow.mk (M.whiskerRight f Y) = Arrow.mk (M'.whiskerRight f Y) := by
    intro X₁ X₂ f Y
    rw [← @tensorHom_id _ _ M, ← @tensorHom_id _ _ M']
    exact hhom _ _
  have key : M.toMonoidalCategoryStruct = M'.toMonoidalCategoryStruct := by
    generalize M.toMonoidalCategoryStruct = S at *
    generalize M'.toMonoidalCategoryStruct = S' at *
    obtain ⟨tO, wL, wR, tH, tU, as, lU, rU⟩ := S
    obtain ⟨tO', wL', wR', tH', tU', as', lU', rU'⟩ := S'
    dsimp only at hobj hunit hhom hassoc hl hr wl wr
    obtain rfl : tO = tO' := funext fun A => funext fun B => hobj A B
    obtain rfl : tU = tU' := hunit
    obtain rfl : @wL = @wL' := by
      funext X Y₁ Y₂ f
      exact Arrow.mk_injective _ _ (wl X f)
    obtain rfl : @wR = @wR' := by
      funext X₁ X₂ f Y
      exact Arrow.mk_injective _ _ (wr f Y)
    obtain rfl : @tH = @tH' := by
      funext A B A' B' f g
      exact Arrow.mk_injective _ _ (hhom f g)
    obtain rfl : as = as' := by
      funext A B E
      exact Iso.ext (Arrow.mk_injective _ _ (hassoc A B E))
    obtain rfl : lU = lU' := by
      funext A
      exact Iso.ext (Arrow.mk_injective _ _ (hl A))
    obtain rfl : rU = rU' := by
      funext A
      exact Iso.ext (Arrow.mk_injective _ _ (hr A))
    rfl
  cases M
  cases M'
  dsimp only at key
  subst key
  rfl

variable {D : Type u} [Category.{v} D] [Preadditive D]

/-- Sums of morphisms that are equal as arrows are equal as arrows. -/
theorem Arrow.mk_add_congr {X Y X' Y' : D} {a b : X ⟶ Y} {a' b' : X' ⟶ Y'}
    (ha : Arrow.mk a = Arrow.mk a') (hb : Arrow.mk b = Arrow.mk b') :
    Arrow.mk (a + b) = Arrow.mk (a' + b') := by
  obtain rfl : X = X' := congrArg (fun z : Arrow D => z.left) ha
  obtain rfl : Y = Y' := congrArg (fun z : Arrow D => z.right) ha
  rw [Arrow.mk_injective _ _ ha, Arrow.mk_injective _ _ hb]

/-- Multiples of morphisms that are equal as arrows are equal as arrows. -/
theorem Arrow.mk_smul_congr {k : Type w} [Semiring k] [Linear k D] (r : k) {X Y X' Y' : D}
    {a : X ⟶ Y} {a' : X' ⟶ Y'} (ha : Arrow.mk a = Arrow.mk a') :
    Arrow.mk (r • a) = Arrow.mk (r • a') := by
  obtain rfl : X = X' := congrArg (fun z : Arrow D => z.left) ha
  obtain rfl : Y = Y' := congrArg (fun z : Arrow D => z.right) ha
  rw [Arrow.mk_injective _ _ ha]

/-- The zero morphisms between equal objects are equal as arrows. -/
theorem Arrow.mk_zero_congr {X Y X' Y' : D} (hX : X = X') (hY : Y = Y') :
    Arrow.mk (0 : X ⟶ Y) = Arrow.mk (0 : X' ⟶ Y') := by
  subst hX
  subst hY
  rfl

end CategoryTheory

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
variable {k : Type w} [CommRing k]

namespace RibbonCat

/-- Two diagrams with the same figure give the same morphism of the category of diagrams. -/
theorem hom_eq_hom_of_figure_eq {A B : Boundary C} {E E' : Diagram A B}
    (h : E'.figure = E.figure) : E.hom k = E'.hom k :=
  Diagram.toHom_eq_of_figure_eq k h

variable {M M' : MonoidalCategory (RibbonCat k C)}

/-- Two monoidal structures of juxtaposition have, as arrows, the same tensor products of the
morphisms of diagrams. -/
theorem tensorHom_hom_arrow_eq_of_isJuxtaposition
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    (h' : RibbonCat.IsCrossingTwist.IsJuxtaposition M') {A B A' B' : Boundary C}
    (F : Diagram A B) (G : Diagram A' B') :
    Arrow.mk (M.tensorHom (F.hom k) (G.hom k)) = Arrow.mk (M'.tensorHom (F.hom k) (G.hom k)) := by
  obtain ⟨H, hH, e⟩ := h.2.2.2.2.2.2.1 F G
  obtain ⟨H', hH', e'⟩ := h'.2.2.2.2.2.2.1 F G
  exact e.trans ((congrArg Arrow.mk (hom_eq_hom_of_figure_eq (k := k) (hH'.trans hH.symm))).trans
    e'.symm)

/-- Two monoidal structures of juxtaposition have, as arrows, the same tensor products of all
morphisms: both are bilinear, and they agree on the morphisms of diagrams. -/
theorem tensorHom_arrow_eq_of_isJuxtaposition
    (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    (h' : RibbonCat.IsCrossingTwist.IsJuxtaposition M') {A B A' B' : RibbonCat k C}
    (f : A ⟶ B) (g : A' ⟶ B') :
    Arrow.mk (M.tensorHom f g) = Arrow.mk (M'.tensorHom f g) := by
  have hobj : ∀ X Y : RibbonCat k C, M.tensorObj X Y = M'.tensorObj X Y :=
    fun X Y => (h.1 X Y).trans (h'.1 X Y).symm
  have key : ∀ (F : Diagram A B) (g : A' ⟶ B'),
      Arrow.mk (M.tensorHom (F.hom k) g) = Arrow.mk (M'.tensorHom (F.hom k) g) := by
    intro F g
    refine RibbonCat.hom_induction k (motive := fun g : A' ⟶ B' =>
      Arrow.mk (M.tensorHom (F.hom k) g) = Arrow.mk (M'.tensorHom (F.hom k) g)) g ?_ ?_ ?_
    · have e := h.2.2.2.2.2.1 (0 : k) (F.hom k) (0 : A' ⟶ B')
      have e' := h'.2.2.2.2.2.1 (0 : k) (F.hom k) (0 : A' ⟶ B')
      rw [zero_smul, zero_smul] at e e'
      exact (congrArg Arrow.mk e).trans ((Arrow.mk_zero_congr (hobj _ _) (hobj _ _)).trans
        (congrArg Arrow.mk e').symm)
    · intro g g' hg hg'
      exact (congrArg Arrow.mk (h.2.2.2.1 (F.hom k) g g')).trans
        ((Arrow.mk_add_congr hg hg').trans (congrArg Arrow.mk (h'.2.2.2.1 (F.hom k) g g')).symm)
    · intro s G
      exact (congrArg Arrow.mk (h.2.2.2.2.2.1 s (F.hom k) (G.hom k))).trans
        ((Arrow.mk_smul_congr s (tensorHom_hom_arrow_eq_of_isJuxtaposition h h' F G)).trans
          (congrArg Arrow.mk (h'.2.2.2.2.2.1 s (F.hom k) (G.hom k))).symm)
  refine RibbonCat.hom_induction k (motive := fun f : A ⟶ B =>
    Arrow.mk (M.tensorHom f g) = Arrow.mk (M'.tensorHom f g)) f ?_ ?_ ?_
  · have e := h.2.2.2.2.1 (0 : k) (0 : A ⟶ B) g
    have e' := h'.2.2.2.2.1 (0 : k) (0 : A ⟶ B) g
    rw [zero_smul, zero_smul] at e e'
    exact (congrArg Arrow.mk e).trans ((Arrow.mk_zero_congr (hobj _ _) (hobj _ _)).trans
      (congrArg Arrow.mk e').symm)
  · intro f f' hf hf'
    exact (congrArg Arrow.mk (h.2.2.1 f f' g)).trans ((Arrow.mk_add_congr hf hf').trans
      (congrArg Arrow.mk (h'.2.2.1 f f' g)).symm)
  · intro r F
    exact (congrArg Arrow.mk (h.2.2.2.2.1 r (F.hom k) g)).trans
      ((Arrow.mk_smul_congr r (key F g)).trans
        (congrArg Arrow.mk (h'.2.2.2.2.1 r (F.hom k) g)).symm)

/-- **Uniqueness of the monoidal structure of juxtaposition.** Two monoidal structures on the
category of coloured ribbon diagrams that are induced by juxtaposition are equal. -/
theorem isJuxtaposition_eq (h : RibbonCat.IsCrossingTwist.IsJuxtaposition M)
    (h' : RibbonCat.IsCrossingTwist.IsJuxtaposition M') : M = M' := by
  refine MonoidalCategory.ext_of_arrow_eq M M' (fun A B => (h.1 A B).trans (h'.1 A B).symm)
    (h.2.1.trans h'.2.1.symm) (fun f g => tensorHom_arrow_eq_of_isJuxtaposition h h' f g)
    (fun A B D => ?_) (fun A => ?_) (fun A => ?_)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.1 A B D
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.1 A B D
    exact e.trans ((congrArg Arrow.mk (hom_eq_hom_of_figure_eq (k := k) (hE'.trans hE.symm))).trans
      e'.symm)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.1 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.1 A
    exact e.trans ((congrArg Arrow.mk (hom_eq_hom_of_figure_eq (k := k) (hE'.trans hE.symm))).trans
      e'.symm)
  · obtain ⟨E, hE, e⟩ := h.2.2.2.2.2.2.2.2.2 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.2.2.2.2.2 A
    exact e.trans ((congrArg Arrow.mk (hom_eq_hom_of_figure_eq (k := k) (hE'.trans hE.symm))).trans
      e'.symm)

/-- **Uniqueness of the structure of crossings and twists.** Two structures of crossings and
twists on the category of coloured ribbon diagrams have the same monoidal structure and, over
it, the same braiding, the same duals with their units and counits, and the same twist. -/
theorem isCrossingTwist_eq {Br : @BraidedCategory (RibbonCat k C) _ M}
    {Br' : @BraidedCategory (RibbonCat k C) _ M'}
    {Rg : @RightRigidCategory (RibbonCat k C) _ M}
    {Rg' : @RightRigidCategory (RibbonCat k C) _ M'}
    {ϑ ϑ' : 𝟭 (RibbonCat k C) ≅ 𝟭 (RibbonCat k C)} (h : RibbonCat.IsCrossingTwist M Br Rg ϑ)
    (h' : RibbonCat.IsCrossingTwist M' Br' Rg' ϑ') :
    M = M' ∧ HEq Br Br' ∧ HEq Rg Rg' ∧ ϑ = ϑ' := by
  obtain rfl := isJuxtaposition_eq h.1 h'.1
  refine ⟨rfl, heq_of_eq ?_, heq_of_eq ?_, ?_⟩
  · have hb : Br.braiding = Br'.braiding := by
      funext A B
      obtain ⟨E, hE, e⟩ := h.2.1 A B
      obtain ⟨E', hE', e'⟩ := h'.2.1 A B
      exact Iso.ext (Arrow.mk_injective _ _ (e.trans ((congrArg Arrow.mk
        (hom_eq_hom_of_figure_eq (k := k) (hE'.trans hE.symm))).trans e'.symm)))
    cases Br
    cases Br'
    dsimp only at hb
    subst hb
    rfl
  · have hr : ∀ X : RibbonCat k C, Rg.rightDual X = Rg'.rightDual X := by
      intro X
      have hd : (Rg.rightDual X).rightDual = (Rg'.rightDual X).rightDual :=
        (h.2.2.2.1 X).trans (h'.2.2.2.1 X).symm
      obtain ⟨c, hc⟩ := Boundary.exists_isPush X
      obtain ⟨E, hE, e⟩ := h.2.2.2.2.1 X c hc
      obtain ⟨E', hE', e'⟩ := h'.2.2.2.2.1 X c hc
      have hη := e.trans ((congrArg Arrow.mk
        (hom_eq_hom_of_figure_eq (k := k) (hE'.trans hE.symm))).trans e'.symm)
      obtain ⟨F, hF, e₂⟩ := h.2.2.2.2.2 X c hc
      obtain ⟨F', hF', e₂'⟩ := h'.2.2.2.2.2 X c hc
      have hε := e₂.trans ((congrArg Arrow.mk
        (hom_eq_hom_of_figure_eq (k := k) (hF'.trans hF.symm))).trans e₂'.symm)
      clear e e' e₂ e₂'
      generalize Rg.rightDual X = a at hd hη hε ⊢
      generalize Rg'.rightDual X = a' at hd hη hε ⊢
      obtain @⟨Y, p⟩ := a
      obtain @⟨Y', p'⟩ := a'
      dsimp only at hd
      subst hd
      obtain ⟨co, ev, q₁, q₂⟩ := p
      obtain ⟨co', ev', q₁', q₂'⟩ := p'
      obtain rfl : co = co' := Arrow.mk_injective _ _ hη
      obtain rfl : ev = ev' := Arrow.mk_injective _ _ hε
      rfl
    obtain @⟨rd⟩ := Rg
    obtain @⟨rd'⟩ := Rg'
    obtain rfl : rd = rd' := funext hr
    rfl
  · ext A
    obtain ⟨E, hE, e⟩ := h.2.2.1 A
    obtain ⟨E', hE', e'⟩ := h'.2.2.1 A
    exact Arrow.mk_injective A A (e.trans ((congrArg Arrow.mk
      (hom_eq_hom_of_figure_eq (k := k) (hE'.trans hE.symm))).trans e'.symm))

end RibbonCat

end RibbonGraphB
