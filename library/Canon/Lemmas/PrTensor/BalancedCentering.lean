/-
The morphisms that a balanced functor of bimodule categories induces from centered structures
on its two factors, and their extension along a relative Deligne–Kelly tensor product.
-/
import Canon.Lemmas.PrTensor.Bimodule

/-!
# Centered structures along balanced functors of bimodule categories

Let `M` be a `C`–`D`-bimodule category, `N` a `D`–`E`-bimodule category, `P` a
`C`–`E`-bimodule category and `F : M × N → P` a balanced functor of bimodule categories.
Morphisms `eM : x ⊙ₗ m ⟶ m ⊙ᵣ y` and `eN : y ⊙ₗ n ⟶ n ⊙ᵣ z` induce

`x ⊙ₗ F (m, n) ⟶ F (x ⊙ₗ m, n) ⟶ F (m ⊙ᵣ y, n) ⟶ F (m, y ⊙ₗ n) ⟶ F (m, n ⊙ᵣ z) ⟶ F (m, n) ⊙ᵣ z`,

the composite of the left lineator, `F (eM, n)`, the balancing, `F (m, eN)` and the right
lineator. This is the formula for the centered structure of a composite of centered bimodule
categories on the objects `m ⊠ n`. This file shows that these morphisms inherit naturality
and the three axioms of a centered structure from `eM` and `eN` and that, when `F` is a
relative Deligne–Kelly tensor product, they extend to natural isomorphisms on all of `P`
that still satisfy the axioms.

## Main results

* `PrTensorLemmas.pureCentering`: the induced morphism on `F (m, n)`.
* `PrTensorLemmas.pureCentering_naturality_left`, `pureCentering_naturality_right`,
  `pureCentering_naturality_obj`, `pureCentering_balancing`: it is natural in `m`, in `n` and
  in the acting objects, and commutes with the balancing.
* `PrTensorLemmas.pureCentering_left`, `pureCentering_right`, `pureCentering_tensor`: it
  satisfies axioms (1), (2) and (3) of a centered structure, up to the lineators of `F`.
* `PrTensorLemmas.exists_iso_eq_pureCentering`: the extension to a natural family of
  isomorphisms `x ⊙ₗ q ≅ q ⊙ᵣ z` on a relative Deligne–Kelly tensor product.
* `PrTensorLemmas.naturality_obj_of_pureCentering`, `left_of_pureCentering`,
  `right_of_pureCentering`, `tensor_of_pureCentering`: a natural family with these values on
  the objects `F (m, n)` is natural in the acting objects and satisfies the three axioms.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory TensorCat

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v u

section Bimodule

variable {C E P : Type u} [Category.{v} C] [MonoidalCategory C] [Category.{v} E]
  [MonoidalCategory E] [Category.{v} P] [MonoidalLeftAction C P] [MonoidalRightAction E P]
  [BimoduleCategory C E P]

/-- The inverse of the middle associator of a bimodule category is natural in the object
acted on. -/
theorem actionHomRight_actionHomLeft_middleAssocIso_inv (c : C) {q q' : P} (f : q ⟶ q')
    (e : E) :
    (c ⊴ₗ (f ⊵ᵣ e)) ≫ (BimoduleCategory.middleAssocIso c q' e).inv =
      (BimoduleCategory.middleAssocIso c q e).inv ≫ ((c ⊴ₗ f) ⊵ᵣ e) := by
  have h := BimoduleCategory.middleAssocIso_hom_naturality (𝟙 c) f (𝟙 e)
  rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
  simpa using h.symm

/-- The right-hand side of axiom (1) of a centered structure is natural in the object
acted on. -/
theorem left_composite_naturality {x c : C} {z : E} (τ : x ⊗ c ⟶ c ⊗ x)
    (t : ∀ q : P, x ⊙ₗ q ⟶ q ⊙ᵣ z)
    (ht : ∀ {q q' : P} (f : q ⟶ q'), (x ⊴ₗ f) ≫ t q' = t q ≫ (f ⊵ᵣ z)) {q q' : P}
    (f : q ⟶ q') :
    (x ⊴ₗ (c ⊴ₗ f)) ≫ (αₗ x c q').inv ≫ (τ ⊵ₗ q') ≫ (αₗ c x q').hom ≫ (c ⊴ₗ t q') ≫
        (BimoduleCategory.middleAssocIso c q' z).inv =
      ((αₗ x c q).inv ≫ (τ ⊵ₗ q) ≫ (αₗ c x q).hom ≫ (c ⊴ₗ t q) ≫
        (BimoduleCategory.middleAssocIso c q z).inv) ≫ ((c ⊴ₗ f) ⊵ᵣ z) := by
  have n1 : (x ⊴ₗ (c ⊴ₗ f)) ≫ (αₗ x c q').inv = (αₗ x c q).inv ≫ ((x ⊗ c) ⊴ₗ f) := by
    simp
  have n2 := MonoidalLeftAction.action_exchange τ f
  have n3 : ((c ⊗ x) ⊴ₗ f) ≫ (αₗ c x q').hom = (αₗ c x q).hom ≫ (c ⊴ₗ (x ⊴ₗ f)) := by
    simp
  have n4 : (c ⊴ₗ (x ⊴ₗ f)) ≫ (c ⊴ₗ t q') = (c ⊴ₗ t q) ≫ (c ⊴ₗ (f ⊵ᵣ z)) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      ht f]
  have n5 := actionHomRight_actionHomLeft_middleAssocIso_inv c f z
  rw [reassoc_of% n1, reassoc_of% n2, reassoc_of% n3, reassoc_of% n4, n5]
  simp only [Category.assoc]

/-- The right-hand side of axiom (2) of a centered structure is natural in the object
acted on. -/
theorem right_composite_naturality {x : C} {z e : E} (τ : z ⊗ e ⟶ e ⊗ z)
    (t : ∀ q : P, x ⊙ₗ q ⟶ q ⊙ᵣ z)
    (ht : ∀ {q q' : P} (f : q ⟶ q'), (x ⊴ₗ f) ≫ t q' = t q ≫ (f ⊵ᵣ z)) {q q' : P}
    (f : q ⟶ q') :
    (x ⊴ₗ (f ⊵ᵣ e)) ≫ (BimoduleCategory.middleAssocIso x q' e).inv ≫ (t q' ⊵ᵣ e) ≫
        (αᵣ q' z e).inv ≫ (q' ⊴ᵣ τ) ≫ (αᵣ q' e z).hom =
      ((BimoduleCategory.middleAssocIso x q e).inv ≫ (t q ⊵ᵣ e) ≫ (αᵣ q z e).inv ≫
        (q ⊴ᵣ τ) ≫ (αᵣ q e z).hom) ≫ ((f ⊵ᵣ e) ⊵ᵣ z) := by
  have r1 := actionHomRight_actionHomLeft_middleAssocIso_inv x f e
  have r2 : ((x ⊴ₗ f) ⊵ᵣ e) ≫ (t q' ⊵ᵣ e) = (t q ⊵ᵣ e) ≫ ((f ⊵ᵣ z) ⊵ᵣ e) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      ht f]
  have r3 : ((f ⊵ᵣ z) ⊵ᵣ e) ≫ (αᵣ q' z e).inv = (αᵣ q z e).inv ≫ (f ⊵ᵣ (z ⊗ e)) := by
    simp
  have r4 := (MonoidalRightAction.action_exchange f τ).symm
  have r5 : (f ⊵ᵣ (e ⊗ z)) ≫ (αᵣ q' e z).hom = (αᵣ q e z).hom ≫ ((f ⊵ᵣ e) ⊵ᵣ z) := by
    simp
  rw [reassoc_of% r1, reassoc_of% r2, reassoc_of% r3, reassoc_of% r4, r5]
  simp only [Category.assoc]

/-- The right-hand side of axiom (3) of a centered structure is natural in the object
acted on. -/
theorem tensor_composite_naturality {x₁ x₂ x₁₂ : C} {z₁ z₂ z₁₂ : E} (dC : x₁₂ ⟶ x₁ ⊗ x₂)
    (mE : z₁ ⊗ z₂ ⟶ z₁₂) (t₁ : ∀ q : P, x₁ ⊙ₗ q ⟶ q ⊙ᵣ z₁)
    (ht₁ : ∀ {q q' : P} (f : q ⟶ q'), (x₁ ⊴ₗ f) ≫ t₁ q' = t₁ q ≫ (f ⊵ᵣ z₁))
    (t₂ : ∀ q : P, x₂ ⊙ₗ q ⟶ q ⊙ᵣ z₂)
    (ht₂ : ∀ {q q' : P} (f : q ⟶ q'), (x₂ ⊴ₗ f) ≫ t₂ q' = t₂ q ≫ (f ⊵ᵣ z₂)) {q q' : P}
    (f : q ⟶ q') :
    (x₁₂ ⊴ₗ f) ≫ (dC ⊵ₗ q') ≫ (αₗ x₁ x₂ q').hom ≫ (x₁ ⊴ₗ t₂ q') ≫
        (BimoduleCategory.middleAssocIso x₁ q' z₂).inv ≫ (t₁ q' ⊵ᵣ z₂) ≫
          (αᵣ q' z₁ z₂).inv ≫ (q' ⊴ᵣ mE) =
      ((dC ⊵ₗ q) ≫ (αₗ x₁ x₂ q).hom ≫ (x₁ ⊴ₗ t₂ q) ≫
        (BimoduleCategory.middleAssocIso x₁ q z₂).inv ≫ (t₁ q ⊵ᵣ z₂) ≫ (αᵣ q z₁ z₂).inv ≫
          (q ⊴ᵣ mE)) ≫ (f ⊵ᵣ z₁₂) := by
  have s1 := MonoidalLeftAction.action_exchange dC f
  have s2 : ((x₁ ⊗ x₂) ⊴ₗ f) ≫ (αₗ x₁ x₂ q').hom = (αₗ x₁ x₂ q).hom ≫ (x₁ ⊴ₗ (x₂ ⊴ₗ f)) := by
    simp
  have s3 : (x₁ ⊴ₗ (x₂ ⊴ₗ f)) ≫ (x₁ ⊴ₗ t₂ q') = (x₁ ⊴ₗ t₂ q) ≫ (x₁ ⊴ₗ (f ⊵ᵣ z₂)) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, ← MonoidalLeftAction.actionHomRight_comp,
      ht₂ f]
  have s4 := actionHomRight_actionHomLeft_middleAssocIso_inv x₁ f z₂
  have s5 : ((x₁ ⊴ₗ f) ⊵ᵣ z₂) ≫ (t₁ q' ⊵ᵣ z₂) = (t₁ q ⊵ᵣ z₂) ≫ ((f ⊵ᵣ z₁) ⊵ᵣ z₂) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, ← MonoidalRightAction.comp_actionHomLeft,
      ht₁ f]
  have s6 : ((f ⊵ᵣ z₁) ⊵ᵣ z₂) ≫ (αᵣ q' z₁ z₂).inv = (αᵣ q z₁ z₂).inv ≫ (f ⊵ᵣ (z₁ ⊗ z₂)) := by
    simp
  have s7 := (MonoidalRightAction.action_exchange f mE).symm
  rw [reassoc_of% s1, reassoc_of% s2, reassoc_of% s3, reassoc_of% s4, reassoc_of% s5,
    reassoc_of% s6, s7]
  simp only [Category.assoc]

omit [BimoduleCategory C E P] in
/-- A family of morphisms `x ⊙ₗ q ⟶ q ⊙ᵣ z` of a bimodule category that is natural in the
acting objects and in the object acted on separately is natural in both at once. -/
theorem actionHom_comp_eq {x x' : C} {z z' : E} {q q' : P} (fx : x ⟶ x') (fz : z ⟶ z')
    (g : q ⟶ q') (t : x ⊙ₗ q ⟶ q ⊙ᵣ z) (t₁ : x' ⊙ₗ q ⟶ q ⊙ᵣ z') (t₂ : x' ⊙ₗ q' ⟶ q' ⊙ᵣ z')
    (h₁ : (fx ⊵ₗ q) ≫ t₁ = t ≫ (q ⊴ᵣ fz)) (h₂ : (x' ⊴ₗ g) ≫ t₂ = t₁ ≫ (g ⊵ᵣ z')) :
    (fx ⊙ₗₘ g) ≫ t₂ = t ≫ (g ⊙ᵣₘ fz) := by
  rw [MonoidalLeftAction.actionHom_def, Category.assoc, h₂, reassoc_of% h₁,
    MonoidalRightAction.actionHom_def']

end Bimodule

section Pure

variable {k : Type w} [Field k] {C D E : Type u} [Category.{v} C] [MonoidalCategory C]
  [Category.{v} D] [MonoidalCategory D] [Category.{v} E] [MonoidalCategory E]
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]
  {N : Type u} [Category.{v} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  [MonoidalRightAction E N] [BimoduleCategory D E N]
  {P : Type u} [Category.{v} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]
  [MonoidalRightAction E P] [BimoduleCategory C E P]
  (F : BalancedFunctor k D M N P) [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) C]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) E]

/-- The morphism `x ⊙ₗ F (m, n) ⟶ F (m, n) ⊙ᵣ z` that a balanced functor `F` of bimodule
categories induces from morphisms `eM : x ⊙ₗ m ⟶ m ⊙ᵣ y` and `eN : y ⊙ₗ n ⟶ n ⊙ᵣ z`: the
left lineator, `F (eM, n)`, the balancing, `F (m, eN)` and the right lineator. -/
def pureCentering {x : C} {y : D} {z : E} {m : M} {n : N} (eM : x ⊙ₗ m ⟶ m ⊙ᵣ y)
    (eN : y ⊙ₗ n ⟶ n ⊙ᵣ z) : x ⊙ₗ (F.functor.obj m).obj n ⟶ (F.functor.obj m).obj n ⊙ᵣ z :=
  μₗ (F.functor.flip.obj n) x m ≫ (F.functor.map eM).app n ≫ (F.balancing m y n).hom ≫
    (F.functor.obj m).map eN ≫ δᵣ (F.functor.obj m) n z

omit [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P] in
/-- The isomorphism `x ⊙ₗ F (m, n) ≅ F (m, n) ⊙ᵣ z` that a balanced functor `F` of bimodule
categories induces from isomorphisms `eM : x ⊙ₗ m ≅ m ⊙ᵣ y` and `eN : y ⊙ₗ n ≅ n ⊙ᵣ z`; its
forward direction is `pureCentering F eM.hom eN.hom`. -/
def pureCenteringIso {x : C} {y : D} {z : E} {m : M} {n : N} (eM : x ⊙ₗ m ≅ m ⊙ᵣ y)
    (eN : y ⊙ₗ n ≅ n ⊙ᵣ z) : x ⊙ₗ (F.functor.obj m).obj n ≅ (F.functor.obj m).obj n ⊙ᵣ z :=
  Functor.LeftLinear.μₗIso (F.functor.flip.obj n) x m ≪≫ (F.functor.mapIso eM).app n ≪≫
    F.balancing m y n ≪≫ (F.functor.obj m).mapIso eN ≪≫
      (Functor.RightLinear.μᵣIso (F.functor.obj m) n z).symm

omit [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
  [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) C]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) E] in
/-- The balancing of a balanced functor is natural in the first variable. -/
theorem balancing_hom_naturality_left {m m' : M} (f : m ⟶ m') (y : D) (n : N) :
    (F.functor.map (f ⊵ᵣ y)).app n ≫ (F.balancing m' y n).hom =
      (F.balancing m y n).hom ≫ (F.functor.map f).app (y ⊙ₗ n) := by
  have h := F.balancing_naturality f (𝟙 y) (𝟙 n)
  simpa using h

omit [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
  [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) C]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) E] in
/-- The balancing of a balanced functor is natural in the object moved across. -/
theorem balancing_hom_naturality_middle (m : M) {y y' : D} (g : y ⟶ y') (n : N) :
    (F.functor.map (m ⊴ᵣ g)).app n ≫ (F.balancing m y' n).hom =
      (F.balancing m y n).hom ≫ (F.functor.obj m).map (g ⊵ₗ n) := by
  have h := F.balancing_naturality (𝟙 m) g (𝟙 n)
  simpa using h

omit [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P]
  [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) C]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) E] in
/-- The balancing of a balanced functor is natural in the second variable. -/
theorem balancing_hom_naturality_right (m : M) (y : D) {n n' : N} (h : n ⟶ n') :
    (F.functor.obj (m ⊙ᵣ y)).map h ≫ (F.balancing m y n').hom =
      (F.balancing m y n).hom ≫ (F.functor.obj m).map (y ⊴ₗ h) := by
  have h := F.balancing_naturality (𝟙 m) (𝟙 y) h
  simpa using h

variable {F}

/-- The inverse left lineators of a balanced functor of bimodule categories are natural in
the second variable. -/
theorem μₗ_naturality_snd (hF : F.IsBimoduleBalanced C E) (x : C) (m : M) {n n' : N}
    (g : n ⟶ n') :
    (x ⊴ₗ (F.functor.obj m).map g) ≫ μₗ (F.functor.flip.obj n') x m =
      μₗ (F.functor.flip.obj n) x m ≫ (F.functor.obj (x ⊙ₗ m)).map g := by
  have h0 := hF.1 x m g
  rw [← cancel_epi (δₗ (F.functor.flip.obj n) x m), ← reassoc_of% h0]
  simp

/-- The inverse left lineators of a balanced functor of bimodule categories commute with
the balancing, up to the middle associator of the first bimodule category. -/
theorem μₗ_balancing (hF : F.IsBimoduleBalanced C E) (x : C) (m : M) (d : D) (n : N) :
    μₗ (F.functor.flip.obj n) x (m ⊙ᵣ d) ≫
        (F.functor.map (BimoduleCategory.middleAssocIso x m d).inv).app n ≫
          (F.balancing (x ⊙ₗ m) d n).hom =
      (x ⊴ₗ (F.balancing m d n).hom) ≫ μₗ (F.functor.flip.obj (d ⊙ₗ n)) x m := by
  have hg := hF.2.2.2.1 x m d n
  have h1 : (F.functor.map (BimoduleCategory.middleAssocIso x m d).inv).app n ≫
      (F.functor.map (BimoduleCategory.middleAssocIso x m d).hom).app n = 𝟙 _ := by
    rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id, CategoryTheory.Functor.map_id]
    rfl
  rw [← cancel_mono (δₗ (F.functor.flip.obj (d ⊙ₗ n)) x m)]
  simp only [Category.assoc]
  rw [hg, reassoc_of% h1]
  simp

/-- The inverse left lineators of a balanced functor of bimodule categories commute with
the right lineators, up to the middle associator of the target. -/
theorem μₗ_δᵣ (hF : F.IsBimoduleBalanced C E) (x : C) (m : M) (n : N) (z : E) :
    μₗ (F.functor.flip.obj (n ⊙ᵣ z)) x m ≫ δᵣ (F.functor.obj (x ⊙ₗ m)) n z =
      (x ⊴ₗ δᵣ (F.functor.obj m) n z) ≫
        (BimoduleCategory.middleAssocIso x ((F.functor.obj m).obj n) z).inv ≫
          (μₗ (F.functor.flip.obj n) x m ⊵ᵣ z) := by
  have h := hF.2.2.1 x m n z
  rw [← cancel_epi (δₗ (F.functor.flip.obj (n ⊙ᵣ z)) x m), reassoc_of% h]
  simp [← MonoidalRightAction.comp_actionHomLeft]

/-- Naturality in the first variable of the induced morphisms on the objects `F (m, n)`. -/
theorem pureCentering_naturality_left (hF : F.IsBimoduleBalanced C E) {x : C} {y : D} {z : E}
    {m m' : M} (f : m ⟶ m') (n : N) (eM : x ⊙ₗ m ⟶ m ⊙ᵣ y) (eM' : x ⊙ₗ m' ⟶ m' ⊙ᵣ y)
    (h : (x ⊴ₗ f) ≫ eM' = eM ≫ (f ⊵ᵣ y)) (eN : y ⊙ₗ n ⟶ n ⊙ᵣ z) :
    (x ⊴ₗ (F.functor.map f).app n) ≫ pureCentering F eM' eN =
      pureCentering F eM eN ≫ ((F.functor.map f).app n ⊵ᵣ z) := by
  have h1 := μₗ_naturality_right (F.functor.flip.obj n) x f
  have h2 : (F.functor.map (x ⊴ₗ f)).app n ≫ (F.functor.map eM').app n =
      (F.functor.map eM).app n ≫ (F.functor.map (f ⊵ᵣ y)).app n := by
    rw [← NatTrans.comp_app, ← F.functor.map_comp, h, F.functor.map_comp, NatTrans.comp_app]
  have h3 := balancing_hom_naturality_left F f y n
  have h4 := (F.functor.map f).naturality eN
  have h5 := hF.2.1 f n z
  dsimp only [pureCentering]
  dsimp only [Functor.flip_obj_map] at h1
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, ← reassoc_of% h4, h5]
  simp only [Category.assoc]

/-- Naturality in the second variable of the induced morphisms on the objects `F (m, n)`. -/
theorem pureCentering_naturality_right (hF : F.IsBimoduleBalanced C E) {x : C} {y : D}
    {z : E} (m : M) {n n' : N} (g : n ⟶ n') (eM : x ⊙ₗ m ⟶ m ⊙ᵣ y) (eN : y ⊙ₗ n ⟶ n ⊙ᵣ z)
    (eN' : y ⊙ₗ n' ⟶ n' ⊙ᵣ z) (h : (y ⊴ₗ g) ≫ eN' = eN ≫ (g ⊵ᵣ z)) :
    (x ⊴ₗ (F.functor.obj m).map g) ≫ pureCentering F eM eN' =
      pureCentering F eM eN ≫ ((F.functor.obj m).map g ⊵ᵣ z) := by
  have h1 := μₗ_naturality_snd hF x m g
  have h2 := (F.functor.map eM).naturality g
  have h3 := balancing_hom_naturality_right F m y g
  have h4 : (F.functor.obj m).map (y ⊴ₗ g) ≫ (F.functor.obj m).map eN' =
      (F.functor.obj m).map eN ≫ (F.functor.obj m).map (g ⊵ᵣ z) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  have h5 := δᵣ_naturality_left (F.functor.obj m) g z
  dsimp only [pureCentering]
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]
  simp only [Category.assoc]

omit [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P] in
/-- Naturality in the acting objects of the induced morphisms on the objects `F (m, n)`. -/
theorem pureCentering_naturality_obj {x x' : C} {y y' : D} {z z' : E} (fx : x ⟶ x')
    (fy : y ⟶ y') (fz : z ⟶ z') {m : M} {n : N} (eM : x ⊙ₗ m ⟶ m ⊙ᵣ y)
    (eM' : x' ⊙ₗ m ⟶ m ⊙ᵣ y') (hM : (fx ⊵ₗ m) ≫ eM' = eM ≫ (m ⊴ᵣ fy))
    (eN : y ⊙ₗ n ⟶ n ⊙ᵣ z) (eN' : y' ⊙ₗ n ⟶ n ⊙ᵣ z')
    (hN : (fy ⊵ₗ n) ≫ eN' = eN ≫ (n ⊴ᵣ fz)) :
    (fx ⊵ₗ (F.functor.obj m).obj n) ≫ pureCentering F eM' eN' =
      pureCentering F eM eN ≫ ((F.functor.obj m).obj n ⊴ᵣ fz) := by
  have h1 := μₗ_naturality_left (F.functor.flip.obj n) fx m
  have h2 : (F.functor.map (fx ⊵ₗ m)).app n ≫ (F.functor.map eM').app n =
      (F.functor.map eM).app n ≫ (F.functor.map (m ⊴ᵣ fy)).app n := by
    rw [← NatTrans.comp_app, ← F.functor.map_comp, hM, F.functor.map_comp, NatTrans.comp_app]
  have h3 := balancing_hom_naturality_middle F m fy n
  have h4 : (F.functor.obj m).map (fy ⊵ₗ n) ≫ (F.functor.obj m).map eN' =
      (F.functor.obj m).map eN ≫ (F.functor.obj m).map (n ⊴ᵣ fz) := by
    rw [← Functor.map_comp, hN, Functor.map_comp]
  have h5 := δᵣ_naturality_right (F.functor.obj m) n fz
  dsimp only [pureCentering]
  dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at h1
  rw [reassoc_of% h1, reassoc_of% h2, reassoc_of% h3, reassoc_of% h4, h5]
  simp only [Category.assoc]

/-- The induced morphisms on the objects `F (m, n)` commute with the balancing, when the
given morphisms at `m ⊙ᵣ d` and at `d ⊙ₗ n` are those at `m` and at `n` followed and
preceded by the same crossing `σ : y ⊗ d ⟶ d ⊗ y`, as in axioms (2) and (1) of a centered
structure. -/
theorem pureCentering_balancing (hF : F.IsBimoduleBalanced C E) {x : C} {y d : D} {z : E}
    (m : M) (n : N) (σ : y ⊗ d ⟶ d ⊗ y) (eM : x ⊙ₗ m ⟶ m ⊙ᵣ y)
    (eMd : x ⊙ₗ (m ⊙ᵣ d) ⟶ (m ⊙ᵣ d) ⊙ᵣ y)
    (hM : eMd = (BimoduleCategory.middleAssocIso x m d).inv ≫ (eM ⊵ᵣ d) ≫ (αᵣ m y d).inv ≫
      (m ⊴ᵣ σ) ≫ (αᵣ m d y).hom)
    (eN : y ⊙ₗ n ⟶ n ⊙ᵣ z) (eNd : y ⊙ₗ (d ⊙ₗ n) ⟶ (d ⊙ₗ n) ⊙ᵣ z)
    (hN : eNd = (αₗ y d n).inv ≫ (σ ⊵ₗ n) ≫ (αₗ d y n).hom ≫ (d ⊴ₗ eN) ≫
      (BimoduleCategory.middleAssocIso d n z).inv) :
    (x ⊴ₗ (F.balancing m d n).hom) ≫ pureCentering F eM eNd =
      pureCentering F eMd eN ≫ ((F.balancing m d n).hom ⊵ᵣ z) := by
  have ha := hF.2.2.2.2 m d n z
  have hb := balancing_hom_naturality_right F m d eN
  have hc := F.pentagon m d y n
  have hd := balancing_hom_naturality_middle F m σ n
  have he := F.pentagon m y d n
  have hf := balancing_hom_naturality_left F eM d n
  have hg := μₗ_balancing hF x m d n
  have he' : (F.functor.map (αᵣ m y d).inv).app n ≫ (F.balancing m (y ⊗ d) n).hom =
      (F.balancing (m ⊙ᵣ y) d n).hom ≫ (F.balancing m y (d ⊙ₗ n)).hom ≫
        (F.functor.obj m).map (αₗ y d n).inv := by
    have h1 : (F.functor.map (αᵣ m y d).inv).app n ≫ (F.functor.map (αᵣ m y d).hom).app n =
        𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
      rfl
    have h2 : (F.functor.obj m).map (αₗ y d n).hom ≫ (F.functor.obj m).map (αₗ y d n).inv =
        𝟙 _ := by
      rw [← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id]
    calc (F.functor.map (αᵣ m y d).inv).app n ≫ (F.balancing m (y ⊗ d) n).hom
        = (F.functor.map (αᵣ m y d).inv).app n ≫ ((F.balancing m (y ⊗ d) n).hom ≫
            (F.functor.obj m).map (αₗ y d n).hom) ≫ (F.functor.obj m).map (αₗ y d n).inv := by
          simp only [Category.assoc]
          rw [h2, Category.comp_id]
      _ = _ := by
          rw [← he]
          simp only [Category.assoc]
          rw [reassoc_of% h1]
  subst hM hN
  dsimp only [pureCentering]
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc]
  rw [← ha, reassoc_of% hb, reassoc_of% hc, reassoc_of% hd, reassoc_of% he', reassoc_of% hf,
    reassoc_of% hg]

/-- The induced morphisms on the objects `F (m, n)` satisfy axiom (1) of a centered
structure, transported along the left lineator `F (c ⊙ₗ m, n) ≅ c ⊙ₗ F (m, n)`, when the
given morphisms on the first factor satisfy it. -/
theorem pureCentering_left (hF : F.IsBimoduleBalanced C E) {x c : C} {y : D} {z : E} (m : M)
    (n : N) (τ : x ⊗ c ⟶ c ⊗ x) (eM : x ⊙ₗ m ⟶ m ⊙ᵣ y)
    (eMc : x ⊙ₗ (c ⊙ₗ m) ⟶ (c ⊙ₗ m) ⊙ᵣ y)
    (hM : eMc = (αₗ x c m).inv ≫ (τ ⊵ₗ m) ≫ (αₗ c x m).hom ≫ (c ⊴ₗ eM) ≫
      (BimoduleCategory.middleAssocIso c m y).inv)
    (eN : y ⊙ₗ n ⟶ n ⊙ᵣ z) :
    (x ⊴ₗ μₗ (F.functor.flip.obj n) c m) ≫ pureCentering F eMc eN ≫
        (δₗ (F.functor.flip.obj n) c m ⊵ᵣ z) =
      (αₗ x c ((F.functor.obj m).obj n)).inv ≫ (τ ⊵ₗ (F.functor.obj m).obj n) ≫
        (αₗ c x ((F.functor.obj m).obj n)).hom ≫ (c ⊴ₗ pureCentering F eM eN) ≫
          (BimoduleCategory.middleAssocIso c ((F.functor.obj m).obj n) z).inv := by
  have t1 := μₗ_associativity_inv (F.functor.flip.obj n) x c m
  have t2 := μₗ_naturality_left (F.functor.flip.obj n) τ m
  have t3 := μₗ_associativity (F.functor.flip.obj n) c x m
  have t4 := μₗ_naturality_right (F.functor.flip.obj n) c eM
  have t5 := μₗ_balancing hF c m y n
  have t6 := μₗ_naturality_snd hF c m eN
  have t7 := μₗ_δᵣ hF c m n z
  have t8 : (μₗ (F.functor.flip.obj n) c m ⊵ᵣ z) ≫ (δₗ (F.functor.flip.obj n) c m ⊵ᵣ z) =
      𝟙 ((c ⊙ₗ (F.functor.obj m).obj n) ⊙ᵣ z) := by
    rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.μₗ_comp_δₗ,
      MonoidalRightAction.id_actionHomLeft]
    rfl
  subst hM
  dsimp only [pureCentering]
  dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at t1 t2 t3 t4
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp]
  rw [reassoc_of% t1, ← reassoc_of% t2, reassoc_of% t3, ← reassoc_of% t4, reassoc_of% t5,
    ← reassoc_of% t6, reassoc_of% t7, t8, Category.comp_id]

/-- The induced morphisms on the objects `F (m, n)` satisfy axiom (2) of a centered
structure, transported along the right lineator `F (m, n ⊙ᵣ e) ≅ F (m, n) ⊙ᵣ e`, when the
given morphisms on the second factor satisfy it. -/
theorem pureCentering_right (hF : F.IsBimoduleBalanced C E) {x : C} {y : D} {z e : E} (m : M)
    (n : N) (τ : z ⊗ e ⟶ e ⊗ z) (eM : x ⊙ₗ m ⟶ m ⊙ᵣ y) (eN : y ⊙ₗ n ⟶ n ⊙ᵣ z)
    (eNe : y ⊙ₗ (n ⊙ᵣ e) ⟶ (n ⊙ᵣ e) ⊙ᵣ z)
    (hN : eNe = (BimoduleCategory.middleAssocIso y n e).inv ≫ (eN ⊵ᵣ e) ≫ (αᵣ n z e).inv ≫
      (n ⊴ᵣ τ) ≫ (αᵣ n e z).hom) :
    (x ⊴ₗ μᵣ (F.functor.obj m) n e) ≫ pureCentering F eM eNe ≫
        (δᵣ (F.functor.obj m) n e ⊵ᵣ z) =
      (BimoduleCategory.middleAssocIso x ((F.functor.obj m).obj n) e).inv ≫
        (pureCentering F eM eN ⊵ᵣ e) ≫ (αᵣ ((F.functor.obj m).obj n) z e).inv ≫
          ((F.functor.obj m).obj n ⊴ᵣ τ) ≫ (αᵣ ((F.functor.obj m).obj n) e z).hom := by
  have u1 := δᵣ_associativity (F.functor.obj m) n e z
  have u2 := δᵣ_naturality_right (F.functor.obj m) n τ
  have u3 := δᵣ_associativity_inv (F.functor.obj m) n z e
  have u4 := δᵣ_naturality_left (F.functor.obj m) eN e
  have u5 := hF.2.2.2.2 m y n e
  have u6 := hF.2.1 eM n e
  have u7 := μₗ_δᵣ hF x m n e
  have u8 : (x ⊴ₗ μᵣ (F.functor.obj m) n e) ≫ (x ⊴ₗ δᵣ (F.functor.obj m) n e) =
      𝟙 (x ⊙ₗ ((F.functor.obj m).obj n ⊙ᵣ e)) := by
    rw [← MonoidalLeftAction.actionHomRight_comp, Functor.RightLinear.μᵣ_comp_δᵣ,
      MonoidalLeftAction.actionHomRight_id]
  subst hN
  dsimp only [pureCentering]
  simp only [Functor.map_comp, Category.assoc, MonoidalRightAction.comp_actionHomLeft]
  rw [← u1, reassoc_of% u2, ← reassoc_of% u3, reassoc_of% u4, reassoc_of% u5, reassoc_of% u6,
    reassoc_of% u7, reassoc_of% u8]

/-- The induced morphisms on the objects `F (m, n)` satisfy axiom (3) of a centered
structure when the given morphisms on both factors satisfy it, the comultiplication
`dD : y₁₂ ⟶ y₁ ⊗ y₂` being a section of the multiplication `mD : y₁ ⊗ y₂ ⟶ y₁₂`. -/
theorem pureCentering_tensor (hF : F.IsBimoduleBalanced C E) {x₁ x₂ x₁₂ : C} {y₁ y₂ y₁₂ : D}
    {z₁ z₂ z₁₂ : E} (m : M) (n : N) (dC : x₁₂ ⟶ x₁ ⊗ x₂) (mD : y₁ ⊗ y₂ ⟶ y₁₂)
    (dD : y₁₂ ⟶ y₁ ⊗ y₂) (hD : mD ≫ dD = 𝟙 (y₁ ⊗ y₂)) (mE : z₁ ⊗ z₂ ⟶ z₁₂)
    (eM₁ : x₁ ⊙ₗ m ⟶ m ⊙ᵣ y₁) (eM₂ : x₂ ⊙ₗ m ⟶ m ⊙ᵣ y₂) (eM₁₂ : x₁₂ ⊙ₗ m ⟶ m ⊙ᵣ y₁₂)
    (hM : eM₁₂ = (dC ⊵ₗ m) ≫ (αₗ x₁ x₂ m).hom ≫ (x₁ ⊴ₗ eM₂) ≫
      (BimoduleCategory.middleAssocIso x₁ m y₂).inv ≫ (eM₁ ⊵ᵣ y₂) ≫ (αᵣ m y₁ y₂).inv ≫
        (m ⊴ᵣ mD))
    (eN₁ : y₁ ⊙ₗ n ⟶ n ⊙ᵣ z₁) (eN₂ : y₂ ⊙ₗ n ⟶ n ⊙ᵣ z₂) (eN₁₂ : y₁₂ ⊙ₗ n ⟶ n ⊙ᵣ z₁₂)
    (hN : eN₁₂ = (dD ⊵ₗ n) ≫ (αₗ y₁ y₂ n).hom ≫ (y₁ ⊴ₗ eN₂) ≫
      (BimoduleCategory.middleAssocIso y₁ n z₂).inv ≫ (eN₁ ⊵ᵣ z₂) ≫ (αᵣ n z₁ z₂).inv ≫
        (n ⊴ᵣ mE)) :
    pureCentering F eM₁₂ eN₁₂ =
      (dC ⊵ₗ (F.functor.obj m).obj n) ≫ (αₗ x₁ x₂ ((F.functor.obj m).obj n)).hom ≫
        (x₁ ⊴ₗ pureCentering F eM₂ eN₂) ≫
          (BimoduleCategory.middleAssocIso x₁ ((F.functor.obj m).obj n) z₂).inv ≫
            (pureCentering F eM₁ eN₁ ⊵ᵣ z₂) ≫ (αᵣ ((F.functor.obj m).obj n) z₁ z₂).inv ≫
              ((F.functor.obj m).obj n ⊴ᵣ mE) := by
  have s1 := μₗ_naturality_left (F.functor.flip.obj n) dC m
  have s2 := μₗ_associativity (F.functor.flip.obj n) x₁ x₂ m
  have s3 := μₗ_naturality_right (F.functor.flip.obj n) x₁ eM₂
  have s4 := balancing_hom_naturality_left F eM₁ y₂ n
  have s5 : (F.functor.map (m ⊴ᵣ mD)).app n ≫ (F.balancing m y₁₂ n).hom ≫
      (F.functor.obj m).map (dD ⊵ₗ n) = (F.balancing m (y₁ ⊗ y₂) n).hom := by
    rw [reassoc_of% balancing_hom_naturality_middle F m mD n, ← Functor.map_comp,
      ← MonoidalLeftAction.comp_actionHomLeft, hD, MonoidalLeftAction.id_actionHomLeft,
      CategoryTheory.Functor.map_id, Category.comp_id]
  have s6 : (F.functor.map (αᵣ m y₁ y₂).inv).app n ≫ (F.balancing m (y₁ ⊗ y₂) n).hom ≫
      (F.functor.obj m).map (αₗ y₁ y₂ n).hom =
      (F.balancing (m ⊙ᵣ y₁) y₂ n).hom ≫ (F.balancing m y₁ (y₂ ⊙ₗ n)).hom := by
    have h1 : (F.functor.map (αᵣ m y₁ y₂).inv).app n ≫
        (F.functor.map (αᵣ m y₁ y₂).hom).app n = 𝟙 _ := by
      rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.inv_hom_id,
        CategoryTheory.Functor.map_id]
      rfl
    rw [← F.pentagon m y₁ y₂ n, reassoc_of% h1]
  have s7 := μₗ_balancing hF x₁ m y₂ n
  have s8 := balancing_hom_naturality_right F m y₁ eN₂
  have s9 := (F.functor.map eM₁).naturality eN₂
  have s10 := μₗ_naturality_snd hF x₁ m eN₂
  have s11 := δᵣ_naturality_right (F.functor.obj m) n mE
  have s12 := δᵣ_associativity_inv (F.functor.obj m) n z₁ z₂
  have s13 := δᵣ_naturality_left (F.functor.obj m) eN₁ z₂
  have s14 := hF.2.2.2.2 m y₁ n z₂
  have s15 := hF.2.1 eM₁ n z₂
  have s16 := μₗ_δᵣ hF x₁ m n z₂
  subst hM hN
  dsimp only [pureCentering]
  dsimp only [Functor.flip_obj_map, Functor.flip_obj_obj] at s1 s2 s3
  simp only [Functor.map_comp, NatTrans.comp_app, Category.assoc,
    MonoidalLeftAction.actionHomRight_comp, MonoidalRightAction.comp_actionHomLeft]
  rw [← reassoc_of% s1, reassoc_of% s2, ← reassoc_of% s3, reassoc_of% s5, reassoc_of% s6,
    reassoc_of% s4, reassoc_of% s7, ← reassoc_of% s8, ← reassoc_of% s9, ← reassoc_of% s10,
    s11, ← reassoc_of% s12, reassoc_of% s13, reassoc_of% s14, reassoc_of% s15,
    reassoc_of% s16]

end Pure

section Universal

variable {k : Type u} [Field k] {C D E : Type (u + 1)} [Category.{u} C] [MonoidalCategory C]
  [Category.{u} D] [MonoidalCategory D] [Category.{u} E] [MonoidalCategory E]
  {M : Type (u + 1)} [Category.{u} M] [Preadditive M] [Linear k M] [MonoidalLeftAction C M]
  [MonoidalRightAction D M] [BimoduleCategory C D M]
  {N : Type (u + 1)} [Category.{u} N] [Preadditive N] [Linear k N] [MonoidalLeftAction D N]
  [MonoidalRightAction E N] [BimoduleCategory D E N]
  {P : Type (u + 1)} [Category.{u} P] [Preadditive P] [Linear k P] [MonoidalLeftAction C P]
  [MonoidalRightAction E P] [BimoduleCategory C E P]
  {F : BalancedFunctor k D M N P} [∀ n : N, Functor.LeftLinear (F.functor.flip.obj n) C]
  [∀ m : M, Functor.RightLinear (F.functor.obj m) E]

/-- On a relative Deligne–Kelly tensor product `F : M × N → P` of bimodule categories, the
isomorphisms that `F` induces on the objects `F (m, n)` from natural isomorphisms
`eM m : x ⊙ₗ m ≅ m ⊙ᵣ y` and `eN n : y ⊙ₗ n ≅ n ⊙ᵣ z` extend to a natural family of
isomorphisms `x ⊙ₗ q ≅ q ⊙ᵣ z` on all of `P`, provided that `eM` and `eN` satisfy axioms (2)
and (1) of a centered structure with the same crossings `σ d : y ⊗ d ⟶ d ⊗ y`. -/
theorem exists_iso_eq_pureCentering (hF : F.IsBimoduleBalanced C E)
    (hU : PrTensor.IsRelativeDeligneKellyProduct k F)
    (hl : ∀ x : C, PrTensor.IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction C P).obj x))
    (hr : ∀ z : E,
      PrTensor.IsCocontinuousLinear k ((MonoidalRightAction.curriedAction E P).obj z))
    {x : C} {y : D} {z : E} (σ : ∀ d : D, y ⊗ d ⟶ d ⊗ y)
    (eM : ∀ m : M, x ⊙ₗ m ≅ m ⊙ᵣ y)
    (eM_nat : ∀ {m m' : M} (f : m ⟶ m'), (x ⊴ₗ f) ≫ (eM m').hom = (eM m).hom ≫ (f ⊵ᵣ y))
    (eM_right : ∀ (m : M) (d : D), (eM (m ⊙ᵣ d)).hom =
      (BimoduleCategory.middleAssocIso x m d).inv ≫ ((eM m).hom ⊵ᵣ d) ≫ (αᵣ m y d).inv ≫
        (m ⊴ᵣ σ d) ≫ (αᵣ m d y).hom)
    (eN : ∀ n : N, y ⊙ₗ n ≅ n ⊙ᵣ z)
    (eN_nat : ∀ {n n' : N} (g : n ⟶ n'), (y ⊴ₗ g) ≫ (eN n').hom = (eN n).hom ≫ (g ⊵ᵣ z))
    (eN_left : ∀ (d : D) (n : N), (eN (d ⊙ₗ n)).hom =
      (αₗ y d n).inv ≫ (σ d ⊵ₗ n) ≫ (αₗ d y n).hom ≫ (d ⊴ₗ (eN n).hom) ≫
        (BimoduleCategory.middleAssocIso d n z).inv) :
    ∃ t : ∀ q : P, x ⊙ₗ q ≅ q ⊙ᵣ z,
      (∀ {q q' : P} (f : q ⟶ q'), (x ⊴ₗ f) ≫ (t q').hom = (t q).hom ≫ (f ⊵ᵣ z)) ∧
        ∀ (m : M) (n : N), (t ((F.functor.obj m).obj n)).hom =
          pureCentering F (eM m).hom (eN n).hom := by
  have := hU.isLocallyPresentable
  have := hU.isEquivalence P
  let Φ := PrTensor.postcompBalanced k P F hU.isCocontinuousBilinear
  let e : F.postcomp ((MonoidalLeftAction.curriedAction C P).obj x)
        (hl x).isRightExactLinear ≅
      F.postcomp ((MonoidalRightAction.curriedAction E P).obj z) (hr z).isRightExactLinear :=
    BalancedFunctor.isoMk
      (NatIso.ofComponents
        (fun m => NatIso.ofComponents (fun n => pureCenteringIso F (eM m) (eN n))
          (fun g => pureCentering_naturality_right hF m g (eM m).hom (eN _).hom (eN _).hom
            (eN_nat g)))
        (fun f => by
          ext n
          exact pureCentering_naturality_left hF f n (eM _).hom (eM _).hom (eM_nat f)
            (eN n).hom))
      (fun m d n => pureCentering_balancing hF m n (σ d) (eM m).hom (eM (m ⊙ᵣ d)).hom
        (eM_right m d) (eN n).hom (eN (d ⊙ₗ n)).hom (eN_left d n))
  let θ := Φ.preimageIso
    (X := ⟨(MonoidalLeftAction.curriedAction C P).obj x, hl x⟩)
    (Y := ⟨(MonoidalRightAction.curriedAction E P).obj z, hr z⟩) (ObjectProperty.isoMk _ e)
  refine ⟨fun q => ((PrTensor.cocontinuousLinear k P P).ι.mapIso θ).app q,
    fun f => ((PrTensor.cocontinuousLinear k P P).ι.mapIso θ).hom.naturality f, fun m n => ?_⟩
  have h := Φ.map_preimage (X := ⟨(MonoidalLeftAction.curriedAction C P).obj x, hl x⟩)
    (Y := ⟨(MonoidalRightAction.curriedAction E P).obj z, hr z⟩)
    (ObjectProperty.isoMk _ e).hom
  exact congrArg (fun t => (t.hom.natTrans.app m).app n) h

omit [BimoduleCategory C D M] [BimoduleCategory D E N] [BimoduleCategory C E P] in
/-- Naturality in the acting objects: natural families with the induced values on the
objects `F (m, n)` are intertwined by the actions of morphisms `fx` and `fz` that intertwine
the given morphisms on both factors, through some `fy`. -/
theorem naturality_obj_of_pureCentering (hU : PrTensor.IsRelativeDeligneKellyProduct k F)
    (hl : ∀ x : C, PrTensor.IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction C P).obj x))
    (hr : ∀ z : E,
      PrTensor.IsCocontinuousLinear k ((MonoidalRightAction.curriedAction E P).obj z))
    {x x' : C} {y y' : D} {z z' : E} (fx : x ⟶ x') (fy : y ⟶ y') (fz : z ⟶ z')
    (eM : ∀ m : M, x ⊙ₗ m ⟶ m ⊙ᵣ y) (eM' : ∀ m : M, x' ⊙ₗ m ⟶ m ⊙ᵣ y')
    (hM : ∀ m : M, (fx ⊵ₗ m) ≫ eM' m = eM m ≫ (m ⊴ᵣ fy))
    (eN : ∀ n : N, y ⊙ₗ n ⟶ n ⊙ᵣ z) (eN' : ∀ n : N, y' ⊙ₗ n ⟶ n ⊙ᵣ z')
    (hN : ∀ n : N, (fy ⊵ₗ n) ≫ eN' n = eN n ≫ (n ⊴ᵣ fz))
    (t : ∀ q : P, x ⊙ₗ q ⟶ q ⊙ᵣ z)
    (ht : ∀ {q q' : P} (f : q ⟶ q'), (x ⊴ₗ f) ≫ t q' = t q ≫ (f ⊵ᵣ z))
    (hp : ∀ (m : M) (n : N), t ((F.functor.obj m).obj n) = pureCentering F (eM m) (eN n))
    (t' : ∀ q : P, x' ⊙ₗ q ⟶ q ⊙ᵣ z')
    (ht' : ∀ {q q' : P} (f : q ⟶ q'), (x' ⊴ₗ f) ≫ t' q' = t' q ≫ (f ⊵ᵣ z'))
    (hp' : ∀ (m : M) (n : N), t' ((F.functor.obj m).obj n) = pureCentering F (eM' m) (eN' n))
    (q : P) : (fx ⊵ₗ q) ≫ t' q = t q ≫ (q ⊴ᵣ fz) := by
  have := hU.isLocallyPresentable
  let a : (MonoidalLeftAction.curriedAction C P).obj x ⟶
      (MonoidalRightAction.curriedAction E P).obj z' :=
    { app := fun q => (fx ⊵ₗ q) ≫ t' q
      naturality := fun q q' f => by
        change (x ⊴ₗ f) ≫ (fx ⊵ₗ q') ≫ t' q' = ((fx ⊵ₗ q) ≫ t' q) ≫ (f ⊵ᵣ z')
        rw [reassoc_of% MonoidalLeftAction.action_exchange fx f, ht' f, Category.assoc] }
  let b : (MonoidalLeftAction.curriedAction C P).obj x ⟶
      (MonoidalRightAction.curriedAction E P).obj z' :=
    { app := fun q => t q ≫ (q ⊴ᵣ fz)
      naturality := fun q q' f => by
        change (x ⊴ₗ f) ≫ t q' ≫ (q' ⊴ᵣ fz) = (t q ≫ (q ⊴ᵣ fz)) ≫ (f ⊵ᵣ z')
        rw [reassoc_of% ht f, ← MonoidalRightAction.action_exchange f fz, Category.assoc] }
  have h := hU.natTrans_ext (hl x) (hr z') a b (fun m n => by
    change (fx ⊵ₗ _) ≫ t' _ = t _ ≫ (_ ⊴ᵣ fz)
    rw [hp, hp']
    exact pureCentering_naturality_obj fx fy fz (eM m) (eM' m) (hM m) (eN n) (eN' n) (hN n))
  exact congrArg (fun s => s.app q) h

/-- Axiom (1) of a centered structure passes to a natural family with the induced values on
the objects `F (m, n)`, when the given morphisms on the first factor satisfy it. -/
theorem left_of_pureCentering (hF : F.IsBimoduleBalanced C E)
    (hU : PrTensor.IsRelativeDeligneKellyProduct k F)
    (hl : ∀ x : C, PrTensor.IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction C P).obj x))
    (hr : ∀ z : E,
      PrTensor.IsCocontinuousLinear k ((MonoidalRightAction.curriedAction E P).obj z))
    {x c : C} {y : D} {z : E} (τ : x ⊗ c ⟶ c ⊗ x) (eM : ∀ m : M, x ⊙ₗ m ⟶ m ⊙ᵣ y)
    (hM : ∀ m : M, eM (c ⊙ₗ m) = (αₗ x c m).inv ≫ (τ ⊵ₗ m) ≫ (αₗ c x m).hom ≫ (c ⊴ₗ eM m) ≫
      (BimoduleCategory.middleAssocIso c m y).inv)
    (eN : ∀ n : N, y ⊙ₗ n ⟶ n ⊙ᵣ z) (t : ∀ q : P, x ⊙ₗ q ⟶ q ⊙ᵣ z)
    (ht : ∀ {q q' : P} (f : q ⟶ q'), (x ⊴ₗ f) ≫ t q' = t q ≫ (f ⊵ᵣ z))
    (hp : ∀ (m : M) (n : N), t ((F.functor.obj m).obj n) = pureCentering F (eM m) (eN n))
    (q : P) :
    t (c ⊙ₗ q) = (αₗ x c q).inv ≫ (τ ⊵ₗ q) ≫ (αₗ c x q).hom ≫ (c ⊴ₗ t q) ≫
      (BimoduleCategory.middleAssocIso c q z).inv := by
  have := hU.isLocallyPresentable
  let a : (MonoidalLeftAction.curriedAction C P).obj c ⋙
        (MonoidalLeftAction.curriedAction C P).obj x ⟶
      (MonoidalLeftAction.curriedAction C P).obj c ⋙
        (MonoidalRightAction.curriedAction E P).obj z :=
    { app := fun q => t (c ⊙ₗ q)
      naturality := fun q q' f => ht (c ⊴ₗ f) }
  let b : (MonoidalLeftAction.curriedAction C P).obj c ⋙
        (MonoidalLeftAction.curriedAction C P).obj x ⟶
      (MonoidalLeftAction.curriedAction C P).obj c ⋙
        (MonoidalRightAction.curriedAction E P).obj z :=
    { app := fun q => (αₗ x c q).inv ≫ (τ ⊵ₗ q) ≫ (αₗ c x q).hom ≫ (c ⊴ₗ t q) ≫
        (BimoduleCategory.middleAssocIso c q z).inv
      naturality := fun q q' f => left_composite_naturality τ t ht f }
  have h := hU.natTrans_ext ((hl c).comp k (hl x)) ((hl c).comp k (hr z)) a b (fun m n => by
    have h1 := ht (μₗ (F.functor.flip.obj n) c m)
    have h2 := pureCentering_left hF m n τ (eM m) (eM (c ⊙ₗ m)) (hM m) (eN n)
    have h3 : (μₗ (F.functor.flip.obj n) c m ⊵ᵣ z) ≫ (δₗ (F.functor.flip.obj n) c m ⊵ᵣ z) =
        𝟙 ((c ⊙ₗ (F.functor.obj m).obj n) ⊙ᵣ z) := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Functor.LeftLinear.μₗ_comp_δₗ,
        MonoidalRightAction.id_actionHomLeft]
      rfl
    change t (c ⊙ₗ (F.functor.obj m).obj n) = (αₗ x c _).inv ≫ (τ ⊵ₗ _) ≫ (αₗ c x _).hom ≫
      (c ⊴ₗ t _) ≫ (BimoduleCategory.middleAssocIso c _ z).inv
    rw [hp m n, ← h2, ← hp (c ⊙ₗ m) n]
    dsimp only [Functor.flip_obj_obj] at h1
    rw [reassoc_of% h1, h3, Category.comp_id])
  exact congrArg (fun s => s.app q) h

/-- Axiom (2) of a centered structure passes to a natural family with the induced values on
the objects `F (m, n)`, when the given morphisms on the second factor satisfy it. -/
theorem right_of_pureCentering (hF : F.IsBimoduleBalanced C E)
    (hU : PrTensor.IsRelativeDeligneKellyProduct k F)
    (hl : ∀ x : C, PrTensor.IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction C P).obj x))
    (hr : ∀ z : E,
      PrTensor.IsCocontinuousLinear k ((MonoidalRightAction.curriedAction E P).obj z))
    {x : C} {y : D} {z e : E} (τ : z ⊗ e ⟶ e ⊗ z) (eM : ∀ m : M, x ⊙ₗ m ⟶ m ⊙ᵣ y)
    (eN : ∀ n : N, y ⊙ₗ n ⟶ n ⊙ᵣ z)
    (hN : ∀ n : N, eN (n ⊙ᵣ e) = (BimoduleCategory.middleAssocIso y n e).inv ≫ (eN n ⊵ᵣ e) ≫
      (αᵣ n z e).inv ≫ (n ⊴ᵣ τ) ≫ (αᵣ n e z).hom)
    (t : ∀ q : P, x ⊙ₗ q ⟶ q ⊙ᵣ z)
    (ht : ∀ {q q' : P} (f : q ⟶ q'), (x ⊴ₗ f) ≫ t q' = t q ≫ (f ⊵ᵣ z))
    (hp : ∀ (m : M) (n : N), t ((F.functor.obj m).obj n) = pureCentering F (eM m) (eN n))
    (q : P) :
    t (q ⊙ᵣ e) = (BimoduleCategory.middleAssocIso x q e).inv ≫ (t q ⊵ᵣ e) ≫
      (αᵣ q z e).inv ≫ (q ⊴ᵣ τ) ≫ (αᵣ q e z).hom := by
  have := hU.isLocallyPresentable
  let a : (MonoidalRightAction.curriedAction E P).obj e ⋙
        (MonoidalLeftAction.curriedAction C P).obj x ⟶
      (MonoidalRightAction.curriedAction E P).obj e ⋙
        (MonoidalRightAction.curriedAction E P).obj z :=
    { app := fun q => t (q ⊙ᵣ e)
      naturality := fun q q' f => ht (f ⊵ᵣ e) }
  let b : (MonoidalRightAction.curriedAction E P).obj e ⋙
        (MonoidalLeftAction.curriedAction C P).obj x ⟶
      (MonoidalRightAction.curriedAction E P).obj e ⋙
        (MonoidalRightAction.curriedAction E P).obj z :=
    { app := fun q => (BimoduleCategory.middleAssocIso x q e).inv ≫ (t q ⊵ᵣ e) ≫
        (αᵣ q z e).inv ≫ (q ⊴ᵣ τ) ≫ (αᵣ q e z).hom
      naturality := fun q q' f => right_composite_naturality τ t ht f }
  have h := hU.natTrans_ext ((hr e).comp k (hl x)) ((hr e).comp k (hr z)) a b (fun m n => by
    have h1 := ht (μᵣ (F.functor.obj m) n e)
    have h2 := pureCentering_right hF m n τ (eM m) (eN n) (eN (n ⊙ᵣ e)) (hN n)
    have h3 : (μᵣ (F.functor.obj m) n e ⊵ᵣ z) ≫ (δᵣ (F.functor.obj m) n e ⊵ᵣ z) =
        𝟙 (((F.functor.obj m).obj n ⊙ᵣ e) ⊙ᵣ z) := by
      rw [← MonoidalRightAction.comp_actionHomLeft, Functor.RightLinear.μᵣ_comp_δᵣ,
        MonoidalRightAction.id_actionHomLeft]
    change t ((F.functor.obj m).obj n ⊙ᵣ e) = (BimoduleCategory.middleAssocIso x _ e).inv ≫
      (t _ ⊵ᵣ e) ≫ (αᵣ _ z e).inv ≫ (_ ⊴ᵣ τ) ≫ (αᵣ _ e z).hom
    rw [hp m n, ← h2, ← hp m (n ⊙ᵣ e), reassoc_of% h1, h3, Category.comp_id])
  exact congrArg (fun s => s.app q) h

/-- Axiom (3) of a centered structure passes to natural families with the induced values on
the objects `F (m, n)`, when the given morphisms on both factors satisfy it, the
comultiplication `dD : y₁₂ ⟶ y₁ ⊗ y₂` being a section of the multiplication
`mD : y₁ ⊗ y₂ ⟶ y₁₂`. -/
theorem tensor_of_pureCentering (hF : F.IsBimoduleBalanced C E)
    (hU : PrTensor.IsRelativeDeligneKellyProduct k F)
    (hl : ∀ x : C, PrTensor.IsCocontinuousLinear k ((MonoidalLeftAction.curriedAction C P).obj x))
    (hr : ∀ z : E,
      PrTensor.IsCocontinuousLinear k ((MonoidalRightAction.curriedAction E P).obj z))
    {x₁ x₂ x₁₂ : C} {y₁ y₂ y₁₂ : D} {z₁ z₂ z₁₂ : E} (dC : x₁₂ ⟶ x₁ ⊗ x₂) (mD : y₁ ⊗ y₂ ⟶ y₁₂)
    (dD : y₁₂ ⟶ y₁ ⊗ y₂) (hD : mD ≫ dD = 𝟙 (y₁ ⊗ y₂)) (mE : z₁ ⊗ z₂ ⟶ z₁₂)
    (eM₁ : ∀ m : M, x₁ ⊙ₗ m ⟶ m ⊙ᵣ y₁) (eM₂ : ∀ m : M, x₂ ⊙ₗ m ⟶ m ⊙ᵣ y₂)
    (eM₁₂ : ∀ m : M, x₁₂ ⊙ₗ m ⟶ m ⊙ᵣ y₁₂)
    (hM : ∀ m : M, eM₁₂ m = (dC ⊵ₗ m) ≫ (αₗ x₁ x₂ m).hom ≫ (x₁ ⊴ₗ eM₂ m) ≫
      (BimoduleCategory.middleAssocIso x₁ m y₂).inv ≫ (eM₁ m ⊵ᵣ y₂) ≫ (αᵣ m y₁ y₂).inv ≫
        (m ⊴ᵣ mD))
    (eN₁ : ∀ n : N, y₁ ⊙ₗ n ⟶ n ⊙ᵣ z₁) (eN₂ : ∀ n : N, y₂ ⊙ₗ n ⟶ n ⊙ᵣ z₂)
    (eN₁₂ : ∀ n : N, y₁₂ ⊙ₗ n ⟶ n ⊙ᵣ z₁₂)
    (hN : ∀ n : N, eN₁₂ n = (dD ⊵ₗ n) ≫ (αₗ y₁ y₂ n).hom ≫ (y₁ ⊴ₗ eN₂ n) ≫
      (BimoduleCategory.middleAssocIso y₁ n z₂).inv ≫ (eN₁ n ⊵ᵣ z₂) ≫ (αᵣ n z₁ z₂).inv ≫
        (n ⊴ᵣ mE))
    (t₁ : ∀ q : P, x₁ ⊙ₗ q ⟶ q ⊙ᵣ z₁)
    (ht₁ : ∀ {q q' : P} (f : q ⟶ q'), (x₁ ⊴ₗ f) ≫ t₁ q' = t₁ q ≫ (f ⊵ᵣ z₁))
    (hp₁ : ∀ (m : M) (n : N),
      t₁ ((F.functor.obj m).obj n) = pureCentering F (eM₁ m) (eN₁ n))
    (t₂ : ∀ q : P, x₂ ⊙ₗ q ⟶ q ⊙ᵣ z₂)
    (ht₂ : ∀ {q q' : P} (f : q ⟶ q'), (x₂ ⊴ₗ f) ≫ t₂ q' = t₂ q ≫ (f ⊵ᵣ z₂))
    (hp₂ : ∀ (m : M) (n : N),
      t₂ ((F.functor.obj m).obj n) = pureCentering F (eM₂ m) (eN₂ n))
    (t₁₂ : ∀ q : P, x₁₂ ⊙ₗ q ⟶ q ⊙ᵣ z₁₂)
    (ht₁₂ : ∀ {q q' : P} (f : q ⟶ q'), (x₁₂ ⊴ₗ f) ≫ t₁₂ q' = t₁₂ q ≫ (f ⊵ᵣ z₁₂))
    (hp₁₂ : ∀ (m : M) (n : N),
      t₁₂ ((F.functor.obj m).obj n) = pureCentering F (eM₁₂ m) (eN₁₂ n))
    (q : P) :
    t₁₂ q = (dC ⊵ₗ q) ≫ (αₗ x₁ x₂ q).hom ≫ (x₁ ⊴ₗ t₂ q) ≫
      (BimoduleCategory.middleAssocIso x₁ q z₂).inv ≫ (t₁ q ⊵ᵣ z₂) ≫ (αᵣ q z₁ z₂).inv ≫
        (q ⊴ᵣ mE) := by
  have := hU.isLocallyPresentable
  let a : (MonoidalLeftAction.curriedAction C P).obj x₁₂ ⟶
      (MonoidalRightAction.curriedAction E P).obj z₁₂ :=
    { app := t₁₂
      naturality := fun q q' f => ht₁₂ f }
  let b : (MonoidalLeftAction.curriedAction C P).obj x₁₂ ⟶
      (MonoidalRightAction.curriedAction E P).obj z₁₂ :=
    { app := fun q => (dC ⊵ₗ q) ≫ (αₗ x₁ x₂ q).hom ≫ (x₁ ⊴ₗ t₂ q) ≫
        (BimoduleCategory.middleAssocIso x₁ q z₂).inv ≫ (t₁ q ⊵ᵣ z₂) ≫ (αᵣ q z₁ z₂).inv ≫
          (q ⊴ᵣ mE)
      naturality := fun q q' f => tensor_composite_naturality dC mE t₁ ht₁ t₂ ht₂ f }
  have h := hU.natTrans_ext (hl x₁₂) (hr z₁₂) a b (fun m n => by
    change t₁₂ ((F.functor.obj m).obj n) = (dC ⊵ₗ _) ≫ (αₗ x₁ x₂ _).hom ≫ (x₁ ⊴ₗ t₂ _) ≫
      (BimoduleCategory.middleAssocIso x₁ _ z₂).inv ≫ (t₁ _ ⊵ᵣ z₂) ≫ (αᵣ _ z₁ z₂).inv ≫
        (_ ⊴ᵣ mE)
    rw [hp₁₂, hp₁, hp₂]
    exact pureCentering_tensor hF m n dC mD dD hD mE (eM₁ m) (eM₂ m) (eM₁₂ m) (hM m) (eN₁ n)
      (eN₂ n) (eN₁₂ n) (hN n))
  exact congrArg (fun s => s.app q) h

end Universal

end PrTensorLemmas
