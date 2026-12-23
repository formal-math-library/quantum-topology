import Canon.Lemmas.Semisimple.Completeness
import Mathlib.CategoryTheory.Products.Basic

/-!
# Natural transformations between biadditive functors on decomposed objects

Let `C₁` and `C₂` be preadditive categories in which every object is a finite direct sum of
members of the families `X₁ : I₁ → C₁` and `X₂ : I₂ → C₂`
(`CategoryTheory.Semisimple.Decomposition`), and let `P Q : C₁ × C₂ ⥤ E` be functors to a
preadditive category that are additive in each variable (`IsBiadditive`).

* `IsBiadditive.hom_ext_of_decomposition`: a morphism out of `P (Z₁, Z₂)` is determined by its
  composites with the images of the inclusions of the summands of `Z₁` and `Z₂`.
* `natTrans_ext_of_decomposition`: a natural transformation `P ⟶ Q` is determined by its
  components at the pairs `(X₁ i, X₂ j)`.
* `exists_natTrans_of_decomposition`: a family of morphisms `P (X₁ i, X₂ j) ⟶ Q (X₁ i, X₂ j)`
  that is natural with respect to the morphisms between members of the families is the
  restriction of a natural transformation `P ⟶ Q`.
* `exists_natIso_of_decomposition`: the same for families of isomorphisms and natural
  isomorphisms.
-/

namespace CategoryTheory.Semisimple

open Limits CategoryTheory.Prod

universe v₁ v₂ v₃ u₁ u₂ u₃ w₁ w₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Preadditive C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Preadditive C₂]
  {E : Type u₃} [Category.{v₃} E] [Preadditive E]

/-- A functor of two variables is biadditive when it is additive on morphisms in each variable
separately. -/
structure IsBiadditive (P : C₁ × C₂ ⥤ E) : Prop where
  /-- Additivity in the first variable. -/
  map_add_left {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} (f f' : Z₁ ⟶ Z₁') (g : Z₂ ⟶ Z₂') :
    P.map ((f + f') ×ₘ g) = P.map (f ×ₘ g) + P.map (f' ×ₘ g)
  /-- Additivity in the second variable. -/
  map_add_right {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} (f : Z₁ ⟶ Z₁') (g g' : Z₂ ⟶ Z₂') :
    P.map (f ×ₘ (g + g')) = P.map (f ×ₘ g) + P.map (f ×ₘ g')

namespace IsBiadditive

variable {P : C₁ × C₂ ⥤ E}

/-- A biadditive functor sends sums in the two variables to the double sum. -/
theorem map_sum_sum (hP : IsBiadditive P) {Z₁ Z₁' : C₁} {Z₂ Z₂' : C₂} {α β : Type*}
    (s : Finset α) (s' : Finset β) (f : α → (Z₁ ⟶ Z₁')) (g : β → (Z₂ ⟶ Z₂')) :
    P.map ((∑ a ∈ s, f a) ×ₘ (∑ b ∈ s', g b)) = ∑ a ∈ s, ∑ b ∈ s', P.map (f a ×ₘ g b) := by
  have h1 : ∀ g' : Z₂ ⟶ Z₂', P.map ((∑ a ∈ s, f a) ×ₘ g') = ∑ a ∈ s, P.map (f a ×ₘ g') :=
    fun g' => map_sum (AddMonoidHom.mk' (fun f' : Z₁ ⟶ Z₁' => P.map (f' ×ₘ g'))
      fun f' f'' => hP.map_add_left f' f'' g') f s
  have h2 : ∀ f' : Z₁ ⟶ Z₁', P.map (f' ×ₘ (∑ b ∈ s', g b)) = ∑ b ∈ s', P.map (f' ×ₘ g b) :=
    fun f' => map_sum (AddMonoidHom.mk' (fun g' : Z₂ ⟶ Z₂' => P.map (f' ×ₘ g'))
      fun g' g'' => hP.map_add_right f' g' g'') g s'
  rw [h1]
  exact Finset.sum_congr rfl fun a _ => h2 (f a)

variable {I₁ : Type w₁} {I₂ : Type w₂} {X₁ : I₁ → C₁} {X₂ : I₂ → C₂}

/-- The identity of the value of a biadditive functor at a pair of decomposed objects is the
sum of the images of the projections to the summands followed by the images of the
inclusions. -/
theorem sum_map_π_comp_map_ι (hP : IsBiadditive P) {Z₁ : C₁} {Z₂ : C₂}
    (D₁ : Decomposition X₁ Z₁) (D₂ : Decomposition X₂ Z₂) :
    ∑ a, ∑ b, P.map (D₁.π a ×ₘ D₂.π b) ≫ P.map (D₁.ι a ×ₘ D₂.ι b) = 𝟙 (P.obj (Z₁, Z₂)) := by
  rw [← P.map_id, prod_id, ← D₁.total, ← D₂.total, hP.map_sum_sum]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => (P.map_comp _ _).symm

/-- A morphism out of the value of a biadditive functor at a pair of decomposed objects is
determined by its composites with the images of the inclusions of the summands. -/
theorem hom_ext_of_decomposition (hP : IsBiadditive P) {Z₁ : C₁} {Z₂ : C₂}
    (D₁ : Decomposition X₁ Z₁) (D₂ : Decomposition X₂ Z₂) {W : E} {φ ψ : P.obj (Z₁, Z₂) ⟶ W}
    (h : ∀ a b, P.map (D₁.ι a ×ₘ D₂.ι b) ≫ φ = P.map (D₁.ι a ×ₘ D₂.ι b) ≫ ψ) : φ = ψ := by
  have key : ∀ χ : P.obj (Z₁, Z₂) ⟶ W,
      χ = ∑ a, ∑ b, P.map (D₁.π a ×ₘ D₂.π b) ≫ P.map (D₁.ι a ×ₘ D₂.ι b) ≫ χ := by
    intro χ
    conv_lhs => rw [← Category.id_comp χ, ← hP.sum_map_π_comp_map_ι D₁ D₂]
    simp only [Preadditive.sum_comp, Category.assoc]
  rw [key φ, key ψ]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by rw [h]

end IsBiadditive

variable {I₁ : Type w₁} {I₂ : Type w₂} {X₁ : I₁ → C₁} {X₂ : I₂ → C₂} {P Q : C₁ × C₂ ⥤ E}

/-- Two natural transformations between functors of two variables, the first of which is
biadditive, are equal as soon as they have the same components at the pairs of members of two
families of which every object is a finite direct sum. -/
theorem natTrans_ext_of_decomposition (h₁ : ∀ Z : C₁, Nonempty (Decomposition X₁ Z))
    (h₂ : ∀ Z : C₂, Nonempty (Decomposition X₂ Z)) (hP : IsBiadditive P) {τ τ' : P ⟶ Q}
    (h : ∀ i j, τ.app (X₁ i, X₂ j) = τ'.app (X₁ i, X₂ j)) : τ = τ' := by
  ext ⟨Z₁, Z₂⟩
  obtain ⟨D₁⟩ := h₁ Z₁
  obtain ⟨D₂⟩ := h₂ Z₂
  refine hP.hom_ext_of_decomposition D₁ D₂ fun a b => ?_
  rw [τ.naturality, τ'.naturality, h]

/-- **Extension of natural families.** Let every object of `C₁` and of `C₂` be a finite direct
sum of members of the families `X₁` and `X₂`, and let `P` and `Q` be biadditive functors on
`C₁ × C₂`. A family of morphisms `t i j : P (X₁ i, X₂ j) ⟶ Q (X₁ i, X₂ j)` that is natural
with respect to the morphisms between members of the families consists of the components of a
natural transformation `P ⟶ Q`. -/
theorem exists_natTrans_of_decomposition (h₁ : ∀ Z : C₁, Nonempty (Decomposition X₁ Z))
    (h₂ : ∀ Z : C₂, Nonempty (Decomposition X₂ Z)) (hP : IsBiadditive P) (hQ : IsBiadditive Q)
    (t : ∀ i j, P.obj (X₁ i, X₂ j) ⟶ Q.obj (X₁ i, X₂ j))
    (ht : ∀ {i i' : I₁} {j j' : I₂} (u : X₁ i ⟶ X₁ i') (v : X₂ j ⟶ X₂ j'),
      P.map (u ×ₘ v) ≫ t i' j' = t i j ≫ Q.map (u ×ₘ v)) :
    ∃ τ : P ⟶ Q, ∀ i j, τ.app (X₁ i, X₂ j) = t i j := by
  let D₁ : ∀ Z : C₁, Decomposition X₁ Z := fun Z => (h₁ Z).some
  let D₂ : ∀ Z : C₂, Decomposition X₂ Z := fun Z => (h₂ Z).some
  let app : ∀ Z : C₁ × C₂, P.obj Z ⟶ Q.obj Z := fun Z =>
    ∑ a, ∑ b, P.map ((D₁ Z.1).π a ×ₘ (D₂ Z.2).π b) ≫ t _ _ ≫
      Q.map ((D₁ Z.1).ι a ×ₘ (D₂ Z.2).ι b)
  have key : ∀ (Z₁ : C₁) (Z₂ : C₂) {i : I₁} {j : I₂} (u : X₁ i ⟶ Z₁) (v : X₂ j ⟶ Z₂),
      P.map (u ×ₘ v) ≫ app (Z₁, Z₂) = t i j ≫ Q.map (u ×ₘ v) := by
    intro Z₁ Z₂ i j u v
    calc P.map (u ×ₘ v) ≫ app (Z₁, Z₂)
        = ∑ a, ∑ b, t i j ≫ Q.map (((u ≫ (D₁ Z₁).π a) ≫ (D₁ Z₁).ι a) ×ₘ
            ((v ≫ (D₂ Z₂).π b) ≫ (D₂ Z₂).ι b)) := by
          simp only [app, Preadditive.comp_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          have e1 : P.map (u ×ₘ v) ≫ P.map ((D₁ Z₁).π a ×ₘ (D₂ Z₂).π b) =
              P.map ((u ≫ (D₁ Z₁).π a) ×ₘ (v ≫ (D₂ Z₂).π b)) := (P.map_comp _ _).symm
          have e2 : Q.map ((u ≫ (D₁ Z₁).π a) ×ₘ (v ≫ (D₂ Z₂).π b)) ≫
                Q.map ((D₁ Z₁).ι a ×ₘ (D₂ Z₂).ι b) =
              Q.map (((u ≫ (D₁ Z₁).π a) ≫ (D₁ Z₁).ι a) ×ₘ ((v ≫ (D₂ Z₂).π b) ≫ (D₂ Z₂).ι b)) :=
            (Q.map_comp _ _).symm
          rw [← Category.assoc, e1, ← Category.assoc, ht, Category.assoc, e2]
      _ = t i j ≫ Q.map (u ×ₘ v) := by
          simp only [← Preadditive.comp_sum]
          rw [← hQ.map_sum_sum, (D₁ Z₁).comp_total, (D₂ Z₂).comp_total]
  refine ⟨{ app := app, naturality := ?_ }, fun i j => ?_⟩
  · rintro ⟨Z₁, Z₂⟩ ⟨Z₁', Z₂'⟩ ⟨f, g⟩
    refine hP.hom_ext_of_decomposition (D₁ Z₁) (D₂ Z₂) fun a b => ?_
    have e1 : P.map ((D₁ Z₁).ι a ×ₘ (D₂ Z₂).ι b) ≫ P.map (X := (Z₁, Z₂)) (Y := (Z₁', Z₂')) (f, g) =
        P.map (((D₁ Z₁).ι a ≫ f) ×ₘ ((D₂ Z₂).ι b ≫ g)) := (P.map_comp _ _).symm
    have e2 : Q.map ((D₁ Z₁).ι a ×ₘ (D₂ Z₂).ι b) ≫ Q.map (X := (Z₁, Z₂)) (Y := (Z₁', Z₂')) (f, g) =
        Q.map (((D₁ Z₁).ι a ≫ f) ×ₘ ((D₂ Z₂).ι b ≫ g)) := (Q.map_comp _ _).symm
    rw [← Category.assoc, e1, key, ← Category.assoc, key, Category.assoc, e2]
  · have h := key (X₁ i) (X₂ j) (𝟙 _) (𝟙 _)
    rwa [← prod_id, P.map_id, Q.map_id, Category.id_comp, Category.comp_id] at h

/-- **Extension of natural families of isomorphisms.** Let every object of `C₁` and of `C₂` be
a finite direct sum of members of the families `X₁` and `X₂`, and let `P` and `Q` be biadditive
functors on `C₁ × C₂`. A family of isomorphisms `t i j : P (X₁ i, X₂ j) ≅ Q (X₁ i, X₂ j)` that
is natural with respect to the morphisms between members of the families consists of the
components of a natural isomorphism `P ≅ Q`. -/
theorem exists_natIso_of_decomposition (h₁ : ∀ Z : C₁, Nonempty (Decomposition X₁ Z))
    (h₂ : ∀ Z : C₂, Nonempty (Decomposition X₂ Z)) (hP : IsBiadditive P) (hQ : IsBiadditive Q)
    (t : ∀ i j, P.obj (X₁ i, X₂ j) ≅ Q.obj (X₁ i, X₂ j))
    (ht : ∀ {i i' : I₁} {j j' : I₂} (u : X₁ i ⟶ X₁ i') (v : X₂ j ⟶ X₂ j'),
      P.map (u ×ₘ v) ≫ (t i' j').hom = (t i j).hom ≫ Q.map (u ×ₘ v)) :
    ∃ τ : P ≅ Q, ∀ i j, τ.hom.app (X₁ i, X₂ j) = (t i j).hom := by
  obtain ⟨τ, hτ⟩ := exists_natTrans_of_decomposition h₁ h₂ hP hQ (fun i j => (t i j).hom) ht
  obtain ⟨τ', hτ'⟩ := exists_natTrans_of_decomposition h₁ h₂ hQ hP (fun i j => (t i j).inv)
    fun {i i' j j'} u v => by
      rw [← cancel_epi (t i j).hom, ← Category.assoc, ← ht, Category.assoc, Iso.hom_inv_id,
        Category.comp_id, Iso.hom_inv_id_assoc]
  refine ⟨⟨τ, τ', ?_, ?_⟩, hτ⟩
  · refine natTrans_ext_of_decomposition h₁ h₂ hP fun i j => ?_
    rw [NatTrans.comp_app, hτ, hτ', Iso.hom_inv_id, NatTrans.id_app]
  · refine natTrans_ext_of_decomposition h₁ h₂ hQ fun i j => ?_
    rw [NatTrans.comp_app, hτ, hτ', Iso.inv_hom_id, NatTrans.id_app]

end CategoryTheory.Semisimple
