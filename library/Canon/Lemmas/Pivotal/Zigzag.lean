/-
Zigzags in a monoidal category: an object `X` with a right dual `Y`, bent `k` times to and fro,
with the arcs that close the bends from below and from above, and the value of a ribbon category
on a kink.
-/
import Canon.TensorCat.Ribbon
import Canon.Lemmas.Pivotal.Ribbon

/-!
# Zigzags

Let `Y` be a right dual of an object `X` of a monoidal category. The object
`X ⊗ (Y ⊗ X) ⊗ ⋯ ⊗ (Y ⊗ X)` with `k` factors `Y ⊗ X` is the strand `X` bent `k` times to and fro;
`k` coevaluations, one below each of the pairs of factors `X ⊗ Y`, and `k` evaluations, one above
each of the pairs `Y ⊗ X`, join its factors to one strand.

## Main definitions and results

* `Pivotal.zigzagObj X Y k`, `Pivotal.zigzagCups X Y k`, `Pivotal.zigzagCaps X Y k`.
* `Pivotal.zigzagCups_comp_zigzagCaps`: the arcs below followed by the arcs above are the
  identity of `X`.
* `Pivotal.zigzagCups_succ_comp_zigzagCaps_succ`: a morphism on the first `2k + 1` factors of a
  zigzag with `k + 1` bends closes up as it does in the zigzag with `k` bends.
* `Pivotal.coevaluation_comp_braiding_comp_braiding`: in a ribbon category, the double braiding of
  an object with its dual, on top of the coevaluation, is two inverse twists.
-/

open CategoryTheory MonoidalCategory

namespace Pivotal

universe v u

section Zigzag

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] (X Y : C) [ExactPairing X Y]

/-- The object `X ⊗ (Y ⊗ X) ⊗ ⋯ ⊗ (Y ⊗ X)` with `k` factors `Y ⊗ X`, bracketed from the left. -/
def zigzagObj : ℕ → C
  | 0 => X
  | k + 1 => zigzagObj k ⊗ (Y ⊗ X)

/-- The lower arcs of a zigzag with `k` bends: the morphism from `X` to
`X ⊗ (Y ⊗ X) ⊗ ⋯ ⊗ (Y ⊗ X)` made of `k` coevaluations. With the factors numbered from `0`, for
each `j < k` a coevaluation of `X` and `Y` lands in the factors `2j` and `2j + 1`, and the source
`X` goes to the last factor, the factor `2k`. -/
def zigzagCups : (k : ℕ) → (X ⟶ zigzagObj X Y k)
  | 0 => 𝟙 X
  | k + 1 => (λ_ X).inv ≫ (η_ X Y ≫ zigzagCups k ▷ Y) ▷ X ≫ (α_ (zigzagObj X Y k) Y X).hom

/-- The upper arcs of a zigzag with `k` bends: the morphism from
`X ⊗ (Y ⊗ X) ⊗ ⋯ ⊗ (Y ⊗ X)` to `X` made of `k` evaluations. With the factors numbered from `0`,
for each `0 < j ≤ k` an evaluation of `X` and `Y` takes the factors `2j - 1` and `2j`, and the
factor `0` goes to the target `X`. -/
def zigzagCaps : (k : ℕ) → (zigzagObj X Y k ⟶ X)
  | 0 => 𝟙 X
  | k + 1 => (zigzagCaps k ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom

/-- An endomorphism of `X` slides out of a bend: this is the zigzag identity. -/
theorem coevaluation_comp_whiskerRight_comp_evaluation (h : X ⟶ X) :
    (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ h ▷ (Y ⊗ X) ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom = h := by
  rw [← whisker_exchange_assoc, rightUnitor_naturality]
  have z := ExactPairing.evaluation_coevaluation X Y
  calc (λ_ X).inv ≫ η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y ≫ (ρ_ X).hom ≫ h
      = (λ_ X).inv ≫ (η_ X Y ▷ X ≫ (α_ X Y X).hom ≫ X ◁ ε_ X Y) ≫ (ρ_ X).hom ≫ h := by
        simp only [Category.assoc]
    _ = h := by
        rw [z]
        simp

/-- A morphism on the first `2k + 1` factors of a zigzag with `k + 1` bends, beside the last two
factors, closes up to the same endomorphism of `X` as it does in the zigzag with `k` bends: the
last bend is pulled straight. -/
theorem zigzagCups_succ_comp_zigzagCaps_succ (k : ℕ) (g : zigzagObj X Y k ⟶ zigzagObj X Y k) :
    zigzagCups X Y (k + 1) ≫ g ▷ (Y ⊗ X) ≫ zigzagCaps X Y (k + 1) =
      zigzagCups X Y k ≫ g ≫ zigzagCaps X Y k := by
  refine Eq.trans ?_ (coevaluation_comp_whiskerRight_comp_evaluation X Y
    (zigzagCups X Y k ≫ g ≫ zigzagCaps X Y k))
  show ((λ_ X).inv ≫ (η_ X Y ≫ zigzagCups X Y k ▷ Y) ▷ X ≫ (α_ (zigzagObj X Y k) Y X).hom) ≫
    g ▷ (Y ⊗ X) ≫ (zigzagCaps X Y k ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom = _
  simp only [comp_whiskerRight, Category.assoc, associator_naturality_left_assoc, tensorHom_def]

/-- The lower arcs of a zigzag followed by its upper arcs are the identity of `X`: the zigzag is
pulled straight. -/
theorem zigzagCups_comp_zigzagCaps : ∀ k : ℕ, zigzagCups X Y k ≫ zigzagCaps X Y k = 𝟙 X
  | 0 => Category.comp_id _
  | k + 1 => by
    have h := zigzagCups_succ_comp_zigzagCaps_succ X Y k (𝟙 _)
    refine Eq.trans (congrArg (fun f => zigzagCups X Y (k + 1) ≫ f) ?_)
      (h.trans ((congrArg (fun f => zigzagCups X Y k ≫ f) (Category.id_comp _)).trans
        (zigzagCups_comp_zigzagCaps k)))
    exact ((congrArg (fun f => f ≫ zigzagCaps X Y (k + 1)) (id_whiskerRight _ _)).trans
      (Category.id_comp _)).symm

/-- A kink at the bottom of a zigzag with one bend: an endomorphism `d` of `X ⊗ Y` on the first
two strands that the lower arc turns into `t` on the first strand alone leaves `t` on the
straightened strand. -/
theorem zigzagCups_one_comp_whiskerRight_comp_zigzagCaps_one (d : X ⊗ Y ⟶ X ⊗ Y) (t : X ⟶ X)
    (h : η_ X Y ≫ d = η_ X Y ≫ t ▷ Y) :
    zigzagCups X Y 1 ≫ ((α_ X Y X).inv ≫ d ▷ X ≫ (α_ X Y X).hom) ≫ zigzagCaps X Y 1 = t := by
  refine Eq.trans ?_ (coevaluation_comp_whiskerRight_comp_evaluation X Y t)
  show ((λ_ X).inv ≫ (η_ X Y ≫ 𝟙 X ▷ Y) ▷ X ≫ (α_ X Y X).hom) ≫
    ((α_ X Y X).inv ≫ d ▷ X ≫ (α_ X Y X).hom) ≫ (𝟙 X ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom = _
  have h' : (η_ X Y ≫ 𝟙 X ▷ Y) ▷ X ≫ d ▷ X = η_ X Y ▷ X ≫ (t ▷ Y) ▷ X := by
    rw [id_whiskerRight, Category.comp_id, ← comp_whiskerRight, h, comp_whiskerRight]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, id_tensorHom]
  rw [reassoc_of% h', associator_naturality_left_assoc]

/-- A kink at the top of a zigzag with one bend: an endomorphism `d` of `Y ⊗ X` on the last two
strands that the upper arc turns into `t` on the last strand alone leaves `t` on the
straightened strand. -/
theorem zigzagCups_one_comp_whiskerLeft_comp_zigzagCaps_one (d : Y ⊗ X ⟶ Y ⊗ X) (t : X ⟶ X)
    (h : d ≫ ε_ X Y = Y ◁ t ≫ ε_ X Y) :
    zigzagCups X Y 1 ≫ X ◁ d ≫ zigzagCaps X Y 1 = t := by
  show ((λ_ X).inv ≫ (η_ X Y ≫ 𝟙 X ▷ Y) ▷ X ≫ (α_ X Y X).hom) ≫ X ◁ d ≫
    (𝟙 X ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom = _
  have h' : X ◁ d ≫ X ◁ ε_ X Y = X ◁ (Y ◁ t) ≫ X ◁ ε_ X Y := by
    rw [← MonoidalCategory.whiskerLeft_comp, h, MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, id_tensorHom, id_whiskerRight, Category.comp_id]
  rw [reassoc_of% h', ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  have z := ExactPairing.evaluation_coevaluation X Y
  rw [reassoc_of% z]
  simp

/-- Two kinks of a zigzag with one bend: an endomorphism `d` of `X ⊗ Y` on the first two strands
that the lower arc turns into `t` on the first strand alone, followed by an endomorphism `d'` of
`Y ⊗ X` on the last two strands that the upper arc turns into `t'` on the last strand alone,
leaves `t'` and then `t` on the straightened strand. -/
theorem zigzagCups_one_comp_whiskerRight_comp_whiskerLeft_comp_zigzagCaps_one
    (d : X ⊗ Y ⟶ X ⊗ Y) (t : X ⟶ X) (h : η_ X Y ≫ d = η_ X Y ≫ t ▷ Y)
    (d' : Y ⊗ X ⟶ Y ⊗ X) (t' : X ⟶ X) (h' : d' ≫ ε_ X Y = Y ◁ t' ≫ ε_ X Y) :
    zigzagCups X Y 1 ≫ ((α_ X Y X).inv ≫ d ▷ X ≫ (α_ X Y X).hom) ≫ X ◁ d' ≫
      zigzagCaps X Y 1 = t' ≫ t := by
  show ((λ_ X).inv ≫ (η_ X Y ≫ 𝟙 X ▷ Y) ▷ X ≫ (α_ X Y X).hom) ≫
    ((α_ X Y X).inv ≫ d ▷ X ≫ (α_ X Y X).hom) ≫ X ◁ d' ≫ (𝟙 X ⊗ₘ ε_ X Y) ≫ (ρ_ X).hom = _
  have h₁ : (η_ X Y ≫ 𝟙 X ▷ Y) ▷ X ≫ d ▷ X = η_ X Y ▷ X ≫ (t ▷ Y) ▷ X := by
    rw [id_whiskerRight, Category.comp_id, ← comp_whiskerRight, h, comp_whiskerRight]
  have h₂ : X ◁ d' ≫ X ◁ ε_ X Y = X ◁ (Y ◁ t') ≫ X ◁ ε_ X Y := by
    rw [← MonoidalCategory.whiskerLeft_comp, h', MonoidalCategory.whiskerLeft_comp]
  simp only [Category.assoc, Iso.hom_inv_id_assoc, id_tensorHom]
  rw [reassoc_of% h₁, reassoc_of% h₂, associator_naturality_left_assoc,
    ← whisker_exchange_assoc, ← associator_naturality_right_assoc, ← whisker_exchange_assoc,
    ← leftUnitor_inv_naturality_assoc]
  exact congrArg (fun f => t' ≫ f) (coevaluation_comp_whiskerRight_comp_evaluation X Y t)

end Zigzag

section Ribbon

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C] {θ : 𝟭 C ≅ 𝟭 C}

/-- In a ribbon category the coevaluation of an object turns the double braiding of the object
with its dual into two inverse twists of the object. -/
theorem coevaluation_comp_braiding_comp_braiding (hθ : TensorCat.IsRibbon θ) (X : C) :
    η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom =
      η_ X Xᘁ ≫ (θ.inv.app X ≫ θ.inv.app X) ▷ Xᘁ := by
  obtain ⟨a, a', b, b', ha, ha', hb, hb', haa, hbb⟩ : ∃ (a a' : X ⟶ X) (b b' : Xᘁ ⟶ Xᘁ),
      a = θ.hom.app X ∧ a' = θ.inv.app X ∧ b = θ.hom.app Xᘁ ∧ b' = θ.inv.app Xᘁ ∧
        a ≫ a' = 𝟙 X ∧ b ≫ b' = 𝟙 Xᘁ :=
    ⟨_, _, _, _, rfl, rfl, rfl, rfl, θ.hom_inv_id_app X, θ.hom_inv_id_app Xᘁ⟩
  have n : η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom ≫ (a ⊗ₘ b) = η_ X Xᘁ := by
    have n := θ.hom.naturality (η_ X Xᘁ)
    rw [hθ.1.app_unit, hθ.1 X Xᘁ] at n
    rw [ha, hb]
    simpa using n
  have m : η_ X Xᘁ ≫ X ◁ b = η_ X Xᘁ ≫ a ▷ Xᘁ := by
    rw [ha, hb, ← hθ.2 X]
    exact coevaluation_comp_rightAdjointMate (θ.hom.app X)
  rw [← ha']
  have m' : η_ X Xᘁ ≫ X ◁ b' = η_ X Xᘁ ≫ a' ▷ Xᘁ := by
    calc η_ X Xᘁ ≫ X ◁ b' = η_ X Xᘁ ≫ (a ▷ Xᘁ ≫ a' ▷ Xᘁ) ≫ X ◁ b' := by
          rw [← comp_whiskerRight, haa, id_whiskerRight, Category.id_comp]
      _ = (η_ X Xᘁ ≫ a ▷ Xᘁ) ≫ X ◁ b' ≫ a' ▷ Xᘁ := by
          rw [Category.assoc, Category.assoc, ← whisker_exchange]
      _ = (η_ X Xᘁ ≫ X ◁ b) ≫ X ◁ b' ≫ a' ▷ Xᘁ := by rw [m]
      _ = η_ X Xᘁ ≫ a' ▷ Xᘁ := by
          rw [Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hbb,
            MonoidalCategory.whiskerLeft_id, Category.id_comp]
  calc η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom
      = (η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom ≫ (a ⊗ₘ b)) ≫ (a' ⊗ₘ b') := by
        simp only [Category.assoc, tensorHom_comp_tensorHom, haa, hbb, id_tensorHom_id,
          Category.comp_id]
    _ = η_ X Xᘁ ≫ (a' ⊗ₘ b') := by rw [n]
    _ = η_ X Xᘁ ≫ X ◁ b' ≫ a' ▷ Xᘁ := by rw [tensorHom_def']
    _ = η_ X Xᘁ ≫ (a' ≫ a') ▷ Xᘁ := by rw [reassoc_of% m', comp_whiskerRight]

/-- In a ribbon category the coevaluation of an object turns the inverse of the double braiding
of the object with its dual into two twists of the object. -/
theorem coevaluation_comp_braiding_inv_comp_braiding_inv (hθ : TensorCat.IsRibbon θ) (X : C) :
    η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ (β_ X Xᘁ).inv =
      η_ X Xᘁ ≫ (θ.hom.app X ≫ θ.hom.app X) ▷ Xᘁ := by
  have h := coevaluation_comp_braiding_comp_braiding hθ X
  obtain ⟨t, t', ht, ht', htt⟩ : ∃ t t' : X ⟶ X, t = θ.hom.app X ≫ θ.hom.app X ∧
      t' = θ.inv.app X ≫ θ.inv.app X ∧ t' ≫ t = 𝟙 X :=
    ⟨_, _, rfl, rfl, by simp⟩
  rw [← ht'] at h
  rw [← ht]
  have hc : t ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom =
      (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom ≫ t ▷ Xᘁ := by
    rw [BraidedCategory.braiding_naturality_left_assoc, BraidedCategory.braiding_naturality_right]
  calc η_ X Xᘁ ≫ (β_ Xᘁ X).inv ≫ (β_ X Xᘁ).inv
      = (η_ X Xᘁ ≫ t' ▷ Xᘁ ≫ t ▷ Xᘁ) ≫ (β_ Xᘁ X).inv ≫ (β_ X Xᘁ).inv := by
        rw [← comp_whiskerRight, htt, id_whiskerRight, Category.comp_id]
    _ = (η_ X Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom) ≫ t ▷ Xᘁ ≫
          (β_ Xᘁ X).inv ≫ (β_ X Xᘁ).inv := by
        rw [h]
        simp only [Category.assoc]
    _ = η_ X Xᘁ ≫ (t ▷ Xᘁ ≫ (β_ X Xᘁ).hom ≫ (β_ Xᘁ X).hom) ≫
          (β_ Xᘁ X).inv ≫ (β_ X Xᘁ).inv := by
        rw [hc]
        simp only [Category.assoc]
    _ = η_ X Xᘁ ≫ t ▷ Xᘁ := by
        simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.hom_inv_id, Category.comp_id]

/-- In a ribbon category the evaluation of an object turns the double braiding of the dual with
the object into two inverse twists of the object. -/
theorem braiding_comp_braiding_comp_evaluation (hθ : TensorCat.IsRibbon θ) (X : C) :
    (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ =
      Xᘁ ◁ (θ.inv.app X ≫ θ.inv.app X) ≫ ε_ X Xᘁ := by
  obtain ⟨a, a', b, ha, ha', hb, haa⟩ : ∃ (a a' : X ⟶ X) (b : Xᘁ ⟶ Xᘁ),
      a = θ.hom.app X ∧ a' = θ.inv.app X ∧ b = θ.hom.app Xᘁ ∧ a' ≫ a = 𝟙 X :=
    ⟨_, _, _, rfl, rfl, rfl, θ.inv_hom_id_app X⟩
  have n : (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ (b ⊗ₘ a) ≫ ε_ X Xᘁ = ε_ X Xᘁ := by
    have n := θ.hom.naturality (ε_ X Xᘁ)
    rw [hθ.1.app_unit, hθ.1 Xᘁ X] at n
    rw [ha, hb]
    simpa using n.symm
  have m : b ▷ X ≫ ε_ X Xᘁ = Xᘁ ◁ a ≫ ε_ X Xᘁ := by
    rw [ha, hb, ← hθ.2 X]
    exact rightAdjointMate_comp_evaluation (θ.hom.app X)
  rw [← ha']
  have hc : ∀ s : X ⟶ X, Xᘁ ◁ s ≫ (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom =
      (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ s := by
    intro s
    rw [BraidedCategory.braiding_naturality_right_assoc, BraidedCategory.braiding_naturality_left]
  have n' : (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ (a ≫ a) ≫ ε_ X Xᘁ = ε_ X Xᘁ := by
    calc (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ (a ≫ a) ≫ ε_ X Xᘁ
        = (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ a ≫ Xᘁ ◁ a ≫ ε_ X Xᘁ := by
          rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
      _ = (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ Xᘁ ◁ a ≫ b ▷ X ≫ ε_ X Xᘁ := by rw [m]
      _ = (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ (b ⊗ₘ a) ≫ ε_ X Xᘁ := by
          rw [tensorHom_def', Category.assoc]
      _ = ε_ X Xᘁ := n
  calc (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom ≫ ε_ X Xᘁ
      = Xᘁ ◁ (a' ≫ a') ≫ (Xᘁ ◁ (a ≫ a) ≫ (β_ Xᘁ X).hom ≫ (β_ X Xᘁ).hom) ≫ ε_ X Xᘁ := by
        rw [← Category.assoc (Xᘁ ◁ (a' ≫ a')), ← Category.assoc (Xᘁ ◁ (a' ≫ a')),
          ← MonoidalCategory.whiskerLeft_comp]
        have e : (a' ≫ a') ≫ a ≫ a = 𝟙 X := by
          rw [Category.assoc, reassoc_of% haa, haa]
        rw [e, MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc]
    _ = Xᘁ ◁ (a' ≫ a') ≫ ε_ X Xᘁ := by
        rw [hc, Category.assoc, Category.assoc, n']

end Ribbon

end Pivotal
