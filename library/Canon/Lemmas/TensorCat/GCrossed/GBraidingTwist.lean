import Canon.Lemmas.CategoryTheory.BraidedLoop
import Canon.Lemmas.FurtherTheory.CrossedRibbon.Traces
import Canon.Lemmas.TensorCat.GCrossed.GBraiding
import Canon.Lemmas.TensorCat.GCrossed.TwistDual

/-!
# The twist of a crossed braiding in the form of Turaev and Virelizier

The twist of a braided `G`-crossed pivotal category is the partial trace on the right of the crossed
braiding.  Turaev and Virelizier take the partial trace on the left of their braiding `τ`, which is
inverse to it.  The two twists are inverse to each other, and one is self-dual exactly when the
other is.

* `TensorCat.GBraiding.twist`: the twist `θ_X : X ⟶ φ_α X` of Turaev and Virelizier.
* `TensorCat.GBraiding.IsRibbon`: a `G`-ribbon category in their sense.
* `TensorCat.BraidedGCrossed.twist_gBraiding`: it is inverse to the twist of a braided `G`-crossed
  category.
* `TensorCat.BraidedGCrossed.isGRibbon_iff`: the two notions of `G`-ribbon categories agree.
-/

open CategoryTheory MonoidalCategory MulOpposite
open Functor.LaxMonoidal

universe w w' v u

noncomputable section

namespace TensorCat

section Pure

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- A morphism to an object with a dual is determined by its composite with the evaluation. -/
theorem whiskerLeft_evaluation_injective {A X P : C} [ExactPairing X P] :
    Function.Injective fun f : A ⟶ X => P ◁ f ≫ ε_ X P := by
  intro f f' h
  have key : ∀ f : A ⟶ X, f = (λ_ A).inv ≫ η_ X P ▷ A ≫ (α_ X P A).hom ≫ X ◁ (P ◁ f ≫ ε_ X P) ≫
      (ρ_ X).hom := fun f => by
    calc f = 𝟙 _ ⊗≫ f ⊗≫ (η_ X P ▷ X ⊗≫ X ◁ ε_ X P) ⊗≫ 𝟙 _ := by
          rw [ExactPairing.evaluation_coevaluation'']; monoidal
      _ = 𝟙 _ ⊗≫ (𝟙_ C ◁ f ≫ η_ X P ▷ X) ⊗≫ X ◁ ε_ X P ⊗≫ 𝟙 _ := by monoidal
      _ = _ := by rw [whisker_exchange]; monoidal
  rw [key f, key f']
  exact congrArg (fun t => (λ_ A).inv ≫ η_ X P ▷ A ≫ (α_ X P A).hom ≫ X ◁ t ≫ (ρ_ X).hom) h

/-- Closing the inverse of a crossing `c` on the left, when `c` and the crossing `d` slide past an
evaluation. -/
theorem leftPartialTrace_whiskerRight_evaluation {X X' Z Z' W W' : C} [ExactPairing X X']
    [ExactPairing X' X] [ExactPairing Z' Z] [ExactPairing W W'] [ExactPairing W' W]
    (c : X ⊗ Z ≅ W ⊗ X) (d : X ⊗ Z' ⟶ W' ⊗ X) (e : X ⟶ W) (he : Pivotal.MatesAgree X X' W W' e)
    (h : c.hom ▷ Z' ≫ (α_ W X Z').hom ≫ W ◁ d ≫ (α_ W W' X).inv ≫ ε_ W' W ▷ X ≫ (λ_ X).hom =
      (α_ X Z Z').hom ≫ X ◁ ε_ Z' Z ≫ (ρ_ X).hom) :
    Pivotal.leftPartialTrace X X' (e ▷ X ≫ c.inv) ▷ Z' ≫ ε_ Z' Z = d ≫ W' ◁ e ≫ ε_ W W' := by
  have h' : c.inv ▷ Z' ≫ (α_ X Z Z').hom ≫ X ◁ ε_ Z' Z ≫ (ρ_ X).hom =
      (α_ W X Z').hom ≫ W ◁ d ≫ (α_ W W' X).inv ≫ ε_ W' W ▷ X ≫ (λ_ X).hom := by
    rw [← h, ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp]
  have hm : Pivotal.leftMate X X' W W' e ▷ X ≫ ε_ X X' = W' ◁ e ≫ ε_ W W' := by
    have h₁ := Pivotal.rightMate_evaluation X X' W W' e
    rwa [he] at h₁
  rw [← hm]
  dsimp only [Pivotal.leftPartialTrace, Pivotal.leftMate]
  calc
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ X ▷ Z' ⊗≫ X' ◁ e ▷ X ▷ Z' ⊗≫ X' ◁ c.inv ▷ Z' ⊗≫
        (ε_ X X' ▷ (Z ⊗ Z') ≫ 𝟙_ C ◁ ε_ Z' Z) ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ X ▷ Z' ⊗≫ X' ◁ e ▷ X ▷ Z' ⊗≫
        X' ◁ (c.inv ▷ Z' ≫ (α_ X Z Z').hom ≫ X ◁ ε_ Z' Z ≫ (ρ_ X).hom) ⊗≫ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ η_ X' X ▷ (X ⊗ Z') ⊗≫ X' ◁ (e ▷ (X ⊗ Z') ≫ W ◁ d) ⊗≫ X' ◁ ε_ W' W ▷ X ⊗≫
        ε_ X X' ⊗≫ 𝟙 _ := by
      rw [h']; monoidal
    _ = 𝟙 _ ⊗≫ (η_ X' X ▷ (X ⊗ Z') ≫ (X' ⊗ X) ◁ d) ⊗≫ X' ◁ e ▷ (W' ⊗ X) ⊗≫
        X' ◁ ε_ W' W ▷ X ⊗≫ ε_ X X' ⊗≫ 𝟙 _ := by
      rw [← whisker_exchange]; monoidal
    _ = _ := by
      rw [← whisker_exchange]; monoidal

end Pure

variable {k : Type w} [Field k] {G : Type w'} [Group G] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.leftDualPairing

namespace GBraiding

variable {γ : Grading G C} {φ : GroupAction Gᵐᵒᵖ C}

/-- The twist `θ_X : X ⟶ φ_α X` of an object `X` of degree `α`: the partial trace on the left of the
braiding `τ_{X,X} : X ⊗ X ⟶ X ⊗ φ_α X`. -/
def twist (B : GBraiding k γ φ) (α : G) (X : C) (hX : γ.component α X) :
    X ⟶ (φ.F (op α)).obj X :=
  Pivotal.leftPartialTrace X (Xᘁ : C) (B.τ α X X hX).hom

/-- A `G`-ribbon category in the form of Turaev and Virelizier: duals have inverse degrees, the
crossing is by pivotal functors, and the twist is self-dual,
`(θ_X)* = (φ_0)_X* (φ_2(α⁻¹, α)_X⁻¹)* φ¹_{α⁻¹}(φ_α X) θ_{(φ_α X)*}` for `X` of degree `α`. -/
structure IsRibbon (B : GBraiding k γ φ) : Prop where
  /-- The dual of an object of degree `α` has degree `α⁻¹`. -/
  dual_mem : ∀ α X, γ.component α X → γ.component α⁻¹ (Xᘁ : C)
  /-- The crossing is by pivotal functors. -/
  isPivotalFunctor : ∀ α, IsPivotalFunctor (φ.F (op α))
  /-- The twist is self-dual. -/
  twist_dual : ∀ α X (hX : γ.component α X)
    (hY : γ.component α⁻¹ (((φ.F (op α)).obj X)ᘁ : C)),
    (B.twist α X hX)ᘁ = B.twist α⁻¹ _ hY ≫
      (mapRightDualIso (φ.F (op α⁻¹)) ((φ.F (op α)).obj X)).hom ≫
        ((φ.cancelIso (congrArg op (mul_inv_cancel α))).inv.app X)ᘁ

end GBraiding

namespace BraidedGCrossed

variable (S : BraidedGCrossed k G C) {a b : G}

/-- The isomorphism `T_a T_b X ≅ X`, for `a = b⁻¹`. -/
abbrev cancelObj (h : a * b = 1) (X : C) : (S.action.F a).obj ((S.action.F b).obj X) ≅ X :=
  (S.action.cancelIso h).app X

/-- The isomorphism `Y ⊗ T_b X ≅ X ⊗ Y`, for `Y` of degree `a = b⁻¹`. -/
def passIso (h : a * b = 1) (X Y : C) (hY : S.grading.component a Y) :
    Y ⊗ (S.action.F b).obj X ≅ X ⊗ Y :=
  S.braiding a Y hY ((S.action.F b).obj X) ≪≫ whiskerRightIso (S.cancelObj h X) Y

/-- The partial trace on the left of the inverse crossed braiding, `X ⟶ T_b X` for `X` of degree
`a = b⁻¹`. -/
def leftTwist (h : a * b = 1) (X : C) (hX : S.grading.component a X) :
    X ⟶ (S.action.F b).obj X :=
  Pivotal.leftPartialTrace X (Xᘁ : C) (S.passIso h X X hX).inv

/-- The pairing of `T_a(Zᘁ)` with `X`, where `Z = T_b X`. -/
def passPairing (h : a * b = 1) (X : C) :
    (S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ⊗ X ⟶ 𝟙_ C :=
  (S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ◁ (S.cancelObj h X).inv ≫
    μ (S.action.F a) (((S.action.F b).obj X)ᘁ : C) ((S.action.F b).obj X) ≫
      (S.action.F a).map (ε_ ((S.action.F b).obj X) (((S.action.F b).obj X)ᘁ : C)) ≫
        Functor.OplaxMonoidal.η (S.action.F a)

omit [PivotalCategoryB C] in
theorem passPairing_eq (h : a * b = 1) (X : C) : S.passPairing h X =
    (mapRightDualIso (S.action.F a) ((S.action.F b).obj X)).hom ▷ X ≫
      (((S.action.F a).obj ((S.action.F b).obj X))ᘁ : C) ◁ (S.cancelObj h X).inv ≫
        ε_ ((S.action.F a).obj ((S.action.F b).obj X)) _ := by
  rw [← whisker_exchange_assoc, mapRightDualIso_hom_evaluation]
  rfl

/-- The left twist followed by an evaluation. -/
theorem leftTwist_whiskerRight_evaluation (h : a * b = 1) (hF : IsPivotalFunctor (S.action.F a))
    {X : C} (hX : S.grading.component a X) :
    S.leftTwist h X hX ▷ (((S.action.F b).obj X)ᘁ : C) ≫
        ε_ (((S.action.F b).obj X)ᘁ : C) ((S.action.F b).obj X) =
      (S.braiding a X hX (((S.action.F b).obj X)ᘁ : C)).hom ≫ S.passPairing h X := by
  have hb := FurtherTheory.CrossedRibbon.braiding_evaluation S a hF hX ((S.action.F b).obj X)
  rw [passPairing_eq, ← Category.assoc]
  refine leftPartialTrace_whiskerRight_evaluation (S.braiding a X hX ((S.action.F b).obj X))
    ((S.braiding a X hX _).hom ≫ _ ▷ X) (S.cancelObj h X).inv (PivotalCategoryB.matesAgree _) ?_
  simpa only [MonoidalCategory.whiskerLeft_comp, Category.assoc] using hb

/-- The twist followed by the pairing is the inverse braiding followed by an evaluation. -/
theorem whiskerLeft_crossedTwist_passPairing (h : a * b = 1) {X : C}
    (hZ : S.grading.component a ((S.action.F b).obj X)) :
    (S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ◁
        (S.crossedTwist a _ hZ ≫ (S.cancelObj h X).hom) ≫ S.passPairing h X =
      (S.braiding a _ hZ (((S.action.F b).obj X)ᘁ : C)).inv ≫
        ε_ (((S.action.F b).obj X)ᘁ : C) ((S.action.F b).obj X) := by
  rw [← FurtherTheory.CrossedRibbon.whiskerLeft_twist_evaluation S a hZ, passPairing,
    ← MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  rfl

/-- The twist of `T_b X` followed by the left twist of `X` is the identity. -/
theorem crossedTwist_comp_leftTwist (h : a * b = 1) (hF : IsPivotalFunctor (S.action.F a)) {X : C}
    (hX : S.grading.component a X) (hZ : S.grading.component a ((S.action.F b).obj X)) :
    (S.crossedTwist a _ hZ ≫ (S.cancelObj h X).hom) ≫ S.leftTwist h X hX = 𝟙 _ := by
  apply RibbonCategory.whiskerRight_evaluation_injective (Y := (((S.action.F b).obj X)ᘁ : C))
  rw [comp_whiskerRight, Category.assoc, S.leftTwist_whiskerRight_evaluation h hF hX,
    reassoc_of% S.braiding_naturality_left a hZ hX, S.whiskerLeft_crossedTwist_passPairing h hZ,
    Iso.hom_inv_id_assoc, id_whiskerRight, Category.id_comp]

/-- The left twist of `X` followed by the twist of `T_b X` is the identity. -/
theorem leftTwist_comp_crossedTwist (h : a * b = 1) (hF : IsPivotalFunctor (S.action.F a)) {X : C}
    (hX : S.grading.component a X) (hZ : S.grading.component a ((S.action.F b).obj X)) :
    S.leftTwist h X hX ≫ S.crossedTwist a _ hZ ≫ (S.cancelObj h X).hom = 𝟙 _ := by
  have h₁ : (S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ◁ (S.leftTwist h X hX ≫
      S.crossedTwist a _ hZ ≫ (S.cancelObj h X).hom) ≫ S.passPairing h X = S.passPairing h X := by
    have hn := S.braiding_naturality_left a hX hZ (S.leftTwist h X hX)
      (((S.action.F b).obj X)ᘁ : C)
    rw [← Iso.eq_comp_inv, Category.assoc, ← Iso.inv_comp_eq] at hn
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc,
      S.whiskerLeft_crossedTwist_passPairing h hZ, ← reassoc_of% hn,
      S.leftTwist_whiskerRight_evaluation h hF hX, Iso.inv_hom_id_assoc]
  rw [← cancel_mono (S.cancelObj h X).inv, Category.id_comp]
  apply whiskerLeft_evaluation_injective (P := (((S.action.F a).obj ((S.action.F b).obj X))ᘁ : C))
  dsimp only
  simp only [passPairing_eq] at h₁
  rw [whisker_exchange_assoc, cancel_epi] at h₁
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc]
  exact h₁

/-- The left twist is an isomorphism, whose inverse is the twist of `T_b X`. -/
def leftTwistIso (h : a * b = 1) (hF : IsPivotalFunctor (S.action.F a)) (X : C)
    (hX : S.grading.component a X) (hZ : S.grading.component a ((S.action.F b).obj X)) :
    X ≅ (S.action.F b).obj X where
  hom := S.leftTwist h X hX
  inv := S.crossedTwist a _ hZ ≫ (S.cancelObj h X).hom
  hom_inv_id := S.leftTwist_comp_crossedTwist h hF hX hZ
  inv_hom_id := S.crossedTwist_comp_leftTwist h hF hX hZ

/-- **The two twists are inverse to each other**: the twist `X ⟶ φ_α X` of Turaev and Virelizier, for
`X` of degree `α`, is inverse to the crossed twist `φ_α X ⟶ T_α φ_α X ≅ X`, where
`φ_α = T_{α⁻¹}`. -/
theorem twist_gBraiding {α : G} (hF : IsPivotalFunctor (S.action.F α)) {X : C}
    (hX : S.grading.component α X) (hZ : S.grading.component α ((S.action.F α⁻¹).obj X)) :
    ∃ e : X ≅ (S.action.F α⁻¹).obj X, e.hom = S.gBraiding.twist α X hX ∧
      e.inv = S.crossedTwist α _ hZ ≫ (S.cancelObj (mul_inv_cancel α) X).hom :=
  ⟨S.leftTwistIso (mul_inv_cancel α) hF X hX hZ, rfl, rfl⟩

/-- The left twist is self-dual exactly when the twist is. -/
theorem leftTwist_dual_iff (h : a * b = 1) (h' : b * a = 1) (hF : IsPivotalFunctor (S.action.F a))
    (hF' : IsPivotalFunctor (S.action.F b)) {X : C} (hX : S.grading.component a X)
    (hZ : S.grading.component a ((S.action.F b).obj X))
    (hY : S.grading.component b (((S.action.F b).obj X)ᘁ : C))
    (hY' : S.grading.component b ((S.action.F a).obj (((S.action.F b).obj X)ᘁ : C))) :
    (S.leftTwist h X hX)ᘁ = S.leftTwist h' _ hY ≫
        (mapRightDualIso (S.action.F a) ((S.action.F b).obj X)).hom ≫ (S.cancelObj h X).invᘁ ↔
      (S.crossedTwist b _ hY' ≫ (S.cancelObj h' (((S.action.F b).obj X)ᘁ : C)).hom) ▷
          (S.action.F b).obj X ≫ ε_ ((S.action.F b).obj X) (((S.action.F b).obj X)ᘁ : C) =
        (S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ◁ S.crossedTwist a _ hZ ≫
          μ (S.action.F a) (((S.action.F b).obj X)ᘁ : C) ((S.action.F b).obj X) ≫
            (S.action.F a).map (ε_ ((S.action.F b).obj X) (((S.action.F b).obj X)ᘁ : C)) ≫
              Functor.OplaxMonoidal.η (S.action.F a) := by
  let θ := S.leftTwistIso h hF X hX hZ
  let θ' := S.leftTwistIso h' hF' (((S.action.F b).obj X)ᘁ : C) hY hY'
  have h₁ : (S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ◁ θ.inv ≫ S.passPairing h X =
      (S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ◁ S.crossedTwist a _ hZ ≫
        μ (S.action.F a) (((S.action.F b).obj X)ᘁ : C) ((S.action.F b).obj X) ≫
          (S.action.F a).map (ε_ ((S.action.F b).obj X) (((S.action.F b).obj X)ᘁ : C)) ≫
            Functor.OplaxMonoidal.η (S.action.F a) := by
    rw [passPairing, ← MonoidalCategory.whiskerLeft_comp_assoc]
    simp only [θ, leftTwistIso, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  have h₂ : ∀ t : X ⟶ (S.action.F b).obj X, tᘁ ▷ X ≫ ε_ X (Xᘁ : C) =
      (((S.action.F b).obj X)ᘁ : C) ◁ t ≫ ε_ ((S.action.F b).obj X) _ :=
    rightAdjointMate_comp_evaluation
  have h₃ : (θ'.hom ≫ (mapRightDualIso (S.action.F a) ((S.action.F b).obj X)).hom ≫
      (S.cancelObj h X).invᘁ) ▷ X ≫ ε_ X (Xᘁ : C) = θ'.hom ▷ X ≫ S.passPairing h X := by
    rw [passPairing_eq, comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc,
      rightAdjointMate_comp_evaluation]
  rw [← h₁]
  change θ.homᘁ = θ'.hom ≫ _ ↔ θ'.inv ▷ _ ≫ _ = _
  rw [← whiskerRight_comp_evaluation_injective.eq_iff, h₂, h₃, ← cancel_epi (θ'.inv ▷ X),
    ← comp_whiskerRight_assoc, Iso.inv_hom_id, id_whiskerRight, Category.id_comp,
    ← cancel_epi ((S.action.F a).obj (((S.action.F b).obj X)ᘁ : C) ◁ θ.inv),
    whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, Iso.inv_hom_id,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

omit [RightRigidCategory C] [PivotalCategoryB C] in
theorem cancelObj_hom (h : a * b = 1) (X : C) : (S.cancelObj h X).hom =
    (S.action.γ a b).hom.app X ≫ eqToHom (congrArg (fun m => (S.action.F m).obj X) h) ≫
      S.action.unitIso.hom.app X := by
  simp [GroupAction.cancelIso, GroupAction.mulIso, GroupAction.congrIso_hom_app]

omit [RightRigidCategory C] [PivotalCategoryB C] in
/-- The isomorphism `φ_a φ_b X ≅ X` of the crossing is that of the action. -/
theorem crossing_cancelIso_inv_app {p q : Gᵐᵒᵖ} (h : p * q = 1) (h' : (unop p)⁻¹ * (unop q)⁻¹ = 1)
    (X : C) : (S.action.crossing.cancelIso h).inv.app X = (S.cancelObj h' X).inv := by
  let T := S.action
  have hm : ∀ {p q r : Gᵐᵒᵖ} (h : p * q = r) (h' : (unop p)⁻¹ * (unop q)⁻¹ = (unop r)⁻¹) (Y : C),
      (T.crossing.mulIso h).hom.app Y = (T.mulIso h').hom.app Y := by
    intro p q r h h' Y
    subst h
    rw [GroupAction.mulIso_rfl]
    rfl
  have hh : (T.crossing.cancelIso h).app X = S.cancelObj h' X := by
    ext
    have := (T.crossing.isEquivalence q)
    apply (T.crossing.F q).map_injective
    have hqp : q * p = 1 := mul_eq_one_comm.1 h
    have h₁ := T.crossing.map_cancelIso h hqp (one_mul q) X
    have h₂ := T.map_cancelIso (a := (unop q)⁻¹) h' (mul_eq_one_comm.1 h') (one_mul _) X
    have key : ∀ c (_ : c = 1) (h₁ : (unop q)⁻¹ * (unop p)⁻¹ = c)
        (h₂ : c * (unop q)⁻¹ = (unop q)⁻¹),
        (T.mulIso h₁).hom.app ((T.F (unop q)⁻¹).obj X) ≫ (T.mulIso h₂).hom.app X =
          (T.mulIso (mul_eq_one_comm.1 h')).hom.app ((T.F (unop q)⁻¹).obj X) ≫
            (T.mulIso (one_mul (unop q)⁻¹)).hom.app X := by
      rintro _ rfl _ _
      rfl
    refine h₁.trans (Eq.trans ?_ h₂.symm)
    rw [hm hqp (by simpa using mul_eq_one_comm.1 h'), hm (one_mul q) (by simp)]
    exact key _ inv_one _ _
  exact congrArg Iso.inv hh

/-- The left twist is self-dual exactly when the twist is, for every object. -/
theorem forall_twist_dual_iff
    (hd : ∀ g X, S.grading.component g X → S.grading.component g⁻¹ (Xᘁ : C))
    (hF : ∀ g, IsPivotalFunctor (S.action.F g)) :
    (∀ α X (hX : S.grading.component α X)
      (hY : S.grading.component α⁻¹ (((S.action.F α⁻¹).obj X)ᘁ : C)),
      (S.leftTwist (mul_inv_cancel α) X hX)ᘁ = S.leftTwist (mul_inv_cancel α⁻¹) _ hY ≫
        (mapRightDualIso (S.action.F α⁻¹⁻¹) ((S.action.F α⁻¹).obj X)).hom ≫
          (S.cancelObj (inv_mul_cancel α⁻¹) X).invᘁ) ↔
    ∀ g X (hX : S.grading.component g X)
      (hY : S.grading.component g⁻¹ ((S.action.F g).obj (Xᘁ : C))),
      S.dualTwist g X hY ▷ X ≫ ε_ X (Xᘁ : C) =
        (S.action.F g).obj (Xᘁ : C) ◁ S.crossedTwist g X hX ≫ μ (S.action.F g) (Xᘁ : C) X ≫
          (S.action.F g).map (ε_ X (Xᘁ : C)) ≫ Functor.OplaxMonoidal.η (S.action.F g) := by
  have key : ∀ α X (hX : S.grading.component α X)
      (hY : S.grading.component α⁻¹ (((S.action.F α⁻¹).obj X)ᘁ : C))
      (hZ : S.grading.component α ((S.action.F α⁻¹).obj X))
      (hY' : S.grading.component α⁻¹ ((S.action.F α).obj (((S.action.F α⁻¹).obj X)ᘁ : C)))
      (β : G) (h₁ : α⁻¹ * β = 1) (h₂ : β * α⁻¹ = 1),
      (S.leftTwist (mul_inv_cancel α) X hX)ᘁ = S.leftTwist h₁ _ hY ≫
        (mapRightDualIso (S.action.F β) ((S.action.F α⁻¹).obj X)).hom ≫ (S.cancelObj h₂ X).invᘁ ↔
      S.dualTwist α _ hY' ▷ (S.action.F α⁻¹).obj X ≫ ε_ ((S.action.F α⁻¹).obj X) _ =
        (S.braiding α _ hZ (((S.action.F α⁻¹).obj X)ᘁ : C)).inv ≫
          ε_ (((S.action.F α⁻¹).obj X)ᘁ : C) ((S.action.F α⁻¹).obj X) := by
    intro α X hX hY hZ hY' β h₁ h₂
    obtain rfl : β = α := (eq_inv_of_mul_eq_one_left h₂).trans (inv_inv α)
    rw [S.leftTwist_dual_iff h₂ h₁ (hF _) (hF _) hX hZ hY hY', cancelObj_hom,
      ← FurtherTheory.CrossedRibbon.whiskerLeft_twist_evaluation S _ hZ]
    rfl
  have hm : ∀ g h X, S.grading.component h X → g * h * g⁻¹ = h →
      S.grading.component h ((S.action.F g).obj X) := fun g h X hX e => e ▸ S.map_component g h X hX
  constructor
  · intro h g Z hZ hY
    have hX := hm g g Z hZ (mul_inv_cancel_right g g)
    have hZ₁ := hm g⁻¹ g _ hX (by simp)
    have hY₁ := hm g g⁻¹ _ (hd g _ hZ₁) (by simp)
    have h₁ := (key g _ hX (hd g _ hZ₁) hZ₁ hY₁ _ _ _).1 (h g _ hX (hd g _ hZ₁))
    have := S.grading.monoidalPreadditive
    let u := S.cancelObj (inv_mul_cancel g) Z
    exact (S.dualTwist_whiskerRight_evaluation_of_cover g Z hZ hY (fun _ : Fin 1 => _)
      (fun _ => u.hom) (fun _ => u.inv) (by simp) (fun _ => hZ₁) (fun _ => hY₁)
      fun _ => h₁).trans (FurtherTheory.CrossedRibbon.whiskerLeft_twist_evaluation S g hZ).symm
  · intro h α X hX hY
    have hZ := hm α⁻¹ α X hX (by simp)
    have hY' := hm α α⁻¹ _ hY (by simp)
    exact (key α X hX hY hZ hY' _ _ _).2 ((h α _ hZ hY').trans
      (FurtherTheory.CrossedRibbon.whiskerLeft_twist_evaluation S α hZ))

/-- **The two notions of `G`-ribbon categories agree**: a braided `G`-crossed pivotal category is
`G`-ribbon exactly when the crossing `φ_α = T_{α⁻¹}` and the braiding `τ` of Turaev and Virelizier
that it gives are `G`-ribbon in their sense. -/
theorem isGRibbon_iff : S.IsGRibbon ↔ S.gBraiding.IsRibbon := by
  have hp : (∀ g, IsPivotalFunctor (S.action.F g)) ↔
      ∀ α, IsPivotalFunctor (S.action.crossing.F (op α)) :=
    ⟨fun h α => h α⁻¹, fun h g => inv_inv g ▸ h g⁻¹⟩
  refine ⟨fun h => ⟨h.dual_mem, hp.1 h.isPivotalFunctor, fun α X hX hY => ?_⟩,
    fun h => ⟨h.dual_mem, hp.2 h.isPivotalFunctor,
      (S.forall_twist_dual_iff h.dual_mem (hp.2 h.isPivotalFunctor)).1 fun α X hX hY => ?_⟩⟩
  · rw [S.crossing_cancelIso_inv_app _ (inv_mul_cancel α⁻¹)]
    exact (S.forall_twist_dual_iff h.dual_mem h.isPivotalFunctor).2 h.twist_dual α X hX hY
  · have h₁ := h.twist_dual α X hX hY
    rwa [S.crossing_cancelIso_inv_app _ (inv_mul_cancel α⁻¹)] at h₁

end BraidedGCrossed

end TensorCat
