import Canon.Other.Proofs.Lemmas.Category.Coend.JumpFamilies
import Canon.Other.Proofs.Lemmas.Category.Pattern.JumpCrossing
import Canon.Other.Proofs.Lemmas.Category.Pattern.Modules

/-!
# Modules over a pattern algebra from loops round the handles

Operations on the maps `x ⊗ y ⟶ N`, one for each handle and natural in both objects, which are
trivial at the unit, multiplicative, and commute according to the positions of their handles are
the jumps followed by exactly one action of the algebra of the pattern on `N`.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main definitions

* `Canon.loopFront`, `Canon.loopBeneath`: an operation on the first, or the second, of two factors.

## Main results

* `Canon.IsPatternAlgebra.existsUnique_action_of_loops`
-/

open CategoryTheory MonoidalCategory MonObj

noncomputable section

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

section Loops

variable {N : C} (θ : ∀ x y : C, (x ⊗ y ⟶ N) → (x ⊗ y ⟶ N))

/-- An operation on the first of two factors. -/
def loopFront (x y z : C) (f : (x ⊗ y) ⊗ z ⟶ N) : (x ⊗ y) ⊗ z ⟶ N :=
  (α_ x y z).hom ≫ θ x (y ⊗ z) ((α_ x y z).inv ≫ f)

variable [BraidedCategory C]

/-- An operation on the second of two factors, which passes beneath the first to the front and
back. -/
def loopBeneath (x y z : C) (f : (x ⊗ y) ⊗ z ⟶ N) : (x ⊗ y) ⊗ z ⟶ N :=
  (β_ y x).inv ▷ z ≫ loopFront θ y x z ((β_ y x).hom ▷ z ≫ f)

variable {c : CoendCowedge C} {θ} {γ : c.pt ⊗ N ⟶ N}
  (hθ : ∀ (V x : C) [ExactPairing V x] (y : C) (f : x ⊗ y ⟶ N), θ x y f = c.jumpApply γ V x f)

include hθ

omit [BraidedCategory C] in
theorem loopFront_eq (V x y z : C) [ExactPairing V x] (f : (x ⊗ y) ⊗ z ⟶ N) :
    loopFront θ x y z f =
      (c.pairJump V x ▷ y ≫ (α_ _ _ _).hom) ▷ z ≫ (α_ _ _ _).hom ≫ c.pt ◁ f ≫ γ := by
  rw [loopFront, hθ V, CoendCowedge.jumpApply]
  simp only [whiskerLeft_comp, Category.assoc]
  monoidal

theorem loopBeneath_eq (W x y z : C) [ExactPairing W y] (f : (x ⊗ y) ⊗ z ⟶ N) :
    loopBeneath θ x y z f =
      (x ◁ c.pairJump W y ≫ (α_ _ _ _).inv ≫ (β_ c.pt x).inv ▷ y ≫ (α_ _ _ _).hom) ▷ z ≫
        (α_ _ _ _).hom ≫ c.pt ◁ f ≫ γ := by
  have h : (β_ y x).inv ≫ c.pairJump W y ▷ x ≫ (α_ _ _ _).hom ≫ c.pt ◁ (β_ y x).hom =
      x ◁ c.pairJump W y ≫ (α_ _ _ _).inv ≫ (β_ c.pt x).inv ▷ y ≫ (α_ _ _ _).hom := by
    rw [← BraidedCategory.braiding_inv_naturality_right_assoc,
      BraidedCategory.braiding_tensor_left_inv]
    simp
  rw [loopBeneath, loopFront_eq hθ W, ← h]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
    associator_naturality_middle_assoc]

end Loops

variable [BraidedCategory C]

namespace CoendAlgebra

variable {F : CoendAlgebra C} {N : C} {θ θ' : ∀ x y : C, (x ⊗ y ⟶ N) → (x ⊗ y ⟶ N)}
  {γ γ' : F.pt ⊗ N ⟶ N}
  (hθ : ∀ (V x : C) [ExactPairing V x] (y : C) (f : x ⊗ y ⟶ N), θ x y f = F.jumpApply γ V x f)
  (hθ' : ∀ (V x : C) [ExactPairing V x] (y : C) (f : x ⊗ y ⟶ N),
    θ' x y f = F.jumpApply γ' V x f)

include hθ hθ'

/-- The second factor moved first, then the first. -/
theorem loopBeneath_loopFront (V x W y z : C) [ExactPairing V x] [ExactPairing W y]
    (f : (x ⊗ y) ⊗ z ⟶ N) :
    loopBeneath θ' x y z (loopFront θ x y z f) =
      F.doubleJump V x W y ▷ z ≫ (α_ _ _ _).hom ≫ (F.pt ⊗ F.pt) ◁ f ≫
        (α_ _ _ _).hom ≫ F.pt ◁ γ ≫ γ' := by
  rw [loopFront_eq hθ V, loopBeneath_eq hθ' W, CoendCowedge.doubleJump]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- The first factor moved first and staying in front, then the second. -/
theorem loopFront_loopBeneath (V x W y z : C) [ExactPairing V x] [ExactPairing W y]
    (f : (x ⊗ y) ⊗ z ⟶ N) :
    loopFront θ x y z (loopBeneath θ' x y z f) =
      F.jumpBeforeJump V x W y ▷ z ≫ (α_ _ _ _).hom ≫ (F.pt ⊗ F.pt) ◁ f ≫
        (α_ _ _ _).hom ≫ F.pt ◁ γ' ≫ γ := by
  rw [loopBeneath_eq hθ' W, loopFront_eq hθ V, CoendCowedge.jumpBeforeJump]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

/-- The first factor moved first, then passed by the second, which moves. -/
theorem loopFront_braiding_loopFront (V x W y z : C) [ExactPairing V x] [ExactPairing W y]
    (f : (y ⊗ x) ⊗ z ⟶ N) :
    loopFront θ x y z ((β_ x y).hom ▷ z ≫ loopFront θ' y x z f) =
      F.jumpThenJump V x W y ▷ z ≫ (α_ _ _ _).hom ≫ (F.pt ⊗ F.pt) ◁ f ≫
        (α_ _ _ _).hom ≫ F.pt ◁ γ' ≫ γ := by
  rw [loopFront_eq hθ' W, loopFront_eq hθ V, CoendCowedge.jumpThenJump]
  simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc]
  monoidal

variable [(tensorLeft N).IsLeftAdjoint]

/-- Loops round unlinked handles exchange the two actions by the braiding. -/
theorem unlinked_exchange (h : ∀ x y z f,
      loopFront θ x y z (loopBeneath θ' x y z f) = loopBeneath θ' x y z (loopFront θ x y z f)) :
    (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ ≫ γ' =
      (β_ F.pt F.pt).hom ▷ N ≫ (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ' ≫ γ :=
  F.hom_ext_of_doubleJump fun V x W y _ _ z f => by
    rw [← loopBeneath_loopFront hθ hθ' V x W y z f, ← h x y z f,
      loopFront_loopBeneath hθ hθ' V x W y z f, CoendCowedge.jumpBeforeJump_eq,
      comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]

/-- Loops round nested handles exchange the two actions by the nested crossing. -/
theorem nested_exchange {X : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hX : IsNestedCrossing F X)
    (h : ∀ x y z f, loopFront θ x y z ((β_ x y).hom ▷ z ≫ loopFront θ' y x z f) =
      loopBeneath θ' x y z (loopFront θ x y z ((β_ x y).hom ▷ z ≫ f))) :
    (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ ≫ γ' =
      X.hom ▷ N ≫ (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ' ≫ γ :=
  F.hom_ext_of_doubleJump fun V x W y _ _ z f => by
    obtain ⟨g, rfl⟩ : ∃ g, (β_ x y).hom ▷ z ≫ g = f :=
      ⟨(β_ x y).inv ▷ z ≫ f, by simp⟩
    rw [← loopBeneath_loopFront hθ hθ' V x W y z, ← h x y z g,
      loopFront_braiding_loopFront hθ hθ' V x W y z g, nested_eq hX]
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc]
    rw [← whisker_exchange_assoc, ← whisker_exchange_assoc]

/-- Loops round linked handles exchange the two actions by the linked crossing. -/
theorem linked_exchange {X : F.pt ⊗ F.pt ≅ F.pt ⊗ F.pt} (hX : IsLinkedCrossing F X)
    (h : ∀ x y z f,
      loopFront θ x y z ((β_ x y).hom ▷ z ≫ loopFront θ' y x z ((β_ y x).hom ▷ z ≫ f)) =
        loopBeneath θ' x y z (loopFront θ x y z f)) :
    (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ ≫ γ' =
      X.hom ▷ N ≫ (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ' ≫ γ :=
  F.hom_ext_of_doubleJump fun V x W y _ _ z f => by
    rw [← loopBeneath_loopFront hθ hθ' V x W y z f, ← h x y z f,
      loopFront_braiding_loopFront hθ hθ' V x W y z]
    have e := congrArg (fun t => t ▷ z ≫ (α_ _ _ _).hom ≫ (F.pt ⊗ F.pt) ◁ f ≫
      (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ' ≫ γ) (linked_eq hX V x W y)
    simp only [whiskerLeft_comp, comp_whiskerRight, Category.assoc,
      associator_naturality_middle_assoc, associator_naturality_left_assoc] at e ⊢
    rw [e, ← whisker_exchange_assoc]

end CoendAlgebra

namespace IsPatternAlgebra

variable {n : ℕ} {P : GluingPattern n} {F : CoendAlgebra C} {a : Mon C}
  {e : Fin n → (F.toMon ⟶ a)}

/-- Operations on the maps into `N`, one for each handle, which obey the relations of loops round
the handles, are the jumps followed by exactly one action of the algebra. -/
theorem existsUnique_action_of_loops (ha : IsPatternAlgebra P F a e) (N : C)
    [(tensorLeft N).IsLeftAdjoint] (θ : Fin n → ∀ x y : C, (x ⊗ y ⟶ N) → (x ⊗ y ⟶ N))
    (hx : ∀ i {x x' : C} (f : x ⟶ x') (y : C) (g : x' ⊗ y ⟶ N),
      θ i x y (f ▷ y ≫ g) = f ▷ y ≫ θ i x' y g)
    (hy : ∀ i (x : C) {y y' : C} (h : y ⟶ y') (g : x ⊗ y' ⟶ N),
      θ i x y (x ◁ h ≫ g) = x ◁ h ≫ θ i x y' g)
    (hone : ∀ i y f, θ i (𝟙_ C) y f = f)
    (hmul : ∀ i x y z f,
      θ i (x ⊗ y) z f = loopBeneath (θ i) x y z (loopFront (θ i) x y z f))
    (hunlinked : ∀ i j, P.IsUnlinked i j → ∀ x y z f,
      loopFront (θ i) x y z (loopBeneath (θ j) x y z f) =
        loopBeneath (θ j) x y z (loopFront (θ i) x y z f))
    (hnested : ∀ i j, P.IsNested i j → ∀ x y z f,
      loopFront (θ i) x y z ((β_ x y).hom ▷ z ≫ loopFront (θ j) y x z f) =
        loopBeneath (θ j) x y z (loopFront (θ i) x y z ((β_ x y).hom ▷ z ≫ f)))
    (hlinked : ∀ i j, P.IsLinked i j → ∀ x y z f,
      loopFront (θ i) x y z ((β_ x y).hom ▷ z ≫ loopFront (θ j) y x z ((β_ y x).hom ▷ z ≫ f)) =
        loopBeneath (θ j) x y z (loopFront (θ i) x y z f)) :
    ∃! act : a.X ⊗ N ⟶ N, (η[a.X] ▷ N ≫ act = (λ_ N).hom) ∧
      (μ[a.X] ▷ N ≫ act = (α_ a.X a.X N).hom ≫ a.X ◁ act ≫ act) ∧
      ∀ i (V x : C) [ExactPairing V x] (y : C) (f : x ⊗ y ⟶ N),
        θ i x y f = (F.pairJump V x ≫ (e i).hom ▷ x) ▷ y ≫ (α_ _ _ _).hom ≫ a.X ◁ f ≫ act := by
  choose γ hγ hu using fun i => F.isUniversal.existsUnique_jumpApply N (θ i) (hx i) (hy i)
  have hexch (i j : Fin n) (hij : i < j) : ∃ X, P.IsCrossing F i j X ∧
      (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ i ≫ γ j =
        X ▷ N ≫ (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ j ≫ γ i := by
    obtain ⟨X, hX, -⟩ := ha.exchange i j hij
    refine ⟨X, hX, ?_⟩
    rcases hX with ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ | ⟨h, L, hL, rfl⟩ |
      ⟨h, rfl⟩ | ⟨h, rfl⟩
    · exact CoendAlgebra.linked_exchange (hγ i) (hγ j) hL (hlinked i j h)
    · rw [CoendAlgebra.linked_exchange (hγ j) (hγ i) hL (hlinked j i h), inv_hom_whiskerRight_assoc]
    · exact CoendAlgebra.nested_exchange (hγ i) (hγ j) hL (hnested i j h)
    · rw [CoendAlgebra.nested_exchange (hγ j) (hγ i) hL (hnested j i h), inv_hom_whiskerRight_assoc]
    · exact CoendAlgebra.unlinked_exchange (hγ i) (hγ j) (hunlinked i j h)
    · rw [CoendAlgebra.unlinked_exchange (hγ j) (hγ i) (hunlinked j i h),
        inv_hom_whiskerRight_assoc]
  have hone' (i : Fin n) : F.monObj.one ▷ N ≫ γ i = (λ_ N).hom := by
    have h := (hγ i (𝟙_ C) (𝟙_ C) N (λ_ N).hom).symm.trans (hone i N _)
    rw [CoendCowedge.jumpApply, F.pairJump_unit] at h
    rw [← h]
    monoidal
  have hmul' (i : Fin n) : F.monObj.mul ▷ N ≫ γ i =
      (α_ F.pt F.pt N).hom ≫ F.pt ◁ γ i ≫ γ i :=
    F.hom_ext_of_doubleJump fun V x W y _ _ z f => by
      let _ : ExactPairing (W ⊗ V) (x ⊗ y) := ExactPairing.tensor
      rw [← CoendAlgebra.loopBeneath_loopFront (hγ i) (hγ i) V x W y z f, ← hmul i x y z f,
        hγ i (W ⊗ V) (x ⊗ y) z f, CoendCowedge.jumpApply, F.pairJump_tensor,
        comp_whiskerRight_assoc, associator_naturality_left_assoc, ← whisker_exchange_assoc]
  have heq (i : Fin n) (act : a.X ⊗ N ⟶ N) (V x : C) [ExactPairing V x] (y : C)
      (f : x ⊗ y ⟶ N) :
      (F.pairJump V x ≫ (e i).hom ▷ x) ▷ y ≫ (α_ _ _ _).hom ≫ a.X ◁ f ≫ act =
        F.jumpApply ((e i).hom ▷ N ≫ act) V x f := by
    simp [CoendCowedge.jumpApply, whisker_exchange_assoc]
  obtain ⟨act, ⟨h₁, h₂, h₃⟩, huniq⟩ := ha.existsUnique_action N γ hone' hmul' hexch
  refine ⟨act, ⟨h₁, h₂, fun i V x _ y f => ?_⟩, fun act' ⟨h₁', h₂', h₃'⟩ => huniq _ ⟨h₁', h₂', ?_⟩⟩
  · rw [heq, h₃ i, hγ i V x y f]
  · exact fun i => hu i _ fun V x _ y f => (h₃' i V x y f).trans (heq i act' V x y f)

end IsPatternAlgebra

end Canon

end
