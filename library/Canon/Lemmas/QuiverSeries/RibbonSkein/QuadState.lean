import Canon.Lemmas.QuiverSeries.RibbonSkein.PlatReduction
import Canon.Lemmas.QuiverSeries.RibbonSkein.WebStates

/-!
# States of four cables

The crossings of four signed cables act by permutations on their states from the unit. They
satisfy the braid relations, and two equal cups are carried to themselves by `s₁ x s₁⁻¹` and to
the cups with the opposite signs by `x = s₀ s₂⁻¹`.
-/

open CategoryTheory MonoidalCategory BraidedCategory TangleB.RibbonCat

namespace QuiverSeries.RibbonSkein

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [BraidedCategory C]
  [RightRigidCategory C]

/-- A morphism from the unit to four signed cables. -/
abbrev QuadState (S : C) : Type v :=
  Σ w : Bool × Bool × Bool × Bool, (𝟙_ C ⟶ valuationObj S w.1 ⊗ signObj S w.2)

/-- A crossing of two neighbours of four cables. -/
def quadCrossFun (S : C) : Fin 3 → Bool → QuadState S → QuadState S
  | 0, sgn, ⟨(a, b, c, d), m⟩ =>
    ⟨(b, a, c, d), m ≫ crossLeft sgn _ _ (valuationObj S c ⊗ valuationObj S d)⟩
  | 1, sgn, ⟨(a, b, c, d), m⟩ => ⟨(a, c, b, d), m ≫ _ ◁ crossLeft sgn _ _ _⟩
  | 2, sgn, ⟨(a, b, c, d), m⟩ => ⟨(a, b, d, c), m ≫ _ ◁ (_ ◁ crossing sgn _ _)⟩

/-- A crossing and the opposite one cancel. -/
theorem quadCrossFun_quadCrossFun (S : C) (i : Fin 3) (sgn : Bool) (x : QuadState S) :
    quadCrossFun S i (!sgn) (quadCrossFun S i sgn x) = x := by
  obtain ⟨⟨a, b, c, d⟩, m⟩ := x
  fin_cases i <;> refine congrArg (Sigma.mk _) ?_
  · exact (Category.assoc _ _ _).trans
      ((congrArg (m ≫ ·) (crossLeft_comp_crossLeft sgn _ _ _)).trans (Category.comp_id _))
  · refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) ?_).trans (Category.comp_id _))
    exact ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (_ ◁ ·) (crossLeft_comp_crossLeft sgn _ _ _))).trans (whiskerLeft_id _ _)
  · refine (Category.assoc _ _ _).trans ((congrArg (m ≫ ·) ?_).trans (Category.comp_id _))
    exact ((MonoidalCategory.whiskerLeft_comp _ _ _).symm.trans
      (congrArg (_ ◁ ·) (whiskerLeft_crossing_comp sgn _ _ _))).trans (whiskerLeft_id _ _)

/-- A positive crossing as a permutation of the states. -/
def quadCross (S : C) (i : Fin 3) : Equiv.Perm (QuadState S) where
  toFun := quadCrossFun S i true
  invFun := quadCrossFun S i false
  left_inv := quadCrossFun_quadCrossFun S i true
  right_inv := quadCrossFun_quadCrossFun S i false

/-- The permutation of a letter is its crossing. -/
theorem letterPerm_quadCross (S : C) (l : Fin 3 × Bool) (x : QuadState S) :
    letterPerm (quadCross S) l x = quadCrossFun S l.1 l.2 x := by
  obtain ⟨i, _ | _⟩ := l <;> rfl

omit [RightRigidCategory C] in
/-- The braid relation beside a bystander. -/
theorem crossLeft_yangBaxter_bystander (A B D E : C) :
    crossLeft true A B (D ⊗ E) ≫ B ◁ crossLeft true A D E ≫ crossLeft true B D (A ⊗ E) =
      A ◁ crossLeft true B D E ≫ crossLeft true A D (B ⊗ E) ≫ D ◁ crossLeft true A B E := by
  calc crossLeft true A B (D ⊗ E) ≫ B ◁ crossLeft true A D E ≫ crossLeft true B D (A ⊗ E)
      = 𝟙 _ ⊗≫ (crossLeft true A B D ≫ B ◁ crossing true A D ≫ crossLeft true B D A) ▷ E
          ⊗≫ 𝟙 _ := by
        simp only [crossLeft]; monoidal
    _ = _ := by
        rw [crossLeft_yangBaxter]
        simp only [crossLeft]; monoidal

omit [RightRigidCategory C] in
/-- Crossings of separate pairs commute. -/
theorem crossLeft_crossing_comm (A B D E : C) (s t : Bool) :
    crossLeft s A B (D ⊗ E) ≫ B ◁ (A ◁ crossing t D E) =
      A ◁ (B ◁ crossing t D E) ≫ crossLeft s A B (E ⊗ D) := by
  calc crossLeft s A B (D ⊗ E) ≫ B ◁ (A ◁ crossing t D E)
      = 𝟙 _ ⊗≫ (crossing s A B ▷ (D ⊗ E) ≫ (B ⊗ A) ◁ crossing t D E) ⊗≫ 𝟙 _ := by
        simp only [crossLeft]; monoidal
    _ = _ := by
        rw [← whisker_exchange]
        simp only [crossLeft]; monoidal

/-- The first two permutations braid. -/
theorem quadCross_braid₀₁ (S : C) :
    quadCross S 0 * quadCross S 1 * quadCross S 0 =
      quadCross S 1 * quadCross S 0 * quadCross S 1 := by
  refine Equiv.ext fun ⟨⟨a, b, c, d⟩, m⟩ => congrArg (Sigma.mk (c, b, a, d)) ?_
  exact (Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (crossLeft_yangBaxter_bystander _ _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (Category.assoc _ _ _).symm)))

/-- The last two permutations braid. -/
theorem quadCross_braid₁₂ (S : C) :
    quadCross S 1 * quadCross S 2 * quadCross S 1 =
      quadCross S 2 * quadCross S 1 * quadCross S 2 := by
  refine Equiv.ext fun ⟨⟨a, b, c, d⟩, m⟩ => congrArg (Sigma.mk (a, d, c, b)) ?_
  have h : ∀ {P Q R T : C} (u : P ⟶ Q) (v : Q ⟶ R) (w : R ⟶ T) (A : C) (f : 𝟙_ C ⟶ A ⊗ P),
      ((f ≫ A ◁ u) ≫ A ◁ v) ≫ A ◁ w = f ≫ A ◁ (u ≫ v ≫ w) := by intros; simp
  exact (h _ _ _ _ _).trans ((congrArg (fun f => m ≫ valuationObj S a ◁ f)
    (crossLeft_yangBaxter _ _ _)).trans (h _ _ _ _ _).symm)

/-- The outer permutations commute. -/
theorem quadCross_comm (S : C) : quadCross S 0 * quadCross S 2 = quadCross S 2 * quadCross S 0 := by
  refine Equiv.ext fun ⟨⟨a, b, c, d⟩, m⟩ => congrArg (Sigma.mk (b, a, d, c)) ?_
  exact ((Category.assoc _ _ _).trans
    ((congrArg (m ≫ ·) (crossLeft_crossing_comm _ _ _ _ true true).symm).trans
      (Category.assoc _ _ _).symm))

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Two equal cups beside each other. -/
def twoCups {A B : C} (e : 𝟙_ C ⟶ A ⊗ B) : 𝟙_ C ⟶ A ⊗ (B ⊗ (A ⊗ B)) :=
  e ≫ A ◁ ((ρ_ B).inv ≫ B ◁ e)

omit [BraidedCategory C] [RightRigidCategory C] in
/-- Two equal cups inside each other. -/
def nestedCups {A B : C} (e : 𝟙_ C ⟶ A ⊗ B) : 𝟙_ C ⟶ A ⊗ (A ⊗ (B ⊗ B)) :=
  e ≫ A ◁ ((λ_ B).inv ≫ e ▷ B ≫ (α_ A B B).hom)

omit [RightRigidCategory C] in
/-- The first cup turns and the other cup follows it. -/
theorem twoCups_comp {A B D E : C} (e : 𝟙_ C ⟶ A ⊗ B) (h : 𝟙_ C ⟶ D ⊗ E) (s : Bool) :
    (e ≫ A ◁ ((ρ_ B).inv ≫ B ◁ h)) ≫ crossLeft s A B (D ⊗ E) =
      (e ≫ crossing s A B) ≫ B ◁ ((ρ_ A).inv ≫ A ◁ h) := by
  calc (e ≫ A ◁ ((ρ_ B).inv ≫ B ◁ h)) ≫ crossLeft s A B (D ⊗ E)
      = e ⊗≫ ((A ⊗ B) ◁ h ≫ crossing s A B ▷ (D ⊗ E)) ⊗≫ 𝟙 _ := by
        simp only [crossLeft]; monoidal
    _ = _ := by rw [whisker_exchange]; monoidal

omit [RightRigidCategory C] in
/-- A negative crossing in the middle of two cups, from the cup inside. -/
theorem twoCups_crossLeft_eq_crossLeft {A B : C} (e : 𝟙_ C ⟶ A ⊗ B) :
    twoCups e ≫ A ◁ crossLeft false B A B = nestedCups e ≫ crossLeft true A A (B ⊗ B) := by
  have h : e ▷ A ≫ (α_ A B A).hom ≫ A ◁ crossing false B A ≫ (α_ A A B).inv ≫
      crossing false A A ▷ B ≫ (α_ A A B).hom = (λ_ A).hom ≫ (ρ_ A).inv ≫ A ◁ e := by
    have hn := BraidedCategory.braiding_inv_naturality_left e A
    rw [braiding_tensor_right_inv, braiding_inv_tensorUnit_right] at hn
    simp only [crossing, Bool.false_eq_true, if_false]
    simpa using hn
  have key : twoCups e ≫ A ◁ crossLeft false B A B ≫ crossLeft false A A (B ⊗ B) =
      nestedCups e := by
    calc twoCups e ≫ A ◁ crossLeft false B A B ≫ crossLeft false A A (B ⊗ B)
        = 𝟙 _ ⊗≫ (e ▷ 𝟙_ C ≫ (A ⊗ B) ◁ e) ⊗≫ A ◁ crossing false B A ▷ B ⊗≫
            crossing false A A ▷ (B ⊗ B) ⊗≫ 𝟙 _ := by
          simp only [twoCups, crossLeft]; monoidal
      _ = e ⊗≫ (e ▷ A ≫ (α_ A B A).hom ≫ A ◁ crossing false B A ≫ (α_ A A B).inv ≫
            crossing false A A ▷ B ≫ (α_ A A B).hom) ▷ B ⊗≫ 𝟙 _ := by
          rw [← whisker_exchange]; monoidal
      _ = _ := by rw [h]; simp only [nestedCups]; monoidal
  rw [← key, Category.assoc, Category.assoc,
    show crossLeft false A A (B ⊗ B) ≫ crossLeft true A A (B ⊗ B) = 𝟙 _ from
      crossLeft_comp_crossLeft false _ _ _, Category.comp_id]

omit [RightRigidCategory C] in
/-- A negative crossing in the middle of two cups, from the other cup inside. -/
theorem twoCups_crossLeft_eq_crossing {A B : C} (e : 𝟙_ C ⟶ A ⊗ B) :
    twoCups e ≫ A ◁ crossLeft false B A B = nestedCups e ≫ A ◁ (A ◁ crossing true B B) := by
  have h : B ◁ e ≫ (α_ B A B).inv ≫ crossing false B A ▷ B ≫ (α_ A B B).hom ≫
      A ◁ crossing false B B ≫ (α_ A B B).inv = (ρ_ B).hom ≫ (λ_ B).inv ≫ e ▷ B := by
    have hn := BraidedCategory.braiding_inv_naturality_right B e
    rw [braiding_tensor_left_inv, braiding_inv_tensorUnit_left] at hn
    simp only [crossing, Bool.false_eq_true, if_false]
    simpa using hn
  have key : twoCups e ≫ A ◁ crossLeft false B A B ≫ A ◁ (A ◁ crossing false B B) =
      nestedCups e := by
    calc twoCups e ≫ A ◁ crossLeft false B A B ≫ A ◁ (A ◁ crossing false B B)
        = e ⊗≫ A ◁ (B ◁ e ≫ (α_ B A B).inv ≫ crossing false B A ▷ B ≫ (α_ A B B).hom ≫
            A ◁ crossing false B B ≫ (α_ A B B).inv) ⊗≫ 𝟙 _ := by
          simp only [twoCups, crossLeft]; monoidal
      _ = _ := by rw [h]; simp only [nestedCups]; monoidal
  rw [← key, Category.assoc, Category.assoc, ← MonoidalCategory.whiskerLeft_comp,
    show A ◁ crossing false B B ≫ A ◁ crossing true B B = 𝟙 _ from
      whiskerLeft_crossing_comp false A B B, MonoidalCategory.whiskerLeft_id, Category.comp_id]

/-- **`s₁ x s₁⁻¹` fixes two equal cups.** -/
theorem quadCross_conj_twoCups (S : C) (s t : Bool)
    (e : 𝟙_ C ⟶ valuationObj S s ⊗ valuationObj S t) :
    (quadCross S 1 * (quadCross S 0 * (quadCross S 2)⁻¹) * (quadCross S 1)⁻¹)
      ⟨(s, t, s, t), twoCups e⟩ = ⟨(s, t, s, t), twoCups e⟩ := by
  refine congrArg (Sigma.mk _) ?_
  show (((twoCups e ≫ valuationObj S s ◁ crossLeft false (valuationObj S t) (valuationObj S s)
      (valuationObj S t)) ≫ valuationObj S s ◁ (valuationObj S s ◁
        crossing false (valuationObj S t) (valuationObj S t))) ≫
    crossLeft true (valuationObj S s) (valuationObj S s)
      (valuationObj S t ⊗ valuationObj S t)) ≫ valuationObj S s ◁ crossLeft true (valuationObj S s)
        (valuationObj S t) (valuationObj S t) = twoCups e
  simp only [Category.assoc]
  rw [reassoc_of% (twoCups_crossLeft_eq_crossing e), ← MonoidalCategory.whiskerLeft_comp_assoc,
    show valuationObj S s ◁ crossing true (valuationObj S t) (valuationObj S t) ≫
      valuationObj S s ◁ crossing false _ _ = 𝟙 _ from whiskerLeft_crossing_comp true _ _ _,
    MonoidalCategory.whiskerLeft_id, Category.id_comp,
    ← reassoc_of% (twoCups_crossLeft_eq_crossLeft e), ← MonoidalCategory.whiskerLeft_comp,
    show crossLeft false (valuationObj S t) (valuationObj S s) (valuationObj S t) ≫
      crossLeft true _ _ _ = 𝟙 _ from crossLeft_comp_crossLeft false _ _ _,
    MonoidalCategory.whiskerLeft_id, Category.comp_id]

section Linear

variable [Preadditive C] [MonoidalPreadditive C] {K : Type*} [Field K] [Linear K C]
  [MonoidalLinear K C]

/-- **`x` exchanges the signs of two equal cups.** -/
theorem quadCross_twoCups (S : C) (s t : Bool) (e : 𝟙_ C ⟶ valuationObj S s ⊗ valuationObj S t)
    (e' : 𝟙_ C ⟶ valuationObj S t ⊗ valuationObj S s) {c : K} (hc : c ≠ 0)
    (h : e ≫ crossing true _ _ = c • e') (h' : e ≫ crossing false _ _ = c⁻¹ • e') :
    (quadCross S 0 * (quadCross S 2)⁻¹) ⟨(s, t, s, t), twoCups e⟩ =
      ⟨(t, s, t, s), twoCups e'⟩ := by
  refine congrArg (Sigma.mk _) ?_
  show (twoCups e ≫ valuationObj S s ◁ (valuationObj S t ◁ crossing false (valuationObj S s)
      (valuationObj S t))) ≫ crossLeft true (valuationObj S s) (valuationObj S t)
        (valuationObj S t ⊗ valuationObj S s) = twoCups e'
  have h1 : twoCups e ≫ valuationObj S s ◁ (valuationObj S t ◁
      crossing false (valuationObj S s) (valuationObj S t)) =
      e ≫ valuationObj S s ◁ ((ρ_ (valuationObj S t)).inv ≫
        valuationObj S t ◁ (c⁻¹ • e')) := by
    rw [twoCups, Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Category.assoc,
      ← MonoidalCategory.whiskerLeft_comp, h']
  rw [h1, twoCups_comp, h, twoCups]
  simp [smul_smul, hc]

end Linear

end QuiverSeries.RibbonSkein
