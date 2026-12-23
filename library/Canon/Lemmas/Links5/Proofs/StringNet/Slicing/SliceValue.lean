/-
Values of the slices of a picture in terms of lines of signed colours.
-/
import Canon.BordismPresentation.StringNet.Lines
import Canon.Lemmas.Links5.Proofs.StringNet.TopGraph

/-!
# The values of slices

A slice of a sliced picture acts on the value of the picture above it: a vertex inserts its colour
between the ends beside it, a birth inserts a coevaluation, and a death applies an evaluation. These
are the insertions and removals by which the values of coloured graphs are composed.

## Main results

* `Links5.StringNet.value_vertex`, `Links5.StringNet.value_birth`, `Links5.StringNet.value_death`:
  the value of a picture with one more slice.
* `Links5.StringNet.exists_presents_value`: the value of the picture of one vertex.
-/

open CategoryTheory MonoidalCategory

namespace Links5.StringNet

open Autonomous (appIso)
open BordismPresentation.StringNet (lineObj castLine opposite turnOn turnOff insertLine removeLine)
open Canon (padEnds tensorListAppendIso endsObject)
open Canon.StringNet (SlicedNet)

universe s v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

/-! ### The two products of a line -/

/-- The two products of a line are compared factor by factor. -/
theorem toEnds_cons (a : C × Bool) (L : List (C × Bool)) :
    toEnds (a :: L) = eqToHom (by obtain ⟨X, _ | _⟩ := a <;> rfl) ⊗ₘ toEnds L := by
  have key : ∀ {A A' B B' : C} (h₁ : A = A') (h₂ : B = B') (h : A ⊗ B = A' ⊗ B'),
      eqToHom h = eqToHom h₁ ⊗ₘ eqToHom h₂ := by
    rintro _ _ _ _ rfl rfl _
    simp
  exact key _ _ _

/-- The comparison of the two products is compatible with concatenation. -/
theorem toEnds_append (l r : List (C × Bool)) :
    toEnds (l ++ r) ≫ (tensorListAppendIso _ l r).hom =
      (appIso _ l r).hom ≫ (toEnds l ⊗ₘ toEnds r) := by
  induction l with
  | nil =>
    exact (leftUnitor_inv_naturality (toEnds r)).trans
      (congrArg ((λ_ _).inv ≫ ·) (id_tensorHom _ _).symm)
  | cons a l ih =>
    have key : ∀ {A A' X X' L L' R R' : C} (e : A ⟶ A') {t : X ⟶ X'} {p : X ⟶ L ⊗ R}
        {p' : X' ⟶ L' ⊗ R'} {u : L ⟶ L'} {w : R ⟶ R'}, t ≫ p' = p ≫ (u ⊗ₘ w) →
        (e ⊗ₘ t) ≫ A' ◁ p' ≫ (α_ A' L' R').inv = (A ◁ p ≫ (α_ A L R).inv) ≫ ((e ⊗ₘ u) ⊗ₘ w) := by
      intro A A' X X' L L' R R' e t p p' u w h
      rw [Category.assoc, ← associator_inv_naturality, tensorHom_def, Category.assoc,
        ← whiskerLeft_comp_assoc, h, MonoidalCategory.whiskerLeft_comp, Category.assoc,
        ← whisker_exchange_assoc, tensorHom_def e, Category.assoc]
    exact (congrArg (· ≫ _) (toEnds_cons a (l ++ r))).trans ((key _ ih).trans
      (congrArg (fun f => (appIso _ (a :: l) r).hom ≫ (f ⊗ₘ toEnds r)) (toEnds_cons a l).symm))

/-- Morphisms applied to a part of a line correspond. -/
theorem toEnds_padEnds (l r : List (C × Bool)) {s t : List (C × Bool)} {g : lineObj s ⟶ lineObj t}
    {F : endsObject id s ⟶ endsObject id t} (h : toEnds s ≫ F = g ≫ toEnds t) :
    toEnds (l ++ (s ++ r)) ≫ padEnds id l r F = ((appIso _ l (s ++ r)).hom ≫ lineObj l ◁
      ((appIso _ s r).hom ≫ g ▷ lineObj r ≫ (appIso _ t r).inv) ≫ (appIso _ l (t ++ r)).inv) ≫
        toEnds (l ++ (t ++ r)) := by
  have hi : ∀ t r : List (C × Bool), (appIso _ t r).inv ≫ toEnds (t ++ r) =
      (toEnds t ⊗ₘ toEnds r) ≫ (tensorListAppendIso _ t r).inv := fun t r => by
    rw [Iso.inv_comp_eq, ← Category.assoc, ← toEnds_append, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  have h1 := toEnds_append l (s ++ r)
  have h2 := toEnds_append s r
  have h3 : toEnds (s ++ r) ≫ (tensorListAppendIso _ s r).hom ≫ F ▷ endsObject id r ≫
      (tensorListAppendIso _ t r).inv = ((appIso _ s r).hom ≫ g ▷ lineObj r ≫
        (appIso _ t r).inv) ≫ toEnds (t ++ r) := by
    rw [reassoc_of% h2, Category.assoc, Category.assoc, hi, tensorHom_def', tensorHom_def',
      Category.assoc, ← comp_whiskerRight_assoc, h, comp_whiskerRight_assoc, whisker_exchange_assoc,
      Category.assoc]
  rw [padEnds, reassoc_of% h1, Category.assoc, Category.assoc, hi, tensorHom_def, tensorHom_def,
    Category.assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, h3,
    MonoidalCategory.whiskerLeft_comp_assoc, Category.assoc, whisker_exchange_assoc]

/-- Nothing is beside an inserted value. -/
theorem insertLine_nil {m : List (C × Bool)} (f : 𝟙_ C ⟶ lineObj m) :
    insertLine [] [] f = f ≫ castLine (List.append_nil m).symm := by
  have h : (appIso (fun a : C × Bool => _root_.StringNet.signed a.2 a.1) m []).inv =
      (ρ_ _).hom ≫ castLine (List.append_nil m).symm := by
    rw [← Autonomous.appIso_nil_right_inv, Category.assoc]
    simp [Autonomous.castIso]
  have h' : (ρ_ (𝟙_ C)).inv ≫ (λ_ (𝟙_ C)).hom ≫ f ≫ castLine (List.append_nil m).symm =
      f ≫ castLine (List.append_nil m).symm := by
    rw [unitors_equal, Iso.inv_hom_id_assoc]
  rw [insertLine, h]
  simpa [unitors_inv_equal] using h'

/-! ### Slices -/

variable [PivotalCategoryB C]

attribute [local instance] PivotalCategoryB.toOther

/-- The coevaluations of the two settings agree. -/
theorem turnOn_toEnds (a : C × Bool) :
    turnOn a ≫ toEnds [a, opposite a] = SlicedNet.birthMap a := by
  obtain ⟨X, _ | _⟩ := a
  · exact (Category.comp_id _).trans ((congrArg (η_ (Xᘁ : C) (Xᘁ : C)ᘁ ≫ ·)
      (MonoidalCategory.whiskerLeft_comp _ _ _)).trans (Category.assoc _ _ _).symm)
  · exact Category.comp_id _

/-- The evaluations of the two settings agree. -/
theorem toEnds_deathMap (a : C × Bool) :
    toEnds [a, opposite a] ≫ SlicedNet.deathMap a = turnOff a := by
  obtain ⟨X, _ | _⟩ := a <;> exact Category.id_comp _

/-- A vertex inserts its colour. -/
theorem value_vertex (l r : List (C × Bool)) (N : SlicedNet C (l ++ r)) (ends : List (C × Bool))
    {f : 𝟙_ C ⟶ lineObj (l ++ r)} (hf : N.value = f ≫ toEnds _) (φ : 𝟙_ C ⟶ lineObj ends) :
    (SlicedNet.vertex l r N ends (φ ≫ toEnds _)).value = (f ≫ insertLine l r φ) ≫ toEnds _ :=
  (congrArg (· ≫ _) hf).trans ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
    (toEnds_padEnds l r (s := []) (Category.id_comp _))).trans (Category.assoc _ _ _).symm))

/-- A birth inserts a coevaluation. -/
theorem value_birth (l r : List (C × Bool)) (N : SlicedNet C (l ++ r)) (a : C × Bool)
    {f : 𝟙_ C ⟶ lineObj (l ++ r)} (hf : N.value = f ≫ toEnds _) :
    (SlicedNet.birth l r N a).value = (f ≫ insertLine l r (turnOn a)) ≫ toEnds _ :=
  (congrArg (· ≫ _) hf).trans ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
    (toEnds_padEnds l r (s := []) ((Category.id_comp _).trans (turnOn_toEnds a).symm))).trans
      (Category.assoc _ _ _).symm))

/-- A death applies an evaluation. -/
theorem value_death (l r : List (C × Bool)) (a : C × Bool)
    (N : SlicedNet C (l ++ ([a, opposite a] ++ r)))
    {f : 𝟙_ C ⟶ lineObj (l ++ ([a, opposite a] ++ r))} (hf : N.value = f ≫ toEnds _) :
    (SlicedNet.death l r a N).value = (f ≫ removeLine l r (turnOff a)) ≫ toEnds _ :=
  (congrArg (· ≫ _) hf).trans ((Category.assoc _ _ _).trans ((congrArg (f ≫ ·)
    (toEnds_padEnds l r (t := []) ((toEnds_deathMap a).trans (Category.comp_id _).symm))).trans
      (Category.assoc _ _ _).symm))

/-- **The picture of one vertex has the colour of the vertex as its value.** -/
theorem exists_presents_value {S : Type s} [TopologicalSpace S]
    {B : Canon.StringNet.BoundaryValue S C} {G : Canon.StringNet.GraphData B} {h : ℂ → S}
    {m L : List (C × Bool)} {φ : 𝟙_ C ⟶ lineObj m}
    (hG : G.Presents h (.vertex [] [] .empty m (φ ≫ toEnds m))) (e : m = L) :
    ∃ N : SlicedNet C L, G.Presents h N ∧ N.value = (φ ≫ castLine e) ≫ toEnds L := by
  have key : ∀ {L L' : List (C × Bool)} (e : L = L') {N : SlicedNet C L} {f : 𝟙_ C ⟶ lineObj L},
      G.Presents h N → N.value = f ≫ toEnds L →
        ∃ N' : SlicedNet C L', G.Presents h N' ∧ N'.value = (f ≫ castLine e) ≫ toEnds L' := by
    rintro L _ rfl N f h1 h2
    exact ⟨N, h1, by simpa using h2⟩
  obtain ⟨N, h1, h2⟩ := key ((List.append_nil m).trans e) hG
    (value_vertex [] [] .empty m (f := 𝟙 (𝟙_ C)) (Category.comp_id _).symm φ)
  refine ⟨N, h1, h2.trans ?_⟩
  rw [Category.id_comp, insertLine_nil]
  simp

end Links5.StringNet
