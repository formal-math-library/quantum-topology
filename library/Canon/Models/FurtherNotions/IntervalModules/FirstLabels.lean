import Canon.FactorizationHomology.Models.IntervalFirstLabel
import Canon.Models.FoundationalLemmas.RelativeTensor.GroupSets

/-!
# The monoid of first labels with its two modules

For a set `S` of labels, `Option S` is a monoid whose product keeps the first factor that is not
`none`.  Like every monoid it acts on itself from the right and from the left, and this gives an
algebra with a right and a left module in the types with products.  This file computes the products
of chains in it.

## Main definitions and results

* `ComparisonTheorems.IntervalModules.SelfCollage`: the collage of a monoid that acts on itself from both
  sides, and `ComparisonTheorems.IntervalModules.SelfCollage.value`: the element that a morphism is.
* `ComparisonTheorems.IntervalModules.Labels`: the monoid of first labels.
* `ComparisonTheorems.IntervalModules.Labels.value_seg_eq_of_iff`: the product of a chain is its first
  label.
-/

open CategoryTheory FoundationalLemmas InfinityCat

namespace ComparisonTheorems.IntervalModules

/-- The collage of a monoid `G` that acts on itself from the right and from the left. -/
def SelfCollage (G : Type) [Monoid G] : Type :=
  Collage

namespace SelfCollage

variable {G : Type} [Monoid G] {a b c d : SelfCollage G}

instance (G : Type) [Monoid G] : Category.{0} (SelfCollage G) :=
  collageCategory G G G

/-- The element of the monoid that a morphism of the collage is: `1` for the two identities outside,
and the product of two factors for their class in the balanced product. -/
def value : {a b : SelfCollage G} → (a ⟶ b) → G
  | .left, .left, _ => 1
  | .left, .middle, m => m
  | .left, .right, q => Quot.lift (fun s : G × G => s.1 * s.2) (by
      rintro s s' ⟨g, h₁, h₂⟩
      rw [← h₁, ← h₂]
      simp [mul_assoc]) q
  | .middle, .left, f => PEmpty.elim f
  | .middle, .middle, g => g
  | .middle, .right, n => n
  | .right, .left, f => PEmpty.elim f
  | .right, .middle, f => PEmpty.elim f
  | .right, .right, _ => 1

theorem value_comp (f : a ⟶ b) (g : b ⟶ c) : value (f ≫ g) = value f * value g := by
  cases a <;> cases b <;> cases c <;> first
    | exact PEmpty.elim f
    | exact PEmpty.elim g
    | rfl
    | exact (one_mul _).symm
    | exact (mul_one _).symm

theorem value_id (a : SelfCollage G) : value (𝟙 a) = 1 := by
  cases a <;> rfl

theorem value_eqToHom_comp (h : a = b) (f : b ⟶ c) (h' : c = d) :
    value (eqToHom h ≫ f ≫ eqToHom h') = value f := by
  subst h h'
  simp

end SelfCollage

/-- The monoid of first labels with labels in `S`: the set `Option S`. -/
def Labels (S : Type) : Type :=
  Option S

namespace Labels

/-- The product of two labels is the first one that is not `none`. -/
instance (S : Type) : Monoid (Labels S) where
  mul a b := Option.orElse a fun _ => b
  one := none
  mul_assoc a b c := by cases a <;> rfl
  one_mul _ := rfl
  mul_one a := by cases a <;> rfl

open SelfCollage

variable {S : Type}

theorem mul_eq_one_iff {a b : Labels S} : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  rcases a with _ | a
  · exact ⟨fun h => ⟨rfl, h⟩, fun h => h.2⟩
  · exact ⟨fun h => (Option.some_ne_none a h).elim, fun h => (Option.some_ne_none a h.1).elim⟩

/-- A label as an element of the monoid of first labels. -/
def of (l : S) : Labels S :=
  some l

theorem of_ne_one (l : S) : of l ≠ 1 :=
  Option.some_ne_none l

theorem mul_eq_of_iff {a b : Labels S} {l : S} : a * b = of l ↔ a = of l ∨ a = 1 ∧ b = of l := by
  rcases a with _ | a
  · exact ⟨fun h => Or.inr ⟨rfl, h⟩, fun h => h.elim (fun h => (of_ne_one l h.symm).elim) And.right⟩
  · exact ⟨Or.inl, fun h => h.elim id fun h => (of_ne_one a h.1).elim⟩

variable {m : ℕ} {v : Fin (m + 1) → SelfCollage (Labels S)} {P : Fin m → Prop}
  (x : ∀ c : Fin m, P c → (v c.castSucc ⟶ v c.succ)) (a : Fin (m + 1))

/-- The product of a chain of labels is `1` exactly when all of them are. -/
theorem value_seg_eq_one_iff (b : Fin (m + 1)) (h : a ≤ b) (hP : Chain.Covers P a b) :
    value (Chain.seg x a b h hP) = 1 ↔
      ∀ c (h₁ : a ≤ c.castSucc) (h₂ : c.succ ≤ b), value (x c (hP c h₁ h₂)) = 1 := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le a)
    rw [Chain.seg_self, value_id]
    exact ⟨fun _ c _ h₂ => absurd h₂ (not_le.2 (Fin.succ_pos c)), fun _ => rfl⟩
  | succ d ih =>
    rcases le_or_gt a d.castSucc with hd | hd
    · rw [Chain.seg_succ x d hd, value_comp, mul_eq_one_iff, ih hd]
      refine ⟨fun H c h₁ h₂ => ?_, fun H =>
        ⟨fun c h₁ h₂ => H c h₁ (h₂.trans (Fin.castSucc_le_succ d)), H d hd le_rfl⟩⟩
      rcases (Fin.succ_le_succ_iff.1 h₂).eq_or_lt with rfl | hlt
      · exact H.2
      · exact H.1 c h₁ (Fin.succ_le_castSucc_iff.2 hlt)
    · obtain rfl := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 hd)
      rw [Chain.seg_self, value_id]
      exact ⟨fun _ c h₁ h₂ => absurd (h₁.trans_lt (Fin.castSucc_lt_succ.trans_le h₂))
        (lt_irrefl _), fun _ => rfl⟩

/-- The product of a chain of labels is its first label: the label of a factor such that all the
earlier factors are `1`. -/
theorem value_seg_eq_of_iff (l : S) (b : Fin (m + 1)) (h : a ≤ b) (hP : Chain.Covers P a b) :
    value (Chain.seg x a b h hP) = of l ↔
      ∃ c, ∃ (h₁ : a ≤ c.castSucc) (h₂ : c.succ ≤ b), value (x c (hP c h₁ h₂)) = of l ∧
        ∀ c' (h₁' : a ≤ c'.castSucc) (h' : c' < c),
          value (x c' (hP c' h₁' ((Fin.succ_le_succ_iff.2 h'.le).trans h₂))) = 1 := by
  induction b using Fin.induction with
  | zero =>
    obtain rfl := le_antisymm h (Fin.zero_le a)
    rw [Chain.seg_self, value_id]
    exact ⟨fun h => (of_ne_one l h.symm).elim,
      fun ⟨c, _, h₂, _⟩ => absurd h₂ (not_le.2 (Fin.succ_pos c))⟩
  | succ d ih =>
    rcases le_or_gt a d.castSucc with hd | hd
    · rw [Chain.seg_succ x d hd, value_comp, mul_eq_of_iff, ih hd]
      constructor
      · rintro (⟨c, h₁, h₂, hc, hc'⟩ | ⟨hn, hl⟩)
        · exact ⟨c, h₁, h₂.trans (Fin.castSucc_le_succ d), hc, hc'⟩
        · exact ⟨d, hd, le_rfl, hl, fun c' h₁' h' => (value_seg_eq_one_iff x a _ hd _).1 hn c' h₁'
            (Fin.succ_le_castSucc_iff.2 h')⟩
      · rintro ⟨c, h₁, h₂, hc, hc'⟩
        rcases (Fin.succ_le_succ_iff.1 h₂).eq_or_lt with rfl | hlt
        · exact Or.inr ⟨(value_seg_eq_one_iff x a _ hd _).2 fun c' h₁' h₂' =>
            hc' c' h₁' (Fin.succ_le_castSucc_iff.1 h₂'), hc⟩
        · exact Or.inl ⟨c, h₁, Fin.succ_le_castSucc_iff.2 hlt, hc, hc'⟩
    · obtain rfl := le_antisymm h (Fin.castSucc_lt_iff_succ_le.1 hd)
      rw [Chain.seg_self, value_id]
      exact ⟨fun h => (of_ne_one l h.symm).elim,
        fun ⟨c, h₁, h₂, _⟩ => absurd (h₁.trans_lt (Fin.castSucc_lt_succ.trans_le h₂))
          (lt_irrefl _)⟩

section Products

variable {I : Fin 1 → SimplexCategory} (v : Fin ((I 0).len + 1) → SelfCollage (Labels S))
  {X Y : (Over (DeltaN.of.{1} I))ᵒᵖ} (f : X ⟶ Y) (j : Fin (DeltaN.numCells Y.unop.left.shape))
  (y : ∀ i, Chain.cutMap f.unop.left i = some j → (Chain.famObj v X.unop).mem i)

/-- A product of labels is `1` only if all the factors are. -/
theorem eq_one_of_value_famMap (h : value ((Chain.famMap v f).map j y) = 1)
    (i : Fin (DeltaN.numCells X.unop.left.shape)) (hi : Chain.cutMap f.unop.left i = some j) :
    value (y i hi) = 1 := by
  have hc := (Chain.cut_map_eq_some_iff _ _ _).1 hi
  exact (congrArg value (Chain.edges_cell y i hi)).symm.trans
    ((value_seg_eq_one_iff _ _ _ _ _).1 ((value_eqToHom_comp _ _ _).symm.trans h) _ hc.1 hc.2)

/-- The algebra of chains of labels multiplies the labels of the steps that a step covers to the
first one of them. -/
theorem value_famMap_eq_of_iff (l : S) :
    value ((Chain.famMap v f).map j y) = of l ↔
      ∃ i, ∃ hi : Chain.cutMap f.unop.left i = some j, value (y i hi) = of l ∧
        ∀ i' (hi' : Chain.cutMap f.unop.left i' = some j), Chain.cell i' < Chain.cell i →
          value (y i' hi') = 1 := by
  refine (congrArg (· = of l) (value_eqToHom_comp _ _ _)).to_iff.trans
    ((value_seg_eq_of_iff _ _ l _ _ _).trans ⟨?_, ?_⟩)
  · rintro ⟨c, h₁, h₂, hc, hc'⟩
    refine ⟨Chain.num c, Chain.covers_map f j c h₁ h₂, (value_eqToHom_comp _ _ _).symm.trans hc,
      fun i' hi' hlt => ?_⟩
    rw [Chain.cell_num] at hlt
    exact (congrArg value (Chain.edges_cell y i' hi')).symm.trans
      (hc' (Chain.cell i') ((Chain.cut_map_eq_some_iff _ _ _).1 hi').1 hlt)
  · rintro ⟨i, hi, hl, hi'⟩
    have h := (Chain.cut_map_eq_some_iff _ _ _).1 hi
    refine ⟨Chain.cell i, h.1, h.2, (congrArg value (Chain.edges_cell y i hi)).trans hl,
      fun c' h₁' hlt => (value_eqToHom_comp _ _ _).trans (hi' _ _ ?_)⟩
    rwa [Chain.cell_num]

end Products

end Labels

end ComparisonTheorems.IntervalModules
