import Mathlib.CategoryTheory.Monoidal.Discrete
import Mathlib.CategoryTheory.Monoidal.Types.Basic

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace Canon.Models.BoolWordPrespectrum

/-- The sphere functor: `n ↦` words of length `n` in `Bool`; a map of `Discrete ℕ` keeps the
word. -/
def sphere : Discrete ℕ ⥤ Type where
  obj n := {w : List Bool // w.length = n.as}
  map f := ↾fun w => ⟨w.1, w.2.trans f.1.1⟩

/-- The lax monoidal structure of `sphere`: the empty word and concatenation of words. -/
@[reducible] def sphereLaxMonoidal : sphere.LaxMonoidal where
  ε := ↾fun _ => ⟨[], rfl⟩
  μ m n := ↾fun p => ⟨p.1.1 ++ p.2.1, by simp [p.1.2, p.2.2]⟩
  μ_natural_left _ _ := rfl
  μ_natural_right _ _ := rfl
  associativity _ _ _ := by ext ⟨⟨a, b⟩, c⟩; exact Subtype.ext (List.append_assoc _ _ _)
  left_unitality _ := rfl
  right_unitality _ := by ext ⟨a, _⟩; exact Subtype.ext (List.append_nil _).symm

attribute [scoped instance] sphereLaxMonoidal

/-- The weight functor: `n ↦ {k // k ≤ n}`; a map of `Discrete ℕ` keeps the number. -/
def weight : Discrete ℕ ⥤ Type where
  obj n := {k : ℕ // k ≤ n.as}
  map f := ↾fun k => ⟨k.1, k.2.trans f.1.1.le⟩

/-- The action of words on weights: `(k, w) ↦ k + (number of letters true in w)`. -/
def weightAction (d e : Discrete ℕ) : weight.obj d ⊗ sphere.obj e ⟶ weight.obj (d ⊗ e) :=
  ↾fun p => (⟨p.1.1 + p.2.1.count true, by
    have : p.2.1.count true ≤ p.2.1.length := List.count_le_length
    have h1 := p.1.2
    have h2 := p.2.2
    change _ ≤ d.as + e.as
    omega⟩ : {k : ℕ // k ≤ d.as + e.as})

/-- The action is natural in the weight. -/
theorem weightAction_naturality_left {d d' : Discrete ℕ} (f : d ⟶ d') (e : Discrete ℕ) :
    weight.map f ▷ sphere.obj e ≫ weightAction d' e = weightAction d e ≫ weight.map (f ▷ e) :=
  rfl

/-- The action is natural in the word. -/
theorem weightAction_naturality_right (d : Discrete ℕ) {e e' : Discrete ℕ} (g : e ⟶ e') :
    weight.obj d ◁ sphere.map g ≫ weightAction d e' = weightAction d e ≫ weight.map (d ◁ g) :=
  rfl

/-- The empty word acts as the identity. -/
theorem weightAction_unit (d : Discrete ℕ) :
    weight.obj d ◁ ε sphere ≫ weightAction d (𝟙_ _) ≫ weight.map (ρ_ d).hom =
      (ρ_ (weight.obj d)).hom :=
  rfl

/-- Acting by two words in turn is acting by their concatenation. -/
theorem weightAction_assoc (d e f : Discrete ℕ) :
    weightAction d e ▷ sphere.obj f ≫ weightAction (d ⊗ e) f ≫ weight.map (α_ d e f).hom =
      (α_ (weight.obj d) (sphere.obj e) (sphere.obj f)).hom ≫ weight.obj d ◁ μ sphere e f ≫
        weightAction d (e ⊗ f) := by
  ext ⟨⟨k, a⟩, b⟩
  refine Subtype.ext ?_
  change k.1 + a.1.count true + b.1.count true = k.1 + (a.1 ++ b.1).count true
  rw [List.count_append]
  omega

/-- The number of letters `true`, from words of length `n` to weights `≤ n`. -/
def count : sphere ⟶ weight where
  app n := ↾fun w => ⟨w.1.count true, List.count_le_length.trans w.2.le⟩

/-- Counting letters `true` commutes with the actions: the count of a concatenation is the
sum of the counts. -/
theorem count_comm (d e : Discrete ℕ) :
    μ sphere d e ≫ count.app (d ⊗ e) = count.app d ▷ sphere.obj e ≫ weightAction d e := by
  ext ⟨a, b⟩
  exact Subtype.ext (List.count_append ..)

/-- The number of letters `false`, from words of length `n` to weights `≤ n`. -/
def countFalse : sphere ⟶ weight where
  app n := ↾fun w => ⟨w.1.count false, List.count_le_length.trans w.2.le⟩

/-- Counting letters `false` does not commute with the actions: the one-letter word `true`
acting on the empty word has no letter `false` but adds one to the weight. -/
theorem countFalse_not_comm :
    ¬ (μ sphere ⟨0⟩ ⟨1⟩ ≫ countFalse.app (⟨0⟩ ⊗ ⟨1⟩) =
      countFalse.app ⟨0⟩ ▷ sphere.obj ⟨1⟩ ≫ weightAction ⟨0⟩ ⟨1⟩) := fun h => by
  have := congrArg Subtype.val
    (types_congr_hom h ((⟨[], rfl⟩, ⟨[true], rfl⟩) : sphere.obj ⟨0⟩ × sphere.obj ⟨1⟩))
  exact absurd this (by decide)

/-- A competing action that forgets the weight: `(k, w) ↦` the number of letters `true` in
`w`. -/
def dropAction (d e : Discrete ℕ) : weight.obj d ⊗ sphere.obj e ⟶ weight.obj (d ⊗ e) :=
  ↾fun p => (⟨p.2.1.count true, by
    have : p.2.1.count true ≤ p.2.1.length := List.count_le_length
    have h2 := p.2.2
    change _ ≤ d.as + e.as
    omega⟩ : {k : ℕ // k ≤ d.as + e.as})

/-- The competing action `dropAction` is natural in the weight and in the word. Naturality is no
test here: over the discrete `Discrete ℕ` every family is natural. -/
theorem dropAction_naturality (d d' e e' : Discrete ℕ) (f : d ⟶ d') (g : e ⟶ e') :
    (weight.map f ▷ sphere.obj e ≫ dropAction d' e = dropAction d e ≫ weight.map (f ▷ e)) ∧
      (weight.obj d ◁ sphere.map g ≫ dropAction d e' = dropAction d e ≫ weight.map (d ◁ g)) :=
  ⟨rfl, rfl⟩

/-- The competing action `dropAction` fails the unit law: the empty word sends the weight `1`
to `0`. -/
theorem dropAction_not_unit :
    ¬ (weight.obj ⟨1⟩ ◁ ε sphere ≫ dropAction ⟨1⟩ (𝟙_ _) ≫
        weight.map (ρ_ (⟨1⟩ : Discrete ℕ)).hom = (ρ_ (weight.obj ⟨1⟩)).hom) := fun h => by
  have := congrArg Subtype.val (types_congr_hom h
    (((⟨1, le_rfl⟩ : {k : ℕ // k ≤ 1}), PUnit.unit) : weight.obj ⟨1⟩ × PUnit))
  exact absurd this (by decide)

/-- A second action of words on weights: `(k, w) ↦ k + (number of letters false in w)`. -/
def falseAction (d e : Discrete ℕ) : weight.obj d ⊗ sphere.obj e ⟶ weight.obj (d ⊗ e) :=
  ↾fun p => (⟨p.1.1 + p.2.1.count false, by
    have : p.2.1.count false ≤ p.2.1.length := List.count_le_length
    have h1 := p.1.2
    have h2 := p.2.2
    change _ ≤ d.as + e.as
    omega⟩ : {k : ℕ // k ≤ d.as + e.as})

/-- The second action `falseAction` is associative: the count of a concatenation is the sum of
the counts. -/
theorem falseAction_assoc (d e f : Discrete ℕ) :
    falseAction d e ▷ sphere.obj f ≫ falseAction (d ⊗ e) f ≫ weight.map (α_ d e f).hom =
      (α_ (weight.obj d) (sphere.obj e) (sphere.obj f)).hom ≫ weight.obj d ◁ μ sphere e f ≫
        falseAction d (e ⊗ f) := by
  ext ⟨⟨k, a⟩, b⟩
  refine Subtype.ext ?_
  change k.1 + a.1.count false + b.1.count false = k.1 + (a.1 ++ b.1).count false
  rw [List.count_append]
  omega

/-- A competing action that only asks whether a letter `true` occurs:
`(k, w) ↦ k + (1 if true ∈ w, else 0)`. -/
def anyAction (d e : Discrete ℕ) : weight.obj d ⊗ sphere.obj e ⟶ weight.obj (d ⊗ e) :=
  ↾fun p => (⟨p.1.1 + (if true ∈ p.2.1 then 1 else 0), by
    have h1 := p.1.2
    have h2 := p.2.2
    change _ ≤ d.as + e.as
    split_ifs with h
    · have := List.length_pos_of_mem h
      omega
    · omega⟩ : {k : ℕ // k ≤ d.as + e.as})

/-- The competing action `anyAction` satisfies the unit law: the empty word has no letter
`true`. -/
theorem anyAction_unit (d : Discrete ℕ) :
    weight.obj d ◁ ε sphere ≫ anyAction d (𝟙_ _) ≫ weight.map (ρ_ d).hom =
      (ρ_ (weight.obj d)).hom := by
  ext ⟨k, ⟨⟩⟩
  exact Subtype.ext (Nat.add_zero _)

/-- The competing action `anyAction` fails associativity: on the weight `0`, the word `true`
followed by the word `true` gives `2`, the word `true true` gives `1`. -/
theorem anyAction_not_assoc :
    ¬ (anyAction ⟨0⟩ ⟨1⟩ ▷ sphere.obj ⟨1⟩ ≫ anyAction (⟨0⟩ ⊗ ⟨1⟩) ⟨1⟩ ≫
        weight.map (α_ (⟨0⟩ : Discrete ℕ) ⟨1⟩ ⟨1⟩).hom =
      (α_ (weight.obj ⟨0⟩) (sphere.obj ⟨1⟩) (sphere.obj ⟨1⟩)).hom ≫
        weight.obj ⟨0⟩ ◁ μ sphere ⟨1⟩ ⟨1⟩ ≫ anyAction ⟨0⟩ (⟨1⟩ ⊗ ⟨1⟩)) := fun h => by
  have := congrArg Subtype.val (types_congr_hom h
    ((((⟨0, le_rfl⟩ : {k : ℕ // k ≤ 0}), (⟨[true], rfl⟩ : sphere.obj ⟨1⟩)),
      (⟨[true], rfl⟩ : sphere.obj ⟨1⟩)) : (weight.obj ⟨0⟩ × sphere.obj ⟨1⟩) × sphere.obj ⟨1⟩))
  exact absurd this (by decide)

end Canon.Models.BoolWordPrespectrum
