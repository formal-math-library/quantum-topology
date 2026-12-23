import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Diagram.PlacedChains
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.SignOperations

/-!
# The spaced steps of the exchange of two steps

Two steps, their joins in both orders and the common output are placed at two images of a point of
a curve.  Where the images agree they are parts of the convolution of the steps, and where they do
not meet of the joins with labels apart.

See more: Zhu, *An introduction to affine Grassmannians and the geometric Satake equivalence*,
Section 5.3.

## Main definitions

* `SatakeTheory.SpacedSteps.stepAt`, `SatakeTheory.SpacedSteps.joinAt`, `SatakeTheory.SpacedSteps.twoAt`:
  the steps, the joins and the output.
* `SatakeTheory.SpacedSteps.convolvedAt`, `SatakeTheory.SpacedSteps.mergedAt`,
  `SatakeTheory.SpacedSteps.oneAt`: the convolution.
* `SatakeTheory.SpacedSteps.apartAt`, `SatakeTheory.SpacedSteps.separatedAt`,
  `SatakeTheory.SpacedSteps.outputAt`: the joins with labels apart.
-/

noncomputable section

universe u w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperation FactorisationOperad
open LanglandsTheory.UnitAssociative (steps)

namespace SatakeTheory

/-- Over an input lie the inputs that go to it. -/
theorem setMultiplicity_of_total {ρ ρ' : FactorisationOperation.{w}} {f : ρ ⟶ ρ'}
    (u : Fin ρ.src.index.card → Fin ρ'.src.index.card)
    (hk : ∀ a, (ρ.src.colour a).isHecke = true) (hu : ∀ a, f.pre.index a = some (u a))
    (e : Fin ρ.src.index.card → Label ρ → ℤ) {b : Fin ρ'.src.index.card} (hb : b ∈ heckeInputs ρ')
    (j : Label ρ) : setMultiplicity e (inputsOver f {b}) j = ∑ a with u a = b, e a j := by
  have h : inputsOver f {b} = ↑(Finset.univ.filter fun a => u a = b) := by
    ext a
    rw [Finset.coe_filter]
    refine ⟨fun ⟨_, _, hx, he, _⟩ => ⟨Finset.mem_univ _, ?_⟩,
      fun ⟨_, ha⟩ => ⟨hk a, b, rfl, ?_, hb.2⟩⟩
    · exact (Option.some_injective _ ((hu a).symm.trans he)).trans hx
    · exact (hu a).trans (congrArg some ha)
  rw [setMultiplicity, h, finsum_mem_coe_finset]

namespace SpacedSteps

variable {k : Type u} [Field k] {K R R' : CommAlgCat.{u} k} {c : K}

/-! ### The steps, their joins and the output -/

section Objects

/-- One of two steps at the image of the point. -/
def stepAt (a : Fin 2) (φ : K ⟶ R) : SpacedSteps.{u, w} c where
  operation := partAt (𝟙 (steps 2)) a
  algebra := R
  place _ := φ
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem _ _ _ := by simp
  multiplicity (b : Fin 2) _ := if b = a then 1 else 0
  reaches (b : Fin 2) (j : Fin 1) h := by
    obtain rfl : b = a := by by_contra hb; exact h (if_neg hb)
    exact ⟨rfl, 0, Subsingleton.elim (α := Fin 1) _ _⟩

variable (c) in
/-- Two maps from `K` that the images of `c` separate. -/
def IsPair (τ : Fin 2 → (K ⟶ R)) : Prop :=
  ∀ i j a, (τ i).hom a - (τ j).hom a ∈ Ideal.span {(τ i).hom c - (τ j).hom c}

variable {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair c τ)

/-- The join of two steps at two images of the point. -/
def joinAt (i : Fin 2) : SpacedSteps.{u, w} c where
  operation := partAt (join i) (0 : Fin 1)
  algebra := R
  place := τ
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem := hτ
  multiplicity (b : Fin 2) (j : Fin 2) := if b = j then 1 else 0
  reaches (b : Fin 2) (j : Fin 2) h := by
    obtain rfl : b = j := by by_contra hb; exact h (if_neg hb)
    match i with
    | 0 => exact ⟨rfl, 0, rfl⟩
    | 1 => exact ⟨rfl, 0, rfl⟩

/-- The output of the joins. -/
def twoAt : SpacedSteps.{u, w} c where
  operation := partAt (𝟙 (single twoLabels)) (0 : Fin 1)
  algebra := R
  place := τ
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem := hτ
  multiplicity _ _ := 1
  reaches (_ : Fin 1) (j : Fin 2) _ := ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), j, rfl⟩

/-- The convolution of two steps at one image of the point. -/
def convolvedAt (φ : K ⟶ R) : SpacedSteps.{u, w} c where
  operation := partAt (convolveSteps 1) (0 : Fin 1)
  algebra := R
  place _ := φ
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem _ _ _ := by simp
  multiplicity _ _ := 1
  reaches (_ : Fin 2) (j : Fin 1) _ :=
    ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), 0, Subsingleton.elim (α := Fin 1) _ _⟩

/-- The output of the joins with its labels brought together. -/
def mergedAt (φ : K ⟶ R) : SpacedSteps.{u, w} c where
  operation := partAt (mergeLabels 1) (0 : Fin 1)
  algebra := R
  place _ := φ
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem _ _ _ := by simp
  multiplicity _ _ := 2
  reaches (_ : Fin 1) (j : Fin 1) _ := ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _),
    (0 : Fin 2), Subsingleton.elim (α := Fin 1) _ _⟩

/-- The output of the convolution. -/
def oneAt (φ : K ⟶ R) : SpacedSteps.{u, w} c where
  operation := partAt (𝟙 (steps 1)) (0 : Fin 1)
  algebra := R
  place _ := φ
  isUnit_sub _ _ h := (h trivial).elim
  sub_mem _ _ _ := by simp
  multiplicity _ _ := 2
  reaches (_ : Fin 1) (j : Fin 1) _ :=
    ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), 0, Subsingleton.elim (α := Fin 1) _ _⟩

variable (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom c - (τ j).hom c))

/-- The joins at two places that do not meet. -/
def apartAt : SpacedSteps.{u, w} c where
  operation := partAt joinApart (0 : Fin 1)
  algebra := R
  place := τ
  isUnit_sub := hu
  sub_mem := hτ
  multiplicity (b : Fin 2) (j : Fin 2) := if b = j then 1 else 0
  reaches (b : Fin 2) (j : Fin 2) h := by
    obtain rfl : b = j := by by_contra hb; exact h (if_neg hb)
    exact ⟨rfl, 0, rfl⟩

/-- The output of the joins with its labels made apart. -/
def separatedAt : SpacedSteps.{u, w} c where
  operation := partAt (separateLabels 1) (0 : Fin 1)
  algebra := R
  place := τ
  isUnit_sub := hu
  sub_mem := hτ
  multiplicity _ _ := 1
  reaches (_ : Fin 1) (j : Fin 2) _ := ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), j, rfl⟩

/-- The output with labels apart. -/
def outputAt : SpacedSteps.{u, w} c where
  operation := partAt (𝟙 (single apartLabels)) (0 : Fin 1)
  algebra := R
  place := τ
  isUnit_sub := hu
  sub_mem := hτ
  multiplicity _ _ := 1
  reaches (_ : Fin 1) (j : Fin 2) _ := ⟨congrArg some (Subsingleton.elim (α := Fin 1) _ _), j, rfl⟩

end Objects

/-! ### Their maps -/

section Moves

variable (φ : R ⟶ R')

/-- A step under a map of algebras. -/
def stepMap (a : Fin 2) {σ : K ⟶ R} {σ' : K ⟶ R'} (h : σ ≫ φ = σ') :
    (stepAt.{u, w} (c := c) a σ).Hom (stepAt a σ') where
  operation := 𝟙 _
  map := φ
  place_comp _ := h
  multiplicity_eq := (Hom.id (stepAt a σ)).multiplicity_eq

variable {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair c τ) {τ' : Fin 2 → (K ⟶ R')} (hτ' : IsPair c τ')
  (h : ∀ j, τ j ≫ φ = τ' j)

/-- A join under a map of algebras. -/
def joinMap (i : Fin 2) : (joinAt.{u, w} hτ i).Hom (joinAt hτ' i) where
  operation := 𝟙 _
  map := φ
  place_comp j := (congrArg (τ · ≫ φ) (labelMap_id j)).trans (h j)
  multiplicity_eq := (Hom.id (joinAt hτ i)).multiplicity_eq

/-- The output under a map of algebras. -/
def twoMap : (twoAt.{u, w} hτ).Hom (twoAt hτ') where
  operation := 𝟙 _
  map := φ
  place_comp j := (congrArg (τ · ≫ φ) (labelMap_id j)).trans (h j)
  multiplicity_eq := (Hom.id (twoAt hτ)).multiplicity_eq

end Moves

section Parts

variable {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair c τ)

/-- A step of a join. -/
def joinToStepAt (i a : Fin 2) : (joinAt.{u, w} hτ i).Hom (stepAt a (τ a)) where
  operation := joinToStep i a
  map := 𝟙 R
  place_comp _ := by
    match i with
    | 0 => exact Category.comp_id _
    | 1 => exact Category.comp_id _
  multiplicity_eq (b : Fin 2) hb (j : Fin 2) := by
    refine (setMultiplicity_of_total (f := joinToStep i a) (fun a : Fin 2 => a) (fun _ => rfl)
      (fun _ => rfl) _ hb j).trans ?_
    obtain rfl : b = a := Option.some_injective _ hb.2
    have key : ∀ b j : Fin 2, ∑ a : Fin 2 with a = b, (if a = j then (1 : ℤ) else 0) =
      ∑ _i : Fin 1 with b = j, if b = b then 1 else 0 := by decide
    match i with
    | 0 => exact key b j
    | 1 => exact key b j

/-- The output of a join. -/
def joinToTwoAt (i : Fin 2) : (joinAt.{u, w} hτ i).Hom (twoAt hτ) where
  operation := joinToTwo i
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 1) hb (j : Fin 2) := by
    refine (setMultiplicity_of_total (f := joinToTwo i) (fun _ => (0 : Fin 1)) (fun _ => rfl)
      (index_join i) _ hb j).trans ?_
    have key : ∀ (b : Fin 1) (j : Fin 2), ∑ a : Fin 2 with (0 : Fin 1) = b,
      (if a = j then (1 : ℤ) else 0) = ∑ i : Fin 2 with i = j, 1 := by decide
    exact key b j

/-- The steps at one place exchanged. -/
def stepSwapAt (a : Fin 2) (φ : K ⟶ R) :
    (stepAt.{u, w} (c := c) a φ).Hom (stepAt (Equiv.swap 0 1 a) φ) where
  operation := stepSwap a
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 2) hb (j : Fin 1) := by
    refine (setMultiplicity_of_total (f := stepSwap a) (fun a : Fin 2 => Equiv.swap (0 : Fin 2) 1 a)
      (fun _ => rfl) (fun _ => rfl) _ hb j).trans ?_
    have key : ∀ (a b : Fin 2) (j : Fin 1), ∑ a' : Fin 2 with Equiv.swap (0 : Fin 2) 1 a' = b,
      (if a' = a then (1 : ℤ) else 0) =
        ∑ i : Fin 1 with i = j, if b = Equiv.swap (0 : Fin 2) 1 a then 1 else 0 := by decide
    exact key a b j

end Parts

section Convolved

variable (φ : K ⟶ R)

variable (c) in
theorem isPair_const : IsPair c fun _ : Fin 2 => φ :=
  fun _ _ _ => by simp

/-- A join at one place as part of the convolution. -/
def convolvedToJoinAt (i : Fin 2) :
    (convolvedAt.{u, w} (c := c) φ).Hom (joinAt (isPair_const c φ) i) where
  operation := convolveToJoin i
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 2) hb (j : Fin 1) := by
    match i with
    | 0 =>
      refine (setMultiplicity_of_total (f := convolveToJoin 0) (fun a : Fin 2 => a)
        (fun _ => rfl) (fun _ => rfl) _ hb j).trans ?_
      have key : ∀ (b : Fin 2) (j : Fin 1), ∑ a' : Fin 2 with a' = b, (1 : ℤ) =
        ∑ i : Fin 2 with (0 : Fin 1) = j, if b = i then 1 else 0 := by decide
      exact key b j
    | 1 =>
      refine (setMultiplicity_of_total (f := convolveToJoin 1)
        (fun a : Fin 2 => Equiv.swap (0 : Fin 2) 1 a) (fun _ => rfl) (fun _ => rfl) _ hb j).trans ?_
      have key : ∀ (b : Fin 2) (j : Fin 1), ∑ a' : Fin 2 with Equiv.swap (0 : Fin 2) 1 a' = b,
        (1 : ℤ) = ∑ i : Fin 2 with (0 : Fin 1) = j, if b = i then 1 else 0 := by decide
      exact key b j

/-- The output of the joins as part of the convolution. -/
def convolvedToMergedAt (i : Fin 2) :
    (convolvedAt.{u, w} (c := c) φ).Hom (mergedAt φ) where
  operation := convolveToMerge i
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 1) hb (j : Fin 1) := by
    refine (setMultiplicity_of_total (f := convolveToMerge i) (fun _ => (0 : Fin 1))
      (fun _ => rfl) (fun a => ?_) _ hb j).trans ?_
    · match i with
      | 0 => rfl
      | 1 => rfl
    · have key : ∀ (b j : Fin 1), ∑ a' : Fin 2 with (0 : Fin 1) = b, (1 : ℤ) =
        ∑ i : Fin 1 with i = j, 2 := by decide
      exact key b j

/-- The output of the joins. -/
def mergedToTwoAt : (mergedAt.{u, w} (c := c) φ).Hom (twoAt (isPair_const c φ)) where
  operation := mergeToTwo
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 1) hb (j : Fin 1) := by
    refine (setMultiplicity_of_total (f := mergeToTwo) (fun a : Fin 1 => a) (fun _ => rfl)
      (fun _ => rfl) _ hb j).trans ?_
    have key : ∀ (b j : Fin 1), ∑ a' : Fin 1 with a' = b, (2 : ℤ) =
      ∑ i : Fin 2 with (0 : Fin 1) = j, 1 := by decide
    exact key b j

/-- The output of the convolution. -/
def mergedToOneAt : (mergedAt.{u, w} (c := c) φ).Hom (oneAt φ) where
  operation := mergeToOne
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 1) hb (j : Fin 1) := by
    refine (setMultiplicity_of_total (f := mergeToOne) (fun a : Fin 1 => a) (fun _ => rfl)
      (fun _ => rfl) _ hb j).trans ?_
    have key : ∀ (b j : Fin 1), ∑ a' : Fin 1 with a' = b, (2 : ℤ) =
      ∑ i : Fin 1 with i = j, 2 := by decide
    exact key b j

end Convolved

section Apart

variable {τ : Fin 2 → (K ⟶ R)} (hτ : IsPair c τ)
  (hu : ∀ i j, i ≠ j → IsUnit ((τ i).hom c - (τ j).hom c))

/-- A join as part of the joins with labels apart. -/
def apartToJoinAt (i : Fin 2) : (apartAt.{u, w} hτ hu).Hom (joinAt hτ i) where
  operation := apartToJoin i
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 2) hb (j : Fin 2) := by
    refine (setMultiplicity_of_total (f := apartToJoin i) (fun a : Fin 2 => a) (fun _ => rfl)
      (fun _ => rfl) _ hb j).trans ?_
    have key : ∀ (b j : Fin 2), ∑ a' : Fin 2 with a' = b, (if a' = j then (1 : ℤ) else 0) =
      ∑ i : Fin 2 with i = j, if b = i then 1 else 0 := by decide
    exact key b j

/-- The output as part of the joins with labels apart. -/
def apartToSeparatedAt (i : Fin 2) : (apartAt.{u, w} hτ hu).Hom (separatedAt hτ hu) where
  operation := apartToSeparate i
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 1) hb (j : Fin 2) := by
    refine (setMultiplicity_of_total (f := apartToSeparate i) (fun _ => (0 : Fin 1))
      (fun _ => rfl) (index_join i) _ hb j).trans ?_
    have key : ∀ (b : Fin 1) (j : Fin 2), ∑ a' : Fin 2 with (0 : Fin 1) = b,
      (if a' = j then (1 : ℤ) else 0) = ∑ i : Fin 2 with i = j, 1 := by decide
    exact key b j

/-- The output with labels that may meet. -/
def separatedToTwoAt : (separatedAt.{u, w} hτ hu).Hom (twoAt hτ) where
  operation := separateToTwo
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 1) hb (j : Fin 2) := by
    refine (setMultiplicity_of_total (f := separateToTwo) (fun a : Fin 1 => a) (fun _ => rfl)
      (fun _ => rfl) _ hb j).trans ?_
    have key : ∀ (b : Fin 1) (j : Fin 2), ∑ a' : Fin 1 with a' = b, (1 : ℤ) =
      ∑ i : Fin 2 with i = j, 1 := by decide
    exact key b j

/-- The output with labels apart. -/
def separatedToOutputAt : (separatedAt.{u, w} hτ hu).Hom (outputAt hτ hu) where
  operation := separateToApart
  map := 𝟙 R
  place_comp _ := Category.comp_id _
  multiplicity_eq (b : Fin 1) hb (j : Fin 2) := by
    refine (setMultiplicity_of_total (f := separateToApart) (fun a : Fin 1 => a) (fun _ => rfl)
      (fun _ => rfl) _ hb j).trans ?_
    have key : ∀ (b : Fin 1) (j : Fin 2), ∑ a' : Fin 1 with a' = b, (1 : ℤ) =
      ∑ i : Fin 2 with i = j, 1 := by decide
    exact key b j

end Apart

end SpacedSteps

end SatakeTheory
