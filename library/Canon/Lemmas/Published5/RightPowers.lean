/-
The two bracketings of the tensor powers of an object.
-/
import Canon.BraidRep.AtPair
import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.KazhdanWenzl.BCD.Kauffman.TensorPowPlace

/-!
# Operators on right-bracketed tensor powers

There are two forms of the tensor powers of an object `X`: `KazhdanWenzl.lpow X m`, bracketed to the
left, and `BraidRep.tensorPow X m`, bracketed to the right with the unit object at the end. The map
`KazhdanWenzl.toTensorPow` carries morphisms from the first form to the second.

* `Published5.toTensorPow_whiskerRight`: one more factor on the right.
* `Published5.toTensorPow_ePlace_hom`: an automorphism of `X ⊗ X` in two neighbouring factors.
-/

universe v u

namespace Published5

open CategoryTheory MonoidalCategory BraidRep _root_.KazhdanWenzl FrobeniusSchur

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The isomorphism from the left-bracketed to the right-bracketed power treats the last factor as
follows: it is moved to its place in the right-bracketed power. -/
theorem lpowTensorPowIso_succ (X : C) : ∀ m, lpowTensorPowIso X (m + 1) =
    whiskerRightIso (lpowTensorPowIso X m) X ≪≫ tensorPowShift X m
  | 0 => by
    ext
    change ((λ_ X).hom ≫ (ρ_ X).inv) ≫ X ◁ 𝟙 _ = 𝟙 _ ▷ X ≫ (λ_ X).hom ≫ (ρ_ X).inv
    simp
  | m + 1 => by
    ext
    have h := congrArg Iso.hom (lpowTensorPowIso_succ X m)
    change (lpowSuccIso X (m + 1)).hom ≫ X ◁ (lpowTensorPowIso X (m + 1)).hom =
      ((lpowSuccIso X m).hom ≫ X ◁ (lpowTensorPowIso X m).hom) ▷ X ≫
        (α_ X (tensorPow X m) X).hom ≫ X ◁ (tensorPowShift X m).hom
    rw [h, lpowSuccIso_succ]
    simp

/-- One more factor on the right: on right-bracketed powers the new factor is moved to its place. -/
theorem toTensorPow_whiskerRight {m n : ℕ} (f : lpow X m ⟶ lpow X n) :
    toTensorPow (n := m + 1) (m := n + 1) (f ▷ X) =
      (tensorPowShift X m).inv ≫ toTensorPow f ▷ X ≫ (tensorPowShift X n).hom := by
  rw [toTensorPow, lpowTensorPowIso_succ, lpowTensorPowIso_succ, toTensorPow]
  simp

/-- Changing the bracketing is injective on morphisms. -/
theorem toTensorPow_injective {m n : ℕ} :
    Function.Injective (toTensorPow : (lpow X m ⟶ lpow X n) → _) := fun f g h => by
  rw [toTensorPow, toTensorPow, cancel_epi, cancel_mono] at h
  exact h

/-- Changing the bracketing of a scalar multiple. -/
theorem toTensorPow_smul {k : Type*} [Field k] [Preadditive C] [Linear k C] {m n : ℕ} (c : k)
    (f : lpow X m ⟶ lpow X n) : toTensorPow (c • f) = c • toTensorPow f := by
  rw [toTensorPow, toTensorPow, Linear.smul_comp, Linear.comp_smul]

/-- A map out of the unit object crosses the object `X` in the same way in the two forms of the
tensor powers. -/
theorem crossing_iff {k : Type*} [Field k] [Preadditive C] [Linear k C] {n : ℕ}
    (ν : 𝟙_ C ⟶ lpow X n) (f : lpow X (n + 1) ⟶ lpow X (n + 1)) (θ : k) :
    ((ρ_ X).inv ≫ X ◁ (ν ≫ (lpowTensorPowIso X n).hom)) ≫ toTensorPow f =
        θ • ((λ_ X).inv ≫ (ν ≫ (lpowTensorPowIso X n).hom) ▷ X ≫ (tensorPowShift X n).hom) ↔
      shiftL (b := 0) (b' := n) ν ≫ f = θ • ν ▷ X := by
  have h0 : toTensorPow (n := 0) (m := n) ν = ν ≫ (lpowTensorPowIso X n).hom := Category.id_comp _
  have h1 : (ρ_ X).inv ≫ toTensorPow (n := 1) (m := n + 1) (shiftL (b := 0) (b' := n) ν ≫ f) =
      ((ρ_ X).inv ≫ X ◁ (ν ≫ (lpowTensorPowIso X n).hom)) ≫ toTensorPow f := by
    rw [toTensorPow_comp, toTensorPow_shiftL, ← h0]
    exact (Category.assoc _ _ _).symm
  have h2 : (ρ_ X).inv ≫ toTensorPow (n := 1) (m := n + 1) (θ • ν ▷ X) =
      θ • ((λ_ X).inv ≫ (ν ≫ (lpowTensorPowIso X n).hom) ▷ X ≫ (tensorPowShift X n).hom) := by
    have h3 : toTensorPow (n := 1) (m := n + 1) (ν ▷ X) = ((ρ_ X).hom ≫ (λ_ X).inv) ≫
        (ν ≫ (lpowTensorPowIso X n).hom) ▷ X ≫ (tensorPowShift X n).hom := by
      rw [← h0]
      exact toTensorPow_whiskerRight (m := 0) (n := n) ν
    refine (congrArg _ (toTensorPow_smul (m := 1) (n := n + 1) θ (ν ▷ X))).trans ?_
    refine (Linear.comp_smul _ _ _ _ _ _).trans (congrArg (θ • ·) ?_)
    refine (congrArg _ h3).trans (Eq.trans ?_ (Iso.inv_hom_id_assoc (ρ_ X) _))
    exact congrArg _ (Category.assoc _ _ _)
  rw [← h1, ← h2]
  exact (cancel_epi _).trans toTensorPow_injective.eq_iff

/-- Changing the bracketing is injective. -/
theorem toTensorPow_eq_zero_iff [Preadditive C] {m n : ℕ} (f : lpow X m ⟶ lpow X n) :
    toTensorPow f = 0 ↔ f = 0 := by
  rw [toTensorPow, Preadditive.IsIso.comp_left_eq_zero, Preadditive.IsIso.comp_right_eq_zero]

/-- An automorphism of `X ⊗ X` in two neighbouring factors, as a placed endomorphism. -/
theorem atPair_hom (op : X ⊗ X ≅ X ⊗ X) : ∀ (m : ℕ) (i : Fin m),
    (atPair op m i).hom = place X op.hom m i
  | 0, i => i.elim0
  | m + 1, i => by
    induction i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [place_succ, ← atPair_hom op m j]
      rfl

/-- An automorphism of `X ⊗ X` in two neighbouring factors keeps its place. -/
theorem toTensorPow_ePlace_hom [Preadditive C] (op : X ⊗ X ≅ X ⊗ X) (m : ℕ) (i : Fin m) :
    toTensorPow (ePlace op.hom (m + 1) i) = (atPair op m i).hom :=
  (toTensorPow_ePlace op.hom m i).trans (atPair_hom op m i).symm

end Published5
