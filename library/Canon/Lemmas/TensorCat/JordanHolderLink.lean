/-
The two forms of Jordan–Hölder series of subobjects, and of the multiplicity `[X : Y]`.
-/
import Canon.CategoryTheory.Abelian.LocallyFinite.JordanHolder
import Canon.Lemmas.TensorCat.CompositionMultiplicityFamily

/-!
# Jordan–Hölder series as structures and as chains

`CategoryTheory.JordanHolderSeries X` is a chain of subobjects of `X` with simple quotients,
bundled with the proofs that it starts at `0` and ends at `X`;
`CategoryTheory.Abelian.IsJordanHolderSeries` is the same condition on a chain. This file passes
from one to the other, and compares the multiplicity `CategoryTheory.compositionMultiplicity`,
an infimum over all series with values in `ℕ∞`, with
`CategoryTheory.Abelian.compositionMultiplicity`, the multiplicity in a chosen series.

## Main results

* `CategoryTheory.JordanHolderSeries.isJordanHolderSeries`,
  `CategoryTheory.JordanHolderSeries.ofIsJordanHolderSeries`: the two forms of a series.
* `CategoryTheory.JordanHolderSeries.multiplicity_eq_seriesMultiplicity`: the two counts of the
  quotients isomorphic to a given object agree.
* `CategoryTheory.compositionMultiplicity_eq_coe`,
  `CategoryTheory.compositionMultiplicity_eq_top`: the infimum is the multiplicity in a chosen
  series when `X` has a series, and `⊤` otherwise.
* `CategoryTheory.toNat_compositionMultiplicity`: read in `ℕ`, the infimum is
  `CategoryTheory.Abelian.compositionMultiplicity`.
* `CategoryTheory.toNat_compositionMultiplicity_of_iso`: its value on isomorphic copies of a
  simple object and of the object counted.
* `CategoryTheory.objectLength_eq_coe`, `CategoryTheory.objectLength_eq_top`: the same for the
  length.
-/

namespace CategoryTheory

open Limits

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] {X : C}

namespace JordanHolderSeries

/-- The chain of a Jordan–Hölder series is a Jordan–Hölder series of subobjects. -/
theorem isJordanHolderSeries (s : JordanHolderSeries X) :
    Abelian.IsJordanHolderSeries (X := X) s.toRelSeries :=
  ⟨s.head_eq_bot, s.last_eq_top⟩

/-- A chain of subobjects from `0` to `X` with simple quotients, as a Jordan–Hölder series. -/
def ofIsJordanHolderSeries {s : RelSeries (Abelian.simpleQuotient X)}
    (hs : Abelian.IsJordanHolderSeries s) : JordanHolderSeries X where
  toRelSeries := s
  head_eq_bot := hs.1
  last_eq_top := hs.2

/-- The number of factors of a Jordan–Hölder series that are isomorphic to `Y` is the
multiplicity of `Y` in its chain. -/
theorem multiplicity_eq_seriesMultiplicity (s : JordanHolderSeries X) (Y : C) :
    s.multiplicity Y = Abelian.seriesMultiplicity (X := X) s.toRelSeries Y :=
  Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    ⟨fun h => ⟨Exists.fst (s.step i), h⟩, fun ⟨_, h⟩ => h⟩)

end JordanHolderSeries

/-- An object has a Jordan–Hölder series exactly when it has a Jordan–Hölder series of
subobjects. -/
theorem nonempty_jordanHolderSeries_iff :
    Nonempty (JordanHolderSeries X) ↔
      ∃ s : RelSeries (Abelian.simpleQuotient X), Abelian.IsJordanHolderSeries s :=
  ⟨fun ⟨s⟩ => ⟨_, s.isJordanHolderSeries⟩,
    fun ⟨_, hs⟩ => ⟨JordanHolderSeries.ofIsJordanHolderSeries hs⟩⟩

/-- For an object with a Jordan–Hölder series, the infimum over all series of the multiplicity
of `Y` is the multiplicity of `Y` in a chosen series. -/
theorem compositionMultiplicity_eq_coe (h : Nonempty (JordanHolderSeries X)) (Y : C) :
    compositionMultiplicity X Y = (Abelian.compositionMultiplicity X Y : ℕ∞) := by
  have := h
  have hs : ∀ s : JordanHolderSeries X,
      (s.multiplicity Y : ℕ∞) = (Abelian.compositionMultiplicity X Y : ℕ∞) := fun s => by
    rw [s.multiplicity_eq_seriesMultiplicity,
      Abelian.compositionMultiplicity_eq s.isJordanHolderSeries]
  rw [compositionMultiplicity, iInf_congr hs, iInf_const]

/-- For an object without Jordan–Hölder series the infimum is `⊤`. -/
theorem compositionMultiplicity_eq_top (h : ¬ Nonempty (JordanHolderSeries X)) (Y : C) :
    compositionMultiplicity X Y = ⊤ := by
  have := not_nonempty_iff.1 h
  exact iInf_of_empty _

/-- Read in `ℕ`, with `0` for `⊤`, the infimum over all Jordan–Hölder series of the multiplicity
of `Y` is the multiplicity `[X : Y]` in a chosen series, `0` for an object without series. -/
theorem toNat_compositionMultiplicity (X Y : C) :
    (compositionMultiplicity X Y).toNat = Abelian.compositionMultiplicity X Y := by
  by_cases h : Nonempty (JordanHolderSeries X)
  · rw [compositionMultiplicity_eq_coe h, ENat.toNat_natCast]
  · rw [compositionMultiplicity_eq_top h, ENat.toNat_top,
      Abelian.compositionMultiplicity_of_not_exists fun h' =>
        h (nonempty_jordanHolderSeries_iff.2 h')]

open Classical in
/-- The multiplicity of `Y` in an object isomorphic to a simple object `S`, read in `ℕ`: it is
`1` when `S` is isomorphic to `Y`, and `0` otherwise. -/
theorem toNat_compositionMultiplicity_of_iso {S : C} [Simple S] (e : X ≅ S) (Y : C) :
    (compositionMultiplicity X Y).toNat = if Nonempty (S ≅ Y) then 1 else 0 := by
  rw [toNat_compositionMultiplicity, Abelian.compositionMultiplicity_of_iso_simple e,
    Abelian.isoIndicator]

/-- For an object with a Jordan–Hölder series, the length is the number of steps of every
series. -/
theorem objectLength_eq_coe (s : JordanHolderSeries X) : objectLength X = (s.length : ℕ∞) := by
  have : Nonempty (JordanHolderSeries X) := ⟨s⟩
  have hs : ∀ t : JordanHolderSeries X, (t.length : ℕ∞) = (s.length : ℕ∞) := fun t => by
    rw [t.isJordanHolderSeries.length_eq s.isJordanHolderSeries]
  rw [objectLength, iInf_congr hs, iInf_const]

/-- The length of an object without Jordan–Hölder series is `⊤`. -/
theorem objectLength_eq_top (h : ¬ Nonempty (JordanHolderSeries X)) : objectLength X = ⊤ := by
  have := not_nonempty_iff.1 h
  exact iInf_of_empty _

end CategoryTheory
