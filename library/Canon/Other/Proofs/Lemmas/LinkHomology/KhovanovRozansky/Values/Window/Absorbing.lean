import Mathlib.CategoryTheory.Linear.Basic
import Mathlib.Algebra.Field.Rat

/-!
# Maps through stages that are absorbed by a final object

In a linear category fix an object `A` with an endomorphism `y`. A stage is an object with some
endomorphisms, its dots, and a map from `A`, its unit. A map to `A` is absorbed with exponent `i`
when the dots slide to `y` along it and the unit followed by it is a non-zero multiple of `y ^ i`.
A map of stages raises the exponent by `e` when precomposed with it every absorbed map stays
absorbed, its exponent raised by `e`. These maps compose. Over the rings of circles
in a flat window the dots are the marks and the units are the births; this is what makes its map
unique up to a factor.

## Main definitions

* `AbsorbingStage`, `AbsorbingStage.RaisesExponent`.

## Main results

* `AbsorbingStage.RaisesExponent.comp`, `AbsorbingStage.raisesExponent_zero`,
  `AbsorbingStage.raisesExponent_of_reverse`.
-/

namespace Canon.LinkHomology.KhovanovRozansky

open CategoryTheory

universe v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℚ C] {A : C}

/-- An object with dots and a unit from `A`. -/
structure AbsorbingStage (A : C) where
  /-- The object. -/
  obj : C
  /-- The dots. -/
  dots : Set (End obj)
  /-- The unit. -/
  unit : A ⟶ obj

namespace AbsorbingStage

variable (y : End A)

/-- The dots slide to `y` along a map to `A`. -/
def Slides (S : AbsorbingStage A) (F : S.obj ⟶ A) : Prop :=
  ∀ m ∈ S.dots, m ≫ F = F ≫ y

/-- A map to `A` along which the dots slide to `y` and that takes the unit to a non-zero multiple
of `y ^ i`. -/
def IsAbsorbed (S : AbsorbingStage A) (F : S.obj ⟶ A) (i : ℕ) : Prop :=
  S.Slides y F ∧ ∃ c : ℚ, c ≠ 0 ∧ S.unit ≫ F = c • (y ^ i : End A)

/-- Precomposed with `h` every absorbed map stays absorbed, its exponent raised by `e`. -/
def RaisesExponent {S S' : AbsorbingStage A} (h : S.obj ⟶ S'.obj) (e : ℕ) : Prop :=
  ∀ (F : S'.obj ⟶ A) (i : ℕ), S'.IsAbsorbed y F i → S.IsAbsorbed y (h ≫ F) (i + e)

variable {y} {S S' S'' : AbsorbingStage A} {h : S.obj ⟶ S'.obj} {e : ℕ}

/-- The exponents add. -/
theorem RaisesExponent.comp {h' : S'.obj ⟶ S''.obj} {e' : ℕ} (hh : RaisesExponent y h e)
    (hh' : RaisesExponent y h' e') : RaisesExponent y (h ≫ h') (e + e') := fun F i hF => by
  simpa [add_assoc, add_comm e' e] using hh _ _ (hh' F i hF)

/-- The identity raises by zero. -/
theorem raisesExponent_id (S : AbsorbingStage A) : RaisesExponent y (𝟙 S.obj) 0 :=
  fun F i hF => by simpa using hF

omit [Preadditive C] [Linear ℚ C] in
/-- Along a map that carries each dot to one, absorbed maps go on sliding. -/
theorem Slides.comp {F : S'.obj ⟶ A} (hF : S'.Slides y F)
    (hdot : ∀ m ∈ S.dots, ∃ m' ∈ S'.dots, m ≫ h = h ≫ m') : S.Slides y (h ≫ F) := fun m hm => by
  obtain ⟨m', hm', e⟩ := hdot m hm
  rw [reassoc_of% e, hF m' hm', Category.assoc]

/-- A map that carries dots to dots and the unit to a non-zero multiple of the unit, as a birth or
a merge does, raises by zero. -/
theorem raisesExponent_zero (hdot : ∀ m ∈ S.dots, ∃ m' ∈ S'.dots, m ≫ h = h ≫ m') {c : ℚ}
    (hc : c ≠ 0) (hu : S.unit ≫ h = c • S'.unit) : RaisesExponent y h 0 := fun F i hF => by
  obtain ⟨hs, a, ha, hua⟩ := hF
  refine ⟨hs.comp hdot, c * a, mul_ne_zero hc ha, ?_⟩
  rw [reassoc_of% hu, Linear.smul_comp, hua, smul_smul]
  simp

/-- A map that carries dots to dots, with a map back that takes unit to unit and makes with it a
multiplication by dots of weight `e`, as a split does, raises by `e`. -/
theorem raisesExponent_of_reverse (hdot : ∀ m ∈ S.dots, ∃ m' ∈ S'.dots, m ≫ h = h ≫ m')
    (g : S'.obj ⟶ S.obj) {c a : ℚ} (hc : c ≠ 0) (ha : a ≠ 0) (hg : S'.unit ≫ g = c • S.unit)
    (hgh : ∀ F, S'.Slides y F → g ≫ h ≫ F = a • (F ≫ (y ^ e : End A))) :
    RaisesExponent y h e := fun F i hF => by
  obtain ⟨hs, b, hb, hub⟩ := hF
  refine ⟨hs.comp hdot, c⁻¹ * (a * b), mul_ne_zero (inv_ne_zero hc) (mul_ne_zero ha hb), ?_⟩
  have e₁ : S.unit = c⁻¹ • (S'.unit ≫ g) := by rw [hg, inv_smul_smul₀ hc]
  rw [e₁, Linear.smul_comp, Category.assoc, hgh F hs, Linear.comp_smul, reassoc_of% hub,
    Linear.smul_comp, smul_smul, smul_smul, ← End.mul_def, ← pow_add, add_comm e i]
  simp [mul_assoc]

end AbsorbingStage

end Canon.LinkHomology.KhovanovRozansky
