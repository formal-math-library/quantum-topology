import Canon.AlgebraicTopology.StableHomotopy.MadsenTillmann
import Canon.AlgebraicTopology.StableHomotopy.Colimit
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# The length function of the Thom spaces of frames

The square length `|v|²` of the vector of a point `[p, A, v]` of the Thom space
`StiefelThom.Space ρ P c n q` does not depend on the representative and is `1` at the base point.
It is preserved by the maps of Thom spaces over maps of `P` and by the stabilisation maps, and so
it passes to colimits of sequences of spectra of Thom spaces.

## Main definitions

* `StiefelThom.Space.normSq`: the function `[p, A, v] ↦ |v|²` on the Thom space.
* `StiefelThom.Disc.zeroSection`: the point `(p, (0, 1), 0)` of the zero section of the disc
  bundle over the standard frame.
* `SequentialSpectrum.colimitSpaceLift`: the function on a space of the colimit of a sequence of
  spectra induced by a compatible family of functions.
-/

open Matrix CategoryTheory

namespace StiefelThom

variable {Γ : Type} [Group Γ] {n m : ℕ} {P : Type} {c : Bool} {q : ℕ}

/-- The square length `|v|²` of the vector of a point `[p, A, v]` of the Thom space; it is `1` at
the base point. -/
def Space.normSq (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P] :
    Space ρ P c n q → ℝ :=
  Quotient.lift (Sum.elim (fun x : Disc P c q n m => x.1.2.2 ⬝ᵥ x.1.2.2) fun _ => 1) (by
    rintro a b (h | ⟨γ, rfl⟩)
    · rcases a with x | u <;> rcases b with y | w
      · exact h.1.trans h.2.symm
      · exact h.1
      · exact h.2.symm
      · rfl
    · rcases a with x | u <;> rfl)

section

variable (ρ : Γ →* orthogonalGroup (Fin m) ℝ) [MulAction Γ P]

/-- The square length of the class of a point `(p, A, v)` of the disc bundle is `|v|²`. -/
@[simp]
theorem Space.normSq_mk (x : Disc P c q n m) :
    Space.normSq ρ (Space.mk ρ x) = x.1.2.2 ⬝ᵥ x.1.2.2 :=
  rfl

/-- The square length at the base point of the Thom space is `1`. -/
@[simp]
theorem Space.normSq_base : Space.normSq ρ (Space.base ρ : Space ρ P c n q) = 1 :=
  rfl

/-- A point of the Thom space is the base point exactly when its length is one. -/
theorem Space.normSq_eq_one_iff (z : Space ρ P c n q) :
    Space.normSq ρ z = 1 ↔ z = Space.base ρ := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · exact ⟨fun h => Space.mk_eq_base h, fun h => (congrArg (Space.normSq ρ) h).trans rfl⟩
    · exact ⟨fun _ => rfl, fun _ => rfl⟩

end

section Map

variable {Γ' : Type} [Group Γ'] {P' : Type} [MulAction Γ P] [MulAction Γ' P']

/-- The map of Thom spaces over an equivariant map keeps the square length. -/
theorem Space.normSq_map {ρ : Γ →* orthogonalGroup (Fin m) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin m) ℝ} {φ : Γ →* Γ'} (hρ : ∀ γ, ρ' (φ γ) = ρ γ) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (z : Space ρ P c n q) :
    Space.normSq ρ' (Space.map hρ hf z) = Space.normSq ρ z := by
  induction z using Quotient.inductionOn with
  | _ a => rcases a with x | u <;> rfl

/-- The stabilisation map `Space.stab` of Thom spaces keeps the square length. -/
theorem Space.normSq_stab {ρ : Γ →* orthogonalGroup (Fin n) ℝ}
    {ρ' : Γ' →* orthogonalGroup (Fin (n + 1)) ℝ} {φ : Γ →* Γ'}
    (hρ : ∀ γ, (ρ' (φ γ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) = succDiag (ρ γ)) {f : P → P'}
    (hf : ∀ γ p, f (γ • p) = φ γ • f p) (z : Space ρ P c n q) :
    Space.normSq ρ' (Space.stab hρ hf z) = Space.normSq ρ z := by
  induction z using Quotient.inductionOn with
  | _ a =>
    rcases a with x | u
    · change cons x.1.2.2 0 ⬝ᵥ cons x.1.2.2 0 = x.1.2.2 ⬝ᵥ x.1.2.2
      rw [cons_dotProduct, mul_zero, add_zero]
    · rfl

end Map

/-- The point `(p, (0, 1), 0)` of the zero section of the disc bundle, over the standard frame of
`n` vectors of `ℝ^{q+n}`, which spans the last `n` coordinates. -/
def Disc.zeroSection (p : P) (c : Bool) (q n : ℕ) : Disc P c q n n :=
  ⟨(p, Matrix.fromRows 0 1, 0), by
    refine ⟨?_, fun _ => ?_, ?_⟩
    · change (Matrix.fromRows (0 : Matrix (Fin q) (Fin n) ℝ) 1)ᵀ * Matrix.fromRows 0 1 = 1
      rw [Matrix.transpose_fromRows, Matrix.fromCols_mul_fromRows]
      simp
    · exact Matrix.mulVec_zero _
    · change (0 : Fin q ⊕ Fin n → ℝ) ⬝ᵥ 0 ≤ 1
      simp⟩

/-- The vector of a point of the zero section of the disc bundle has square length `0`. -/
theorem Disc.zeroSection_dotProduct (p : P) (c : Bool) (q n : ℕ) :
    (Disc.zeroSection p c q n).1.2.2 ⬝ᵥ (Disc.zeroSection p c q n).1.2.2 = 0 := by
  change (0 : Fin q ⊕ Fin n → ℝ) ⬝ᵥ 0 = 0
  simp

end StiefelThom

namespace SequentialSpectrum

universe u

variable (F : ℕ → SequentialSpectrum.{u}) (f : ∀ m, F m ⟶ F (m + 1))

/-- The function on the `n`-th space of the colimit of a sequence of spectra induced by a
compatible family of functions on the `n`-th spaces. -/
def colimitSpaceLift {Z : Type*} (n : ℕ) (h : ∀ m, (F m).space n → Z)
    (hh : ∀ m x, h (m + 1) (Hom.app (f m) n x) = h m x) : (colimit F f).space n → Z :=
  Quot.lift (fun a : Σ m, (F m).space n => h a.1 a.2) (by
    rintro a _ rfl
    exact (hh a.1 a.2).symm)

/-- The function on the `n`-th space of the colimit induced by a compatible family `h` takes the
image of a point `x` of the `m`-th spectrum to `h m x`. -/
theorem colimitSpaceLift_colimitIncl {Z : Type*} (n : ℕ) (h : ∀ m, (F m).space n → Z)
    (hh : ∀ m x, h (m + 1) (Hom.app (f m) n x) = h m x) (m : ℕ) (x : (F m).space n) :
    colimitSpaceLift F f n h hh (Hom.app (colimitIncl F f m) n x) = h m x :=
  rfl

/-- The function on the `n`-th space of the colimit induced by a compatible family `h` takes the
base point to the value of `h 0` at the base point of the first spectrum. -/
theorem colimitSpaceLift_base {Z : Type*} (n : ℕ) (h : ∀ m, (F m).space n → Z)
    (hh : ∀ m x, h (m + 1) (Hom.app (f m) n x) = h m x) :
    colimitSpaceLift F f n h hh ((colimit F f).base n) = h 0 ((F 0).base n) :=
  rfl

/-- Every point of a space of the colimit of a sequence of spectra comes from a space of the
sequence. -/
theorem exists_colimitIncl_app_eq (n : ℕ) (z : (colimit F f).space n) :
    ∃ (m : ℕ) (x : (F m).space n), Hom.app (colimitIncl F f m) n x = z :=
  Quot.inductionOn z fun a => ⟨a.1, a.2, rfl⟩

end SequentialSpectrum
