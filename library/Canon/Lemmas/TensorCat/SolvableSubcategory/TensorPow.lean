/-
Powers of an object of prime order and fusion subcategories.
-/
import Canon.Lemmas.BraidRep.Generator
import Canon.Lemmas.TensorCat.LocallyFinite
import Canon.Lemmas.TensorCat.ThickMonoidal
import Mathlib.Data.Int.GCD

/-!
# Powers of an object of prime order in a fusion subcategory

Let `Z` be an object of a monoidal category with `Z^p ≅ 𝟙` for a prime `p`, and let `P` be a
class of objects closed under tensor products, retracts and direct sums
(`TensorCat.IsThickMonoidal`). The exponents `n` with `Z^n` in `P` are closed under addition
and under adding or removing multiples of `p`; as every `0 < j < p` is invertible modulo `p`,
the class `P` contains all powers of `Z` as soon as it contains one power `Z^j` with
`0 < j < p`.

* `BraidRep.nonempty_tensorPow_mul_iso_unit`: if `Z^p ≅ 𝟙` then `Z^(l * p) ≅ 𝟙` for all `l`.
* `TensorCat.IsThickMonoidal.prop_tensorPow_of_prime`: if `P` contains `Z^j` for some
  `0 < j < p`, it contains every power of `Z`.
* `TensorCat.IsThickMonoidal.not_prop_tensorPow`: a fusion subcategory that does not contain
  the direct sum of the powers `Z^i`, `i < p`, contains no power `Z^j` with `0 < j < p`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

/-- If `Z^p` is isomorphic to the unit object, so is `Z^(l * p)` for every `l`. -/
theorem BraidRep.nonempty_tensorPow_mul_iso_unit {C : Type u} [Category.{v} C]
    [MonoidalCategory C] {Z : C} {p : ℕ} (hZp : Nonempty (BraidRep.tensorPow Z p ≅ 𝟙_ C))
    (l : ℕ) : Nonempty (BraidRep.tensorPow Z (l * p) ≅ 𝟙_ C) := by
  induction l with
  | zero =>
    rw [Nat.zero_mul]
    exact ⟨Iso.refl _⟩
  | succ l ih =>
    obtain ⟨e⟩ := hZp
    obtain ⟨e'⟩ := ih
    rw [Nat.succ_mul]
    exact ⟨(BraidRep.tensorPowMul Z p (l * p)).symm ≪≫ (e ⊗ᵢ e') ≪≫ λ_ (𝟙_ C)⟩

namespace TensorCat

namespace IsThickMonoidal

section Monoidal

variable {𝒜 : Type u} [Category.{v} 𝒜] [HasZeroMorphisms 𝒜] [MonoidalCategory 𝒜]
  (P : ObjectProperty 𝒜) [IsThickMonoidal P] (Z : 𝒜)

/-- The exponents of the powers of `Z` in a thick monoidal class are closed under addition. -/
theorem prop_tensorPow_add {a b : ℕ} (ha : P (BraidRep.tensorPow Z a))
    (hb : P (BraidRep.tensorPow Z b)) : P (BraidRep.tensorPow Z (b + a)) :=
  prop_of_iso P (BraidRep.tensorPowMul Z a b) (P.prop_tensor ha hb)

/-- A thick monoidal class that contains a power `Z^j` contains the powers `Z^(m * j)`. -/
theorem prop_tensorPow_mul {j : ℕ} (hj : P (BraidRep.tensorPow Z j)) (m : ℕ) :
    P (BraidRep.tensorPow Z (m * j)) := by
  induction m with
  | zero =>
    rw [Nat.zero_mul]
    exact P.prop_unit
  | succ m ih =>
    rw [Nat.succ_mul]
    exact prop_tensorPow_add P Z hj ih

variable {Z}

/-- If `Z^p` is isomorphic to the unit object, a thick monoidal class that contains
`Z^(i + l * p)` contains `Z^i`. -/
theorem prop_tensorPow_of_add_mul {p : ℕ} (hZp : Nonempty (BraidRep.tensorPow Z p ≅ 𝟙_ 𝒜))
    {i l : ℕ} (h : P (BraidRep.tensorPow Z (i + l * p))) : P (BraidRep.tensorPow Z i) := by
  obtain ⟨e⟩ := BraidRep.nonempty_tensorPow_mul_iso_unit hZp l
  exact prop_of_iso P ((BraidRep.tensorPowMul Z (l * p) i).symm ≪≫
    whiskerRightIso e (BraidRep.tensorPow Z i) ≪≫ λ_ (BraidRep.tensorPow Z i)) h

/-- If `Z^p` is isomorphic to the unit object for a prime `p`, a thick monoidal class that
contains one power `Z^j` with `0 < j < p` contains every power of `Z`. -/
theorem prop_tensorPow_of_prime {p : ℕ} (hp : p.Prime)
    (hZp : Nonempty (BraidRep.tensorPow Z p ≅ 𝟙_ 𝒜)) {j : ℕ} (hj0 : 0 < j) (hjp : j < p)
    (hj : P (BraidRep.tensorPow Z j)) (i : ℕ) : P (BraidRep.tensorPow Z i) := by
  have hcop : Nat.Coprime j p :=
    ((Nat.Prime.coprime_iff_not_dvd hp).2 (Nat.not_dvd_of_pos_of_lt hj0 hjp)).symm
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_of_coprime (i % p) hcop hp.ne_zero
  rw [Nat.mod_mod] at hm
  -- `m * j = i % p + (j * m / p) * p`, and `i = i % p + (i / p) * p`
  have h₁ : m * j = i % p + j * m / p * p := by
    rw [← hm, Nat.mul_comm m j, Nat.mul_comm _ p, Nat.add_comm]
    exact (Nat.div_add_mod (j * m) p).symm
  have h₂ : i % p + i / p * p = i := by
    rw [Nat.mul_comm, Nat.add_comm]
    exact Nat.div_add_mod i p
  have h₃ : P (BraidRep.tensorPow Z (i % p)) :=
    prop_tensorPow_of_add_mul P hZp (h₁ ▸ prop_tensorPow_mul P Z hj m)
  have h₄ : P (BraidRep.tensorPow Z (i / p * p)) :=
    prop_of_iso P (BraidRep.nonempty_tensorPow_mul_iso_unit hZp (i / p)).some.symm P.prop_unit
  exact h₂ ▸ prop_tensorPow_add P Z h₄ h₃

end Monoidal

/-- Let `Z` be an object of a fusion category with `Z^p ≅ 𝟙`, `p` prime. A fusion subcategory
that does not contain the sum of the powers `Z^j`, `j < p`, contains none of the powers `Z^j`
with `0 < j < p`. -/
theorem not_prop_tensorPow (k : Type w) [Field k] {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜]
    [Linear k 𝒜] [MonoidalCategory 𝒜] [IsFusion k 𝒜] (p : ℕ) (hp : p.Prime) (Z : 𝒜)
    (hZp : Nonempty (BraidRep.tensorPow Z p ≅ 𝟙_ 𝒜))
    (c : Bicone fun j : Fin p => BraidRep.tensorPow Z j) (hc : c.IsBilimit)
    (P : ObjectProperty 𝒜) [IsThickMonoidal P] (hF : ¬ P c.pt) (j : ℕ) (hj0 : 0 < j)
    (hjp : j < p) : ¬ P (BraidRep.tensorPow Z j) := by
  intro hj
  have : HasFiniteBiproducts 𝒜 := IsLocallyFinite.hasFiniteBiproducts k 𝒜
  exact hF (prop_of_bicone P c hc fun i => prop_tensorPow_of_prime P hp hZp hj0 hjp hj i)

end IsThickMonoidal

end TensorCat

