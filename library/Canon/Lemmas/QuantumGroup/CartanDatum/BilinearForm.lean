/-
Cartan data as symmetric bilinear forms.
-/
import Canon.QuantumGroup.CartanDatum
import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# Cartan data as bilinear forms

In Lusztig's sense a Cartan datum on `I` is a symmetric bilinear form on the free abelian group with
basis `I` for which every `i · i` is positive and even and every `-2 (i · j) / (i · i)` is a natural
number.  The library's data with their pairings are the same thing.

## Main results

* `QuantumGroup.CartanDatum.exists_equiv_bilinForm`
-/

open Finsupp

namespace QuantumGroup.CartanDatum

variable {I : Type*}

/-- **Cartan data in Lusztig's sense**: a Cartan datum is the same thing as a symmetric bilinear
form on the free abelian group with basis `I` such that `i · i` is positive and even and
`-2 (i · j) / (i · i)` is a natural number for `i ≠ j`. -/
theorem exists_equiv_bilinForm : ∃ e : CartanDatum I ≃ {B : LinearMap.BilinForm ℤ (I →₀ ℤ) //
    B.IsSymm ∧ (∀ i, 0 < B (single i 1) (single i 1) ∧ Even (B (single i 1) (single i 1))) ∧
      ∀ i j, i ≠ j → ∃ d : ℕ, -2 * B (single i 1) (single j 1) =
        d * B (single i 1) (single i 1)},
    ∀ C i j, (e C).1 (single i 1) (single j 1) = C.pairing i j := by
  let F (C : CartanDatum I) : LinearMap.BilinForm ℤ (I →₀ ℤ) :=
    linearCombination ℤ fun i => linearCombination ℤ (C.pairing i)
  have hF (C : CartanDatum I) (i j : I) : F C (single i 1) (single j 1) = C.pairing i j := by
    simp [F]
  have hself (C : CartanDatum I) (i : I) : C.pairing i i = C.d i * 2 := by
    rw [pairing, C.cartan_diag]
  have hext {B B' : LinearMap.BilinForm ℤ (I →₀ ℤ)}
      (h : ∀ i j, B (single i 1) (single j 1) = B' (single i 1) (single j 1)) : B = B' :=
    lhom_ext' fun i => LinearMap.ext_ring <| lhom_ext' fun j => LinearMap.ext_ring (h i j)
  refine ⟨Equiv.ofBijective (fun C => ⟨F C, ⟨fun x y => ?_⟩, fun i => ?_, fun i j hij => ?_⟩)
    ⟨fun C C' h => ?_, fun ⟨B, hB, hpos, hneg⟩ => ?_⟩, hF⟩
  · have : F C = (F C).flip := hext fun i j => by
      rw [LinearMap.BilinForm.flip_apply, hF, hF, pairing, pairing, C.symm]
    exact LinearMap.congr_fun₂ this x y
  · rw [hF, hself]
    exact ⟨mul_pos (Nat.cast_pos.2 (C.d_pos i)) two_pos, even_two.mul_left _⟩
  · obtain ⟨d, hd⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.2 (C.cartan_nonpos i j hij))
    refine ⟨d, ?_⟩
    rw [hF, hF, hself, pairing, ← hd]
    ring
  · have hp (i j : I) : C.pairing i j = C'.pairing i j := by
      rw [← hF, ← hF, show F C = F C' from congrArg Subtype.val h]
    have hd : C.d = C'.d := funext fun i => by
      have := hp i i
      rw [hself, hself] at this
      omega
    obtain ⟨a, d, _, _, h0, _⟩ := C
    obtain ⟨a', d', _, _, _, _⟩ := C'
    obtain rfl : d = d' := hd
    obtain rfl : a = a' := Matrix.ext fun i j =>
      mul_left_cancel₀ (Nat.cast_ne_zero.2 (h0 i).ne') (hp i j)
    rfl
  · have ha (i j : I) : ∃ a : ℤ, (i = j → a = 2) ∧ (i ≠ j → a ≤ 0) ∧
        2 * B (single i 1) (single j 1) = a * B (single i 1) (single i 1) := by
      rcases eq_or_ne i j with rfl | hij
      · exact ⟨2, fun _ => rfl, fun h => absurd rfl h, rfl⟩
      · obtain ⟨d, hd⟩ := hneg i j hij
        exact ⟨-d, fun h => absurd h hij, fun _ => by omega, by rw [neg_mul, ← hd]; ring⟩
    choose a ha2 ha0 ha using ha
    have hm (i : I) : ∃ m : ℕ, B (single i 1) (single i 1) = m * 2 ∧ 0 < m := by
      obtain ⟨h1, k, hk⟩ := hpos i
      exact ⟨k.toNat, by omega, by omega⟩
    choose m hm hm0 using hm
    have h (i j : I) : m i * a i j = B (single i 1) (single j 1) := by
      have := ha i j
      rw [hm] at this
      linarith
    refine ⟨⟨Matrix.of a, m, fun i => ha2 i i rfl, ha0, hm0, fun i j => ?_⟩, Subtype.ext
      (hext fun i j => (hF _ i j).trans (h i j))⟩
    rw [Matrix.of_apply, Matrix.of_apply, h, h]
    exact hB.eq _ _

end QuantumGroup.CartanDatum
