/-
The quotient category of quantum `sl₂`: its rank, and the cases `ℓ = 4` and `ℓ = 6`.
-/
import Canon.Lemmas.QuantumSl2.FrobeniusPerron
import Canon.Lemmas.QuantumSl2.Modular
import Canon.Lemmas.TensorCat.SimpleClassSum

/-!
# The quotient category of quantum `sl₂` at small roots of unity

Let `q ^ 2 = s ^ 4` be a primitive root of unity of order `ℓ ≥ 2`.

* `QuantumSl2.FundamentalQuotient.rank_eq`: the quotient category has `ℓ - 1` classes of simple
  objects.
* For `ℓ = 4`: the Frobenius–Perron dimension of the quotient category is `4`
  (`FPdimCat_of_four`) and the category is not pointed (`not_isPointed_of_four`).
* For `ℓ = 6`: the Frobenius–Perron dimension is `12` (`FPdimCat_of_six`), the category is not
  pointed (`not_isPointed_of_six`) and it is modular (`isModular_twist_of_six`).
* `QuantumSl2.isPrimitiveRoot_pow_four_of_eq_exp_twenty_fourth`: over the complex numbers
  `s = exp(2πi/24)` is a parameter for `ℓ = 6`.

No declaration of this file is a notion of a source.
-/

namespace QuantumSl2

open CategoryTheory MonoidalCategory TensorCat

universe u

namespace FundamentalQuotient

variable {k : Type u} [Field k] {s : kˣ} {ℓ : ℕ}

section RootOfUnity

variable (hℓ : 2 ≤ ℓ) (hs : IsPrimitiveRoot ((s : k) ^ 4) ℓ)

include hℓ hs

/-- When `q ^ 2` is a primitive root of unity of order `ℓ ≥ 2`, the quotient category has
`ℓ - 1` isomorphism classes of simple objects, those of `W_0, …, W_{ℓ-2}`. -/
theorem rank_eq : rank (FundamentalQuotient s) = ℓ - 1 := by
  have hS : ∀ i : Fin (ℓ - 1), Simple (weylSeq hℓ hs i) := fun i =>
    simple_weylSeq hℓ hs i (by omega)
  have h := SimpleClass.card_eq_of_complete (fun i : Fin (ℓ - 1) => weylSeq hℓ hs i)
    (fun i j h => Fin.ext (eq_of_nonempty_weylSeq_iso hℓ hs i j (by omega) (by omega) h))
    (fun X hX => by
      obtain ⟨n, hn, ⟨e⟩⟩ := exists_weylSeq_iso_of_simple hℓ hs X hX
      exact ⟨⟨n, by omega⟩, ⟨e⟩⟩)
  rw [rank, h, Nat.card_eq_fintype_card, Fintype.card_fin]

end RootOfUnity

section Four

variable (hs : IsPrimitiveRoot ((s : k) ^ 4) 4)

include hs

/-- When `q ^ 2` is a primitive fourth root of unity, the quotient category has
Frobenius–Perron dimension `4 / (2 sin² (π / 4)) = 4`. -/
theorem FPdimCat_of_four [IsAlgClosed k] [IsFusion k (FundamentalQuotient s)] :
    FPdimCat k (FundamentalQuotient s) = 4 := by
  rw [FPdimCat_eq (by norm_num) hs, Nat.cast_ofNat, Real.sin_pi_div_four, div_pow,
    Real.sq_sqrt (by norm_num)]
  norm_num

/-- When `q ^ 2` is a primitive fourth root of unity, the quotient category is not pointed: it
has three classes of simple objects and Frobenius–Perron dimension `4`. -/
theorem not_isPointed_of_four [IsAlgClosed k] : ¬ IsPointed (FundamentalQuotient s) := by
  have := isFusion (by norm_num) hs
  intro hp
  have h := (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hp
  rw [FPdimCat_of_four hs, rank_eq (by norm_num) hs] at h
  norm_num at h

end Four

section Six

variable (hs : IsPrimitiveRoot ((s : k) ^ 4) 6)

include hs

/-- When `q ^ 2` is a primitive sixth root of unity, the quotient category has
Frobenius–Perron dimension `6 / (2 sin² (π / 6)) = 12`. -/
theorem FPdimCat_of_six [IsAlgClosed k] [IsFusion k (FundamentalQuotient s)] :
    FPdimCat k (FundamentalQuotient s) = 12 := by
  rw [FPdimCat_eq (by norm_num) hs, Nat.cast_ofNat, Real.sin_pi_div_six]
  norm_num

/-- When `q ^ 2` is a primitive sixth root of unity, the quotient category is not pointed: it
has five classes of simple objects and Frobenius–Perron dimension `12`. -/
theorem not_isPointed_of_six [IsAlgClosed k] : ¬ IsPointed (FundamentalQuotient s) := by
  have := isFusion (by norm_num) hs
  intro hp
  have h := (FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 hp
  rw [FPdimCat_of_six hs, rank_eq (by norm_num) hs] at h
  norm_num at h

/-- When `q ^ 2` is a primitive sixth root of unity, the quotient category with its twist is
modular: `q ^ 6 = s ^ 12` is the cube of `q ^ 2`, which is not `1`. -/
theorem isModular_twist_of_six : IsModular k (twist s) :=
  (isModular_twist_iff (by norm_num) hs).2 fun h =>
    hs.pow_ne_one_of_pos_of_lt three_ne_zero (by norm_num) (by rw [← h]; ring)

end Six

end FundamentalQuotient

/-- Over the complex numbers, for `s = exp(2πi/24)`, the power `s ^ 4` is a primitive sixth
root of unity. -/
theorem isPrimitiveRoot_pow_four_of_eq_exp_twenty_fourth {s : ℂˣ}
    (hs : (s : ℂ) = Complex.exp (2 * Real.pi * Complex.I / 24)) :
    IsPrimitiveRoot ((s : ℂ) ^ 4) 6 := by
  have h := Complex.isPrimitiveRoot_exp 6 (by norm_num)
  have e : (Complex.exp (2 * Real.pi * Complex.I / 24)) ^ 4 =
      Complex.exp (2 * Real.pi * Complex.I / (6 : ℕ)) := by
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [hs, e]
  exact h

end QuantumSl2
