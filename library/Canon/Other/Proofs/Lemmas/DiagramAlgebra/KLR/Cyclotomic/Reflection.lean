import Canon.Other.Proofs.Lemmas.DiagramAlgebra.KLR.Cyclotomic.Cosets

/-!
# The reflection of the diagrams with a fixed number of strands

The reflection of each `R(ν)` gives an antiautomorphism of `SizeAlgebra P n` that fixes dots,
crossings and colours and commutes with adding a strand. It turns the left coset words into right
ones.
-/

noncomputable section

namespace Canon.KLR

universe u v

open MulOpposite
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [CommRing k] {P : KLRParameters D k}

namespace SizeAlgebra

variable {n : ℕ}

variable (P n) in
/-- The reflection in every weight. -/
def reflect : SizeAlgebra P n →ₗ[k] SizeAlgebra P n :=
  LinearMap.pi fun ν => ((opLinearEquiv k).symm.toLinearMap ∘ₗ (reflection P ν.1).toLinearMap) ∘ₗ
    LinearMap.proj ν

lemma reflect_apply (r : SizeAlgebra P n) (ν : SizeWeight I n) :
    reflect P n r ν = unop (reflection P ν.1 (r ν)) := rfl

@[simp] lemma reflect_one : reflect P n 1 = 1 := funext fun ν => by
  rw [reflect_apply, Pi.one_apply, map_one, unop_one]

lemma reflect_mul (r s : SizeAlgebra P n) :
    reflect P n (r * s) = reflect P n s * reflect P n r := funext fun ν => by
  rw [Pi.mul_apply, reflect_apply, reflect_apply, reflect_apply, Pi.mul_apply, map_mul, unop_mul]

@[simp] lemma reflect_algebraMap (c : k) :
    reflect P n (algebraMap k _ c) = algebraMap k _ c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, reflect_one]

@[simp] lemma reflect_X (a : ℕ) : reflect P n (X P a) = X P a := funext fun ν => by
  rw [reflect_apply, X, reflection_x, unop_op]

@[simp] lemma reflect_T (a : ℕ) : reflect P n (T P a) = T P a := funext fun ν => by
  rw [reflect_apply, T, reflection_tau, unop_op]

@[simp] lemma reflect_E (l : List I) : reflect P n (E P l) = E P l := funext fun ν => by
  rw [reflect_apply, E]
  split_ifs <;> simp

@[simp] lemma reflect_colour (a : ℕ) (i : I) : reflect P n (colour P a i) = colour P a i :=
  funext fun ν => by
    rw [reflect_apply, colour, map_sum, Finset.unop_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> simp

lemma reflect_pow (r : SizeAlgebra P n) (m : ℕ) :
    reflect P n (r ^ m) = reflect P n r ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, reflect_mul, ih, ← pow_succ']

lemma reflect_aeval (r : SizeAlgebra P n) (q : Polynomial k) :
    reflect P n (Polynomial.aeval r q) = Polynomial.aeval (reflect P n r) q := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, hp, hq]
  | monomial m c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial, ← Algebra.smul_def, map_smul,
      reflect_pow, Algebra.smul_def]

variable [Fintype I]

@[simp] lemma reflect_reflect (r : SizeAlgebra P n) : reflect P n (reflect P n r) = r := by
  induction r using SizeAlgebra.induction with
  | algebraMap c => simp
  | E l => simp
  | X a _ => simp
  | T a _ => simp
  | add a b ha hb => simp [ha, hb]
  | mul a b ha hb => simp [reflect_mul, ha, hb]

/-- Adding a strand commutes with the reflection. -/
lemma addStrand_reflect (r : SizeAlgebra P n) :
    addStrand P n (reflect P n r) = reflect P (n + 1) (addStrand P n r) := by
  induction r using SizeAlgebra.induction with
  | algebraMap c => simp
  | E l =>
    rw [reflect_E, addStrand_E]
    split_ifs <;> simp
  | X a h => simp [addStrand_X h]
  | T a h => simp [addStrand_T h]
  | add a b ha hb => simp [ha, hb]
  | mul a b ha hb => simp [reflect_mul, ha, hb]

lemma reflect_topColour_mem (c : I → Polynomial (SizeAlgebra P n)) :
    reflect P (n + 1) (topColour P n c) ∈ (topColour P n).range := by
  rw [topColour_apply, map_sum]
  refine sum_mem fun i _ => ?_
  induction c i using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add, add_mul, map_add]; exact add_mem hp hq
  | monomial p r =>
    rw [topHom_monomial, reflect_mul, reflect_mul, reflect_pow, reflect_X, reflect_colour,
      ← addStrand_reflect]
    have hX : X (n := n + 1) P n ∈ (topColour P n).range :=
      ⟨fun _ => Polynomial.X, topColour_X⟩
    refine mul_mem ?_ (mul_mem (pow_mem hX p) ?_)
    · exact ⟨Pi.single i 1, (topColour_single i 1).trans (by rw [map_one, one_mul])⟩
    · exact ⟨fun _ => Polynomial.C (reflect P n r), topColour_C _⟩

/-- The reversed coset words span on the left of the unmixed part. -/
lemma exists_eq_sum_reflect_cycle_mul (y : SizeAlgebra P (n + 1)) :
    ∃ c : Fin (n + 1) → I → Polynomial (SizeAlgebra P n),
      y = ∑ d : Fin (n + 1), reflect P (n + 1) (cycle P n d) * topColour P n (c d) := by
  obtain ⟨c, hc⟩ := cosetMap_surjective (reflect P (n + 1) y)
  choose c' hc' using fun d => reflect_topColour_mem (c d)
  refine ⟨c', ?_⟩
  rw [← reflect_reflect y, ← hc, cosetMap_apply, map_sum]
  exact Finset.sum_congr rfl fun d _ => by rw [reflect_mul, ← hc' d]; rfl

end SizeAlgebra

end Canon.KLR

end
