/-
The partial trace of the Temperley–Lieb algebras as the closure of the last strand between a cup
and a cap, in the language of the algebras, and two identities for crossings built from a
generator.
-/
import Canon.Lemmas.TemperleyLieb.Clasp
import Canon.Lemmas.TemperleyLieb.FusionStep
import Canon.Lemmas.TemperleyLieb.Presentation

/-!
# The closure of the last strand

* `compose_id_tensor_cup_cap`: closing the last strand between a cup and a cap, both to the
  right of vertical strands, is the partial trace.
* `TL.ptrace_addStrand`, `TL.ptrace_gen`: the partial trace on the Temperley–Lieb algebras has
  the value `δ` on an added strand and `1` on the last generator.
* `TL.gen_mul_addStrand_mul_gen`: between two copies of the last generator an element with a
  strand added may be replaced by its partial trace.
* `crossing_mul_crossing_mul_crossing`: three crossings `a + a' e`, `a + a' f`, `a + a' e`.
* `conj_mul_eq_mul_conj_of_braid`: a conjugate that commutes with a braiding element.
-/

namespace TemperleyLiebB

universe u

variable {k : Type u} [CommRing k]

section closure

variable {δ : k} {n : ℕ}

/-- Closing the last strand of a combination of diagrams between a cup and a cap, to the right
of `n` vertical strands, is the partial trace. -/
theorem compose_id_tensor_cup_cap (δ : k) (z : Diagram (n + 1) (n + 1) →₀ k) :
    compose δ (Finsupp.single ((Diagram.id n).tensor Diagram.cup) (1 : k))
        (compose δ (tensorLin z (Finsupp.single (Diagram.id 1) (1 : k)))
          (Finsupp.single ((Diagram.id n).tensor Diagram.cap) (1 : k))) = ptrace δ n z := by
  have h := compose_cup_tensorLin_cap δ (Finsupp.single (Diagram.id n) 1)
    (Finsupp.single (Diagram.id n) 1) z
  rw [compose_id_left, compose_id_right, tensorLin_single_single, tensorLin_single_single,
    mul_one] at h
  exact h

namespace TL

/-- The partial trace of an element with a strand added is the loop value times the
element. -/
theorem ptrace_addStrand (z : TL k δ n) : ptrace δ n (addStrand k δ n z) = δ • z :=
  ptrace_tensorLin_id δ z

/-- The partial trace of the last generator is the unit. -/
theorem ptrace_gen (δ : k) (n : ℕ) :
    ptrace δ (n + 1) (gen k δ n (Nat.lt_succ_self (n + 1))) = (1 : TL k δ (n + 1)) := by
  rw [gen_eq, basis_apply]
  exact ptrace_single_cupCap δ n

/-- The last generator, an element with a strand added, and the last generator again: the
middle element may be replaced by its partial trace `w` with two strands added. -/
theorem gen_mul_addStrand_mul_gen (z : TL k δ (n + 1)) (w : TL k δ n) (hw : ptrace δ n z = w) :
    gen k δ n (Nat.lt_succ_self (n + 1)) * addStrand k δ (n + 1) z *
        gen k δ n (Nat.lt_succ_self (n + 1)) =
      addStrand k δ (n + 1) (addStrand k δ n w) * gen k δ n (Nat.lt_succ_self (n + 1)) := by
  have h1 : ∀ Z : Diagram (n + 2) (n + 2) →₀ k,
      compose δ (compose δ (Finsupp.single (Diagram.id (n + 1)).bend.flip (1 : k))
          (Finsupp.single (Diagram.id (n + 1)).bend 1))
        (compose δ Z (compose δ (Finsupp.single (Diagram.id (n + 1)).bend.flip (1 : k))
          (Finsupp.single (Diagram.id (n + 1)).bend 1))) =
      compose δ (Finsupp.single (Diagram.id (n + 1)).bend.flip (1 : k))
        (compose δ (compose δ (Finsupp.single (Diagram.id (n + 1)).bend 1)
          (compose δ Z (Finsupp.single (Diagram.id (n + 1)).bend.flip (1 : k))))
          (Finsupp.single (Diagram.id (n + 1)).bend 1)) := by
    intro Z
    simp only [compose_assoc]
  have key : ∀ z' : Diagram (n + 1) (n + 1) →₀ k,
      compose δ (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) (1 : k))
        (compose δ (tensorLin z' (Finsupp.single (Diagram.id 1) (1 : k)))
          (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) (1 : k))) =
      compose δ (Finsupp.single (Diagram.cupCap n (Nat.lt_succ_self (n + 1))) (1 : k))
        (tensorLin (tensorLin (ptrace δ n z') (Finsupp.single (Diagram.id 1) (1 : k)))
          (Finsupp.single (Diagram.id 1) (1 : k))) := by
    intro z'
    rw [← compose_bend_id_flip_bend_id δ n, h1, ← ptrace_eq_compose, compose_assoc,
      compose_bend_id_tensorLin]
  subst hw
  rw [gen_eq, basis_apply]
  exact key z

end TL

end closure

section crossing

/-- Three crossings of two elements `e`, `f` with `e * e = d • e` and `e * f * e = e`, for
scalars with `a * a' = 1` and `a' * d = -a - a' ^ 3`. -/
theorem crossing_mul_crossing_mul_crossing {B : Type*} [Ring B] [Algebra k B] (a a' d : k)
    (e f : B) (h1 : a * a' = 1) (hd : a' * d = -a - a' ^ 3) (hee : e * e = d • e)
    (hefe : e * f * e = e) :
    (a • (1 : B) + a' • e) * (a • (1 : B) + a' • f) * (a • (1 : B) + a' • e) =
      a ^ 3 • (1 : B) + a • (e + f) + a' • (e * f + f * e) := by
  have expand : (a • (1 : B) + a' • e) * (a • (1 : B) + a' • f) * (a • (1 : B) + a' • e) =
      a ^ 3 • (1 : B) + (a ^ 2 * a') • (e + f + e) +
        (a * a' ^ 2) • (e * f + e * e + f * e) + a' ^ 3 • (e * f * e) := by
    simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, smul_add,
      smul_smul]
    module
  have c1 : a ^ 2 * a' = a := by linear_combination a * h1
  have c2 : a * a' ^ 2 = a' := by linear_combination a' * h1
  have c3 : a' • (d • e) = (-a - a' ^ 3) • e := by rw [smul_smul, hd]
  rw [expand, hee, hefe, c1, c2]
  simp only [smul_add, c3]
  module

/-- If `T * S * T = S * T * S` and `S` commutes with `Z`, then `S * (T * Z * T) * S` commutes
with `T`. -/
theorem conj_mul_eq_mul_conj_of_braid {M : Type*} [Monoid M] (S T Z : M)
    (hb : T * S * T = S * T * S) (hZ : S * Z = Z * S) :
    S * (T * Z * T) * S * T = T * (S * (T * Z * T) * S) := by
  calc S * (T * Z * T) * S * T = S * T * Z * (T * S * T) := by simp only [mul_assoc]
    _ = S * T * Z * (S * T * S) := by rw [hb]
    _ = S * T * (Z * S) * T * S := by simp only [mul_assoc]
    _ = S * T * (S * Z) * T * S := by rw [hZ]
    _ = S * T * S * Z * T * S := by simp only [mul_assoc]
    _ = T * S * T * Z * T * S := by rw [hb]
    _ = T * (S * (T * Z * T) * S) := by simp only [mul_assoc]

end crossing

end TemperleyLiebB
