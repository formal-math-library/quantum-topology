/-
From the relations to the whole Schrader–Shapiro embedding.
-/
import Canon.Lemmas.QuantumGroup.ClusterRealisation.EmbeddingFormValues
import Canon.Lemmas.QuantumGroup.ClusterRealisation.RelationsCheck
import Mathlib.Algebra.Algebra.Subalgebra.Basic
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs

/-!
# Assembly of the cluster embedding

A homomorphism with the Schrader–Shapiro values is injective, has the central monomials as
images of the `K i K' i` and descends to an injective homomorphism on `U_q`.
-/

namespace QuantumGroup.ClusterRealisation

open Skein Skein.QuantumTorus Cluster

variable {k : Type*} [Field k] {v : kˣ} {n : ℕ}

/-- **The embedding from the relations.**  Over any field in which `q = v ^ 2` has `q ^ 2 ≠ ±1`,
a homomorphism with the Schrader–Shapiro values, `1` and `-1` in the place of the two `√(-1)`,
gives all the assertions on the embedding. -/
theorem embedding_of_hom [NeZero n] (hv : ((v ^ 2 : kˣ) : k) ^ 2 ≠ 1)
    (hv' : ((v ^ 2 : kˣ) : k) ^ 2 ≠ -1)
    (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = -pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) :
    Function.Injective ι ∧
      (∀ i, ι (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) =
          DiscTorus.monomial v (exponentK i + exponentK' i) ∧
        ι (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) ∈
          Subalgebra.center k (DiscTorus k v n)) ∧
      ∃ ι' : UqSlSucc k (v ^ 2) n →ₐ[k]
          RingQuot (fun a b : DiscTorus k v n =>
            ∃ i, a = ι (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) ∧ b = 1),
        Function.Injective ι' ∧
          ∀ x, ι' (BorelDouble.toUq k (v ^ 2) n x) = RingQuot.mkAlgHom k _ (ι x) := by
  have hq2 : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0 := fun h => hv' (by
    have hne : ((v ^ 2 : kˣ) : k) ≠ 0 := Units.ne_zero _
    field_simp at h
    linear_combination h)
  have hKK : ∀ i, ι (BorelDouble.K k (v ^ 2) n i * BorelDouble.K' k (v ^ 2) n i) =
      imageK v i * imageK' v i := fun i => by rw [map_mul, (hι i).2.2.1, (hι i).2.2.2]
  exact ⟨injective_of_values (hasPathFormValues n) hv hq2 one_ne_zero (neg_ne_zero.2 one_ne_zero) ι
      fun i => ⟨(hι i).1.trans (one_smul k _).symm, (hι i).2.1.trans (neg_one_smul k _).symm,
        (hι i).2.2⟩,
    fun i => by rw [hKK]; exact imageK_mul_imageK' v i,
    exists_injective_descent (hasPathFormValues n) hv hq2
      (fun i => AddMonoidHom.ext (form_exponentK_add_exponentK' i)) ι hι
      fun i => (hKK i).trans (imageK_mul_imageK' v i).1⟩

/-- A homomorphism with the values of p.13, `c` being the square root of `-1`, is injective where
`q = v ^ 2` has `q ^ 4 ≠ 1`; for `n = 0` there are no generators and both algebras are `k`. -/
theorem injective_of_values_of_ne (v : kˣ) {c : k} (hc : c * c = -1)
    (hv : ((v ^ 2 : kˣ) : k) ^ 4 ≠ 1) (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = c • pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = c • pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) : Function.Injective ι := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hsurj : Function.Surjective (algebraMap k (BorelDouble k (v ^ 2) 0)) := fun x => by
      obtain ⟨a, rfl⟩ := RingQuot.mkAlgHom_surjective k (BorelDouble.Rel k (v ^ 2) 0) x
      induction a using FreeAlgebra.induction with
      | grade0 r => exact ⟨r, ((BorelDouble.mk k (v ^ 2) 0).commutes r).symm⟩
      | grade1 g => rcases g with i | i | i | i | i | i <;> exact i.elim0
      | mul a b iha ihb =>
        obtain ⟨r, hr⟩ := iha
        obtain ⟨s, hs⟩ := ihb
        exact ⟨r * s, by rw [map_mul, hr, hs]; exact (map_mul _ a b).symm⟩
      | add a b iha ihb =>
        obtain ⟨r, hr⟩ := iha
        obtain ⟨s, hs⟩ := ihb
        exact ⟨r + s, by rw [map_add, hr, hs]; exact (map_add _ a b).symm⟩
    intro x y h
    obtain ⟨r, rfl⟩ := hsurj x
    obtain ⟨s, rfl⟩ := hsurj y
    rw [AlgHom.commutes, AlgHom.commutes] at h
    exact congrArg _ ((algebraMap k (DiscTorus k v 0)).injective h)
  · have : NeZero n := ⟨by omega⟩
    have hc0 : c ≠ 0 := fun h => by simp [h] at hc
    have hq : ((v ^ 2 : kˣ) : k) + ((v ^ 2 : kˣ) : k)⁻¹ ≠ 0 := fun h => hv (by
      have hne : ((v ^ 2 : kˣ) : k) ≠ 0 := Units.ne_zero _
      field_simp at h
      linear_combination (((v ^ 2 : kˣ) : k) ^ 2 - 1) * h)
    exact injective_of_values (hasPathFormValues n)
      (fun h => hv (by linear_combination (((v ^ 2 : kˣ) : k) ^ 2 + 1) * h)) hq hc0 hc0 ι hι

/-- The value on `F i` read along the `Λ`-path of `i`. -/
theorem image_values (ι : BorelDouble k (v ^ 2) n →ₐ[k] DiscTorus k v n)
    (hι : ∀ i, ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i) = -pathImage v true i.rev ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i) (i : Fin n) :
    ι (BorelDouble.E k (v ^ 2) n i) = pathImage v false i ∧
      ι (BorelDouble.F k (v ^ 2) n i.rev) = -pathImage v true i ∧
      ι (BorelDouble.K k (v ^ 2) n i) = imageK v i ∧
      ι (BorelDouble.K' k (v ^ 2) n i) = imageK' v i :=
  ⟨(hι i).1, by rw [(hι _).2.1, Fin.rev_rev], (hι i).2.2⟩

/-- Over `ℚ(v)` the square of `q = v ^ 2` is neither `1` nor `-1`. -/
theorem ratFunc_X_fourth_ne {v : (RatFunc ℚ)ˣ} (hv : (v : RatFunc ℚ) = RatFunc.X) :
    ((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ 1 ∧
      ((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 ≠ -1 := by
  have hval : ((v ^ 2 : (RatFunc ℚ)ˣ) : RatFunc ℚ) ^ 2 =
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 4) := by
    rw [Units.val_pow_eq_pow_val, ← pow_mul, map_pow, RatFunc.algebraMap_X, hv]
  have key : ∀ c : ℚ, c ≠ 0 →
      algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.X ^ 4) ≠
        algebraMap (Polynomial ℚ) (RatFunc ℚ) (Polynomial.C c) := fun c hc h => by
    have := congrArg (Polynomial.eval 0) (RatFunc.algebraMap_injective ℚ h)
    simp at this
    exact hc this.symm
  constructor <;> rw [hval]
  · simpa using key 1 one_ne_zero
  · simpa using key (-1) (by norm_num)

end QuantumGroup.ClusterRealisation
