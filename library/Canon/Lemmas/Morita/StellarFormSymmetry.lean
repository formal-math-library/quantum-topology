/-
Invariant linear forms on a stellar algebra are symmetric.
-/
import Canon.Lemmas.Morita.Pairing
import Canon.Morita.Stellar

/-!
# The symmetry of invariant linear forms on a stellar algebra

Let `(s, σ)` be a stellar structure on an algebra `A`, with the pairing `ε` of `s`.  A linear form
`l` on `A` with `l (ε (σ n ⊗ m)) = l (ε (n ⊗ σ m))` has `l (a * b) = l (b * a)`: moved through `σ`
twice, a factor on the left of `ε (n ⊗ m)` comes out on its right
(`Morita.Stellar.form_mul_comm_of_invariant`).
-/

universe u

open CategoryTheory MulOpposite

namespace Morita.Stellar

open Bimodule

variable {k : Type u} [CommRing k] {A : Alg2.{u} k}

/-- A linear form on a stellar algebra that is invariant under the structure isomorphism is
symmetric. -/
theorem form_mul_comm_of_invariant (S : Stellar A) (l : A.carrier →ₗ[k] k)
    (h : ∀ (n : S.s.N.carrier) (m : S.s.M.carrier),
      l (S.s.counit.hom (tmul S.s.N.str S.s.M.str (S.σ.hom.g n) m)) =
        l (S.s.counit.hom (tmul S.s.N.str S.s.M.str n (S.σ.hom.f m)))) (a b : A.carrier) :
    l (a * b) = l (b * a) := by
  have key (n : S.s.N.carrier) (m : S.s.M.carrier) :
      l (a * S.s.pairA n m) = l (S.s.pairA n m * a) := by
    obtain ⟨m, rfl⟩ : ∃ m' : S.s.M.carrier, (S.σ.hom.f m' : S.s.M.carrier) = m :=
      ⟨S.σ.inv.f m, congrArg (fun p : S.s.conj ⟶ S.s.conj => p.f m) S.σ.inv_hom_id⟩
    calc l (a * S.s.pairA n (S.σ.hom.f m : S.s.M.carrier))
        = l (S.s.pairA (S.s.N.str.lsmul a n) (S.σ.hom.f m : S.s.M.carrier)) :=
          congrArg l (S.s.pairA_lsmul a n _).symm
      _ = l (S.s.pairA (S.σ.hom.g (S.s.N.str.lsmul a n) : S.s.N.carrier) m) := (h _ m).symm
      _ = l (S.s.pairA (S.s.N.str.rsmul (op (Alg2.opEquiv A a)) (S.σ.hom.g n)) m) :=
          congrArg (fun x : S.s.N.carrier => l (S.s.pairA x m))
            (BimoduleCat.Hom.map_lsmul S.σ.hom.g a n)
      _ = l (S.s.pairA (S.σ.hom.g n : S.s.N.carrier) (S.s.M.str.lsmul (Alg2.opEquiv A a) m)) :=
          congrArg (fun x => l (S.s.counit.hom x)) (tmul_rsmul _ _ _)
      _ = l (S.s.pairA n (S.σ.hom.f (S.s.M.str.lsmul (Alg2.opEquiv A a) m) : S.s.M.carrier)) :=
          h n _
      _ = l (S.s.pairA n (S.s.M.str.rsmul (op a) (S.σ.hom.f m))) :=
          congrArg (fun x : S.s.M.carrier => l (S.s.pairA n x))
            (BimoduleCat.Hom.map_lsmul S.σ.hom.f (Alg2.opEquiv A a) m)
      _ = l (S.s.pairA n (S.σ.hom.f m : S.s.M.carrier) * a) := congrArg l (S.s.pairA_rsmul a n _)
  let ε : (S.s.N ≫ S.s.M).carrier →ₗ[k] A.carrier := BimoduleCat.Hom.toLinearMap S.s.counit.hom
  obtain ⟨z, rfl⟩ : ∃ z, ε z = b := ⟨S.s.counit.inv b, Alg2.inv_hom_apply S.s.counit b⟩
  induction z using Tensor.induction_on with
  | zero => rw [map_zero, mul_zero, zero_mul]
  | tmul n m => exact key n m
  | add z w hz hw => rw [map_add, mul_add, add_mul, map_add, map_add, hz, hw]

end Morita.Stellar
