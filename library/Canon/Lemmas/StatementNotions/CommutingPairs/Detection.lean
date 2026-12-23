/-
Functions that vanish at the points of all local algebras of finite dimension.
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.Jacobson.Artinian

/-!
# Detection of functions by local algebras

A function on an affine scheme of finite type is zero if it vanishes at the points with values in
all local algebras of finite dimension.

## Main results

* `StatementNotions.CommutingPairs.mem_of_forall_algHom`
-/

namespace StatementNotions.CommutingPairs

/-- **Local algebras of finite dimension detect functions**: a function that vanishes at all their
points of a closed subscheme is in the ideal of the subscheme. -/
theorem mem_of_forall_algHom {A : Type} [CommRing A] [Algebra ℂ A] [Algebra.FiniteType ℂ A]
    {J : Ideal A} {f : A}
    (h : ∀ (R : Type) [CommRing R] [Algebra ℂ R] [Module.Finite ℂ R] [IsLocalRing R]
      (φ : A →ₐ[ℂ] R), J ≤ RingHom.ker φ → φ f = 0) : f ∈ J := by
  by_contra hf
  have := Algebra.FiniteType.isNoetherianRing ℂ A
  let x : A ⧸ J := Ideal.Quotient.mk J f
  obtain ⟨m, hm, hm'⟩ := Ideal.exists_le_maximal (LinearMap.toSpanSingleton A (A ⧸ J) x).ker
    ((Ideal.ne_top_iff_one _).2 fun h => hf (Ideal.Quotient.eq_zero_iff_mem.1 (by simpa using h)))
  have hx : x ∉ (⨅ i : ℕ, m ^ i • ⊤ : Submodule A (A ⧸ J)) := fun h => by
    obtain ⟨r, hr⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).1 h
    have : 1 - r.1 ∈ m := hm' (by simpa [sub_smul, sub_eq_zero] using hr.symm)
    exact hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem this r.2))
  simp only [Submodule.mem_iInf, not_forall] at hx
  obtain ⟨n, hn⟩ := hx
  have hf' : f ∉ J ⊔ m ^ n := fun h => by
    obtain ⟨j, hj, p, hp, rfl⟩ := Submodule.mem_sup.1 h
    have : x = p • (1 : A ⧸ J) := by
      simp [x, Algebra.smul_def, Ideal.Quotient.eq_zero_iff_mem.2 hj]
    exact hn (this ▸ Submodule.smul_mem_smul hp trivial)
  have key (P : Ideal (A ⧸ (J ⊔ m ^ n))) (hP : P.IsPrime) :
      P.comap (Ideal.Quotient.mk (J ⊔ m ^ n)) = m :=
    (hm.eq_of_le (hP.comap _).ne_top ((hP.comap _).le_of_pow_le (n := n) fun a ha => by
      rw [Ideal.mem_comap, Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right ha)]
      exact P.zero_mem)).symm
  have : Nontrivial (A ⧸ (J ⊔ m ^ n)) := Ideal.Quotient.nontrivial_iff.2 fun h => hf' (h ▸ trivial)
  obtain ⟨P, hP⟩ := Ideal.exists_maximal (A ⧸ (J ⊔ m ^ n))
  obtain ⟨h1, h2⟩ := ((Ring.krullDimLE_zero_and_isLocalRing_tfae (A ⧸ (J ⊔ m ^ n))).out 0 1
    rfl rfl).2 ⟨P, hP.isPrime, fun Q hQ => Ideal.comap_injective_of_surjective _
      Ideal.Quotient.mk_surjective ((key Q hQ).trans (key P hP.isPrime).symm)⟩
  have := (Module.finite_iff_krullDimLE_zero ℂ (A ⧸ (J ⊔ m ^ n))).2 h1
  exact hf' (Ideal.Quotient.eq_zero_iff_mem.1 (h _ (Ideal.Quotient.mkₐ ℂ _)
    (le_sup_left.trans_eq Ideal.mk_ker.symm)))

end StatementNotions.CommutingPairs
