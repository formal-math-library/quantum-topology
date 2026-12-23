import Canon.Lemmas.Published5.Tunnel.Step

/-!
# Infinitely many steps downwards

Factors `N ≤ M` of type II₁ of finite index are the first two terms of a decreasing sequence of
factors in which every term is a basic construction of the next two
(`Published5.exists_chain_below`).
-/

namespace Published5

open VonNeumannAlgebra Subfactor BasicConstruction

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M P Q R : VonNeumannAlgebra H} {e : H →L[ℂ] H} {tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ}

/-- **The downward basic construction** (Jones; Pimsner and Popa). Factors `Q ≤ R` of type II₁ of
finite index contain a factor `P ≤ Q` of type II₁, of the same index in `Q`, such that `R` is a
basic construction of `P ⊆ Q`. -/
theorem exists_isBasicConstruction_below (hQ : Q.IsIIOneFactor) (hR : R.IsIIOneFactor)
    (hQR : Q ≤ R) (hfin : jonesIndex Q R ≠ ⊤) :
    ∃ P e, P.IsIIOneFactor ∧ P ≤ Q ∧ IsBasicConstruction P Q R e := by
  obtain ⟨τ, hτ⟩ := hR.2.2
  obtain ⟨tr, htr⟩ := exists_linearMap_eq_of_isTrace hτ
  obtain ⟨e, h⟩ := exists_isMarkovProjection hQ hR hQR hfin (hτ.of_forall_eq htr)
  obtain ⟨P, hP⟩ := IsMarkovProjection.exists_forall_mem_iff Q h.star_eq
  exact ⟨P, e, h.isIIOneFactor hQ hP, fun x hx => ((hP x).1 hx).1, h.isBasicConstruction hQ hR hP⟩

/-- **Infinitely many steps downwards.** Factors `N ≤ M` of type II₁ of finite index are the first
two terms of a decreasing sequence of factors of type II₁ in which every term is a basic
construction of the next two. -/
theorem exists_chain_below (hN : N.IsIIOneFactor) (hM : M.IsIIOneFactor) (hNM : N ≤ M)
    (hfin : jonesIndex N M ≠ ⊤) :
    ∃ (P : ℕ → VonNeumannAlgebra H) (e : ℕ → H →L[ℂ] H), P 0 = M ∧ P 1 = N ∧
      (∀ k, (P k).IsIIOneFactor) ∧ (∀ k, P (k + 1) ≤ P k) ∧
      (∀ k, jonesIndex (P (k + 1)) (P k) = jonesIndex N M) ∧
      ∀ k, IsBasicConstruction (P (k + 2)) (P (k + 1)) (P k) (e k) := by
  let S := {s : VonNeumannAlgebra H × VonNeumannAlgebra H // s.1.IsIIOneFactor ∧
    s.2.IsIIOneFactor ∧ s.1 ≤ s.2 ∧ jonesIndex s.1 s.2 = jonesIndex N M}
  have step : ∀ s : S, ∃ (s' : S) (e : H →L[ℂ] H), s'.1.2 = s.1.1 ∧
      IsBasicConstruction s'.1.1 s.1.1 s.1.2 e := by
    rintro ⟨⟨Q, R⟩, hQ, hR, hQR, hidx⟩
    obtain ⟨P, e, hP, hPQ, h⟩ := exists_isBasicConstruction_below hQ hR hQR (hidx ▸ hfin)
    exact ⟨⟨(P, Q), hP, hQ, hPQ, h.jonesIndex_eq.symm.trans hidx⟩, e, rfl, h⟩
  choose f e hf he using step
  let s₀ : S := ⟨(N, M), hN, hM, hNM, rfl⟩
  have hsucc : ∀ k, (f^[k + 1] s₀).1.2 = (f^[k] s₀).1.1 := fun k => by
    rw [Function.iterate_succ_apply', hf]
  refine ⟨fun k => (f^[k] s₀).1.2, fun k => e (f^[k] s₀), rfl, hsucc 0, fun k => (f^[k] s₀).2.2.1,
    fun k => ?_, fun k => ?_, fun k => ?_⟩
  · show (f^[k + 1] s₀).1.2 ≤ _
    rw [hsucc k]
    exact (f^[k] s₀).2.2.2.1
  · show jonesIndex (f^[k + 1] s₀).1.2 _ = _
    rw [hsucc k]
    exact (f^[k] s₀).2.2.2.2
  · show IsBasicConstruction (f^[k + 1 + 1] s₀).1.2 (f^[k + 1] s₀).1.2 _ _
    rw [hsucc (k + 1), hsucc k, Function.iterate_succ_apply']
    exact he _

end Published5
