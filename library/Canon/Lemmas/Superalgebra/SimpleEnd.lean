/-
Central simple superalgebras that are simple rings, over an algebraically closed field.
-/
import Canon.Algebra.Superalgebra.BrauerWall
import Canon.Lemmas.Superalgebra.CliffordGrading
import Mathlib.Algebra.Central.End
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.GeneralLinearGroup.AlgEquiv
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

/-!
# Central simple superalgebras that are simple rings

Let `k` be an algebraically closed field in which `2 ≠ 0` and `A` a finite-dimensional
superalgebra over `k` that is a simple ring. Then `A` is the algebra of endomorphisms of a
vector space `U`, its parity automorphism is the conjugation by an endomorphism `P` with
`P * P = 1`, and `A` is isomorphic, as a graded algebra, to the endomorphisms of the super
vector space `U` whose even and odd part are the eigenspaces of `P` for `1` and `-1`.
-/

universe u

namespace BrauerWall

variable {k : Type u} [Field k]

section Involution

variable {U : Type u} [AddCommGroup U] [Module k U]

/-- Over an algebraically closed field, an automorphism `τ` of the algebra of endomorphisms of
a vector space that is not zero, with `τ (τ f) = f` for all `f`, is the conjugation by an
endomorphism `P` with `P * P = 1`. -/
theorem exists_mul_self_eq_one_of_involutive [IsAlgClosed k] [Nontrivial U]
    (τ : Module.End k U ≃ₐ[k] Module.End k U) (hτ : ∀ f, τ (τ f) = f) :
    ∃ P : Module.End k U, P * P = 1 ∧ ∀ f, τ f = P * f * P := by
  obtain ⟨T, hT⟩ := τ.eq_linearEquivConjAlgEquiv
  let S : Module.End k U := T.toLinearMap
  let S' : Module.End k U := T.symm.toLinearMap
  have hSS' : S * S' = 1 := LinearMap.ext fun v => T.apply_symm_apply v
  have hS'S : S' * S = 1 := LinearMap.ext fun v => T.symm_apply_apply v
  have hτf : ∀ f, τ f = S * f * S' := fun f => by rw [hT]; rfl
  -- `S * S` commutes with every endomorphism
  have hk : ∀ X : Module.End k U, S' * (S * X) = X := fun X => by
    rw [← mul_assoc, hS'S, one_mul]
  have hcomm : ∀ f, S * S * f = f * (S * S) := fun f => by
    have h := hτ f
    rw [hτf, hτf] at h
    have h' := congrArg (· * (S * S)) h
    simp only [mul_assoc, hk, hS'S, mul_one] at h'
    rw [mul_assoc]
    exact h'
  obtain ⟨c, hc⟩ : ∃ c : k, algebraMap k (Module.End k U) c = S * S := by
    have hcen : S * S ∈ Subalgebra.center k (Module.End k U) :=
      Subalgebra.mem_center_iff.2 fun f => (hcomm f).symm
    rw [Algebra.IsCentral.center_eq_bot] at hcen
    exact Algebra.mem_bot.1 hcen
  have hc0 : c ≠ 0 := fun h0 => by
    rw [h0, map_zero] at hc
    have h1 : (1 : Module.End k U) = 0 := by
      calc (1 : Module.End k U) = S' * (S' * (S * S)) := by
            rw [← mul_assoc S' S S, hS'S, one_mul, hS'S]
        _ = 0 := by rw [← hc, mul_zero, mul_zero]
    exact one_ne_zero h1
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_eq_mul_self c
  have hd0 : d ≠ 0 := fun h0 => hc0 (by rw [hd, h0, mul_zero])
  have hSS : S * S = c • (1 : Module.End k U) := by rw [← hc, Algebra.algebraMap_eq_smul_one]
  have hS' : S' = c⁻¹ • S := by
    have h1 : (1 : Module.End k U) = c⁻¹ • (S * S) := by
      rw [hSS, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    calc S' = S' * 1 := (mul_one _).symm
      _ = c⁻¹ • (S' * S * S) := by rw [h1, mul_smul_comm, mul_assoc]
      _ = c⁻¹ • S := by rw [hS'S, one_mul]
  refine ⟨d⁻¹ • S, ?_, fun f => ?_⟩
  · have hdd : d⁻¹ * d⁻¹ * (d * d) = 1 := by field_simp
    rw [smul_mul_smul_comm, hSS, smul_smul, hd, hdd, one_smul]
  · rw [hτf, hS']
    simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
    rw [hd, mul_inv]

variable (P : Module.End k U)

/-- The eigenspace of `P` for the eigenvalue `1` is the kernel of `P - 1`. -/
theorem mem_ker_sub_one {v : U} : v ∈ LinearMap.ker (P - 1) ↔ P v = v := by
  rw [LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero]

/-- The eigenspace of `P` for the eigenvalue `-1` is the kernel of `P + 1`. -/
theorem mem_ker_add_one {v : U} : v ∈ LinearMap.ker (P + 1) ↔ P v = -v := by
  rw [LinearMap.mem_ker, LinearMap.add_apply, Module.End.one_apply, add_eq_zero_iff_eq_neg]

/-- When `2 ≠ 0`, the eigenspaces for `1` and `-1` of an endomorphism `P` with `P * P = 1` are
complementary. -/
theorem isCompl_ker_sub_one_ker_add_one (h2 : (2 : k) ≠ 0) (hP : P * P = 1) :
    IsCompl (LinearMap.ker (P - 1)) (LinearMap.ker (P + 1)) := by
  have hPP : ∀ v, P (P v) = v := fun v => congrArg (fun g : Module.End k U => g v) hP
  refine ⟨Submodule.disjoint_def.2 fun v h0 h1 => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun v => ?_⟩
  · rw [mem_ker_sub_one] at h0
    rw [mem_ker_add_one, h0] at h1
    have h : (2 : k) • v = 0 := by
      rw [two_smul]
      nth_rewrite 1 [h1]
      exact neg_add_cancel v
    exact (smul_eq_zero.1 h).resolve_left h2
  · refine ⟨(2⁻¹ : k) • (v + P v), (2⁻¹ : k) • (v - P v), ?_, ?_, ?_⟩
    · rw [mem_ker_sub_one, map_smul, map_add, hPP, add_comm]
    · rw [mem_ker_add_one, map_smul, map_sub, hPP, ← smul_neg, neg_sub]
    · rw [← smul_add, show v + P v + (v - P v) = (2 : k) • v by rw [two_smul]; abel, smul_smul,
        inv_mul_cancel₀ h2, one_smul]

end Involution

/-- Over an algebraically closed field in which `2 ≠ 0`, a central simple superalgebra that is
a simple ring is isomorphic, as a graded algebra, to the endomorphisms of a super vector
space `k ^ n` with `n ≠ 0`. -/
theorem exists_isomorphic_endGrading_of_isSimpleRing [IsAlgClosed k] (h2 : (2 : k) ≠ 0)
    (A : CentralSimpleSuperalgebra k) (hA : IsSimpleRing A.carrier) :
    ∃ (n : ℕ) (_ : NeZero n) (𝒱 : ZMod 2 → Submodule k (Fin n → k))
      (_ : DirectSum.Decomposition 𝒱), GradedAlgebra.Isomorphic A.grading (endGrading 𝒱) := by
  have hfin := A.isCentralSimple.finite
  obtain ⟨n, hn, ⟨e⟩⟩ := IsSimpleRing.exists_algEquiv_matrix_of_isAlgClosed k A.carrier
  let ε : A.carrier ≃ₐ[k] Module.End k (Fin n → k) := e.trans Matrix.toLinAlgEquiv'
  have hσσ := Algebra.parityAlgHom_parityAlgHom A.grading
  let σ : A.carrier ≃ₐ[k] A.carrier :=
    AlgEquiv.ofAlgHom (Algebra.parityAlgHom A.grading) (Algebra.parityAlgHom A.grading)
      (AlgHom.ext hσσ) (AlgHom.ext hσσ)
  let τ : Module.End k (Fin n → k) ≃ₐ[k] Module.End k (Fin n → k) := ε.symm.trans (σ.trans ε)
  have hτε : ∀ a, τ (ε a) = ε (Algebra.parityAlgHom A.grading a) := fun a => by
    change ε (σ (ε.symm (ε a))) = _
    rw [ε.symm_apply_apply]
    rfl
  have hτ : ∀ f, τ (τ f) = f := fun f => by
    obtain ⟨a, rfl⟩ := ε.surjective f
    rw [hτε, hτε, hσσ]
  obtain ⟨P, hPP, hP⟩ := exists_mul_self_eq_one_of_involutive τ hτ
  have hcompl := isCompl_ker_sub_one_ker_add_one P h2 hPP
  suffices hmem : ∀ i, ∀ a ∈ A.grading i,
      ε a ∈ endGrading (twoParts (LinearMap.ker (P - 1)) (LinearMap.ker (P + 1))) i from
    ⟨n, hn, twoParts (LinearMap.ker (P - 1)) (LinearMap.ker (P + 1)),
      (isInternal_twoParts hcompl).chooseDecomposition, ε, hmem⟩
  intro i a ha j v hv
  -- the parity automorphism multiplies `a` by a sign, and `P` multiplies `v` by a sign
  have key : ∀ s t : k, P * ε a * P = s • ε a → P v = t • v → P (ε a v) = (s * t) • ε a v := by
    intro s t hs ht
    have h1 : P * ε a = s • (ε a * P) := by
      calc P * ε a = P * ε a * (P * P) := by rw [hPP, mul_one]
        _ = s • (ε a * P) := by rw [← mul_assoc, hs, smul_mul_assoc]
    have h2' := congrArg (fun g : Module.End k (Fin n → k) => g v) h1
    simp only [Module.End.mul_apply, LinearMap.smul_apply] at h2'
    rw [h2', ht, map_smul, smul_smul]
  have hs : P * ε a * P = (if i = 0 then (1 : k) else -1) • ε a := by
    rw [← hP, hτε, Algebra.parityAlgHom_of_mem A.grading ha]
    split_ifs
    · rw [one_smul]
    · rw [map_neg]
      exact (neg_one_smul k (ε a)).symm
  obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) i <;>
    obtain rfl | rfl := (show ∀ l : ZMod 2, l = 0 ∨ l = 1 by decide) j
  · rw [twoParts_zero, mem_ker_sub_one] at hv
    have h := key 1 1 (by simpa using hs) (by rw [hv, one_smul])
    rw [show ((0 : ZMod 2) + 0) = 0 from rfl, twoParts_zero, mem_ker_sub_one, h, mul_one,
      one_smul]
  · rw [twoParts_one, mem_ker_add_one] at hv
    have h := key 1 (-1) (by simpa using hs) (by rw [hv, neg_smul, one_smul])
    rw [show ((0 : ZMod 2) + 1) = 1 from rfl, twoParts_one, mem_ker_add_one, h, one_mul,
      neg_smul, one_smul]
  · rw [twoParts_zero, mem_ker_sub_one] at hv
    have h := key (-1) 1 (by simpa using hs) (by rw [hv, one_smul])
    rw [show ((1 : ZMod 2) + 0) = 1 from rfl, twoParts_one, mem_ker_add_one, h, mul_one,
      neg_smul, one_smul]
  · rw [twoParts_one, mem_ker_add_one] at hv
    have h := key (-1) (-1) (by simpa using hs) (by rw [hv, neg_smul, one_smul])
    rw [show ((1 : ZMod 2) + 1) = 0 from rfl, twoParts_zero, mem_ker_sub_one, h, neg_mul_neg,
      mul_one, one_smul]

end BrauerWall
