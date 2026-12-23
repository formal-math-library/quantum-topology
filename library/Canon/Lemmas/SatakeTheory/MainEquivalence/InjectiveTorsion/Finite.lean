/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.Extension
import Canon.Lemmas.SatakeTheory.MainEquivalence.InjectiveTorsion.Operators

/-!
# Operators on a finitely generated module with values in the torsion of an injective module

Let `J` be an injective module over a noetherian ring `D`, let `E` be its part killed by the powers
of an ideal `I` of `A`, and let `N` be a finitely generated `A`-module with a triangular family of
operators. Elements of `N ⊗ J` are maps from a noetherian `D`-module to `J`, so that an element `x`
of `N ⊗ E` killed by the earlier operators satisfies `T ^ p x = T ^ (p + 1) x'`.

## Main results

* `SatakeTheory.MainEquivalence.exists_operator_iterate_eq`
-/

open scoped TensorProduct

universe u

namespace SatakeTheory.MainEquivalence

/-- A derivation that preserves an ideal preserves its powers. -/
theorem derivation_mem_pow {k A : Type u} [CommRing k] [CommRing A] [Algebra k A] {I : Ideal A}
    {δ : Derivation k A A} (h : ∀ a ∈ I, δ a ∈ I) (m : ℕ) : ∀ a ∈ I ^ m, δ a ∈ I ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    intro a ha
    rw [pow_succ] at ha ⊢
    refine Submodule.mul_induction_on ha (fun a ha b hb => ?_) fun a b ha hb => ?_
    · rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, mul_comm b]
      exact add_mem (Ideal.mul_mem_mul ha (h b hb)) (Ideal.mul_mem_mul (ih a ha) hb)
    · rw [map_add]
      exact add_mem ha hb

variable {k A D N J E : Type u} [Field k] [CommRing A] [Algebra k A] [IsNoetherianRing A] [Ring D]
  [Algebra k D] [IsNoetherianRing D] [AddCommGroup N] [Module A N] [Module.Finite A N]
  [AddCommGroup J] [Module D J] [Module A J] [Module.Injective D J] [Module.Injective A J]
  [AddCommGroup E] [Module A E] {φ : A →ₐ[k] D} {ι : E →ₗ[A] J} {I : Ideal A} {d : ℕ}
  {ξ : Fin d → D} {δ : Fin d → Derivation k A A} {ψ : Fin d → N →+ N} {j : Fin d}

/-- On a finitely generated module with values in the torsion of an injective module, each operator
of a triangular family is onto on the joint kernel of the earlier ones, up to elements killed by a
power. -/
theorem exists_operator_iterate_eq (hJ : ∀ a (x : J), φ a • x = a • x)
    (hI : ∀ x, x ∈ Set.range ι ↔ ∃ n, ∀ a ∈ I ^ n, a • x = 0)
    (hξ : ∀ j a, ξ j * φ a = φ a * ξ j + φ (δ j a)) (hδ : ∀ j, ∀ a ∈ I, δ j a ∈ I)
    (hlie : ∀ i < j, ∃ γ : Fin d → k, (∀ l, j ≤ l → γ l = 0) ∧
      ξ j * ξ i - ξ i * ξ j = ∑ l, γ l • ξ l ∧
      ∀ n, ψ j (ψ i n) - ψ i (ψ j n) = ∑ l, algebraMap k A (γ l) • ψ l n)
    {T : Fin d → N ⊗[A] J →+ N ⊗[A] J}
    (hT : ∀ j n e, T j (n ⊗ₜ e) = ψ j n ⊗ₜ e + n ⊗ₜ (ξ j • e)) (x : N ⊗[A] E)
    (hx : ∀ i < j, T i (ι.lTensor N x) = 0) : ∃ (p : ℕ) (x' : N ⊗[A] E),
      (∀ i < j, T i (ι.lTensor N x') = 0) ∧
        (T j)^[p] (ι.lTensor N x) = (T j)^[p + 1] (ι.lTensor N x') := by
  obtain ⟨r, n, hn⟩ := Submodule.fg_iff_exists_fin_generating_family.mp
    (Module.Finite.fg_top (R := A) (M := N))
  obtain ⟨y, rfl⟩ := exists_eq_sum_tmul hn x
  have hα (i a) : ∃ c : Fin r → A, ∑ b, c b • n b = ψ i (n a) :=
    (Submodule.mem_span_range_iff_exists_fun A).mp (hn ▸ Submodule.mem_top)
  choose α hα using hα
  -- elements of the tensor product as maps from a free module, operators as endomorphisms
  let R (i : Fin d) : Module.End D (Fin r → D) :=
    Fintype.linearCombination D fun b => Pi.single b (ξ i) + fun a => φ (α i a b)
  let v (e : (Fin r → D) →ₗ[D] J) (a : Fin r) : J := e (Pi.single a 1)
  let t (e : (Fin r → D) →ₗ[D] J) : N ⊗[A] J := ∑ a, n a ⊗ₜ v e a
  have hv (e : (Fin r → D) →ₗ[D] J) (w) : e w = ∑ a, w a • v e a := by
    conv_lhs => rw [pi_eq_sum_univ' w]
    simp [v]
  have hR (i) (e : (Fin r → D) →ₗ[D] J) (b) :
      v (e ∘ₗ R i) b = ξ i • v e b + ∑ a, α i a b • v e a := by
    change e (R i (Pi.single b 1)) = _
    rw [Fintype.linearCombination_apply_single, one_smul, map_add, hv e fun a => φ (α i a b)]
    simp only [hJ]
    rw [← mul_one (ξ i), ← smul_eq_mul, Pi.single_smul, map_smul]
    simp [v]
  have ht (i) (e : (Fin r → D) →ₗ[D] J) : T i (t e) = t (e ∘ₗ R i) := by
    simp only [t, map_sum, hT, hR, TensorProduct.tmul_add, Finset.sum_add_distrib, ← hα,
      TensorProduct.sum_tmul, TensorProduct.tmul_sum, ← TensorProduct.smul_tmul]
    rw [Finset.sum_comm, add_comm]
  have hp (e : (Fin r → D) →ₗ[D] J) (p : ℕ) : (T j)^[p] (t e) = t (e ∘ₗ R j ^ p) := by
    induction p with
    | zero => rfl
    | succ p ih =>
      rw [Function.iterate_succ_apply', ih, ht, pow_succ]
      rfl
  have hm : ∃ m, ∀ a, ∀ f ∈ I ^ m, f • ι (y a) = 0 := by
    choose m hm using fun a => (hI _).1 ⟨y a, rfl⟩
    exact ⟨Finset.univ.sup m, fun a f hf =>
      hm a f (Ideal.pow_le_pow_right (Finset.le_sup (Finset.mem_univ a)) hf)⟩
  obtain ⟨m, hm⟩ := hm
  -- the conditions on an element say that the map vanishes on a set
  let X : Set (Fin r → D) := {w | ∃ i < j, ∃ l : N →ₗ[A] A, R i (fun b => φ (l (n b))) = w} ∪
    {w | ∃ a, ∃ f ∈ I ^ m, Pi.single a (φ f) = w}
  have hX (e : (Fin r → D) →ₗ[D] J) : (∀ w ∈ X, e w = 0) ↔
      (∀ i < j, T i (t e) = 0) ∧ ∀ a, ∀ f ∈ I ^ m, f • v e a = 0 := by
    have h1 (i) (l : N →ₗ[A] A) :
        e (R i fun b => φ (l (n b))) = ∑ b, l (n b) • v (e ∘ₗ R i) b := by
      rw [← LinearMap.comp_apply, hv]
      simp only [hJ]
    have h2 (a) (f : A) : e (Pi.single a (φ f)) = f • v e a := by
      rw [← hJ, ← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    refine ⟨fun h => ⟨fun i hi => ?_, fun a f hf => ?_⟩, ?_⟩
    · rw [ht]
      exact sum_tmul_eq_zero hn fun l => h1 i l ▸ h _ (Or.inl ⟨i, hi, l, rfl⟩)
    · exact h2 a f ▸ h _ (Or.inr ⟨a, f, hf, rfl⟩)
    · rintro ⟨h3, h4⟩ _ (⟨i, hi, l, rfl⟩ | ⟨a, f, hf, rfl⟩)
      · exact h1 i l ▸ sum_smul_eq_zero ((ht i e).symm.trans (h3 i hi)) l
      · exact h2 a f ▸ h4 a f hf
  have hs (e : (Fin r → D) →ₗ[D] J) (he : ∀ w ∈ X, e w = 0) : ∀ w ∈ X, e (R j w) = 0 := by
    rw [hX] at he
    refine (hX (e ∘ₗ R j)).2 ⟨?_, fun a f hf => ?_⟩
    · rw [← ht]
      exact operator_operator_eq_zero hJ hlie hT he.1
    · have h1 : f • ξ j • v e a = ξ j • f • v e a - δ j f • v e a := by
        rw [← hJ, ← hJ, ← hJ, ← mul_smul, ← mul_smul, hξ, add_smul, add_sub_cancel_right]
      rw [hR, smul_add, h1, he.2 a f hf, he.2 a _ (derivation_mem_pow (hδ j) m f hf), smul_zero,
        sub_zero, zero_add, Finset.smul_sum]
      exact Finset.sum_eq_zero fun b _ => by rw [smul_comm, he.2 b f hf, smul_zero]
  let e : (Fin r → D) →ₗ[D] J := Fintype.linearCombination D (ι ∘ y)
  have he : t e = ι.lTensor N (∑ a, n a ⊗ₜ y a) := by simp [t, v, e]
  obtain ⟨p, e', he', h⟩ := exists_comp_pow_eq (R j) X hs e ((hX e).2 ⟨he ▸ hx, fun a f hf => by
    simpa [v, e] using hm a f hf⟩)
  rw [hX] at he'
  choose y' hy' using fun a => (hI (v e' a)).2 ⟨m, he'.2 a⟩
  have ht' : t e' = ι.lTensor N (∑ a, n a ⊗ₜ y' a) := by simp [t, hy']
  exact ⟨p, ∑ a, n a ⊗ₜ y' a, ht' ▸ he'.1, by rw [← he, ← ht', hp, hp, h]⟩

end SatakeTheory.MainEquivalence
