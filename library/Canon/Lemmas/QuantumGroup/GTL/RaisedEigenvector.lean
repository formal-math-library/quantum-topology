/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumGroup.GTL.Regular
import Canon.QuantumGroup.Yangian.Poles

/-!
# Common eigenvectors of the commuting currents of a Yangian

On a finite-dimensional module a common eigenvector `v` of the `ξ_{i,r}` that some `x^+_{j,r}` does
not kill gives another common eigenvector in the span of the `x^+_{j,r} v`.  Its eigenvalues are
`(u - p + a) / (u - p - a)` times those of `v`, with `a = ħ (α_i, α_j) / 2` and one number `p` for
all nodes `i`.

## Main results

* `QuantumGroup.GTL.exists_raised_eigenvector`: the new eigenvector.
* `QuantumGroup.GTL.one_add_value_exchange`: the equation between the eigenvalues.
-/

noncomputable section

open Polynomial

namespace QuantumGroup.GTL

open Yangian

/-- The value at `w` of a series without its first term, by the inverse of `w - X`. -/
theorem IsAdapted.evalSeq_succ_resolvent {M : Type*} [AddCommGroup M] [Module ℂ M] {c : ℕ → M}
    {P : Finset ℂ} {K : ℕ} (hc : IsAdapted c P K) {w : ℂ} (hw : w ∉ P) :
    evalSeq (fun r => c (r + 1)) (resolvent P K w) = w • RationalSeries.value c w - c 0 := by
  have hX : ∀ f : ℂ[X], evalSeq (fun r => c (r + 1)) f = evalSeq c (X * f) := fun f => by
    induction f using Polynomial.induction_on' with
    | add a b ha hb => rw [map_add, ha, hb, mul_add, map_add]
    | monomial n a =>
      rw [← C_mul_X_pow_eq_monomial, mul_left_comm, ← pow_succ', ← smul_eq_C_mul, ← smul_eq_C_mul,
        map_smul, map_smul, evalSeq_X_pow, evalSeq_X_pow]
  have h1 := hc.evalSeq_resolvent_mul hw 1
  rw [show resolvent P K w * (C w - X) * 1 = w • resolvent P K w - X * resolvent P K w by
    rw [smul_eq_C_mul]; ring, map_sub, map_smul, ← hc.value_eq hw, ← hX] at h1
  rw [← pow_zero X, evalSeq_X_pow] at h1
  rw [← h1, sub_sub_cancel]

/-- Two series whose terms satisfy the exchange relation are rational functions `f`, `g` with
`(z - p - a) g(z) = (z - p + a) f(z)`. -/
theorem one_add_value_exchange {γ δ : ℕ → ℂ} {P Q : Finset ℂ} {K L : ℕ} (hγ : IsAdapted γ P K)
    (hδ : IsAdapted δ Q L) {ħ p a m z : ℂ} (hm : 2 * a = ħ * m) (h0 : δ 0 = γ 0 + m)
    (h : ∀ r, δ (r + 1) - (p + a) * δ r = γ (r + 1) - (p - a) * γ r) (hz : z ∉ P) (hz' : z ∉ Q) :
    (z - p - a) * (1 + ħ * RationalSeries.value δ z) =
      (z - p + a) * (1 + ħ * RationalSeries.value γ z) := by
  classical
  have hγ' := hγ.mono (P' := P ∪ Q) (K' := max K L) Finset.subset_union_left (le_max_left _ _)
  have hδ' := hδ.mono (P' := P ∪ Q) (K' := max K L) Finset.subset_union_right (le_max_right _ _)
  have hzu : z ∉ P ∪ Q := by simp [hz, hz']
  set R := resolvent (P ∪ Q) (max K L) z
  have hlin : ∀ (c : ℕ → ℂ) (b : ℂ), evalSeq (fun r => c (r + 1) - b * c r) R =
      evalSeq (fun r => c (r + 1)) R - b * evalSeq c R := fun c b => by
    simp [evalSeq_apply, LinearRecurrence.starProd, Polynomial.sum, mul_sub, Finset.mul_sum,
      mul_left_comm]
  have e := congrArg (fun c => evalSeq c R) (funext h)
  simp only [hlin] at e
  rw [hδ'.evalSeq_succ_resolvent hzu, hγ'.evalSeq_succ_resolvent hzu, ← hδ'.value_eq hzu,
    ← hγ'.value_eq hzu, smul_eq_mul, smul_eq_mul, h0] at e
  linear_combination ħ * e - hm

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ} {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Module (Yangian C ħ) V] [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- A common eigenvector of the `ξ_{i,r}` that some `x^+_{j,r}` does not kill gives another one,
whose eigenvalues are `(u - p + a) / (u - p - a)` times the given ones, `a = ħ (α_i, α_j) / 2`. -/
theorem exists_raised_eigenvector {γ : I → ℕ → ℂ} {v : V}
    (hv : ∀ i r, xiOp C ħ V i r v = γ i r • v) {j : I} {n : ℕ} (hn : xOp C ħ V true j n v ≠ 0) :
    ∃ (p : ℂ) (δ : I → ℕ → ℂ) (w : V), w ≠ 0 ∧ (∀ i r, xiOp C ħ V i r w = δ i r • w) ∧
      ∀ i, δ i 0 = γ i 0 + C.pairing i j ∧ ∀ r, δ i (r + 1) - (p + shift C ħ i j) * δ i r =
        γ i (r + 1) - (p - shift C ħ i j) * γ i r := by
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  set c : ℕ → V := fun r => xSeq ρ true j r v
  have hcv : ∀ f, evalSeq (xSeq ρ true j) f v = evalSeq c f := fun f =>
    map_evalSeq (LinearMap.applyₗ v) _ f
  set S : Set ℂ[X] := {g | g ≠ 0 ∧ LinearRecurrence.IsGeneratingPoly g c}
  obtain ⟨g, ⟨hg0, hg⟩, hmin⟩ := (measure natDegree).wf.has_min S <| by
    obtain ⟨g, hg0, hg⟩ := exists_generating ρ true j
    exact ⟨g, hg0, isGeneratingPoly_iff.2 fun f => by
      rw [← hcv, isGeneratingPoly_iff.1 hg f, LinearMap.zero_apply]⟩
  obtain ⟨p, hp⟩ := IsAlgClosed.exists_root g fun h0 => hn <| by
    rw [eq_C_of_degree_eq_zero h0] at hg hg0
    have := isGeneratingPoly_iff.1 hg (X ^ n)
    rw [mul_comm, ← smul_eq_C_mul, map_smul, evalSeq_X_pow] at this
    exact (smul_eq_zero.1 this).resolve_left fun h => hg0 (by rw [h, map_zero])
  obtain ⟨f, rfl⟩ := dvd_iff_isRoot.2 hp
  have hf0 : f ≠ 0 := right_ne_zero_of_mul hg0
  obtain ⟨h, hh⟩ : ∃ h : ℂ[X], evalSeq c (h * f) ≠ 0 := by
    by_contra! hall
    refine hmin f ⟨hf0, isGeneratingPoly_iff.2 hall⟩ ?_
    change f.natDegree < _
    rw [natDegree_mul (X_sub_C_ne_zero p) hf0, natDegree_X_sub_C]
    omega
  have hX : evalSeq c (X * (h * f)) = p • evalSeq c (h * f) := by
    have := isGeneratingPoly_iff.1 hg h
    rwa [show h * ((X - Polynomial.C p) * f) = X * (h * f) - p • (h * f) by
      rw [smul_eq_C_mul]; ring, map_sub, map_smul, sub_eq_zero] at this
  set w := evalSeq c (h * f)
  let δ : I → ℕ → ℂ := fun i => Nat.rec (γ i 0 + C.pairing i j) fun r d =>
    (p + shift C ħ i j) * d + (γ i (r + 1) - (p - shift C ħ i j) * γ i r)
  refine ⟨p, δ, w, hh, fun i r => ?_, fun i => ⟨rfl, fun r => add_sub_cancel_left _ _⟩⟩
  have hv' : ∀ r, xiSeq ρ i r v = γ i r • v := hv i
  change xiSeq ρ i r w = _
  induction r with
  | zero =>
    have := LinearMap.congr_fun (xiSeq_zero_mul_evalSeq (ρ := ρ) true i j (h * f)) v
    simp only [LinearMap.add_apply, Module.End.mul_apply, LinearMap.smul_apply, hcv, hv', map_smul]
      at this
    rw [show sgn true = 1 from rfl, one_mul, ← add_smul] at this
    exact this
  | succ r ih =>
    have := LinearMap.congr_fun (evalSeq_exchange_xi (ρ := ρ) true i j (h * f) r) v
    simp only [LinearMap.add_apply, LinearMap.sub_apply, Module.End.mul_apply,
      LinearMap.smul_apply, hcv, hv', map_smul, hX, smul_smul] at this
    rw [show evalSeq c (h * f) = w from rfl, ih, show sgn true = 1 from rfl, one_mul] at this
    linear_combination (norm := skip) this
    simp only [δ]
    module

variable [Fintype I]

/-- An eigenvalue of `ξ_i(u)` is rational, with finitely many poles. -/
theorem exists_isAdapted_eigenvalue {i : I} {γ : ℕ → ℂ} {v : V} (h0 : v ≠ 0)
    (hv : ∀ r, xiOp C ħ V i r v = γ r • v) :
    ∃ (P : Finset ℂ) (K : ℕ), IsAdapted γ P K ∧ (P : Set ℂ) = RationalSeries.poles γ := by
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ V, φ v ≠ 0 := by
    by_contra! hall
    exact h0 ((Module.forall_dual_apply_eq_zero_iff ℂ _).1 hall)
  set ρ : Yangian C ħ →ₐ[ℂ] Module.End ℂ V := Algebra.lsmul ℂ ℂ V
  obtain ⟨P, K, h, -⟩ := exists_isPoleBound ρ
  set L : Module.End ℂ V →ₗ[ℂ] ℂ := ((φ v)⁻¹ • φ) ∘ₗ LinearMap.applyₗ v
  have had := (h.xiSeq_adapted i).map L
  have e : (fun r => L (xiSeq ρ i r)) = γ := funext fun r => by
    change (φ v)⁻¹ * φ (xiOp C ħ V i r v) = _
    rw [hv, map_smul, smul_eq_mul, mul_comm, mul_assoc, mul_inv_cancel₀ hφ, mul_one]
  rw [e] at had
  exact exists_isAdapted ⟨polesPoly (P i) K, Finset.prod_ne_zero_iff.2 fun p _ =>
    pow_ne_zero _ (X_sub_C_ne_zero p), isGeneratingPoly_iff.2 had⟩

end QuantumGroup.GTL

end
