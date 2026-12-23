/-
The zeros of the eigenvalues of the Cartan currents, from their poles.
-/
import Canon.Lemmas.QuantumGroup.GTL.InverseUnit
import Canon.Lemmas.YangianWord.EigenvalueRatio

/-!
# Zeros of the eigenvalues

On a finite-dimensional module every eigenvalue of `ξ_i(u)` has as many zeros as poles along each
coset of the multiples of `ħ`.  So a set stable under translation by `± ħ/2` that contains the poles
of an eigenvalue contains its zeros.

## Main results

* `QuantumGroup.GTL.zero_mem_of_poles_subset`
-/

noncomputable section

open Polynomial LinearRecurrence

namespace QuantumGroup.GTL

/-- Two expressions of one series as a quotient of polynomials agree. -/
theorem numerator_mul_eq {T : PowerSeries ℂ} {g g' N N' : ℂ[X]}
    (h : T * (g.reflect g.natDegree : ℂ[X]) = (N.reflect g.natDegree : ℂ[X]))
    (hN : N.natDegree ≤ g.natDegree)
    (h' : T * (g'.reflect g'.natDegree : ℂ[X]) = (N'.reflect g'.natDegree : ℂ[X]))
    (hN' : N'.natDegree ≤ g'.natDegree) : N * g' = N' * g := by
  have key : (N * g').reflect (g.natDegree + g'.natDegree) =
      (N' * g).reflect (g.natDegree + g'.natDegree) := by
    apply Polynomial.coe_inj.1
    rw [reflect_mul _ _ hN le_rfl, add_comm, reflect_mul _ _ hN' le_rfl, Polynomial.coe_mul,
      Polynomial.coe_mul, ← h, ← h']
    ring
  exact reflect_reflect.symm.trans ((congrArg (reflect _) key).trans reflect_reflect)

/-- If the poles of a balanced series lie in `S`, so do its zeros. -/
theorem mem_of_isBalanced {S : Set ℂ} {c : ℕ → ℂ} (hc : YangianWord.IsBalanced S c)
    (hS : RationalSeries.poles c ⊆ S) {z : ℂ} (hz : 1 + RationalSeries.value c z = 0) :
    z ∈ S := by
  classical
  obtain ⟨A, B, hA, hB, hd, hcount, hAB⟩ := hc
  set T : ℕ → ℂ := fun n => Nat.casesOn n 1 c
  obtain ⟨P, K, hP, hPc⟩ := exists_isAdapted (c := c) <| (isScalarRational_mk_iff (S := T)).1
    ⟨B.reverse, reverse_eq_zero.not.2 hB.ne_zero, A.reverse, by
      rw [Algebra.algebraMap_self, Polynomial.map_id]; exact hAB⟩
  set D := polesPoly P K
  have hD : D.Monic := monic_prod_of_monic _ _ fun p _ => (monic_X_sub_C p).pow K
  have hDr : ∀ p ∈ D.roots, p ∈ S := fun p hp => hS <| hPc ▸ Finset.mem_coe.2 (by
    rw [mem_roots hD.ne_zero, IsRoot.def, show D = ∏ p ∈ P, (X - C p) ^ K from rfl, eval_prod,
      Finset.prod_eq_zero_iff] at hp
    obtain ⟨q, hq, h0⟩ := hp
    rw [eval_pow, eval_sub, eval_X, eval_C, pow_eq_zero_iff', sub_eq_zero] at h0
    exact h0.1 ▸ hq)
  have hex : ∃ g : ℂ[X], IsGeneratingPoly g c ∧ g.eval z ≠ 0 := by
    by_contra hex
    rw [RationalSeries.value, dif_neg hex, add_zero] at hz
    exact one_ne_zero hz
  rw [RationalSeries.value, dif_pos hex] at hz
  obtain ⟨hgen, hgz⟩ := hex.choose_spec
  set g := hex.choose
  obtain ⟨N, hNd, hN, -⟩ := exists_numerator (S := T) (g := D) (isGeneratingPoly_iff.2 hP)
  obtain ⟨M, hMd, hM, hMz⟩ := exists_numerator (S := T) (g := g) hgen
  simp only [Algebra.algebraMap_self, Polynomial.map_id, RingHom.id_apply] at hN hM hMz
  have h1 := numerator_mul_eq hN hNd (g' := B) (N' := A) (hAB.trans (by rw [← hd]; rfl)) hd.le
  have hN0 : N ≠ 0 := fun h0 => mul_ne_zero hA.ne_zero hD.ne_zero (by rw [← h1, h0, zero_mul])
  have h2 := congrArg (fun Q => Q.roots.countP (· ∉ S)) h1
  rw [roots_mul (mul_ne_zero hN0 hB.ne_zero), roots_mul (mul_ne_zero hA.ne_zero hD.ne_zero),
    Multiset.countP_add, Multiset.countP_add, hcount, add_comm, add_right_inj,
    Multiset.countP_eq_zero.2 fun p hp => not_not.2 (hDr p hp)] at h2
  refine not_not.1 (Multiset.countP_eq_zero.1 h2 z ((mem_roots hN0).2 ?_))
  have h3 := congrArg (eval z) (numerator_mul_eq hN hNd hM hMd)
  have h4 : M.eval z = 0 := by
    rw [hMz, ← mul_zero (g.eval z), ← hz, smul_eq_mul, smul_eq_mul, mul_add,
      mul_inv_cancel_left₀ hgz]
    rfl
  rw [eval_mul, eval_mul, h4, zero_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_right hgz

open Yangian

variable {I : Type*} {C : CartanDatum I} {ħ : ℂ}

/-- The operators of one node satisfy the triangular relations. -/
theorem isTriangular_node {A : Type*} [Ring A] [Algebra ℂ A] (ρ : Yangian C ħ →ₐ[ℂ] A) (i : I) :
    YangianWord.IsTriangular (fun _ _ : Unit => shift C ħ i i) (fun _ r => ħ • xSeq ρ true i r)
      (fun _ r => xSeq ρ false i r) (fun _ r => ħ • xiSeq ρ i r) := by
  have h1 : sgn true = 1 := rfl
  have h2 : sgn false = -1 := rfl
  refine ⟨fun _ r _ s => ((xiSeq_commute ρ i i r s).smul_left ħ).smul_right ħ, ?_, ?_, ?_⟩
  · rintro - - (_ | n) s
    · simp only [YangianWord.cartanTerm_succ, YangianWord.cartanTerm_zero, one_mul, mul_one,
        smul_mul_smul_comm, shift, xiSeq_zero_mul_xSeq, h1]
      match_scalars <;> ring
    · have h := xiSeq_exchange ρ true i i n s
      simp only [YangianWord.cartanTerm_succ, smul_mul_smul_comm, h1] at h ⊢
      linear_combination (norm := skip) (ħ * ħ) • h
      match_scalars <;> ring
  · rintro - - (_ | n) s
    · simp only [YangianWord.cartanTerm_succ, YangianWord.cartanTerm_zero, one_mul, mul_one,
        smul_mul_assoc, mul_smul_comm, shift, xiSeq_zero_mul_xSeq, h2]
      match_scalars <;> ring
    · have h := xiSeq_exchange ρ false i i n s
      simp only [YangianWord.cartanTerm_succ, smul_mul_assoc, mul_smul_comm, h2] at h ⊢
      linear_combination (norm := skip) ħ • h
      match_scalars <;> ring
  · intro _ _ r s
    have h := xSeq_commutator ρ i i r s
    rw [if_pos rfl] at h ⊢
    rw [← h]
    simp [smul_sub]

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (Yangian C ħ) V]
  [IsScalarTower ℂ (Yangian C ħ) V] [FiniteDimensional ℂ V]

/-- **Zeros from poles.**  A set stable under `± ħ/2` that contains the poles of an eigenvalue of
`ξ_i(u)` on a finite-dimensional module contains its zeros. -/
theorem zero_mem_of_poles_subset (hħ : ħ ≠ 0) {S : Set ℂ}
    (hS : ∀ z ∈ S, z + ħ / 2 ∈ S ∧ z - ħ / 2 ∈ S) {i : I} {γ : ℕ → ℂ} {v : V} (hv0 : v ≠ 0)
    (hv : ∀ r, xiOp C ħ V i r v = γ r • v) (hγ : RationalSeries.poles (fun r => ħ * γ r) ⊆ S)
    {z : ℂ} (hz : 1 + ħ * RationalSeries.value γ z = 0) : z ∈ S := by
  have hS' : ∀ (n : ℕ) (z : ℂ), z + n * (ħ / 2) ∈ S ↔ z ∈ S := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro z
      rw [← ih z, Nat.cast_succ, add_one_mul, ← add_assoc]
      exact ⟨fun h => by simpa using (hS _ h).2, fun h => (hS _ h).1⟩
  have hshift : shift C ħ i i = (2 * C.d i : ℕ) * (ħ / 2) := by
    rw [shift_self]
    push_cast
    ring
  refine mem_of_isBalanced (YangianWord.isBalanced_of_eigenvector
    (isTriangular_node (Algebra.lsmul ℂ ℂ V : Yangian C ħ →ₐ[ℂ] Module.End ℂ V) i)
    (by rw [shift_self]; exact mul_ne_zero hħ (Nat.cast_ne_zero.2 (C.d_pos i).ne'))
    (fun z => by rw [hshift]; exact hS' _ z) hv0 fun r => ?_) hγ ?_
  · rw [LinearMap.smul_apply, mul_smul]
    exact congrArg _ (hv r)
  · have := value_map (L := ħ • (LinearMap.id : ℂ →ₗ[ℂ] ℂ))
      (fun a b hab => by simpa [hħ] using hab) γ z
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at this
    rw [this, hz]

end QuantumGroup.GTL
