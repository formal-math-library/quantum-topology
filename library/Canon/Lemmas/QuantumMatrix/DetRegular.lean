import Canon.Lemmas.QuantumMatrix.FRTComodule
import Canon.Lemmas.QuantumMatrix.OqSLQuotient
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# The quantum determinant is not a zero divisor in `O_q(M_n)`

Over a field, the linear relations among the monomials of degree `m` of the quantum matrix
bialgebra `O_q(M_n)` are detected by the endomorphisms of the free module `W_m` on the words of
length `m` that commute with the Hecke algebra
(`QuantumGroup.FRT.sum_smul_mono_eq_zero_of_forall_commute`).
Suppose that every such endomorphism `ψ` of `W_m` is the compression of one `Ψ` of `W_{m+n}` along
the sign vector of the last `n` letters, the vector of the coefficients of the quantum determinant
on the monomials `x_{w, id}`. Then multiplication by the quantum determinant is injective on
`O_q(M_n)`: the functional of `Ψ` on `a * det_q` is the functional of `ψ` on `a`.

## Main results

* `QuantumGroup.OqM.eq_zero_of_det_mul_eq_zero`: the quantum determinant is not a zero divisor,
  given the compression of the commuting endomorphisms.
* `QuantumGroup.OqM.eq_zero_of_mem_iSup_degree_of_toOqSL_eq_zero`: if the quantum determinant is
  not a zero divisor, the map `O_q(M_n) → O_q(SL_n)` is injective on the sum of the homogeneous
  parts whose degrees are pairwise incongruent modulo `n`.
* `QuantumGroup.FRT.exists_linearMap_toOqSL_mono_eq`: hence one functional on `O_q(SL_n)` has the
  matrix coefficients of given commuting endomorphisms of the `W_m`, for `m` in such a set of
  degrees, as its values on the images of the monomials.
-/

universe u

open HeckeAlgebraB.TensorRep (bas op posL posR)

noncomputable section

namespace QuantumGroup

namespace OqM

section Ring

variable {R : Type u} [CommRing R] {q : Rˣ} {n : ℕ}

/-- The monomial of two pairs of words put end to end is the product of the two monomials. -/
theorem mono_append {a b : ℕ} (I J : Fin a → Fin n) (I' J' : Fin b → Fin n) :
    (mono (Fin.append I I') (Fin.append J J') : OqM R q n) = mono I J * mono I' J' :=
  wordMonomial_append x I J I' J'

/-- If the quantum determinant is not a zero divisor, a homogeneous component of an element of the
kernel of `O_q(M_n) → O_q(SL_n)` vanishes as soon as the components in the other degrees of its
class modulo `n` vanish. -/
theorem decompose_eq_zero_of_toOqSL_eq_zero
    (hdet : ∀ b : OqM R q n, det R q n * b = 0 → b = 0) {a : OqM R q n} (h0 : toOqSL a = 0)
    {m : ℕ}
    (hm : ∀ j : ℕ, j ≠ m → j ≡ m [MOD n] →
      (DirectSum.decompose (degree R q n) a j : OqM R q n) = 0) :
    (DirectSum.decompose (degree R q n) a m : OqM R q n) = 0 := by
  classical
  obtain ⟨b, rfl⟩ := toOqSL_eq_zero_iff.1 h0
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  -- the homogeneous components of `b`
  set c : ℕ → OqM R q n := fun j => (DirectSum.decompose (degree R q n) b j : OqM R q n) with hc
  have hF : ∀ j : ℕ,
      (DirectSum.decompose (degree R q n) ((det R q n - 1) * b) j : OqM R q n) =
        (if n ≤ j then det R q n * c (j - n) else 0) - c j := by
    intro j
    rw [sub_mul, one_mul, DirectSum.decompose_sub, DirectSum.sub_apply,
      AddSubgroupClass.coe_sub, DirectSum.coe_decompose_mul_of_left_mem _ j det_mem_degree]
  -- the components below degree `m` in its class vanish
  have hlow : ∀ j : ℕ, j < m → j ≡ m [MOD n] → c j = 0 := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      intro hj hjm
      have h := hF j
      rw [hm j hj.ne hjm] at h
      split_ifs at h with hnj
      · have hjn : j - n ≡ m [MOD n] := by
          have e : j = j - n + n := by omega
          unfold Nat.ModEq at hjm ⊢
          rw [e, Nat.add_mod_right] at hjm
          exact hjm
        rw [ih (j - n) (by omega) (by omega) hjn, mul_zero, zero_sub] at h
        exact neg_eq_zero.1 h.symm
      · rw [zero_sub] at h
        exact neg_eq_zero.1 h.symm
  -- the component of degree `m` of the element is minus that of `b`
  have hmm : (DirectSum.decompose (degree R q n) ((det R q n - 1) * b) m : OqM R q n) = -c m := by
    have h := hF m
    split_ifs at h with hnm
    · have hmn : m - n ≡ m [MOD n] := by
        have e : m = m - n + n := by omega
        unfold Nat.ModEq
        conv_rhs => rw [e, Nat.add_mod_right]
      rw [hlow (m - n) (by omega) hmn, mul_zero, zero_sub] at h
      exact h
    · rw [zero_sub] at h
      exact h
  -- the components in the degrees `m + t * n` are the multiples by the powers of `det_q`
  have hhigh : ∀ t : ℕ, c (m + t * n) = det R q n ^ t * c m := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h := hF (m + (t + 1) * n)
      have hne : m + (t + 1) * n ≠ m := by
        have : 0 < (t + 1) * n := Nat.mul_pos (Nat.succ_pos t) hn
        omega
      have hle : n ≤ m + (t + 1) * n := by
        have : n ≤ (t + 1) * n := Nat.le_mul_of_pos_left n (Nat.succ_pos t)
        omega
      have hsub : m + (t + 1) * n - n = m + t * n := by
        rw [Nat.succ_mul]
        omega
      have hmod : m + (t + 1) * n ≡ m [MOD n] := by
        unfold Nat.ModEq
        rw [Nat.add_mul_mod_self_right]
      rw [hm _ hne hmod, if_pos hle, hsub, ih] at h
      rw [pow_succ', mul_assoc]
      exact (sub_eq_zero.1 h.symm).symm
  -- only finitely many components are not zero
  have hfin : ∃ N : ℕ, ∀ j, N < j → c j = 0 := by
    refine ⟨(DirectSum.decompose (degree R q n) b).support.sup id, fun j hj => ?_⟩
    by_contra hcj
    have hmem : j ∈ (DirectSum.decompose (degree R q n) b).support := by
      rw [DFinsupp.mem_support_toFun]
      intro h
      exact hcj (by rw [hc]; simp only; rw [h]; rfl)
    have := Finset.le_sup (f := id) hmem
    simp only [id] at this
    omega
  obtain ⟨N, hN⟩ := hfin
  have hcm : c m = 0 := by
    refine eq_zero_of_det_pow_mul_eq_zero hdet (N + 1) (c m) ?_
    rw [← hhigh (N + 1)]
    refine hN _ ?_
    have : N + 1 ≤ (N + 1) * n := Nat.le_mul_of_pos_right (N + 1) hn
    omega
  rw [hmm, hcm, neg_zero]

/-- If the quantum determinant is not a zero divisor in `O_q(M_n)`, the map to `O_q(SL_n)` is
injective on the sum of the homogeneous parts whose degrees lie in a finite set of numbers that
are pairwise incongruent modulo `n`. -/
theorem eq_zero_of_mem_iSup_degree_of_toOqSL_eq_zero
    (hdet : ∀ b : OqM R q n, det R q n * b = 0 → b = 0) {F : Finset ℕ}
    (hF : ∀ i ∈ F, ∀ j ∈ F, i ≡ j [MOD n] → i = j) {a : OqM R q n}
    (ha : a ∈ ⨆ m ∈ F, degree R q n m) (h0 : toOqSL a = 0) : a = 0 := by
  classical
  have hout : ∀ j, j ∉ F → (DirectSum.decompose (degree R q n) a j : OqM R q n) = 0 := by
    intro j hj
    obtain ⟨μ, rfl⟩ := (Submodule.mem_iSup_finset_iff_exists_sum _ _).1 ha
    rw [DirectSum.decompose_sum, DFinsupp.finsetSum_apply, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hij : i ≠ j := by
      rintro rfl
      exact hj hi
    rw [DirectSum.decompose_of_mem_ne _ (μ i).2 hij]
  rw [← DirectSum.sum_support_decompose (degree R q n) a]
  refine Finset.sum_eq_zero fun m _ => ?_
  by_cases hmF : m ∈ F
  · exact decompose_eq_zero_of_toOqSL_eq_zero hdet h0 fun j hj hjm =>
      hout j fun hjF => hj (hF j hjF m hmF hjm)
  · exact hout m hmF

end Ring

section Field

variable {k : Type u} [Field k] {q : kˣ} {n : ℕ}

/-- A homogeneous element of `O_q(M_n)` killed by the quantum determinant is zero, if every
endomorphism of the words of length `m` commuting with the Hecke algebra is the compression,
along the coefficients `sg` of the quantum determinant, of such an endomorphism of the words of
length `m + n`. -/
theorem eq_zero_of_mem_degree_of_mul_det_eq_zero (sg : (Fin n → Fin n) → k)
    (hsg : det k q n = ∑ w : Fin n → Fin n, sg w • (mono w id : OqM k q n))
    (hcmp : ∀ (m : ℕ) (ψ : Module.End k ((Fin m → Fin n) →₀ k)),
      (∀ i : Fin (m - 1),
        Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ψ) →
      ∃ Ψ : Module.End k ((Fin (m + n) → Fin n) →₀ k),
        (∀ i : Fin (m + n - 1),
          Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) Ψ) ∧
        ∀ I J : Fin m → Fin n,
          ψ (bas J) I = ∑ w : Fin n → Fin n, sg w * Ψ (bas (Fin.append J id)) (Fin.append I w))
    {m : ℕ} {a : OqM k q n} (ha : a ∈ degree k q n m) (h : a * det k q n = 0) : a = 0 := by
  rw [degree_eq_span_mono, Submodule.mem_span_range_iff_exists_fun] at ha
  obtain ⟨c, rfl⟩ := ha
  rw [Fintype.sum_prod_type]
  refine FRT.sum_smul_mono_eq_zero_of_forall_commute (c := fun I J => c (I, J)) q fun ψ hψ => ?_
  obtain ⟨Ψ, hΨ, hΨψ⟩ := hcmp m ψ hψ
  obtain ⟨ℓ, hℓ, -⟩ := FRT.exists_linearMap_mono_eq q Ψ hΨ
  have h2 := congrArg ℓ h
  rw [map_zero, hsg, Finset.sum_mul, map_sum, Fintype.sum_prod_type] at h2
  rw [← h2]
  refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => ?_
  rw [hΨψ, Finset.mul_sum, Finset.mul_sum, map_sum]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [smul_mul_assoc, mul_smul_comm, map_smul, map_smul, ← mono_append, hℓ, smul_eq_mul,
    smul_eq_mul]

/-- **The quantum determinant is not a zero divisor** in `O_q(M_n)` over a field, if every
endomorphism of the words of length `m` commuting with the Hecke algebra is the compression,
along the coefficients `sg` of the quantum determinant, of such an endomorphism of the words of
length `m + n`. -/
theorem eq_zero_of_det_mul_eq_zero (sg : (Fin n → Fin n) → k)
    (hsg : det k q n = ∑ w : Fin n → Fin n, sg w • (mono w id : OqM k q n))
    (hcmp : ∀ (m : ℕ) (ψ : Module.End k ((Fin m → Fin n) →₀ k)),
      (∀ i : Fin (m - 1),
        Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) ψ) →
      ∃ Ψ : Module.End k ((Fin (m + n) → Fin n) →₀ k),
        (∀ i : Fin (m + n - 1),
          Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) Ψ) ∧
        ∀ I J : Fin m → Fin n,
          ψ (bas J) I = ∑ w : Fin n → Fin n, sg w * Ψ (bas (Fin.append J id)) (Fin.append I w))
    (a : OqM k q n) (h : det k q n * a = 0) : a = 0 := by
  classical
  rw [← DirectSum.sum_support_decompose (degree k q n) a]
  refine Finset.sum_eq_zero fun j _ => ?_
  refine eq_zero_of_mem_degree_of_mul_det_eq_zero sg hsg hcmp (SetLike.coe_mem _) ?_
  rw [← (det_commute _).eq, ← DirectSum.coe_decompose_mul_add_of_left_mem (degree k q n)
    (i := n) (j := j) (b := a) det_mem_degree, h, DirectSum.decompose_zero]
  rfl

end Field

end OqM

namespace FRT

variable {k : Type u} [Field k] {n : ℕ}

/-- If the quantum determinant is not a zero divisor in `O_q(M_n)`, then for a finite set `F` of
degrees that are pairwise incongruent modulo `n` and endomorphisms `ψ m` of the words of length
`m` commuting with the Hecke algebra, for `m` in `F`, one functional on `O_q(SL_n)` has the
coefficients of all the `ψ m` as its values on the images of the monomials. -/
theorem exists_linearMap_toOqSL_mono_eq (q : kˣ)
    (hdet : ∀ b : OqM k q n, OqM.det k q n * b = 0 → b = 0) {F : Finset ℕ}
    (hF : ∀ i ∈ F, ∀ j ∈ F, i ≡ j [MOD n] → i = j)
    (ψ : ∀ m : ℕ, Module.End k ((Fin m → Fin n) →₀ k))
    (hψ : ∀ m ∈ F, ∀ i : Fin (m - 1),
      Commute (op ((q : k) ^ 2) (q : k) (fun _ : Fin n => (q : k) ^ 2) (posL i) (posR i)) (ψ m)) :
    ∃ φ : (OqSL k q n).1 →ₗ[k] k, ∀ m ∈ F, ∀ I J : Fin m → Fin n,
      φ (OqM.toOqSL (OqM.mono I J)) = ψ m (bas J) I := by
  classical
  have hex : ∀ m : ℕ, ∃ ℓ : OqM k q n →ₗ[k] k, m ∈ F →
      (∀ I J : Fin m → Fin n, ℓ (OqM.mono I J) = ψ m (bas J) I) ∧
        ∀ m' : ℕ, m' ≠ m → ∀ a ∈ OqM.degree k q n m', ℓ a = 0 := by
    intro m
    by_cases hm : m ∈ F
    · obtain ⟨ℓ, h1, h2⟩ := exists_linearMap_mono_eq q (ψ m) (hψ m hm)
      exact ⟨ℓ, fun _ => ⟨h1, h2⟩⟩
    · exact ⟨0, fun h => absurd h hm⟩
  choose ℓ hℓ using hex
  set D : Submodule k (OqM k q n) := ⨆ m ∈ F, OqM.degree k q n m with hD
  set f : D →ₗ[k] (OqSL k q n).1 :=
    (OqM.toOqSL : OqM k q n →ₐ[k] (OqSL k q n).1).toLinearMap ∘ₗ D.subtype with hf
  have hker : LinearMap.ker f = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro a ha
    exact Subtype.ext (OqM.eq_zero_of_mem_iSup_degree_of_toOqSL_eq_zero hdet hF a.2 ha)
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective f hker
  refine ⟨(∑ m ∈ F, ℓ m) ∘ₗ D.subtype ∘ₗ g, fun m hm I J => ?_⟩
  have hmem : (OqM.mono I J : OqM k q n) ∈ D :=
    Submodule.mem_iSup_of_mem m (Submodule.mem_iSup_of_mem hm (OqM.mono_mem_degree I J))
  have hgf : g (OqM.toOqSL (OqM.mono I J)) = ⟨OqM.mono I J, hmem⟩ :=
    DFunLike.congr_fun hg ⟨_, hmem⟩
  rw [LinearMap.comp_apply, LinearMap.comp_apply, hgf, Submodule.subtype_apply,
    LinearMap.sum_apply, Finset.sum_eq_single m, (hℓ m hm).1]
  · intro m' hm' hne
    exact (hℓ m' hm').2 m (Ne.symm hne) _ (OqM.mono_mem_degree I J)
  · intro h
    exact absurd hm h

end FRT

end QuantumGroup
