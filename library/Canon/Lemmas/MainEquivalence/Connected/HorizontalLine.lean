import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical

/-!
# Lines that are stable under a connection

On a smooth projective curve over an algebraically closed field of characteristic zero, a line
subbundle of a vector bundle that is stable under a connection has degree zero, as the residues of
a form are the orders of a generator.  So in a trivial bundle it is constant, and in genus at least
two it has a section after a twist by the canonical bundle.

## Main results

* `CurveField.IsLatticeFamily.exists_divisor_of_horizontal`
* `CurveField.exists_eq_mul_algebraMap`
* `CurveField.IsLatticeFamily.exists_form_of_horizontal`
-/

open Module AlgebraicSet
open KaehlerDifferential (D)
open scoped KaehlerDifferential

namespace CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] [IsAlgClosed k] [IsCurveField k K]
  {V : Type*} [AddCommGroup V] [Module k V] [Module K V] [IsScalarTower k K V]
  {L : Place k K → Submodule k V} {N : V → Dual K V → Ω[K⁄k]}

/-- The order at a place of a vector that spans a line stable under a regular connection is the
residue of the form by which the connection acts on it. -/
theorem IsLatticeFamily.exists_placeResidue_eq (hL : IsLatticeFamily L)
    (hN : ∀ (f : K) v φ, N (f • v) φ = φ v • D k K f + f • N v φ) {x : Place k K}
    (hreg : ∀ v ∈ L x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → N v φ ∈ regularForms x)
    {v : V} (hv0 : v ≠ 0) {a : Ω[K⁄k]} (hv : ∀ φ, N v φ = φ v • a) :
    ∃ n : ℤ, placeResidue x a = n ∧
      ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → φ v ∈ ordGE x n := by
  classical
  obtain ⟨b, hb⟩ := hL.exists_basis x
  obtain ⟨i, hi, hmin⟩ : ∃ i, b.repr v i ≠ 0 ∧
      ∀ j, b.repr v j ≠ 0 → ord x (b.repr v i) ≤ ord x (b.repr v j) := by
    have h : (Finset.univ.filter fun i ↦ b.repr v i ≠ 0).Nonempty := by
      by_contra h
      refine hv0 (b.repr.map_eq_zero_iff.mp (Finsupp.ext fun i ↦ ?_))
      by_contra hi
      exact h ⟨i, by simpa using hi⟩
    obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image _ (fun i ↦ ord x (b.repr v i)) h
    exact ⟨i, by simpa using hi, fun j hj ↦ hmin j (by simpa using hj)⟩
  set c := b.repr v i
  obtain ⟨π, hπ0, hπ⟩ := exists_ord_eq_one x
  set t := π ^ (-ord x c)
  have ht0 : t ≠ 0 := zpow_ne_zero _ hπ0
  have ht (f : K) (hf : f ≠ 0) : ord x (t * f) = ord x f - ord x c := by
    rw [ord_mul x ht0 hf, ord_zpow, hπ]
    ring
  have hmem : t • v ∈ L x := by
    rw [hb, mem_basisLattice]
    intro j
    rw [_root_.map_smul, Finsupp.smul_apply, smul_eq_mul]
    by_cases hj : b.repr v j = 0
    · simp [hj]
    · exact mem_ring_of_ord_nonneg x (by rw [ht _ hj]; linarith [hmin j hj])
  have h := hreg _ hmem (b.coord i) fun w hw ↦ by
    rw [hb, mem_basisLattice] at hw
    exact hw i
  have hc : b.coord i v = c := rfl
  have he : t * c ≠ 0 := mul_ne_zero ht0 hi
  have heq : N (t • v) (b.coord i) =
      (t * c) • (a - (ord x c : k) • (π⁻¹ • D k K π)) := by
    have e : c * ((-ord x c : ℤ) : K) * π ^ (-ord x c - 1) = -(t * c * (ord x c : K) * π⁻¹) := by
      rw [zpow_sub₀ hπ0, zpow_one]
      simp only [t]
      push_cast
      field_simp
    rw [hN, hv, Derivation.leibniz_zpow, hc, smul_sub, ← algebraMap_smul K (ord x c : k),
      ← Int.cast_smul_eq_zsmul K, smul_smul, smul_smul, smul_smul, smul_smul, smul_smul,
      map_intCast, e, neg_smul]
    abel
  rw [heq] at h
  have h' := smul_mem_regularForms (f := (t * c)⁻¹)
    (mem_ring_of_ord_nonneg x (by rw [ord_inv, ht c hi]; simp)) h
  rw [smul_smul, inv_mul_cancel₀ he, one_smul] at h'
  refine ⟨ord x c, ?_, fun φ hφ ↦ ?_⟩
  · have := placeResidue_eq_zero h'
    rwa [map_sub, _root_.map_smul, placeResidue_inv_smul_D x hπ, smul_eq_mul, mul_one,
      sub_eq_zero] at this
  · rw [← b.sum_repr v, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [_root_.map_smul, smul_eq_mul]
    by_cases hj : b.repr v j = 0
    · simp [hj]
    · have := mul_mem_ordGE (x := x) (Or.inr (hmin j hj) : b.repr v j ∈ ordGE x (ord x c))
        (show φ (b j) ∈ ordGE x 0 by
          rw [ordGE_zero]
          exact hφ _ (hb ▸ self_mem_basisLattice b x j))
      rwa [add_zero] at this

variable [CharZero k]

/-- **A line that is stable under a regular connection has degree zero.** -/
theorem IsLatticeFamily.exists_divisor_of_horizontal (hL : IsLatticeFamily L)
    (hN : ∀ (f : K) v φ, N (f • v) φ = φ v • D k K f + f • N v φ)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → N v φ ∈ regularForms x)
    {v : V} (hv0 : v ≠ 0) {a : Ω[K⁄k]} (hv : ∀ φ, N v φ = φ v • a) :
    ∃ E : Place k K →₀ ℤ, degree E = 0 ∧
      ∀ x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → φ v ∈ ordGE x (E x) := by
  choose n hn hφ using fun x ↦ hL.exists_placeResidue_eq hN (hreg x) hv0 hv
  have hfin : (Function.support n).Finite :=
    (finite_setOf_placeResidue_ne_zero a).subset fun x hx ↦ by
      rw [Set.mem_ofPred_eq, hn]
      exact Int.cast_ne_zero.mpr hx
  refine ⟨Finsupp.ofSupportFinite n hfin, ?_, hφ⟩
  have := finsum_placeResidue_eq_zero (k := k) a
  simp only [hn] at this
  rw [degree, ← Int.cast_inj (α := k), Int.cast_zero, ← this, Finsupp.sum, Int.cast_sum,
    finsum_eq_sum_of_support_subset _ (s := (Finsupp.ofSupportFinite n hfin).support)
      fun x hx ↦ by
        rw [Finset.mem_coe, Finsupp.mem_support_iff]
        exact Int.cast_ne_zero.mp hx]
  rfl

/-- **Horizontal lines in a trivial bundle are constant.** -/
theorem exists_eq_mul_algebraMap {n : ℕ} {A : Fin n → Fin n → Ω[K⁄k]}
    (hA : ∀ x i j, A i j ∈ regularForms x) {v : Fin n → K} {a : Ω[K⁄k]}
    (h : ∀ i, D k K (v i) + ∑ j, v j • A i j = v i • a) :
    ∃ (f : K) (c : Fin n → k), ∀ i, v i = f * algebraMap k K (c i) := by
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ⟨0, 0, fun i ↦ by simp⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hv0
  let N (v : Fin n → K) (φ : Dual K (Fin n → K)) : Ω[K⁄k] :=
    ∑ i, φ (Pi.single i 1) • (D k K (v i) + ∑ j, v j • A i j)
  have hφ (φ : Dual K (Fin n → K)) (v : Fin n → K) : ∑ i, φ (Pi.single i 1) * v i = φ v := by
    conv_rhs => rw [← (Pi.basisFun K (Fin n)).sum_repr v, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  have hL : IsLatticeFamily fun x : Place k K ↦ basisLattice (Pi.basisFun K (Fin n)) x :=
    isLatticeFamily_basisLattice _
  obtain ⟨E, hE, hv⟩ := hL.exists_divisor_of_horizontal (N := N) (a := a) (v := v)
    (fun f v φ ↦ by
      rw [← hφ φ v, Finset.sum_smul, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, Derivation.leibniz, smul_add, Finset.smul_sum,
        smul_smul, mul_comm, mul_assoc]
      abel)
    (fun x v hv φ hφ ↦ Submodule.sum_mem _ fun i _ ↦ smul_mem_regularForms
      (hφ _ (by simpa using self_mem_basisLattice (Pi.basisFun K (Fin n)) x i))
      (add_mem (D_mem_regularForms (hv i))
        (Submodule.sum_mem _ fun j _ ↦ smul_mem_regularForms (hv j) (hA x i j)))) hv0 fun φ ↦ by
      simp only [N, h, smul_smul, ← Finset.sum_smul, hφ]
  have hord (j : Fin n) (hj : v j ≠ 0) (x : Place k K) : ord x (v j) = E x := by
    have hle (x : Place k K) : 0 ≤ (principal (v j) - E : Place k K →₀ ℤ) x := by
      have := (hv x (LinearMap.proj j) fun w hw ↦ hw j).resolve_left hj
      simpa using this
    have h0 : degree (principal (k := k) (v j) - E) = 0 := by
      rw [degree_sub, degree_principal, hE, sub_zero]
    have : (principal (v j) - E : Place k K →₀ ℤ) x = 0 := by
      by_contra hx
      exact hx ((Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hle x).mp h0 x
        (Finsupp.mem_support_iff.mpr hx))
    simpa [sub_eq_zero] using this
  have (j : Fin n) : ∃ c : k, v j = v i * algebraMap k K c := by
    rcases eq_or_ne (v j) 0 with hj | hj
    · exact ⟨0, by simp [hj]⟩
    obtain ⟨c, hc⟩ := exists_eq_algebraMap_of_forall_mem (k := k) (f := (v i)⁻¹ * v j) fun x ↦
      mem_ring_of_ord_nonneg x (by
        rw [ord_mul x (inv_ne_zero hi) hj, ord_inv, hord i hi, hord j hj]
        simp)
    exact ⟨c, by rw [← hc, mul_inv_cancel_left₀ hi]⟩
  choose c hc using this
  exact ⟨v i, c, hc⟩

/-- **A horizontal line has a section after a twist by the canonical bundle**, if the genus is at
least two. -/
theorem IsLatticeFamily.exists_form_of_horizontal (hL : IsLatticeFamily L) (hg : 2 ≤ genus k K)
    {N : V →ₗ[k] Dual K V →ₗ[K] Ω[K⁄k]}
    (hN : ∀ (f : K) v φ, N (f • v) φ = φ v • D k K f + f • N v φ)
    (hreg : ∀ x, ∀ v ∈ L x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → N v φ ∈ regularForms x)
    {v : V} {a : Ω[K⁄k]} (hv : ∀ φ, N v φ = φ v • a) :
    ∃ η : Ω[K⁄k], η ≠ 0 ∧
      ∀ x, ∀ φ : Dual K V, (∀ w ∈ L x, φ w ∈ x.ring) → φ v • η ∈ regularForms x := by
  obtain ⟨ψ, hψ⟩ : ∃ ψ : dualForms (regular : Place k K → Submodule k K), ψ ≠ 0 := by
    have : 0 < finrank k (dualForms (regular : Place k K → Submodule k K)) := by
      rw [finrank_dualForms isLatticeFamily_regular]
      exact lt_of_lt_of_le two_pos hg
    have := Module.nontrivial_of_finrank_pos this
    exact exists_ne 0
  have hη : ψ.1 1 ≠ 0 := fun h ↦ hψ (Subtype.ext (LinearMap.ext_ring h))
  rcases eq_or_ne v 0 with rfl | hv0
  · exact ⟨_, hη, fun x φ _ ↦ by simp⟩
  obtain ⟨E, hE, hv⟩ := hL.exists_divisor_of_horizontal (N := fun v φ ↦ N v φ) hN hreg hv0 hv
  obtain ⟨f, hf, hf0⟩ : ∃ f ∈ H0 (divisorLattice (formDivisor (ψ.1 1) - -E)), f ≠ 0 := by
    have hE' : degree (-E) = 0 := by
      rw [← zero_sub, degree_sub, hE]
      rfl
    have h := chi_divisorLattice (formDivisor (ψ.1 1) - -E)
    rw [degree_sub, degree_formDivisor hη, hE', chi] at h
    refine Submodule.exists_mem_ne_zero_of_ne_bot fun h0 ↦ ?_
    rw [h0, finrank_bot] at h
    omega
  refine ⟨f • ψ.1 1, smul_ne_zero hf0 hη, fun x φ hφ ↦ ?_⟩
  rw [smul_smul, smul_mem_regularForms_iff x hη]
  have := mul_mem_ordGE (hv x φ hφ) (mem_H0.mp hf x)
  simpa using this

end CurveField
