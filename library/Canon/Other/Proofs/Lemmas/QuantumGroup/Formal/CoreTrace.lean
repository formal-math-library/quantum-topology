import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanDegree
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CartanExpansion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreAxioms.Sandwich
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreFunctional
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.TraceDivisibility
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Roots

/-!
# Divisibility of quantum traces on the core subalgebra

A functional on the core subalgebra which, multiplied by `g⁻¹ = K_{2ρ}`, is a trace on the lattice
of elements with divisible defects, is divisible by a power of `t` at all rescaled monomials, up
to their degree, once it is at the `K_{-2y}` for `y` in a set of lattice points that is dense for
polynomials.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.X_pow_dvd_X_pow_mul_apply`: the divisibility.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup.IsStandardData

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I} (h : IsStandardData D d w)

omit [DecidableEq I] [CharZero k] in
/-- The powers of the balanced element have divisible defects. -/
theorem mk_balancedSeries_mem_defectLattice (e : ℤ) :
    FormalQuantumGroup.mk D.a d (balancedSeries D d w e) ∈ h.defectLattice :=
  h.mk_expSeries_mem_defectLattice Finset.univ _ id

/-- A rescaled Cartan monomial has divisible defects. -/
theorem X_pow_smul_cartanMonomial_mem_defectLattice (κ : I → ℕ) :
    (X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ ∈ h.defectLattice := by
  classical
  refine h.mem_defectLattice_of_hasAdicSum_pbwMonomial (w' := w)
    (c := fun J ↦ if J = (0, κ, 0) then 1 else 0) fun N ↦ ⟨{(0, κ, 0)}, fun s hs ↦ ⟨0, ?_⟩⟩
  rw [smul_zero, sub_eq_zero, Finset.sum_eq_single_of_mem _ (Finset.singleton_subset_iff.1 hs)
    fun J _ hJ ↦ by rw [if_neg hJ, zero_mul, zero_smul]]
  rw [if_pos rfl, one_mul, pbwMonomial_cartan]
  simp [PBWIndex.degree]

variable (σ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k)

/-- A functional on the core subalgebra read on `U_ℏ`, linear over the scalars. -/
theorem exists_latticeFunctional :
    ∃ ψ : FormalQuantumGroup D.a d →ₗ[k] PowerSeries k, ∀ v (hv : v ∈ h.defectLattice),
      ψ v = σ ⟨rootLeg D.a d 0 v, h.rootLeg_mem_coreTensorPower hv⟩ := by
  let p : Submodule k (FormalQuantumGroup D.a d) := h.defectLattice.restrictScalars k
  let f : p →ₗ[k] PowerSeries k :=
    { toFun := fun v ↦ σ ⟨rootLeg D.a d 0 v.1, h.rootLeg_mem_coreTensorPower v.2⟩
      map_add' := fun u v ↦ by
        rw [← map_add]
        exact congrArg σ (Subtype.ext (map_add (rootLeg D.a d (0 : Fin 1)) _ _))
      map_smul' := fun c v ↦ by
        rw [RingHom.id_apply, ← algebraMap_smul (PowerSeries k) c
          (σ ⟨rootLeg D.a d 0 v.1, h.rootLeg_mem_coreTensorPower v.2⟩), ← map_smul]
        refine congrArg σ (Subtype.ext ?_)
        exact (map_smul (rootLeg D.a d (0 : Fin 1)) c v.1).trans
          (algebraMap_smul (PowerSeries k) c _).symm }
  obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend f
  exact ⟨ψ, fun v hv ↦ LinearMap.congr_fun hψ ⟨v, hv⟩⟩

omit [CharZero k] [Algebra ℚ k] in
/-- A series of scalars vanishing modulo `t ^ L` as a polynomial at the lattice points of a dense
set has all coefficients divisible by `t ^ L`. -/
theorem X_pow_dvd_of_forall_sum_dvd {L : ℕ} {s : Finset (I → ℕ)} {a : (I → ℕ) → PowerSeries k}
    {Y : Set (I →₀ ℤ)}
    (hY : ∀ P : MvPolynomial I k,
      (∀ y ∈ Y, MvPolynomial.eval (fun i ↦ (y i : k)) P = 0) → P = 0)
    (ha : ∀ y ∈ Y, (X : PowerSeries k) ^ L ∣ ∑ κ ∈ s, C (∏ i, (y i : k) ^ κ i) * a κ) :
    ∀ κ ∈ s, (X : PowerSeries k) ^ L ∣ a κ := by
  refine fun κ hκ ↦ X_pow_dvd_iff.2 fun m hm ↦ ?_
  set P : MvPolynomial I k := ∑ κ' ∈ s,
    MvPolynomial.monomial (Finsupp.equivFunOnFinite.symm κ') (coeff m (a κ')) with hP
  have hP0 : P = 0 := hY P fun y hy ↦ by
    have := X_pow_dvd_iff.1 (ha y hy) m hm
    simp only [map_sum, coeff_C_mul] at this
    rw [← this, hP, map_sum]
    refine Finset.sum_congr rfl fun κ' _ ↦ ?_
    rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun i ↦ pow_zero _, mul_comm]
    rfl
  have := congrArg (MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm κ)) hP0
  rw [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_zero] at this
  simpa [MvPolynomial.coeff_monomial, hκ] using this

/-- **Divisibility of quantum traces.** If a functional on the core subalgebra times `g⁻¹` is a
trace on the lattice and is divisible by `t ^ L` at the `K_{-2y}` for a dense set of `y`, then
its value at a rescaled monomial of degree `p` times `t ^ p` is. -/
theorem X_pow_dvd_X_pow_mul_apply {L : ℕ}
    (htr : ∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice, ∀ hab hba,
      σ ⟨rootLeg D.a d 0 (a * b * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hab⟩ =
        σ ⟨rootLeg D.a d 0 (b * a * FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1))), hba⟩)
    {Y : Set (I →₀ ℤ)}
    (hY : ∀ P : MvPolynomial I k,
      (∀ y ∈ Y, MvPolynomial.eval (fun i ↦ (y i : k)) P = 0) → P = 0)
    (hK : ∀ y ∈ Y, (X : PowerSeries k) ^ L ∣ σ ⟨rootLeg D.a d 0 (K D.a d (2 • (-y))),
      h.rootLeg_mem_coreTensorPower (h.K_mem_defectLattice _)⟩)
    (J : PBWIndex w) :
    (X : PowerSeries k) ^ L ∣ X ^ J.degree * σ (h.coreMonomial J) := by
  classical
  obtain ⟨ψ, hψ⟩ := h.exists_latticeFunctional σ
  have hsq : ∀ v ∈ h.defectLattice, ψ ((X : PowerSeries k) • v) = X ^ 2 * ψ v := fun v hv ↦ by
    rw [hψ _ (Submodule.smul_mem _ _ hv), hψ v hv, ← smul_eq_mul, ← map_smul]
    refine congrArg σ (Subtype.ext ?_)
    simp only [SetLike.val_smul, rootLeg_smul]
    rw [← pow_one (X : PowerSeries k), HAdic.squareParameter_X_pow, pow_one]
  have hcont : ∀ N : ℕ, ∀ v ∈ h.defectLayer N, (X : PowerSeries k) ^ N ∣ ψ v := fun N v hv ↦ by
    rw [hψ v (h.mem_defectLayer_iff.1 hv).1]
    exact h.X_pow_dvd_apply_rootLeg σ hv
  -- the Cartan monomials
  have hlow : ∀ κ : I → ℕ,
      (X : PowerSeries k) ^ L ∣ ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ) := by
    have hdeg : ∀ κ : I → ℕ, (X : PowerSeries k) ^ (∑ i, κ i) ∣
        ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ) := fun κ ↦
      hcont _ _ (h.mem_defectLayer_iff.2 ⟨h.X_pow_smul_cartanMonomial_mem_defectLattice κ, _, rfl⟩)
    intro κ
    by_cases hκ : L ≤ ∑ i, κ i
    · exact (pow_dvd_pow X hκ).trans (hdeg κ)
    set s : Finset (I → ℕ) := exponentBox L
    have hκs : κ ∈ s := mem_exponentBox.2 (le_of_not_ge hκ)
    set f : (I → ℕ) → k := fun κ ↦ ∏ i, algebraMap ℚ k ((κ i).factorial : ℚ)⁻¹ * (-1) ^ κ i
      with hf
    have key := X_pow_dvd_of_forall_sum_dvd (L := L) (s := s)
      (a := fun κ ↦ C (f κ) * ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ))
      hY (fun y hy ↦ ?_) κ hκs
    · refine (IsUnit.dvd_mul_left ?_).1 key
      exact (Finset.prod_ne_zero_iff.2 fun i _ ↦ mul_ne_zero ((map_ne_zero _).2 (inv_ne_zero
        (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)))) (pow_ne_zero _ (neg_ne_zero.2
          one_ne_zero))).isUnit.map C
    -- the expansion of `K (-2y)`
    obtain ⟨t, ht⟩ := hasAdicSum_K_two_smul (D := D) (d := d) (-y) L
    obtain ⟨z, hz⟩ := ht (s ∪ t) Finset.subset_union_right
    set c : (I → ℕ) → k :=
      fun κ ↦ ∏ i, algebraMap ℚ k ((κ i).factorial : ℚ)⁻¹ * (((-y) i : ℤ) : k) ^ κ i
    have hcmem : ∀ κ, ((X : PowerSeries k) ^ (∑ i, κ i) * C (c κ)) • cartanMonomial D.a d κ ∈
        h.defectLattice := fun κ ↦ by
      rw [mul_comm, mul_smul]
      exact Submodule.smul_mem _ _ (h.X_pow_smul_cartanMonomial_mem_defectLattice κ)
    have hd : K D.a d (2 • (-y)) - ∑ κ ∈ s ∪ t, ((X : PowerSeries k) ^ (∑ i, κ i) * C (c κ)) •
        cartanMonomial D.a d κ ∈ h.defectLayer L :=
      h.mem_defectLayer_iff.2
        ⟨sub_mem (h.K_mem_defectLattice _) (Submodule.sum_mem _ fun κ _ ↦ hcmem κ), z, hz⟩
    have hψc : ∀ κ, ψ (((X : PowerSeries k) ^ (∑ i, κ i) * C (c κ)) • cartanMonomial D.a d κ) =
        C (c κ) * ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ) := fun κ ↦ by
      rw [mul_comm, mul_smul, show (C (c κ) : PowerSeries k) = algebraMap k (PowerSeries k) (c κ)
        from rfl, algebraMap_smul, map_smul, Algebra.smul_def]
    have e1 := hcont L _ hd
    rw [map_sub, map_sum] at e1
    simp only [hψc] at e1
    have e2 : (X : PowerSeries k) ^ L ∣ ψ (K D.a d (2 • (-y))) := by
      rw [hψ _ (h.K_mem_defectLattice _)]; exact hK y hy
    have e3 : (X : PowerSeries k) ^ L ∣ ∑ κ ∈ (s ∪ t) \ s,
        C (c κ) * ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ) :=
      Finset.dvd_sum fun κ' hκ' ↦ dvd_mul_of_dvd_right ((pow_dvd_pow X (le_of_lt (not_le.1
        fun hle ↦ (Finset.mem_sdiff.1 hκ').2 (mem_exponentBox.2 hle)))).trans (hdeg κ')) _
    have e4 := (dvd_sub e2 e1)
    rw [sub_sub_cancel, ← Finset.sum_sdiff (Finset.subset_union_left : s ⊆ s ∪ t)] at e4
    have e5 := (dvd_add_right e3).1 e4
    refine (dvd_of_eq rfl).trans (Eq.subst (motive := fun u ↦ (X : PowerSeries k) ^ L ∣ u) ?_ e5)
    refine Finset.sum_congr rfl fun κ' _ ↦ ?_
    rw [← mul_assoc, ← map_mul]
    congr 2
    rw [hf, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Finsupp.neg_apply, Int.cast_neg, neg_pow]
    ring
  -- the products of the Cartan monomials with `g⁻¹`
  set g' := FormalQuantumGroup.mk D.a d (balancedSeries D d w (-1)) with hg'
  have hg'mem := h.mk_balancedSeries_mem_defectLattice (-1)
  have hcartan : ∀ κ : I → ℕ, (X : PowerSeries k) ^ L ∣
      ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ * g') := by
    set c : I → k := fun i ↦ ((-(-1) * ∑ r : Fin w.length, D.wordRoot w r i : ℤ) : k) * half d i
    set Λ : FormalQuantumGroup D.a d :=
      (X : PowerSeries k) • constClass D.a d (∑ i, c i • freeH i) with hΛ
    have hΛmem : Λ ∈ h.defectLattice := by
      rw [hΛ, map_sum, Finset.smul_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, smul_comm, ← algebraMap_smul (PowerSeries k) (c i)]
      exact Submodule.smul_mem _ _ (h.X_smul_H_mem_defectLattice i)
    have hpow : ∀ p, Λ ^ p ∈ h.defectLattice := fun p ↦ by
      induction p with
      | zero => rw [pow_zero]; exact h.one_mem_defectLattice
      | succ p ih => rw [pow_succ]; exact h.defectLattice_mul_mem ih hΛmem
    have hind : ∀ (p : ℕ) (κ : I → ℕ), (X : PowerSeries k) ^ L ∣
        ψ ((X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ * Λ ^ p) := by
      intro p
      induction p with
      | zero => intro κ; rw [pow_zero, mul_one]; exact hlow κ
      | succ p ih =>
        intro κ
        have e : (X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ * Λ ^ (p + 1) =
            ∑ i, (c i * ((d i : k))⁻¹) • ((X : PowerSeries k) ^ (∑ j,
            (κ + Pi.single i 1 : I → ℕ) j) •
              cartanMonomial D.a d (κ + Pi.single i 1) * Λ ^ p) := by
          rw [pow_succ', ← mul_assoc]
          conv_lhs => arg 1; arg 2; rw [hΛ, map_sum, Finset.smul_sum]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [cartanMonomial_add, cartanMonomial_single,
            show ∑ j, (κ + Pi.single i 1 : I → ℕ) j = (∑ j, κ j) + 1 by
              simp [Finset.sum_add_distrib], pow_succ, map_smul]
          have key : ∀ (a : PowerSeries k) (x y z : FormalQuantumGroup D.a d) (r s : k), s ≠ 0 →
              a • x * (X : PowerSeries k) • r • y * z =
                (r * s⁻¹) • ((a * X) • (x * s • y) * z) := fun a x y z r s hs ↦ by
            rw [← algebraMap_smul (PowerSeries k) r, ← algebraMap_smul (PowerSeries k) s,
              ← algebraMap_smul (PowerSeries k) (r * s⁻¹)]
            simp only [smul_mul_assoc, mul_smul_comm, smul_smul]
            congr 1
            rw [show algebraMap k (PowerSeries k) (r * s⁻¹) *
              (a * X * algebraMap k (PowerSeries k) s) =
                algebraMap k (PowerSeries k) (r * s⁻¹ * s) * (a * X) by
              simp only [map_mul]; ring, inv_mul_cancel_right₀ hs]
            ring
          exact key _ _ (H D.a d i) _ (c i) _ (Units.ne_zero (d i))
        rw [e, map_sum]
        refine Finset.dvd_sum fun i _ ↦ ?_
        rw [map_smul, Algebra.smul_def]
        exact dvd_mul_of_dvd_right (ih _) _
    intro κ
    obtain ⟨v, hv⟩ := CoreClosure.exists_sub_sum_eq
      (expSeries (k := k) (∑ i, c i • freeH (k := k) i)) L
    have hge : g' - ∑ p ∈ Finset.range L, algebraMap ℚ k ((p.factorial : ℚ)⁻¹) • Λ ^ p =
        (X : PowerSeries k) ^ L • FormalQuantumGroup.mk D.a d v := by
      rw [← mk_X_pow_mul, ← hv, map_sub, map_sum, hg', balancedSeries]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [mk_X_pow_mul, expSeries, coeff_mk, hΛ, smul_pow, smul_comm, ← map_pow, ← map_smul]
      rfl
    have hlay : (X : PowerSeries k) ^ (∑ i, κ i) • cartanMonomial D.a d κ *
        (g' - ∑ p ∈ Finset.range L, algebraMap ℚ k ((p.factorial : ℚ)⁻¹) • Λ ^ p) ∈
          h.defectLayer L := by
      have h1 : g' - ∑ p ∈ Finset.range L, algebraMap ℚ k ((p.factorial : ℚ)⁻¹) • Λ ^ p ∈
          h.defectLayer L := h.mem_defectLayer_iff.2 ⟨sub_mem hg'mem
            (Submodule.sum_mem _ fun p _ ↦ by
              rw [← algebraMap_smul (PowerSeries k)]
              exact Submodule.smul_mem _ _ (hpow p)), _, hge⟩
      have h2 := h.mul_mem_defectLayer (p := 0) (by
        rw [h.defectLayer_zero]; exact h.X_pow_smul_cartanMonomial_mem_defectLattice κ) h1
      rwa [zero_add] at h2
    have e1 := hcont L _ hlay
    rw [mul_sub, map_sub, Finset.mul_sum, map_sum] at e1
    refine (dvd_iff_dvd_of_dvd_sub e1).2 (Finset.dvd_sum fun p _ ↦ ?_)
    rw [mul_smul_comm, map_smul, Algebra.smul_def]
    exact dvd_mul_of_dvd_right (hind p κ) _
  -- the trace
  set φ := ψ ∘ₗ LinearMap.mulRight k g' with hφ
  have hφsq : ∀ v ∈ h.defectLattice, φ ((X : PowerSeries k) • v) = X ^ 2 * φ v := fun v hv ↦ by
    simp only [hφ, LinearMap.comp_apply, LinearMap.mulRight_apply, smul_mul_assoc]
    exact hsq _ (h.defectLattice_mul_mem hv hg'mem)
  have hφcont : ∀ N : ℕ, ∀ v ∈ h.defectLayer N, (X : PowerSeries k) ^ N ∣ φ v := fun N v hv ↦ by
    have := h.mul_mem_defectLayer (q := 0) hv (by rw [h.defectLayer_zero]; exact hg'mem)
    rw [add_zero] at this
    exact hcont N _ this
  have hφtr : ∀ a ∈ h.defectLattice, ∀ b ∈ h.defectLattice, φ (a * b) = φ (b * a) :=
    fun a ha b hb ↦ by
      simp only [hφ, LinearMap.comp_apply, LinearMap.mulRight_apply]
      rw [hψ _ (h.defectLattice_mul_mem (h.defectLattice_mul_mem ha hb) hg'mem),
        hψ _ (h.defectLattice_mul_mem (h.defectLattice_mul_mem hb ha) hg'mem)]
      exact htr a ha b hb _ _
  -- at a monomial
  set v := (X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2 with hv
  have hvmem : v ∈ h.defectLattice := by
    refine h.mem_defectLattice_of_hasAdicSum_pbwMonomial (w' := w)
      (c := fun J' ↦ if J' = J then 1 else 0) fun N ↦ ⟨{J}, fun s hs ↦ ⟨0, ?_⟩⟩
    rw [smul_zero, sub_eq_zero, Finset.sum_eq_single_of_mem _ (Finset.singleton_subset_iff.1 hs)
      fun J' _ hJ ↦ by rw [if_neg hJ, zero_mul, zero_smul], if_pos rfl, one_mul]
  set g := FormalQuantumGroup.mk D.a d (balancedSeries D d w 1)
  have hgg : g * g' = 1 := by
    have := congrArg (evenValue D.a d) (rootBalanced_mul_neg (D := D) (d := d) (w := w) 1)
    rwa [rootBalanced, rootBalanced, ← map_mul, evenValue_rootLeg,
      ← map_one (rootLeg D.a d (0 : Fin 1)), evenValue_rootLeg] at this
  have hmain := h.X_pow_dvd_of_trace φ hφsq hφcont hφtr hcartan
    (h.defectLattice_mul_mem hvmem (h.mk_balancedSeries_mem_defectLattice 1))
  rw [hφ, LinearMap.comp_apply, LinearMap.mulRight_apply, mul_assoc, hgg, mul_one] at hmain
  rw [hψ v hvmem] at hmain
  convert hmain using 1
  rw [← smul_eq_mul, ← map_smul]
  refine congrArg σ (Subtype.ext ?_)
  rw [SetLike.val_smul, coe_coreMonomial]
  change _ = rootLeg D.a d (0 : Fin 1)
    ((X : PowerSeries k) ^ J.degree • pbwMonomial D d w J.1 J.2.1 J.2.2)
  rw [rootLeg_smul, HAdic.squareParameter_X_pow, smul_smul, ← pow_add, two_mul]

end Canon.FormalQuantumGroup.IsStandardData

end
