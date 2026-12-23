import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.CoreUniqueness
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.Core
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Rescaled.TraceVanishing
import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.RootComplete

/-!
# Linear functionals on the core subalgebra

A linear functional on the core subalgebra is continuous, so it takes the values given by the
rescaled monomials. Read on `U_ℏ` through the lattice of elements with divisible defects it is
semilinear for `ℏ = t ^ 2`, and its values at the `N`th layer are divisible by `t ^ N`.

## Main statements

* `Canon.FormalQuantumGroup.IsStandardData.hasAdicSum_apply`: the value at an expansion.
* `Canon.FormalQuantumGroup.IsStandardData.rootLeg_mem_coreTensorPower`: the lattice lies in the
  core subalgebra.
* `Canon.FormalQuantumGroup.IsStandardData.X_pow_dvd_apply_rootLeg`: continuity on the layers.
-/

open PowerSeries

noncomputable section

namespace Canon.FormalQuantumGroup

variable {I : Type*} [Fintype I] [DecidableEq I] {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {D : CartanDatum I} {d : I → kˣ} {w : List I}

omit [DecidableEq I] in
/-- Only finitely many indices of one leg have a bounded degree. -/
theorem finite_degree_lt_one (N : ℕ) : {J : PBWIndex w | J.degree < N}.Finite := by
  convert (finite_degree_lt (w := w) (n := 1) N).preimage
    (f := fun J _ ↦ J) fun J _ J' _ e ↦ congrFun e 0 using 1
  ext J
  simp

namespace IsStandardData

variable (h : IsStandardData D d w)

/-- A rescaled monomial, as an element of the core subalgebra. -/
def coreMonomial (J : PBWIndex w) : coreTensorPower D d w h 1 :=
  ⟨coreTensorBasis D d w h fun _ ↦ J, h.coreTensorBasis_mem_coreTensorPower _⟩

omit [CharZero k] in
/-- The rescaled monomial is the PBW monomial times a power of `t`. -/
theorem coe_coreMonomial (J : PBWIndex w) :
    (h.coreMonomial J : RootPower D.a d 1) = (X : PowerSeries k) ^ J.degree •
      rootLeg D.a d 0 (pbwMonomial D d w J.1 J.2.1 J.2.2) := by
  simp [coreMonomial, coreTensorBasis, List.ofFn_succ]

omit [CharZero k] in
/-- An element of the core subalgebra with its expansion along the indices of one leg. -/
theorem exists_coreExpansion (x : coreTensorPower D d w h 1) :
    ∃ c : PBWIndex w → PowerSeries k, IsAdicNull (X : PowerSeries k) c ∧
      HasAdicSum (X : PowerSeries k) (fun J ↦ c J • (h.coreMonomial J : RootPower D.a d 1))
        (x : RootPower D.a d 1) := by
  obtain ⟨c, hc, hx⟩ := x.2
  let e : PBWIndex w ≃ (Fin 1 → PBWIndex w) := (Equiv.funUnique (Fin 1) (PBWIndex w)).symm
  exact ⟨c ∘ e, fun N ↦ (hc N).preimage e.injective.injOn, hx.comp_equiv e⟩

omit [CharZero k] in
/-- **Continuity.** The value of a functional on the core subalgebra at a sum of rescaled
monomials with coefficients tending to zero is the sum of the values. -/
theorem hasAdicSum_apply (σ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k)
    {c : PBWIndex w → PowerSeries k} (hc : IsAdicNull (X : PowerSeries k) c)
    {x : coreTensorPower D d w h 1}
    (hx : HasAdicSum (X : PowerSeries k) (fun J ↦ c J • (h.coreMonomial J : RootPower D.a d 1))
      (x : RootPower D.a d 1)) :
    HasAdicSum (X : PowerSeries k) (fun J ↦ c J • σ (h.coreMonomial J)) (σ x) := fun N ↦ by
  classical
  refine ⟨(hc N).toFinset, fun s hs ↦ ?_⟩
  have hdvd : ∀ J, ∃ u, J ∉ s → c J = (X : PowerSeries k) ^ N * u := fun J ↦ by
    by_cases hJ : J ∈ s
    · exact ⟨0, fun h ↦ absurd hJ h⟩
    · by_contra hne
      push Not at hne
      exact hJ (hs ((hc N).mem_toFinset.2 fun ⟨u, hu⟩ ↦ (hne u).2 (by simpa using hu)))
  choose u hu using hdvd
  set e : PBWIndex w → PowerSeries k := fun J ↦ if J ∈ s then 0 else u J with he
  have hce : ∀ J, (if J ∈ s then 0 else c J) = (X : PowerSeries k) ^ N * e J := fun J ↦ by
    simp only [he]
    split_ifs with hJ
    · rw [mul_zero]
    · exact hu J hJ
  have henull : IsAdicNull (X : PowerSeries k) e := fun M ↦ (hc (N + M)).subset fun J hJ ↦ by
    rintro ⟨y, hy⟩
    refine hJ ⟨if J ∈ s then 0 else y, ?_⟩
    simp only [he, smul_eq_mul] at hy ⊢
    split_ifs with hJs
    · rw [mul_zero]
    · refine mul_left_cancel₀ (pow_ne_zero N X_ne_zero) ?_
      rw [← hu J hJs, hy, pow_add, mul_assoc]
  obtain ⟨y, hy⟩ := exists_hasAdicSum (k := k) (a := D.a) (d := d) PBWIndex.degree
    (finite_degree_lt_one (w := w))
    fun J ↦ e J • rootLeg D.a d (0 : Fin 1) (pbwMonomial D d w J.1 J.2.1 J.2.2)
  have hy' : HasAdicSum (X : PowerSeries k)
      (fun J ↦ e J • (h.coreMonomial J : RootPower D.a d 1)) y := by
    refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f y)
      (funext fun J ↦ ?_))).1 hy
    rw [coe_coreMonomial, smul_smul, smul_smul, mul_comm]
  have hmem : y ∈ coreTensorPower D d w h 1 :=
    h.mem_coreTensorPower_of_hasAdicSum henull
      (fun J ↦ (h.coreMonomial J).2) hy'
  refine ⟨σ ⟨y, hmem⟩, ?_⟩
  have htail : HasAdicSum (X : PowerSeries k)
      (fun J ↦ (if J ∈ s then 0 else c J) • (h.coreMonomial J : RootPower D.a d 1))
      ((x : RootPower D.a d 1) - ∑ J ∈ s, c J • (h.coreMonomial J : RootPower D.a d 1)) :=
    fun M ↦ by
      obtain ⟨t, ht⟩ := hx M
      refine ⟨t ∪ s, fun t' ht' ↦ ?_⟩
      obtain ⟨z, hz⟩ := ht t' (Finset.union_subset_left ht')
      refine ⟨z, ?_⟩
      have e1 : ∑ J ∈ t', (if J ∈ s then 0 else c J) • (h.coreMonomial J : RootPower D.a d 1) =
          ∑ J ∈ t' \ s, c J • (h.coreMonomial J : RootPower D.a d 1) := by
        simp only [ite_smul, zero_smul, Finset.sum_ite, Finset.sum_const_zero, zero_add]
        exact Finset.sum_congr (by ext; simp) fun _ _ ↦ rfl
      rw [← hz, e1, ← Finset.sum_sdiff (Finset.union_subset_right ht')]
      abel
  have key : x - ∑ J ∈ s, c J • h.coreMonomial J = (X : PowerSeries k) ^ N • ⟨y, hmem⟩ := by
    refine Subtype.ext ?_
    push_cast
    refine hasAdicSum_rootPower_unique htail ?_
    refine (iff_of_eq (congrArg (fun f ↦ HasAdicSum (X : PowerSeries k) f _)
      (funext fun J ↦ ?_))).1 (hy'.smul ((X : PowerSeries k) ^ N))
    rw [hce, Pi.smul_apply, smul_smul]
  have := congrArg σ key
  rw [map_sub, map_sum, map_smul] at this
  simpa only [map_smul] using this

/-- An element of the lattice in an expansion by rescaled monomials, in `U_√ℏ`. -/
theorem exists_rootLeg_expansion {v : FormalQuantumGroup D.a d} (hv : v ∈ h.defectLattice) :
    ∃ c : PBWIndex w → PowerSeries k,
      IsAdicNull (X : PowerSeries k)
        (fun J ↦ HAdic.squareParameter (k := k) (c J) * X ^ J.degree) ∧
      HasAdicSum (X : PowerSeries k)
        (fun J ↦ (HAdic.squareParameter (k := k) (c J) * X ^ J.degree) •
          (h.coreMonomial J : RootPower D.a d 1)) (rootLeg D.a d 0 v) := by
  classical
  obtain ⟨c, hc⟩ := h.exists_hasAdicSum_of_mem_defectLattice hv
  refine ⟨c, fun N ↦ (finite_degree_lt_one N).subset fun J hJ ↦ ?_, fun N ↦ ?_⟩
  · by_contra hlt
    refine hJ ⟨HAdic.squareParameter (k := k) (c J) * X ^ (J.degree - N), ?_⟩
    simp only [Set.mem_ofPred_eq, not_lt] at hlt
    rw [smul_eq_mul, mul_left_comm, ← pow_add, Nat.add_sub_cancel' hlt]
  obtain ⟨s, hs⟩ := hc N
  refine ⟨s, fun t ht ↦ ?_⟩
  obtain ⟨y, hy⟩ := hs t ht
  refine ⟨(X : PowerSeries k) ^ N • rootLeg D.a d 0 y, ?_⟩
  have := congrArg (rootLeg D.a d (0 : Fin 1)) hy
  rw [map_sub, map_sum, rootLeg_smul, HAdic.squareParameter_X_pow] at this
  rw [smul_smul, ← pow_add, ← two_mul, ← this]
  congr 1
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  beta_reduce
  rw [rootLeg_smul, map_mul, HAdic.squareParameter_X_pow, coe_coreMonomial, smul_smul]
  ring_nf

/-- The lattice lies in the core subalgebra. -/
theorem rootLeg_mem_coreTensorPower {v : FormalQuantumGroup D.a d} (hv : v ∈ h.defectLattice) :
    rootLeg D.a d 0 v ∈ coreTensorPower D d w h 1 := by
  obtain ⟨c, hc, hsum⟩ := h.exists_rootLeg_expansion hv
  exact h.mem_coreTensorPower_of_hasAdicSum hc (fun J ↦ (h.coreMonomial J).2) hsum

/-- The values at the elements of the `N`th layer are divisible by `t ^ N`. -/
theorem X_pow_dvd_apply_rootLeg (σ : coreTensorPower D d w h 1 →ₗ[PowerSeries k] PowerSeries k)
    {N : ℕ} {v : FormalQuantumGroup D.a d} (hv : v ∈ h.defectLayer N) :
    (X : PowerSeries k) ^ N ∣
      σ ⟨rootLeg D.a d 0 v, h.rootLeg_mem_coreTensorPower (h.mem_defectLayer_iff.1 hv).1⟩ := by
  classical
  obtain ⟨hv', u, hu⟩ := h.mem_defectLayer_iff.1 hv
  obtain ⟨c, hc, hx⟩ := h.exists_rootLeg_expansion hv'
  have hdvd : ∀ J, (X : PowerSeries k) ^ N ∣
      HAdic.squareParameter (k := k) (c J) * X ^ J.degree := fun J ↦ by
    rcases le_or_gt N J.degree with hJ | hJ
    · exact dvd_mul_of_dvd_right (pow_dvd_pow X hJ) _
    · obtain ⟨χ, hχ⟩ := h.isTopologicalBasis.exists_coordinate J
      obtain ⟨Φ, hΦ⟩ := exists_rootCoordinate (a := D.a) (d := d) (n := 1) fun _ ↦ χ
      have hval : ∀ J', Φ (h.coreMonomial J' : RootPower D.a d 1) =
          if J' = J then (X : PowerSeries k) ^ J.degree else 0 := fun J' ↦ by
        have := hΦ fun _ ↦ pbwMonomial D d w J'.1 J'.2.1 J'.2.2
        simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one] at this
        rw [coe_coreMonomial, map_smul, this, hχ, smul_eq_mul]
        split_ifs with e
        · rw [e, map_one, mul_one]
        · rw [map_zero, mul_zero]
      have e := hx.apply_eq Φ hval
      rw [hu, rootLeg_smul, HAdic.squareParameter_X_pow, map_smul, smul_eq_mul] at e
      refine (mul_dvd_mul_iff_right (pow_ne_zero J.degree (X_ne_zero (R := k)))).1 ?_
      rw [← e, ← pow_add]
      exact dvd_mul_of_dvd_left (pow_dvd_pow X (by omega)) _
  obtain ⟨s, hs⟩ := h.hasAdicSum_apply σ hc (x := ⟨rootLeg D.a d 0 v, _⟩) hx N
  obtain ⟨y, hy⟩ := hs s subset_rfl
  rw [sub_eq_iff_eq_add] at hy
  rw [hy]
  refine dvd_add ?_ (Finset.dvd_sum fun J _ ↦ ?_)
  · exact dvd_mul_right _ _
  · exact dvd_mul_of_dvd_left (hdvd J) _

end IsStandardData

end Canon.FormalQuantumGroup

end
