import Canon.Lemmas.MainEquivalence.ProjectiveLine.Basic
import Canon.Lemmas.MainEquivalence.ProjectiveLine.Chart

/-!
# Direct images along the projective line in degrees `-1` and `1`

Let `M` be a module over the differential operators on the product of a base with the projective
line, and let `θ` be a point of the characteristic variety of the base. If the covectors over `θ`
that vanish along the line do not all belong to the characteristic variety of `M`, then `θ` does not
belong to the characteristic variety of the direct image in degrees `-1` and `1`.

## Main results

* `LineSheaf.FormMap.notMem_characteristicPrimes_ker`: degree `-1`.
* `LineSheaf.FormMap.notMem_characteristicPrimes_coker`: degree `1`.
-/

noncomputable section

open MvPolynomial

namespace DifferentialFrame

variable {R D E : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}

theorem lineRestrict_monomial_coeff (α : Fin (n + 1) →₀ ℕ) (f : Polynomial R) (i : ℕ) :
    ((lineRestrict R n (monomial α f)).coeff i).IsHomogeneous α.degree := by
  rw [lineRestrict, eval₂Hom_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_castSucc]
  by_cases h : α (Fin.last n) = 0
  · have h1 : α.degree = 0 + ∑ i : Fin n, α i.castSucc := by
      rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc, h, add_zero, zero_add]
    have h2 : (∏ i : Fin n, (Polynomial.C (X i : MvPolynomial (Fin n) R)) ^ α i.castSucc) =
        Polynomial.C (∏ i : Fin n, (X i) ^ α i.castSucc) := by
      simp
    simp only [Fin.lastCases_castSucc, Fin.lastCases_last, h, pow_zero, mul_one, h2,
      Polynomial.coeff_mul_C, Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    rw [h1]
    exact (isHomogeneous_C _ _).mul (IsHomogeneous.prod _ _ _ fun i _ => by
      simpa using (isHomogeneous_X R i).pow (α i.castSucc))
  · simp [h, isHomogeneous_zero]

theorem lineRestrict_coeff_isHomogeneous {s : MvPolynomial (Fin (n + 1)) (Polynomial R)} {a : ℕ}
    (hs : s.IsHomogeneous a) (i : ℕ) : ((lineRestrict R n s).coeff i).IsHomogeneous a := by
  rw [s.as_sum, map_sum, Polynomial.finsetSum_coeff]
  refine IsHomogeneous.sum _ _ _ fun α hα => ?_
  have h := lineRestrict_monomial_coeff α (s.coeff α) i
  have h1 : α.degree = a := by
    rw [Finsupp.degree_eq_weight_one]
    exact hs (mem_support_iff.1 hα)
  rwa [h1] at h

theorem lineRestrict_coeff_mem_polyLT {s : MvPolynomial (Fin (n + 1)) (Polynomial R)} {b : ℕ}
    (hs : s ∈ polyLT (Polynomial R) (n + 1) b) (i : ℕ) :
    (lineRestrict R n s).coeff i ∈ polyLT R n b := by
  refine polyLT_induction (P := fun s => (lineRestrict R n s).coeff i ∈ polyLT R n b)
    (by simp) (fun p q hp hq => by
      rw [map_add, Polynomial.coeff_add]; exact add_mem hp hq) (fun α c hα => ?_) hs
  exact polyLT_mono (Nat.succ_le_of_lt hα)
    (isHomogeneous_mem_polyLT (lineRestrict_monomial_coeff α c i))


namespace IsLineChart

variable {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}

/-- An operator whose symbol does not vanish at a covector that vanishes along the line has a
coefficient with this property. -/
theorem exists_symbol_notMem (Φ : DifferentialFrame R D n)
    (Ψ : DifferentialFrame (Polynomial R) E (n + 1))
    {q : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : X (Fin.last n) ∈ q.asIdeal) {a : ℕ} {P : E} (hP : P ∈ Ψ.orderLT (a + 1))
    (hPq : Ψ.symbol a P ∉ q.asIdeal) :
    ∃ i, Φ.nf ((lineRestrict R n (Ψ.nf.symm P)).coeff i) ∈ Φ.orderLT (a + 1) ∧
      Φ.symbol a (Φ.nf ((lineRestrict R n (Ψ.nf.symm P)).coeff i)) ∉
        (q.comap (lineSymbol R n)).asIdeal := by
  obtain ⟨i, hi⟩ : ∃ i, (lineRestrict R n (Ψ.symbol a P)).coeff i ∉
      (q.comap (lineSymbol R n)).asIdeal := by
    by_contra! hc
    obtain ⟨u, hu⟩ := exists_eq_lineExtend (Ψ.symbol a P)
    refine hPq (hu ▸ add_mem ?_ (Ideal.mul_mem_left _ _ hq))
    rw [lineExtend, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_eq_sum]
    exact sum_mem fun i _ => Ideal.mul_mem_right _ _ (hc i)
  have h2 := Ψ.mem_orderLT.1 (Ψ.sub_nf_symbol_mem hP)
  have h3 : (lineRestrict R n (Ψ.nf.symm P)).coeff i =
      (lineRestrict R n (Ψ.symbol a P)).coeff i +
        (lineRestrict R n (Ψ.nf.symm (P - Ψ.nf (Ψ.symbol a P)))).coeff i := by
    rw [map_sub, AddEquiv.symm_apply_apply, ← Polynomial.coeff_add, ← map_add, add_sub_cancel]
  have h6 := Ψ.symbol_isHomogeneous a P
  refine ⟨i, Φ.nf_mem_orderLT (lineRestrict_coeff_mem_polyLT (Ψ.mem_orderLT.1 hP) i), ?_⟩
  rwa [h3, map_add, map_add, Φ.symbol_nf (lineRestrict_coeff_isHomogeneous h6 i),
    Φ.symbol_eq_zero (Φ.nf_mem_orderLT (lineRestrict_coeff_mem_polyLT h2 i)), add_zero]

variable {M : Type*} [AddCommGroup M] [Module D M] [Module E M] {t d : Module.End D M}

/-- An element that is constant along the line is annihilated by operators on the base. -/
theorem exists_smul_eq_zero (h : IsLineChart Φ Ψ t d)
    (hD : ∀ m : ℕ, ∃ c : D, (m + 1) • c = 1)
    {q : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : X (Fin.last n) ∈ q.asIdeal) (hqM : q ∉ Ψ.characteristicPrimes M) {x : M} (hx : d x = 0) :
    ∃ a, ∃ P ∈ Φ.orderLT (a + 1),
      Φ.symbol a P ∉ (q.comap (lineSymbol R n)).asIdeal ∧ P • x = 0 := by
  obtain ⟨a, P, hP, hPq, hPx⟩ := notMem_characteristicPrimes_iff.1 hqM x
  obtain ⟨i, hi, hi'⟩ := exists_symbol_notMem Φ Ψ hq hP hPq
  refine ⟨a, _, hi, hi', ?_⟩
  set s := lineRestrict R n (Ψ.nf.symm P)
  have h5 := h.nf_smul_of_d_eq_zero (Ψ.nf.symm P) hx
  rw [AddEquiv.apply_symm_apply, hPx, Polynomial.sum_over_range _ (by simp)] at h5
  by_cases hi : i < s.natDegree + 1
  · exact Module.End.eq_zero_of_sum_pow_eq_zero h.d_t hD _ (fun i => Φ.nf (s.coeff i) • x)
      (fun i => by rw [map_smul, hx, smul_zero]) h5.symm i hi
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega), map_zero, zero_smul]

end IsLineChart

end DifferentialFrame

namespace LineSheaf.FormMap

open DifferentialFrame

variable {R D E M₀ M₁ M : Type*} [CommRing R] [Ring D] [Ring E] {n : ℕ}
  [AddCommGroup M₀] [Module D M₀] [AddCommGroup M₁] [Module D M₁] [AddCommGroup M] [Module D M]
  {L : LineSheaf D M₀ M₁ M} (f : L.FormMap) [Module E M₀]
  {Φ : DifferentialFrame R D n} {Ψ : DifferentialFrame (Polynomial R) E (n + 1)}

theorem notMem_characteristicPrimes_ker (h : IsLineChart Φ Ψ L.coord₀ f.op₀)
    (h₁ : ∀ x, f.op₁ (L.coord₁ x) = L.coord₁ (f.op₁ x) + x)
    (hD : ∀ m : ℕ, ∃ c : D, (m + 1) • c = 1)
    {q : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : X (Fin.last n) ∈ q.asIdeal) (hqM : q ∉ Ψ.characteristicPrimes M₀) :
    q.comap (lineSymbol R n) ∉ Φ.characteristicPrimes (LinearMap.ker f.d) := by
  rw [notMem_characteristicPrimes_iff]
  rintro ⟨⟨x, y⟩, hxy⟩
  rw [LinearMap.mem_ker, d_apply, Prod.mk_eq_zero, Prod.mk_eq_zero, sub_eq_zero] at hxy
  obtain ⟨hx, hy, hxy⟩ := hxy
  obtain ⟨a, P, hP, hPq, hPx⟩ := h.exists_smul_eq_zero hD hq hqM hx
  refine ⟨a, P, hP, hPq, Subtype.ext (Prod.ext hPx ?_)⟩
  obtain ⟨i, hi⟩ := L.exists_coord₁ (P • y) (by rw [map_smul, ← hxy, ← map_smul, hPx, map_zero])
  exact Module.End.eq_zero_of_pow_apply_eq_zero h₁ hD (x := P • y)
    (by rw [map_smul, hy, smul_zero]) hi

/-- The class of `x / t ^ (k + 1)` in the direct image in degree `1`. -/
def polarClass (k : ℕ) : M₀ →ₗ[D] M ⧸ LinearMap.range f.e :=
  (LinearMap.range f.e).mkQ ∘ₗ (L.coord⁻¹ ^ (k + 1)).toLinearMap ∘ₗ L.res₀

theorem polarClass_apply (k : ℕ) (x : M₀) :
    f.polarClass k x = Submodule.Quotient.mk ((L.coord⁻¹ ^ (k + 1)) (L.res₀ x)) :=
  rfl

theorem polarClass_zero_coord₀ (x : M₀) : f.polarClass 0 (L.coord₀ x) = 0 := by
  rw [polarClass_apply, Submodule.Quotient.mk_eq_zero, L.res₀_coord₀, zero_add, pow_one]
  exact ⟨(x, 0, 0), by simp⟩

theorem polarClass_succ_coord₀ (k : ℕ) (x : M₀) :
    f.polarClass (k + 1) (L.coord₀ x) = f.polarClass k x := by
  rw [polarClass_apply, polarClass_apply, pow_succ _ (k + 1), LinearEquiv.mul_apply, L.res₀_coord₀]
  exact congrArg (fun z => Submodule.Quotient.mk ((L.coord⁻¹ ^ (k + 1)) z))
    (L.coord.symm_apply_apply _)

theorem exists_polarClass_eq_zero (x : M₀) : ∃ K, ∀ k ≥ K, f.polarClass k x = 0 := by
  obtain ⟨i, y, hy⟩ := L.exists_res₁ (L.res₀ x)
  refine ⟨i + 1, fun k hk => ?_⟩
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [polarClass_apply, Submodule.Quotient.mk_eq_zero]
  have h : (L.coord ^ j) (L.res₁ ((L.coord₁ ^ j) y)) = L.res₁ y := by
    clear hk hy
    induction j generalizing y with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ' L.coord₁, Module.End.mul_apply, pow_succ, LinearEquiv.mul_apply, L.coord_res₁,
        ih]
  refine ⟨(0, (L.coord₁ ^ j) y, 0), ?_⟩
  rw [← hy, ← h, ← LinearEquiv.mul_apply, ← LinearEquiv.mul_apply, inv_pow,
    show (L.coord ^ (i + 1 + j + 1))⁻¹ * L.coord ^ i * L.coord ^ j = L.coord⁻¹ * L.coord⁻¹ by
      group]
  simp

theorem polarClass_op₀ (h : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x) (k : ℕ) (x : M₀) :
    f.polarClass k (f.op₀ x) = (k + 1) • f.polarClass (k + 1) x := by
  have h1 : ∀ (k : ℕ) (y : M), f.op ((L.coord⁻¹ ^ k) y) =
      (L.coord⁻¹ ^ k) (f.op y) - k • (L.coord⁻¹ ^ (k + 1)) y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro y
      have h2 := h (L.coord⁻¹ ((L.coord⁻¹ ^ k) y))
      rw [show L.coord (L.coord⁻¹ ((L.coord⁻¹ ^ k) y)) = (L.coord⁻¹ ^ k) y from
        L.coord.apply_symm_apply _, ih] at h2
      have h3 := congrArg (L.coord⁻¹ : M ≃ₗ[D] M) h2
      rw [map_add, map_sub, map_nsmul, show ∀ z, L.coord⁻¹ (L.coord z) = z from
        L.coord.symm_apply_apply, ← sub_eq_iff_eq_add] at h3
      simp only [← LinearEquiv.mul_apply, ← pow_succ'] at h3
      rw [← h3, succ_nsmul, sub_sub]
  rw [polarClass_apply, polarClass_apply, f.res₀_op₀, ← sub_eq_zero, ← Submodule.Quotient.mk_smul,
    ← Submodule.Quotient.mk_sub, Submodule.Quotient.mk_eq_zero]
  refine ⟨(0, 0, -(L.coord⁻¹ ^ (k + 1)) (L.res₀ x)), ?_⟩
  have h2 := h1 (k + 1) (L.res₀ x)
  rw [e_apply]
  simp only [map_zero, zero_add, map_neg, sub_neg_eq_add]
  exact h2

theorem polarClass_coord₀_pow {y : M₀} (hy : ∀ k, f.polarClass (k + 1) y = 0) (i j : ℕ) :
    f.polarClass i ((L.coord₀ ^ j) y) = if i = j then f.polarClass 0 y else 0 := by
  induction j generalizing i with
  | zero => rcases i with _ | i <;> simp [hy]
  | succ j ih =>
    rw [pow_succ', Module.End.mul_apply]
    rcases i with _ | i
    · simp [polarClass_zero_coord₀]
    · simp [polarClass_succ_coord₀, ih]

theorem polarClass_nf_smul (h : IsLineChart Φ Ψ L.coord₀ f.op₀)
    (h' : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (u : MvPolynomial (Fin (n + 1)) (Polynomial R)) {z : M₀} (hz : ∀ k, f.polarClass k z = 0)
    (k : ℕ) : f.polarClass k (Ψ.nf u • z) = 0 := by
  induction u using MvPolynomial.induction_on generalizing z k with
  | C g =>
    rw [nf_C]
    induction g using Polynomial.induction_on generalizing k with
    | C r => rw [h.coeff_C_smul, map_smul, hz, smul_zero]
    | add p q hp hq => rw [map_add, add_smul, map_add, hp, hq, add_zero]
    | monomial m r hp =>
      rw [pow_succ', mul_left_comm, map_mul, mul_smul, h.coeff_X_smul]
      rcases k with _ | k
      · exact f.polarClass_zero_coord₀ _
      · rw [polarClass_succ_coord₀, hp]
  | add p q hp hq => rw [map_add, add_smul, map_add, hp hz, hq hz, add_zero]
  | mul_X p i hp =>
    rw [nf_mul_X, mul_smul]
    refine hp (fun k => ?_) k
    refine Fin.lastCases ?_ (fun i => ?_) i
    · rw [h.op_last_smul, f.polarClass_op₀ h', hz, smul_zero]
    · rw [h.op_smul, map_smul, hz, smul_zero]

/-- Every class in degree `1` is the only polar part of an element. -/
theorem exists_polarClass_eq (h' : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (hD : ∀ m : ℕ, ∃ c : D, (m + 1) • c = 1) (y : M ⧸ LinearMap.range f.e) :
    ∃ x, f.polarClass 0 x = y ∧ ∀ k, f.polarClass (k + 1) x = 0 := by
  have h1 : ∀ k x, ∃ z, f.polarClass 0 z = f.polarClass k x := by
    intro k
    induction k with
    | zero => exact fun x => ⟨x, rfl⟩
    | succ k ih =>
      intro x
      obtain ⟨c, hc⟩ := hD k
      obtain ⟨z, hz⟩ := ih (c • f.op₀ x)
      exact ⟨z, by rw [hz, map_smul, f.polarClass_op₀ h', smul_comm, ← smul_assoc, hc, one_smul]⟩
  obtain ⟨x, hx⟩ : ∃ x, f.polarClass 0 x = y := by
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨i, x, hx⟩ := L.exists_res₀ y
    rcases i with _ | k
    · exact ⟨0, by
        rw [map_zero, eq_comm, Submodule.Quotient.mk_eq_zero]
        exact ⟨(x, 0, 0), by simpa using hx⟩⟩
    · obtain ⟨z, hz⟩ := h1 k x
      refine ⟨z, ?_⟩
      rw [hz, polarClass_apply, hx, ← LinearEquiv.mul_apply, inv_pow, inv_mul_cancel]
      rfl
  have h2 : ∀ K x, (∀ k > K, f.polarClass k x = 0) →
      ∃ x', f.polarClass 0 x' = f.polarClass 0 x ∧ ∀ k, f.polarClass (k + 1) x' = 0 := by
    intro K
    induction K with
    | zero => exact fun x hx => ⟨x, rfl, fun k => hx _ k.succ_pos⟩
    | succ K ih =>
      intro x hx
      obtain ⟨c, hc⟩ := hD K
      have h3 : ∀ i, f.polarClass i (L.coord₀ (f.op₀ x)) = i • f.polarClass i x := by
        rintro (_ | i)
        · rw [polarClass_zero_coord₀, zero_smul]
        · rw [polarClass_succ_coord₀, f.polarClass_op₀ h']
      obtain ⟨x', hx', hx''⟩ := ih (x - c • L.coord₀ (f.op₀ x)) fun k hk => by
        rw [map_sub, map_smul, h3]
        obtain rfl | hk := (Nat.succ_le_of_lt hk).eq_or_lt
        · rw [smul_comm, ← smul_assoc, hc, one_smul, sub_self]
        · rw [hx k hk, smul_zero, smul_zero, sub_zero]
      exact ⟨x', by rw [hx', map_sub, map_smul, h3, zero_smul, smul_zero, sub_zero], hx''⟩
  obtain ⟨K, hK⟩ := f.exists_polarClass_eq_zero x
  exact hx ▸ h2 K x fun k hk => hK k hk.le

theorem notMem_characteristicPrimes_coker (h : IsLineChart Φ Ψ L.coord₀ f.op₀)
    (h' : ∀ x, f.op (L.coord x) = L.coord (f.op x) + x)
    (hD : ∀ m : ℕ, ∃ c : D, (m + 1) • c = 1)
    {q : PrimeSpectrum (MvPolynomial (Fin (n + 1)) (Polynomial R))}
    (hq : X (Fin.last n) ∈ q.asIdeal) (hqM : q ∉ Ψ.characteristicPrimes M₀) :
    q.comap (lineSymbol R n) ∉ Φ.characteristicPrimes (M ⧸ LinearMap.range f.e) := by
  rw [notMem_characteristicPrimes_iff]
  intro y
  obtain ⟨x, rfl, hx⟩ := f.exists_polarClass_eq h' hD y
  obtain ⟨a, P, hP, hPq, hPx⟩ := notMem_characteristicPrimes_iff.1 hqM x
  obtain ⟨i, hi, hi'⟩ := IsLineChart.exists_symbol_notMem Φ Ψ hq hP hPq
  refine ⟨a, _, hi, hi', ?_⟩
  obtain ⟨u, hu⟩ := exists_eq_lineExtend (Ψ.nf.symm P)
  have h1 := congrArg (f.polarClass i) hPx
  rw [← Ψ.nf.apply_symm_apply P, hu, map_add, add_smul, nf_mul_X, mul_smul, h.op_last_smul, map_add,
    f.polarClass_nf_smul h h' u (fun k => by rw [f.polarClass_op₀ h', hx, smul_zero]), add_zero,
    h.nf_lineExtend_smul, map_zero, Polynomial.sum_def, map_sum] at h1
  rw [Finset.sum_congr rfl fun j _ => f.polarClass_coord₀_pow
    (fun k => by rw [map_smul, hx, smul_zero]) i j, Finset.sum_ite_eq] at h1
  split_ifs at h1 with h2
  · rw [← map_smul, h1]
  · rw [Polynomial.notMem_support_iff.1 h2, map_zero, zero_smul]

end LineSheaf.FormMap
