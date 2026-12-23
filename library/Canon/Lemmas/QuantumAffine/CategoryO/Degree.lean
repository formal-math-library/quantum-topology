import Canon.Lemmas.QuantumAffine.CategoryO.Simple

/-!
# Highest ℓ-weights that are polynomial

The Cartan currents pass the negative vectors, raising their degree.  So in a simple module whose
highest ℓ-weight `Ψ` is polynomial of degrees `d` the negative vectors of weight `-β` and degree
above `∑ d_i β_i` act by zero, and each `φ⁺_{i,m}` is on every weight space a scalar multiple of
the coefficient of `Ψ i` up to a nilpotent operator.  For constant `Ψ` the module is a line.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.exists_phi_mul_eq`: passing the negative vectors.
* `QuantumGroup.QuantumAffine.CategoryO.smul_eq_zero_of_degree`: the degree bound.
* `QuantumGroup.QuantumAffine.CategoryO.mem_maxGenEigenspace_phi`: the ℓ-weights.
* `QuantumGroup.QuantumAffine.CategoryO.finrank_eq_one_of_constant`: constant ℓ-weights.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

section Algebra

variable {A : Type*} [Ring A] [Algebra ℂ A] {π : QuantumAffine C q →ₐ[ℂ] A}

omit [DecidableEq I] in
/-- Exchanging the order of a triangle of summation. -/
theorem sum_triangle {M : Type*} [AddCommMonoid M] (f : ℕ → ℕ → M) (m : ℕ) :
    ∑ t ∈ Finset.range (m + 1), ∑ u ∈ Finset.range (m - t + 1), f t u =
      ∑ s ∈ Finset.range (m + 1), ∑ t ∈ Finset.range (s + 1), f t (s - t) := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij' (fun x => ⟨x.1 + x.2, x.1⟩) (fun x => ⟨x.2, x.1 - x.2⟩) ?_ ?_ ?_ ?_ ?_
  all_goals rintro ⟨a, b⟩ h
  all_goals simp only [Finset.mem_sigma, Finset.mem_range] at h ⊢
  all_goals first
    | omega
    | (simp only [Sigma.mk.injEq, heq_eq_eq]; constructor <;> omega)
    | (simp; omega)
    | simp

/-- **The Cartan currents pass the negative vectors, raising the degree.** -/
theorem exists_phi_mul_eq (hπ : π (cHalf C q 1) = 1) (i : I) {β : I → ℕ} {n : ℕ} {y : A}
    (hy : y ∈ negPart π β n) (m : ℕ) :
    ∃ Y : ℕ → A, Y 0 = ((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ) • y ∧
      (∀ u, Y u ∈ negPart π β (n + u)) ∧ ∀ t ≤ m, π (phi C q 1 i (t : ℤ)) * y =
        ∑ u ∈ Finset.range (t + 1), Y u * π (phi C q 1 i ((t - u : ℕ) : ℤ)) := by
  set c₀ : ℂ := ((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ)
  set c : ℕ → ℂ := fun t => ((qPow C q i : ℂ) - ((qPow C q i)⁻¹ : ℂˣ)) * ((t + 1 : ℕ) : ℂ)
  set H : ℕ → A := fun t => π (h C q i ⟨((t + 1 : ℕ) : ℤ), by omega⟩)
  set φ : ℕ → A := fun t => π (phi C q 1 i ((t : ℕ) : ℤ))
  -- the coefficients of `φ y φ⁻¹`, as the exponential of the brackets with the `h`
  obtain ⟨Y, hY0, hYmem, hYrec⟩ : ∃ Y : ℕ → A, Y 0 = c₀ • y ∧
      (∀ u, Y u ∈ negPart π β (n + u)) ∧ ∀ u < m, ((u + 1 : ℕ) : ℂ) • Y (u + 1) =
        ∑ t ∈ Finset.range (u + 1), c t • (H t * Y (u - t) - Y (u - t) * H t) := by
    clear_value c₀
    induction m with
    | zero =>
      refine ⟨fun u => if u = 0 then c₀ • y else 0, if_pos rfl, fun u => ?_, fun u hu => ?_⟩
      · rcases eq_or_ne u 0 with rfl | hu
        · simpa using Submodule.smul_mem _ c₀ hy
        · simp [hu]
      · omega
    | succ m ih =>
      obtain ⟨Y, hY0, hYmem, hY⟩ := ih
      set Z := ((m + 1 : ℕ) : ℂ)⁻¹ • ∑ t ∈ Finset.range (m + 1),
        c t • (H t * Y (m - t) - Y (m - t) * H t)
      refine ⟨Function.update Y (m + 1) Z,
        by rw [Function.update_of_ne (by omega)]; exact hY0, fun u => ?_, fun u hu => ?_⟩
      · rcases eq_or_ne u (m + 1) with rfl | hu
        · rw [Function.update_self]
          refine Submodule.smul_mem _ _ (sum_mem fun t ht => Submodule.smul_mem _ _ ?_)
          have h := h_commutator_mem hπ i t (hYmem (m - t))
          rwa [show n + (m - t) + (t + 1) = n + (m + 1) by
            have := Finset.mem_range.1 ht; omega] at h
        · rw [Function.update_of_ne hu]
          exact hYmem u
      · have hupd : ∀ t, Function.update Y (m + 1) Z (u - t) = Y (u - t) := fun t =>
          Function.update_of_ne (by omega) _ _
        simp only [hupd]
        rcases Nat.lt_or_ge u m with hu' | hu'
        · rw [Function.update_of_ne (by omega), hY u hu']
        · obtain rfl : u = m := by omega
          rw [Function.update_self, smul_inv_smul₀ (Nat.cast_ne_zero.2 u.succ_ne_zero)]
  refine ⟨Y, hY0, hYmem, fun t => ?_⟩
  induction t using Nat.strong_induction_on with
  | _ t ih =>
  intro ht
  rcases t with - | k
  · simp [hY0, phi_zero, ← kImage_val, mem_adWeight.1 (negPart_le_adWeight β n hy) i, c₀]
  refine smul_right_injective A (show ((k + 1 : ℕ) : ℂ) ≠ 0 from Nat.cast_ne_zero.2 k.succ_ne_zero)
    (?_ : ((k + 1 : ℕ) : ℂ) • (φ (k + 1) * y) =
      ((k + 1 : ℕ) : ℂ) • ∑ u ∈ Finset.range (k + 1 + 1), Y u * φ (k + 1 - u))
  have hrec : ∀ l : ℕ, ((l + 1 : ℕ) : ℂ) • φ (l + 1) =
      ∑ t ∈ Finset.range (l + 1), c t • (H t * φ (l - t)) := fun l => map_phi_recursion hπ i l
  have hexp : ∀ t ∈ Finset.range (k + 1), c t • (H t * φ (k - t)) * y =
      ∑ u ∈ Finset.range (k - t + 1), (c t • ((H t * Y u - Y u * H t) * φ (k - t - u)) +
        Y u * (c t • (H t * φ (k - t - u)))) := by
    intro t _
    rw [smul_mul_assoc, mul_assoc, show φ (k - t) * y = _ from ih (k - t) (by omega) (by omega),
      Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [mul_smul_comm, ← smul_add, sub_mul]
    simp only [φ, mul_assoc, sub_add_cancel]
  rw [← smul_mul_assoc, hrec, Finset.sum_mul, Finset.sum_congr rfl hexp]
  simp only [Finset.sum_add_distrib]
  have h1 : ∑ t ∈ Finset.range (k + 1), ∑ u ∈ Finset.range (k - t + 1),
      c t • ((H t * Y u - Y u * H t) * φ (k - t - u)) =
      ∑ s ∈ Finset.range (k + 1), ((s + 1 : ℕ) : ℂ) • (Y (s + 1) * φ (k + 1 - (s + 1))) := by
    rw [sum_triangle fun t u => c t • ((H t * Y u - Y u * H t) * φ (k - t - u))]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hs' := Finset.mem_range.1 hs
    rw [← smul_mul_assoc, hYrec s (by omega), Finset.sum_mul]
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [smul_mul_assoc, show k - t - (s - t) = k + 1 - (s + 1) by
      have := Finset.mem_range.1 ht; omega]
  have h2 : ∑ t ∈ Finset.range (k + 1), ∑ u ∈ Finset.range (k - t + 1),
      Y u * (c t • (H t * φ (k - t - u))) =
      ∑ u ∈ Finset.range (k + 1), ((k + 1 - u : ℕ) : ℂ) • (Y u * φ (k + 1 - u)) := by
    rw [Finset.sum_comm' (t' := Finset.range (k + 1))
      (s' := fun u => Finset.range (k - u + 1)) fun t u => by
        simp only [Finset.mem_range]; omega]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hu' := Finset.mem_range.1 hu
    rw [← Finset.mul_sum, show k + 1 - u = k - u + 1 by omega, ← mul_smul_comm, hrec (k - u)]
    congr 1
    exact Finset.sum_congr rfl fun t _ => by rw [show k - t - u = k - u - t by omega]
  rw [h1, h2, Finset.smul_sum,
    Finset.sum_congr rfl (fun u hu => by
      rw [show ((k + 1 : ℕ) : ℂ) = (u : ℂ) + ((k + 1 - u : ℕ) : ℂ) by
        rw [← Nat.cast_add]; congr 1; have := Finset.mem_range.1 hu; omega, add_smul] :
      ∀ u ∈ Finset.range (k + 1 + 1), ((k + 1 : ℕ) : ℂ) • (Y u * φ (k + 1 - u)) =
        (u : ℂ) • (Y u * φ (k + 1 - u)) + ((k + 1 - u : ℕ) : ℂ) • (Y u * φ (k + 1 - u))),
    Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_range_succ' _ (k + 1), Nat.cast_zero, zero_smul, add_zero]
  · rw [Finset.sum_range_succ _ (k + 1), Nat.sub_self, Nat.cast_zero, zero_smul, add_zero]

end Algebra

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [Module (borel C q) V]
  [IsScalarTower ℂ (borel C q) V]

variable (C q) in
/-- The vectors `y v`, `y` a negative monomial of weight `-β` and degree at least `k`. -/
noncomputable def negFiltration (v : V) (β : I → ℕ) (k : ℕ) : Submodule ℂ V :=
  Submodule.span ℂ {u | ∃ (b : borel C q) (n : ℕ), k ≤ n ∧
    NegMonomial (toLoop C q) β n (b : QuantumLoop C q) ∧ u = b • v}

omit [IsScalarTower ℂ (borel C q) V] in
/-- The filtration starts at all the vectors `y v`. -/
theorem negFiltration_zero (v : V) (β : I → ℕ) :
    negFiltration C q v β 0 = negWeight C q v β := by
  rw [negFiltration, negWeight]
  simp only [Nat.zero_le, true_and]

/-- A vector of a homogeneous part sends `v` into the filtration. -/
theorem smul_mem_negFiltration (hB : BorelModes C q) {v : V} {β : I → ℕ} {k n : ℕ} (hk : k ≤ n)
    {y : borel C q} (hy : (y : QuantumLoop C q) ∈ negPart (toLoop C q) β n) :
    y • v ∈ negFiltration C q v β k := by
  obtain ⟨y, hy'⟩ := y
  change y ∈ negPart (toLoop C q) β n at hy
  induction hy using Submodule.span_induction with
  | mem y hy => exact Submodule.subset_span ⟨⟨y, hy'⟩, n, hk, hy, rfl⟩
  | zero =>
    rw [show (⟨0, hy'⟩ : borel C q) = 0 from rfl, zero_smul]
    exact zero_mem _
  | add y z hy hz ihy ihz =>
    rw [show (⟨y + z, hy'⟩ : borel C q) = ⟨y, hB.negative_le (negPart_le _ _ hy)⟩ +
      ⟨z, hB.negative_le (negPart_le _ _ hz)⟩ from rfl, add_smul]
    exact add_mem (ihy _) (ihz _)
  | smul c y hy ih =>
    rw [show (⟨c • y, hy'⟩ : borel C q) = c • ⟨y, hB.negative_le (negPart_le _ _ hy)⟩ from rfl,
      smul_assoc]
    exact Submodule.smul_mem _ _ (ih _)

variable (hB : BorelModes C q) {Ψ : I → PowerSeries ℂ} {v : V} (hv : IsHighestVector C q Ψ v)
include hB hv

/-- **A Cartan current on `y v`.** -/
theorem phi_smul_negMonomial (i : I) {β : I → ℕ} {n : ℕ} {y : borel C q}
    (hy : (y : QuantumLoop C q) ∈ negPart (toLoop C q) β n) (m : ℕ)
    (h : toLoop C q (phi C q 1 i (m : ℤ)) ∈ borel C q) :
    ∃ Y : ℕ → borel C q,
      Y 0 = ((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ) • y ∧
      (∀ u, (Y u : QuantumLoop C q) ∈ negPart (toLoop C q) β (n + u)) ∧
      (⟨_, h⟩ : borel C q) • y • v =
        ∑ u ∈ Finset.range (m + 1), PowerSeries.coeff (m - u) (Ψ i) • Y u • v := by
  obtain ⟨Y, hY0, hYmem, hY⟩ := exists_phi_mul_eq (toLoop_cHalf_one C q) i hy m
  refine ⟨fun u => ⟨Y u, hB.negative_le (negPart_le _ _ (hYmem u))⟩, Subtype.ext hY0, hYmem, ?_⟩
  have e : (⟨_, h⟩ : borel C q) * y = ∑ u ∈ Finset.range (m + 1),
      (⟨Y u, hB.negative_le (negPart_le _ _ (hYmem u))⟩ : borel C q) *
        ⟨_, hB.phi_mem i (m - u)⟩ := Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    exact hY m le_rfl
  rw [← mul_smul, e, Finset.sum_smul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [mul_smul, hv.2 i (m - u) _, smul_comm]

/-- The Cartan currents less their eigenvalues raise the filtration. -/
theorem phi_sub_mem_negFiltration (i : I) (m : ℕ) (h : toLoop C q (phi C q 1 i (m : ℤ)) ∈ borel C q)
    {β : I → ℕ} {k : ℕ} {u : V} (hu : u ∈ negFiltration C q v β k) :
    (⟨_, h⟩ : borel C q) • u -
        (((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ) *
          PowerSeries.coeff m (Ψ i)) • u ∈ negFiltration C q v β (k + 1) := by
  set T : V →ₗ[ℂ] V := Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q) -
    (((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ) *
      PowerSeries.coeff m (Ψ i)) • LinearMap.id
  refine (Submodule.span_le.2 ?_ : negFiltration C q v β k ≤
    (negFiltration C q v β (k + 1)).comap T) hu
  rintro _ ⟨y, n, hn, hy, rfl⟩
  obtain ⟨Y, hY0, hYmem, hY⟩ := phi_smul_negMonomial hB hv i (Submodule.subset_span hy) m h
  simp only [SetLike.mem_coe, Submodule.mem_comap, T, LinearMap.sub_apply, Algebra.lsmul_coe,
    LinearMap.smul_apply, LinearMap.id_apply]
  rw [hY, Finset.sum_range_succ', hY0, Nat.sub_zero, smul_assoc, smul_smul,
    mul_comm (PowerSeries.coeff m (Ψ i)), add_sub_cancel_right]
  exact sum_mem fun u _ => Submodule.smul_mem _ _
    (smul_mem_negFiltration hB (by omega) (hYmem (u + 1)))

variable [IsSimpleModule (borel C q) V] {ω : I → ℂˣ} (hω : v ∈ Borel.weightSpace C q V ω)
  (h0 : v ≠ 0) (hC : C.IsFiniteType) (hq : ∀ i, ¬ IsOfFinOrder (qPow C q i)) {d : I → ℕ}
  (hd : ∀ i m, d i < m → PowerSeries.coeff m (Ψ i) = 0)
include hω h0 hC hq hd

/-- **The degree bound.** -/
theorem smul_eq_zero_of_degree {β : I → ℕ} {n : ℕ} (hn : ∑ i, d i * β i < n) {y : borel C q}
    (hy : (y : QuantumLoop C q) ∈ negPart (toLoop C q) β n) : y • v = 0 := by
  have hπ := toLoop_cHalf_one C q
  induction hh : ∑ i, β i using Nat.strong_induction_on generalizing β n y with
  | _ N ih =>
  subst hh
  set K : Submodule ℂ (QuantumLoop C q) := (LinearMap.ker
    ((LinearMap.toSpanSingleton (borel C q) V v).restrictScalars ℂ)).map
      (borel C q).val.toLinearMap with hKdef
  have hK : ∀ {z : borel C q}, z • v = 0 → (z : QuantumLoop C q) ∈ K := fun {z} hz =>
    ⟨z, by simpa using hz, rfl⟩
  rcases eq_or_ne β 0 with rfl | hβ
  · have hle : negPart (toLoop C q) (0 : I → ℕ) n ≤ ⊥ := Submodule.span_le.2 fun z hz => by
      obtain ⟨rfl, -⟩ := hz.eq_one rfl
      simp at hn
    rw [show y = 0 from Subtype.ext ((Submodule.mem_bot ℂ).1 (hle hy)), zero_smul]
  refine eq_zero_of_x_smul_eq_zero hB hC hq hv hω h0 hβ
    (smul_mem_weightSpace (negPart_le_adWeight β n hy) hω) fun p r hx => ?_
  obtain ⟨F, hF, hFr⟩ := exists_bracket_eq hπ p hy
  have hFK : F r ∈ K := by
    refine (Submodule.span_le.2 ?_ : Submodule.span ℂ (bracketTerms (toLoop C q) p β n) ≤
      K.comap (LinearMap.proj (r : ℤ))) hF
    rintro _ ⟨β₁, β₂, n₁, n₂, s, a, b, ha, hb, hsum, hdeg, -, rfl⟩
    show a * psi (toLoop C q) p ((r : ℤ) + s) * b ∈ K
    rcases lt_or_ge ((r : ℤ) + s) 0 with ht | ht
    · rw [psi_eq_zero p ht, mul_zero, zero_mul]
      exact zero_mem _
    obtain ⟨t, htn⟩ := Int.eq_ofNat_of_zero_le ht
    set a' : borel C q := ⟨a, hB.negative_le (negPart_le _ _ ha)⟩
    set b' : borel C q := ⟨b, hB.negative_le (negPart_le _ _ hb)⟩
    have e : a * psi (toLoop C q) p ((r : ℤ) + s) * b =
        ((((qPow C q p ^ C.toWeight (-fun j => (β₂ j : ℤ)) p)⁻¹ : ℂˣ)) : ℂ) •
          ((a' * ((⟨_, hB.phi_mem p t⟩ : borel C q) * b') * Borel.k C q (-1) p :
            borel C q) : QuantumLoop C q) := by
      have h := inv_mul_smul (mem_adWeight.1 (negPart_le_adWeight β₂ n₂ hb) p)
      rw [htn, psi, mul_assoc, mul_assoc, h, mul_smul_comm, mul_smul_comm]
      simp only [Subalgebra.coe_mul, mul_assoc]
      rfl
    rw [e]
    refine Submodule.smul_mem _ _ (hK ?_)
    obtain ⟨c, hc⟩ := hv.exists_k_smul hB (-1) p
    obtain ⟨Y, -, hYmem, hY⟩ := phi_smul_negMonomial hB hv p
      (show (b' : QuantumLoop C q) ∈ negPart (toLoop C q) β₂ n₂ from hb) t (hB.phi_mem p t)
    rw [mul_smul, hc, smul_comm, mul_smul, mul_smul, hY, Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_eq_zero fun u hu => ?_
    rcases lt_or_ge (d p) (t - u) with hlt | hle
    · rw [hd p _ hlt, zero_smul, smul_zero, smul_zero]
    rw [smul_comm a', ← mul_smul a']
    have hlt : ∑ i, (β₁ + β₂) i < ∑ i, β i := by
      rw [← hsum, height_add (β₁ + β₂), height_single]
      omega
    have hdβ : ∑ i, d i * β i = ∑ i, d i * (β₁ + β₂) i + d p := by
      rw [← hsum]
      simp [mul_add, Finset.sum_add_distrib, Pi.single_apply]
    rw [ih _ hlt (n := n₁ + (n₂ + u)) (by have := Finset.mem_range.1 hu; omega)
      (mul_mem_negPart (show (a' : QuantumLoop C q) ∈ _ from ha) (hYmem u)) rfl,
      smul_zero, smul_zero]
  obtain ⟨z, hz, hzF⟩ := hFK
  have hzv : z • v = 0 := by simpa using hz
  have e : (⟨_, hx⟩ : borel C q) * y = z * Borel.k C q 1 p + y * ⟨_, hx⟩ := Subtype.ext <| by
    have h := hFr r
    rw [adRaise_apply] at h
    show toLoop C q (x C q 1 p (r : ℤ)) * (y : QuantumLoop C q) =
      (z : QuantumLoop C q) * toLoop C q (k C q 1 p) +
        (y : QuantumLoop C q) * toLoop C q (x C q 1 p (r : ℤ))
    rw [show (z : QuantumLoop C q) = F r from hzF, ← h, ← kImage_val, Units.inv_mul_cancel_right,
      sub_add_cancel]
  obtain ⟨c, hc⟩ := hv.exists_k_smul hB 1 p
  rw [← mul_smul, e, add_smul, mul_smul, mul_smul, hv.x_smul_eq_zero hB hq p r hx, hc,
    smul_zero, add_zero, smul_comm, hzv, smul_zero]

/-- The filtration ends. -/
theorem negFiltration_eq_bot {β : I → ℕ} {k : ℕ} (hk : ∑ i, d i * β i < k) :
    negFiltration C q v β k = ⊥ := by
  rw [eq_bot_iff, negFiltration, Submodule.span_le]
  rintro _ ⟨y, n, hn, hy, rfl⟩
  exact smul_eq_zero_of_degree hB hv hω h0 hC hq hd (by omega) (Submodule.subset_span hy)

/-- **The ℓ-weights below a polynomial highest one.** -/
theorem mem_maxGenEigenspace_phi {β : I → ℕ} {u : V}
    (hu : u ∈ Borel.weightSpace C q V (lowerWeight C q ω β)) (i : I) (m : ℕ)
    (h : toLoop C q (phi C q 1 i (m : ℤ)) ∈ borel C q) :
    u ∈ (Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q)).maxGenEigenspace
      (((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ) *
        PowerSeries.coeff m (Ψ i)) := by
  have hgen : Submodule.span (borel C q) {v} = ⊤ := IsSimpleModule.span_singleton_eq_top _ h0
  rw [hv.mem_negWeight hB hC hq hω hgen, ← negFiltration_zero] at hu
  set T := Algebra.lsmul ℂ ℂ V (⟨_, h⟩ : borel C q) -
    (((qPow C q i ^ C.toWeight (-fun j => (β j : ℤ)) i : ℂˣ) : ℂ) *
      PowerSeries.coeff m (Ψ i)) • (1 : Module.End ℂ V)
  have hT : ∀ (p k : ℕ) (w : V), w ∈ negFiltration C q v β k →
      (T ^ p) w ∈ negFiltration C q v β (k + p) := by
    intro p
    induction p with
    | zero => exact fun k w hw => by simpa using hw
    | succ p ih =>
      intro k w hw
      rw [pow_succ', Module.End.mul_apply, ← add_assoc]
      exact phi_sub_mem_negFiltration hB hv i m h (ih k w hw)
  rw [Module.End.mem_maxGenEigenspace]
  refine ⟨∑ j, d j * β j + 1, (Submodule.mem_bot ℂ).1 ?_⟩
  rw [← negFiltration_eq_bot hB hv hω h0 hC hq hd (β := β) (k := 0 + (∑ j, d j * β j + 1))
    (by omega)]
  exact hT _ 0 u hu

omit hd in
/-- **A simple module of constant highest ℓ-weight is a line.** -/
theorem finrank_eq_one_of_constant (hconst : ∀ i m, 0 < m → PowerSeries.coeff m (Ψ i) = 0) :
    finrank ℂ V = 1 := by
  refine finrank_eq_one v h0 fun w => ?_
  have hgen : Submodule.span (borel C q) {v} = ⊤ := IsSimpleModule.span_singleton_eq_top _ h0
  have hle : ∀ β : I → ℕ, negWeight C q v β ≤ Submodule.span ℂ {v} := by
    intro β
    rcases eq_or_ne β 0 with rfl | hβ
    · exact negWeight_zero_le v
    refine Submodule.span_le.2 ?_
    rintro _ ⟨y, n, hy, rfl⟩
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rcases hy.degree_zero rfl with ⟨h, -⟩ | h
      · exact absurd h hβ
      · rw [show y = 0 from Subtype.ext h, zero_smul]
        exact zero_mem _
    · rw [smul_eq_zero_of_degree hB hv hω h0 hC hq (d := 0) (fun i m hm => hconst i m hm)
        (by simpa using hn) (Submodule.subset_span hy)]
      exact zero_mem _
  exact Submodule.mem_span_singleton.1
    ((iSup_le hle) ((iSup_negWeight_eq_top hB hq hv hgen).symm ▸ Submodule.mem_top))

end QuantumGroup.QuantumAffine.CategoryO
