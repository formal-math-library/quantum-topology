import Canon.Lemmas.QuantumAffine.CategoryO.Negative
import Canon.QuantumGroup.QuantumAffineBorel

/-!
# A triangular spanning set of the Borel algebra

The Borel algebra lies in the span of the products `y a p` of a negative vector `y`, a polynomial
`a` in the `k_i^{±1}` and the `h_{i,r}`, `r ≥ 1`, and a polynomial `p` in the `x⁺_{i,r}`, `r ≥ 0`.

## Main statements

* `QuantumGroup.QuantumAffine.CategoryO.borel_le_triangular`.
-/

open Module

namespace QuantumGroup.QuantumAffine.CategoryO

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ} {A : Type*} [Ring A]
  [Algebra ℂ A] (π : QuantumAffine C q →ₐ[ℂ] A)

/-- The polynomials in the `k_i^{±1}` and the `h_{i,r}`, `r ≥ 1`. -/
noncomputable def cartanPos : Subalgebra ℂ A :=
  Algebra.adjoin ℂ (Set.range (fun p : ℤˣ × I => π (k C q p.1 p.2)) ∪
    Set.range fun p : I × ℕ => π (h C q p.1 ⟨((p.2 + 1 : ℕ) : ℤ), by omega⟩))

/-- The polynomials in the `x⁺_{i,r}`, `r ≥ 0`. -/
noncomputable def positive : Subalgebra ℂ A :=
  Algebra.adjoin ℂ (Set.range fun p : I × ℕ => π (x C q 1 p.1 (p.2 : ℤ)))

/-- The span of the products of a negative vector, a Cartan and a positive polynomial. -/
noncomputable def triangular : Submodule ℂ A :=
  negative π * (Subalgebra.toSubmodule (cartanPos π) * Subalgebra.toSubmodule (positive π))

variable {π}

omit [Fintype I] [DecidableEq I] in
/-- The images of the `k_i^{±1}` are Cartan polynomials. -/
theorem map_k_mem_cartanPos (s : ℤˣ) (i : I) : π (k C q s i) ∈ cartanPos π :=
  Algebra.subset_adjoin (.inl ⟨(s, i), rfl⟩)

omit [Fintype I] [DecidableEq I] in
/-- The polynomials in the `h_{i,r}` are Cartan polynomials. -/
theorem cartanZero_le_cartanPos : cartanZero π ≤ cartanPos π :=
  Algebra.adjoin_mono Set.subset_union_right

omit [Fintype I] [DecidableEq I] in
/-- A subalgebra with the images of the `k_i^{±1}` has those of their monomials. -/
theorem map_kMonomial_mem (S : Subalgebra ℂ A) (hk : ∀ s i, π (k C q s i) ∈ S) (μ : I →₀ ℤ) :
    π (kMonomial C q μ : (QuantumAffine C q)ˣ) ∈ S := by
  induction μ using Finsupp.induction with
  | zero => simp [one_mem]
  | single_add i n ν _ _ ih =>
    rw [kMonomial_add, Units.val_mul, map_mul, kMonomial_single]
    refine mul_mem ?_ ih
    rcases Int.eq_nat_or_neg n with ⟨m, rfl | rfl⟩
    · rw [zpow_natCast, Units.val_pow_eq_pow_val, map_pow]
      exact pow_mem (hk 1 i) m
    · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, map_pow]
      exact pow_mem (hk (-1) i) m

omit [DecidableEq I] in
/-- The image of `k_i^s` passes a vector of a weight by a scalar. -/
theorem map_k_mul_of_mem_adWeight {μ : I → ℤ} {y : A}
    (hy : y ∈ adWeight C (qPow C q) (kImage π) μ) (s : ℤˣ) (i : I) :
    ∃ c : ℂ, c ≠ 0 ∧ π (k C q s i) * y = c • (y * π (k C q s i)) := by
  rcases Int.units_eq_one_or s with rfl | rfl
  · exact ⟨_, Units.ne_zero _, mem_adWeight.1 hy i⟩
  · exact ⟨_, Units.ne_zero _, inv_mul_smul (mem_adWeight.1 hy i)⟩

omit [Fintype I] in
/-- Products with one negative and two polynomial factors are triangular. -/
theorem mul_mem_triangular {y z : A} (hy : y ∈ negative π)
    (hz : z ∈ Subalgebra.toSubmodule (cartanPos π) * Subalgebra.toSubmodule (positive π)) :
    y * z ∈ triangular π :=
  Submodule.mul_mem_mul hy hz

omit [Fintype I] [DecidableEq I] in
/-- A product of a Cartan and a positive polynomial, times a Cartan polynomial on the left. -/
theorem cartanPos_mul_mem {a z : A} (ha : a ∈ cartanPos π)
    (hz : z ∈ Subalgebra.toSubmodule (cartanPos π) * Subalgebra.toSubmodule (positive π)) :
    a * z ∈ Subalgebra.toSubmodule (cartanPos π) * Subalgebra.toSubmodule (positive π) := by
  refine Submodule.mul_induction_on hz (fun b hb p hp => ?_)
    fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
  rw [← mul_assoc]
  exact Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2
    (mul_mem ha ((Subalgebra.mem_toSubmodule _).1 hb))) hp

variable (hπ : π (cHalf C q 1) = 1)
include hπ

/-- An `x⁺_{i,r}`, `r ≥ 0`, passes the Cartan polynomials. -/
theorem map_x_mul_cartanPos_mem (i : I) (r : ℕ) {a : A} (ha : a ∈ cartanPos π) :
    π (x C q 1 i (r : ℤ)) * a ∈ Subalgebra.toSubmodule (cartanPos π) *
      Submodule.span ℂ (Set.range fun p : I × ℕ => π (x C q 1 p.1 (p.2 : ℤ))) := by
  induction ha using Algebra.adjoin_induction generalizing i r with
  | mem a ha =>
    rcases ha with ⟨⟨s, l⟩, rfl⟩ | ⟨⟨l, t⟩, rfl⟩
    · obtain ⟨c, hc, h⟩ := map_k_mul_of_mem_adWeight (map_x_mem_adWeight π 1 i (r : ℤ)) s l
      rw [← inv_smul_smul₀ hc (π (x C q 1 i (r : ℤ)) * π (k C q s l)), ← h]
      exact Submodule.smul_mem _ _ (Submodule.mul_mem_mul
        ((Subalgebra.mem_toSubmodule _).2 (map_k_mem_cartanPos s l))
        (Submodule.subset_span ⟨(i, r), rfl⟩))
    · dsimp only
      rw [← sub_sub_cancel (π (h C q l ⟨((t + 1 : ℕ) : ℤ), by omega⟩) * π (x C q 1 i (r : ℤ)))
          (π (x C q 1 i (r : ℤ)) * π (h C q l ⟨((t + 1 : ℕ) : ℤ), by omega⟩)),
        map_h_commutator_x hπ]
      refine sub_mem (Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2
        (Algebra.subset_adjoin (.inr ⟨(l, t), rfl⟩))) (Submodule.subset_span ⟨(i, r), rfl⟩))
        (Submodule.smul_mem _ _ ?_)
      rw [← one_mul (π (x C q 1 i _))]
      refine Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 (one_mem _))
        (Submodule.subset_span ⟨(i, t + 1 + r), ?_⟩)
      simp
  | algebraMap c =>
    rw [← Algebra.commutes]
    exact Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 (algebraMap_mem _ c))
      (Submodule.subset_span ⟨(i, r), rfl⟩)
  | add a b _ _ iha ihb => rw [mul_add]; exact add_mem (iha i r) (ihb i r)
  | mul a b _ _ iha ihb =>
    rw [← mul_assoc]
    refine Submodule.mul_induction_on (iha i r) (fun c hc z hz => ?_)
      fun z z' hz hz' => by rw [add_mul]; exact add_mem hz hz'
    refine Submodule.span_induction (fun z hz => ?_) (by simp)
      (fun _ _ _ _ h h' => by rw [mul_add, add_mul]; exact add_mem h h')
      (fun d _ _ h => by rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ d h) hz
    obtain ⟨⟨j, u⟩, rfl⟩ := hz
    rw [mul_assoc]
    refine Submodule.mul_induction_on (ihb j u) (fun c' hc' w hw => ?_)
      fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
    rw [← mul_assoc]
    exact Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 (mul_mem
      ((Subalgebra.mem_toSubmodule _).1 hc) ((Subalgebra.mem_toSubmodule _).1 hc'))) hw

/-- An `x⁺_{i,0}` passes a product of a Cartan and a positive polynomial. -/
theorem map_x_zero_mul_mem (i : I) {z : A}
    (hz : z ∈ Subalgebra.toSubmodule (cartanPos π) * Subalgebra.toSubmodule (positive π)) :
    π (x C q 1 i 0) * z ∈
      Subalgebra.toSubmodule (cartanPos π) * Subalgebra.toSubmodule (positive π) := by
  refine Submodule.mul_induction_on hz (fun a ha p hp => ?_)
    fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
  rw [← mul_assoc]
  have h := Submodule.mul_mem_mul (map_x_mul_cartanPos_mem hπ i 0
    ((Subalgebra.mem_toSubmodule _).1 ha)) hp
  rw [Nat.cast_zero, mul_assoc (Subalgebra.toSubmodule (cartanPos π))] at h
  have h2 : Submodule.span ℂ (Set.range fun p : I × ℕ => π (x C q 1 p.1 (p.2 : ℤ))) *
      Subalgebra.toSubmodule (positive π) ≤ Subalgebra.toSubmodule (positive π) :=
    Submodule.mul_le.2 fun w hw p hp => (Subalgebra.mem_toSubmodule _).2
      (mul_mem (Algebra.span_le_adjoin ℂ _ hw) ((Subalgebra.mem_toSubmodule _).1 hp))
  exact Submodule.mul_le.2 (fun _ hc _ hw => Submodule.mul_mem_mul hc (h2 hw)) h

omit hπ in
/-- The image of `k_i^s` times a triangular vector. -/
theorem map_k_mul_triangular_mem (s : ℤˣ) (i : I) {t : A} (ht : t ∈ triangular π) :
    π (k C q s i) * t ∈ triangular π := by
  refine Submodule.mul_induction_on ht (fun y hy z hz => ?_)
    fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
  refine (Submodule.span_le.2 fun w hw => ?_ : negative π ≤ (triangular π).comap
    (LinearMap.mulLeft ℂ (π (k C q s i)) ∘ₗ LinearMap.mulRight ℂ z)) hy
  obtain ⟨β, n, hw⟩ := hw
  obtain ⟨c, -, h⟩ := map_k_mul_of_mem_adWeight hw.mem_adWeight s i
  show π (k C q s i) * (w * z) ∈ triangular π
  rw [← mul_assoc, h, smul_mul_assoc, mul_assoc]
  exact Submodule.smul_mem _ _ (mul_mem_triangular (Submodule.subset_span ⟨β, n, hw⟩)
    (cartanPos_mul_mem (map_k_mem_cartanPos s i) hz))

/-- `x⁺_{i,0}` times a triangular vector. -/
theorem map_x_zero_mul_triangular_mem (i : I) {t : A} (ht : t ∈ triangular π) :
    π (x C q 1 i 0) * t ∈ triangular π := by
  refine Submodule.mul_induction_on ht (fun y hy z hz => ?_)
    fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
  have e : π (x C q 1 i 0) * y =
      y * π (x C q 1 i 0) + adRaise (π (x C q 1 i 0)) (kImage π i) y * (kImage π i : A) := by
    rw [adRaise_apply, Units.inv_mul_cancel_right]
    abel
  rw [← mul_assoc, e, add_mul, mul_assoc, mul_assoc]
  refine add_mem (mul_mem_triangular hy (map_x_zero_mul_mem hπ i hz)) ?_
  refine Submodule.mul_induction_on (adRaise_mem_negCartan hπ i hy) (fun w hw a ha => ?_)
    fun z z' hz hz' => by rw [add_mul]; exact add_mem hz hz'
  rw [mul_assoc]
  refine mul_mem_triangular hw (cartanPos_mul_mem
    (cartanZero_le_cartanPos ((Subalgebra.mem_toSubmodule _).1 ha)) (cartanPos_mul_mem ?_ hz))
  rw [kImage_val]
  exact map_k_mem_cartanPos 1 i

/-- A negative vector times a Cartan polynomial, times a triangular vector. -/
theorem mul_triangular_mem {w a t : A} (hw : w ∈ negative π) (ha : a ∈ cartanPos π)
    (ht : t ∈ triangular π) : w * a * t ∈ triangular π := by
  have key : a * t ∈ triangular π := by
    induction ha using Algebra.adjoin_induction generalizing t with
    | mem a ha =>
      rcases ha with ⟨⟨s, l⟩, rfl⟩ | ⟨⟨l, r⟩, rfl⟩
      · exact map_k_mul_triangular_mem s l ht
      · refine Submodule.mul_induction_on ht (fun y hy z hz => ?_)
          fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
        dsimp only
        rw [← mul_assoc]
        refine Submodule.mul_induction_on
          (cartanZero_mul_mem hπ (Algebra.subset_adjoin ⟨(l, r), rfl⟩) hy) (fun u hu b hb => ?_)
          fun z z' hz hz' => by rw [add_mul]; exact add_mem hz hz'
        rw [mul_assoc]
        exact mul_mem_triangular hu (cartanPos_mul_mem
          (cartanZero_le_cartanPos ((Subalgebra.mem_toSubmodule _).1 hb)) hz)
    | algebraMap c => rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ ht
    | add a b _ _ iha ihb => rw [add_mul]; exact add_mem (iha ht) (ihb ht)
    | mul a b _ _ iha ihb => rw [mul_assoc]; exact iha (ihb ht)
  rw [mul_assoc]
  refine Submodule.mul_induction_on key (fun y hy z hz => ?_)
    fun z z' hz hz' => by rw [mul_add]; exact add_mem hz hz'
  rw [← mul_assoc]
  exact mul_mem_triangular (mul_mem_negative hw hy) hz

omit [Fintype I] hπ in
/-- The iterated brackets along a list are negative monomials. -/
theorem foldr_wOperator_mem_negative (l : List I) (j : I) :
    π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1)) ∈ negative π := by
  induction l with
  | nil =>
    have h := NegMonomial.gen (π := π) j 0
    simp only [zero_add, Nat.cast_one] at h
    exact Submodule.subset_span ⟨_, _, h⟩
  | cons i l ih =>
    have h : π (wOperator C q (-1) i (l.foldr (wOperator C q (-1)) (x C q (-1) j 1))) =
        adLower (π (x C q (-1) i 0)) (kImage π i)
          (π (l.foldr (wOperator C q (-1)) (x C q (-1) j 1))) := by
      rw [adLower_apply, kImage_inv_val, kImage_val, wOperator, neg_neg]
      simp only [map_sub, map_mul, mul_assoc]
    rw [List.foldr_cons, h]
    exact adLower_mem_negative i ih

section Loop

variable (C q)

omit [Fintype I] [DecidableEq I] hπ in
/-- The loop algebra has central charge one. -/
theorem toLoop_cHalf_one : toLoop C q (cHalf C q 1) = 1 := by
  rw [← map_one (toLoop C q)]
  exact RingQuot.mkAlgHom_rel ℂ ⟨rfl, rfl⟩

omit hπ in
/-- **The Borel algebra is spanned triangularly.** -/
theorem borel_le_triangular :
    Subalgebra.toSubmodule (borel C q) ≤ triangular (toLoop C q) := by
  have hπ := toLoop_cHalf_one C q
  intro b hb
  suffices key : ∀ t ∈ triangular (toLoop C q), b * t ∈ triangular (toLoop C q) by
    rw [← mul_one b]
    refine key 1 ?_
    rw [← mul_one (1 : QuantumLoop C q)]
    refine mul_mem_triangular one_mem_negative ?_
    rw [← mul_one (1 : QuantumLoop C q)]
    exact Submodule.mul_mem_mul ((Subalgebra.mem_toSubmodule _).2 (one_mem _))
      ((Subalgebra.mem_toSubmodule _).2 (one_mem _))
  rw [Subalgebra.mem_toSubmodule, borel] at hb
  induction hb using Algebra.adjoin_induction with
  | mem b hb =>
    intro t ht
    rcases hb with ⟨s, i, rfl⟩ | ⟨i, rfl⟩ | ⟨l, j, -, rfl⟩
    · exact map_k_mul_triangular_mem s i ht
    · exact map_x_zero_mul_triangular_mem hπ i ht
    · rw [eZero, map_mul, kTheta]
      exact mul_triangular_mem hπ (foldr_wOperator_mem_negative l j)
        (map_kMonomial_mem _ map_k_mem_cartanPos _) ht
  | algebraMap c => intro t ht; rw [← Algebra.smul_def]; exact Submodule.smul_mem _ _ ht
  | add a b _ _ iha ihb => intro t ht; rw [add_mul]; exact add_mem (iha t ht) (ihb t ht)
  | mul a b _ _ iha ihb => intro t ht; rw [mul_assoc]; exact iha _ (ihb t ht)

end Loop

end QuantumGroup.QuantumAffine.CategoryO
