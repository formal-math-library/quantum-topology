/-
Covariant and coordinate derivatives of tensors on compact sets.
-/
import Canon.Lemmas.Links3.Riemannian.JetNorm
import Canon.Lemmas.Links3.Riemannian.MetricCloseness
import Canon.Lemmas.Links3.Riemannian.SmoothInverse

/-!
# Covariant derivatives and derivatives in coordinates

On a compact subset of the domain of a Riemannian metric in coordinates, the norms of the covariant
derivatives of a tensor field up to an order and those of the derivatives of its components up to
the same order bound each other, with constants that do not depend on the tensor field.

* `Published3.Riemannian.tensorJetNorm k S y`: the size of the jets of the components.
* `Published3.Riemannian.exists_sqrt_tensorNormSq_le`: the covariant derivatives are bounded by the
  derivatives of the components.
* `Published3.Riemannian.exists_tensorJetNorm_le`: the other way round.
-/

open Finset
open Riemannian (christoffel christoffelCLM christoffelCLM_apply IsMetricOn)
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Published3.Riemannian

open CovariantTensor

variable {n m k : ℕ}
  {g : EuclideanSpace ℝ (Fin n) →
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ}
  {U K : Set (EuclideanSpace ℝ (Fin n))} {y : EuclideanSpace ℝ (Fin n)}

/-- The sum of the sizes of the jets of the components of a tensor field. -/
noncomputable def tensorJetNorm (k : ℕ) (S : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n)) :
    ℝ :=
  ∑ I, jetNorm k (S I) y

/-- The size of a jet is not negative. -/
theorem tensorJetNorm_nonneg (k : ℕ) (S : CovariantTensor n m) (y : EuclideanSpace ℝ (Fin n)) :
    0 ≤ tensorJetNorm k S y :=
  sum_nonneg fun _ _ => jetNorm_nonneg _ _ _

/-- The jet of a component is smaller than that of the tensor field. -/
theorem jetNorm_le_tensorJetNorm (S : CovariantTensor n m) (I : Fin m → Fin n) :
    jetNorm k (S I) y ≤ tensorJetNorm k S y :=
  single_le_sum (f := fun I => jetNorm k (S I) y) (fun _ _ => jetNorm_nonneg _ _ _) (mem_univ I)

/-- Higher jets are larger. -/
theorem tensorJetNorm_mono {l : ℕ} (h : l ≤ k) (S : CovariantTensor n m) :
    tensorJetNorm l S y ≤ tensorJetNorm k S y :=
  sum_le_sum fun _ _ => jetNorm_mono h

/-- The terms of the covariant derivative without derivatives of the tensor field. -/
private noncomputable def correction (g : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
    (S : CovariantTensor n m) : CovariantTensor n (m + 1) := fun J y =>
  ∑ s : Fin m, ∑ c : Fin n,
    christoffel g y (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (Fin.tail J s) 1) c *
      S (Function.update (Fin.tail J) s c) y

/-- The Christoffel symbols are smooth. -/
private theorem contDiffAt_christoffel (hg : IsMetricOn g U) (hy : y ∈ U) (a b c : Fin n) :
    ContDiffAt ℝ k (fun z => christoffel g z (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) c) y := by
  have h := ((hg.contDiffOn_christoffelCLM.contDiffAt (hg.isOpen.mem_nhds hy)).of_le
    (m := k) (by exact_mod_cast le_top)).clm_apply
      (contDiffAt_const (c := EuclideanSpace.single a (1 : ℝ)))
  exact (EuclideanSpace.proj c : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).contDiff.contDiffAt.comp y
    (h.clm_apply contDiffAt_const)

/-- The covariant derivative has one derivative less than the tensor field. -/
theorem contDiffAt_covariantDerivative (hg : IsMetricOn g U) (hy : y ∈ U) {S : CovariantTensor n m}
    (hS : ∀ I, ContDiffAt ℝ (k + 1 : ℕ) (S I) y) (J : Fin (m + 1) → Fin n) :
    ContDiffAt ℝ k (covariantDerivative g S J) y := by
  refine (((hS _).fderiv_right (m := k) (by exact_mod_cast le_rfl)).clm_apply
    contDiffAt_const).sub (ContDiffAt.sum fun s _ => ContDiffAt.sum fun c _ =>
      (contDiffAt_christoffel hg hy _ _ _).mul ((hS _).of_le (by exact_mod_cast Nat.le_succ k)))

/-- The iterated covariant derivatives have fewer derivatives than the tensor field. -/
theorem contDiffAt_iteratedCovariantDerivative (hg : IsMetricOn g U) (hy : y ∈ U)
    {S : CovariantTensor n m} {j : ℕ} (hS : ∀ I, ContDiffAt ℝ (k + j : ℕ) (S I) y)
    (J : Fin (m + j) → Fin n) : ContDiffAt ℝ k (iteratedCovariantDerivative g S j J) y := by
  induction j generalizing k with
  | zero => exact hS J
  | succ j ih =>
    exact contDiffAt_covariantDerivative hg hy (ih (k := k + 1) (by
      simpa only [add_assoc, add_comm 1 j] using hS)) J

/-- The jets of the Christoffel symbols are bounded on compact sets. -/
private theorem exists_jetNorm_christoffel_le (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (k : ℕ) : ∃ B, 0 ≤ B ∧ ∀ y ∈ K, ∀ a b c, jetNorm k (fun z => christoffel g z
      (EuclideanSpace.single a 1) (EuclideanSpace.single b 1) c) y ≤ B := by
  choose G hG using fun p : Fin n × Fin n × Fin n => exists_jetNorm_le (k := k) hK fun z hz =>
    contDiffAt_christoffel hg (hKU hz) p.1 p.2.1 p.2.2
  refine ⟨∑ p, |G p|, sum_nonneg fun _ _ => abs_nonneg _, fun y hy a b c => ?_⟩
  exact (hG (a, b, c) y hy).trans ((le_abs_self _).trans
    (single_le_sum (f := fun p => |G p|) (fun _ _ => abs_nonneg _) (mem_univ (a, b, c))))

/-- The terms of the covariant derivative without derivatives of the tensor field are bounded by the
tensor field. -/
private theorem jetNorm_correction_le (hg : IsMetricOn g U) (hy : y ∈ U) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ a b c, jetNorm k (fun z => christoffel g z (EuclideanSpace.single a 1)
      (EuclideanSpace.single b 1) c) y ≤ B) {S : CovariantTensor n m}
    (hS : ∀ I, ContDiffAt ℝ k (S I) y) (J : Fin (m + 1) → Fin n) :
    jetNorm k (correction g S J) y ≤
      m * (n * ((k + 1) * 2 ^ k * B)) * tensorJetNorm k S y := by
  set T : Fin m → Fin n → EuclideanSpace ℝ (Fin n) → ℝ := fun s c z =>
    christoffel g z (EuclideanSpace.single (J 0) 1) (EuclideanSpace.single (Fin.tail J s) 1) c *
      S (Function.update (Fin.tail J) s c) z
  have hd (s c) : ContDiffAt ℝ k (T s c) y :=
    (contDiffAt_christoffel hg hy _ _ c).mul (hS _)
  have h1 (s c) : jetNorm k (T s c) y ≤ (k + 1) * 2 ^ k * B * tensorJetNorm k S y := by
    refine (jetNorm_mul_le (contDiffAt_christoffel hg hy _ _ c) (hS _)).trans ?_
    rw [mul_assoc _ B]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (h _ _ c) (jetNorm_le_tensorJetNorm S _)
      (jetNorm_nonneg _ _ _) hB) (by positivity)
  generalize (k + 1) * 2 ^ k * B = D at h1 ⊢
  have h2 (s : Fin m) : jetNorm k (fun z => ∑ c, T s c z) y ≤ n * (D * tensorJetNorm k S y) := by
    refine (jetNorm_sum_le univ fun c _ => hd s c).trans ?_
    refine (sum_le_sum fun c _ => h1 s c).trans_eq ?_
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  have h3 : jetNorm k (fun z => ∑ s, ∑ c, T s c z) y ≤
      ∑ s : Fin m, n * (D * tensorJetNorm k S y) :=
    (jetNorm_sum_le univ (f := fun s z => ∑ c, T s c z) fun s _ =>
      ContDiffAt.sum fun c _ => hd s c).trans (sum_le_sum fun s _ => h2 s)
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h3
  exact h3.trans_eq (by ring)

/-- These terms are bounded uniformly on compact sets. -/
private theorem exists_jetNorm_correction_le (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (m k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m, (∀ I, ContDiffAt ℝ k (S I) y) →
      ∀ J, jetNorm k (correction g S J) y ≤ C * tensorJetNorm k S y := by
  obtain ⟨B, hB0, hB⟩ := exists_jetNorm_christoffel_le hg hK hKU k
  exact ⟨_, by positivity, fun y hy S hS J => jetNorm_correction_le hg (hKU hy) hB0 (hB y hy) hS J⟩

/-- The covariant derivative is bounded by the tensor field, with one derivative less. -/
private theorem exists_tensorJetNorm_covariantDerivative_le (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (m k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m,
      (∀ I, ContDiffAt ℝ (k + 1 : ℕ) (S I) y) →
        tensorJetNorm k (covariantDerivative g S) y ≤ C * tensorJetNorm (k + 1) S y := by
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_correction_le hg hK hKU m k
  refine ⟨n ^ (m + 1) * (1 + C), by positivity, fun y hy S hS => ?_⟩
  have hS' (I) : ContDiffAt ℝ k (S I) y := (hS I).of_le (by exact_mod_cast Nat.le_succ k)
  have h (J) : jetNorm k (covariantDerivative g S J) y ≤ (1 + C) * tensorJetNorm (k + 1) S y := by
    refine (jetNorm_sub_le (((hS _).fderiv_right (m := k) (by exact_mod_cast le_rfl)).clm_apply
      contDiffAt_const) (ContDiffAt.sum fun s _ => ContDiffAt.sum fun c _ =>
        (contDiffAt_christoffel hg (hKU hy) _ _ _).mul (hS' _))).trans ?_
    rw [add_mul, one_mul]
    refine add_le_add ?_ ((hC y hy S hS' J).trans
      (mul_le_mul_of_nonneg_left (tensorJetNorm_mono (Nat.le_succ k) S) hC0))
    refine (jetNorm_fderiv_apply_le (hS _) _).trans ?_
    simpa using jetNorm_le_tensorJetNorm S (Fin.tail J)
  refine (sum_le_card_nsmul _ _ _ fun J _ => h J).trans_eq ?_
  simp
  ring

/-- The jet of a tensor field is bounded by the jets, of one order less, of the tensor field and its
covariant derivative. -/
private theorem exists_tensorJetNorm_succ_le (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (m k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m,
      (∀ I, ContDiffAt ℝ (k + 1 : ℕ) (S I) y) → tensorJetNorm (k + 1) S y ≤
        C * (tensorJetNorm k S y + tensorJetNorm k (covariantDerivative g S) y) := by
  obtain ⟨C, hC0, hC⟩ := exists_jetNorm_correction_le hg hK hKU m k
  refine ⟨1 + n ^ m * (n * C), by positivity, fun y hy S hS => ?_⟩
  have hS' (I) : ContDiffAt ℝ k (S I) y := (hS I).of_le (by exact_mod_cast Nat.le_succ k)
  have h (a) (I : Fin m → Fin n) :
      jetNorm k (fun z => fderiv ℝ (S I) z (EuclideanSpace.single a 1)) y ≤
        jetNorm k (covariantDerivative g S (Fin.cons a I)) y + C * tensorJetNorm k S y := by
    have e : (fun z => fderiv ℝ (S I) z (EuclideanSpace.single a 1)) = fun z =>
        covariantDerivative g S (Fin.cons a I) z + correction g S (Fin.cons a I) z :=
      funext fun z => by simp [covariantDerivative, correction]
    rw [e]
    exact (jetNorm_add_le (contDiffAt_covariantDerivative hg (hKU hy) hS _)
      (ContDiffAt.sum fun s _ => ContDiffAt.sum fun c _ =>
        (contDiffAt_christoffel hg (hKU hy) _ _ _).mul (hS' _))).trans
          (add_le_add_right (hC y hy S hS' _) _)
  have h0 := tensorJetNorm_nonneg k S y
  have h1 := tensorJetNorm_nonneg k (covariantDerivative g S) y
  calc tensorJetNorm (k + 1) S y ≤ ∑ I, (jetNorm k (S I) y +
        ∑ a, (jetNorm k (covariantDerivative g S (Fin.cons a I)) y + C * tensorJetNorm k S y)) :=
        sum_le_sum fun I _ => (jetNorm_succ_le (hS I)).trans (add_le_add
          (by simpa using norm_iteratedFDeriv_le_jetNorm (f := S I) (y := y) (Nat.zero_le k))
          (sum_le_sum fun a _ => h a I))
    _ = tensorJetNorm k S y + tensorJetNorm k (covariantDerivative g S) y +
        n ^ m * (n * (C * tensorJetNorm k S y)) := by
        rw [tensorJetNorm, tensorJetNorm, sum_cons fun J => jetNorm k (covariantDerivative g S J) y,
          sum_comm (γ := Fin n)]
        simp [sum_add_distrib, add_assoc]
    _ ≤ _ := by
        have h2 : 0 ≤ (n : ℝ) ^ m * (n * C) := by positivity
        nlinarith [mul_nonneg h2 h1]

/-- The jets of the iterated covariant derivatives are bounded by those of the tensor field. -/
private theorem exists_tensorJetNorm_iterated_le (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (m j k : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m,
      (∀ I, ContDiffAt ℝ (k + j : ℕ) (S I) y) →
        tensorJetNorm k (iteratedCovariantDerivative g S j) y ≤ C * tensorJetNorm (k + j) S y := by
  induction j generalizing k with
  | zero => exact ⟨1, zero_le_one, fun y _ S _ => (one_mul _).ge⟩
  | succ j ih =>
    obtain ⟨C, hC0, hC⟩ := exists_tensorJetNorm_covariantDerivative_le hg hK hKU (m + j) k
    obtain ⟨D, hD0, hD⟩ := ih (k + 1)
    refine ⟨C * D, mul_nonneg hC0 hD0, fun y hy S hS => ?_⟩
    rw [show k + (j + 1) = k + 1 + j by ring] at hS ⊢
    refine (hC y hy _ (contDiffAt_iteratedCovariantDerivative hg (hKU hy) hS)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (hD y hy S hS) hC0

/-- The jets of the iterated covariant derivatives are bounded by the values of these derivatives
and the next ones. -/
private theorem exists_tensorJetNorm_iterated_le_sum (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (m k i : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m,
      (∀ I, ContDiffAt ℝ (k + i : ℕ) (S I) y) →
        tensorJetNorm k (iteratedCovariantDerivative g S i) y ≤
          C * ∑ j ∈ range (k + 1), tensorJetNorm 0 (iteratedCovariantDerivative g S (i + j)) y := by
  induction k generalizing i with
  | zero => exact ⟨1, zero_le_one, fun y _ S _ => by simp⟩
  | succ k ih =>
    obtain ⟨C, hC0, hC⟩ := exists_tensorJetNorm_succ_le hg hK hKU (m + i) k
    obtain ⟨D, hD0, hD⟩ := ih i
    obtain ⟨D', hD0', hD'⟩ := ih (i + 1)
    refine ⟨C * (D + D'), mul_nonneg hC0 (add_nonneg hD0 hD0'), fun y hy S hS => ?_⟩
    have h0 (j) : 0 ≤ tensorJetNorm 0 (iteratedCovariantDerivative g S j) y :=
      tensorJetNorm_nonneg _ _ _
    refine (hC y hy _ (contDiffAt_iteratedCovariantDerivative hg (hKU hy) hS)).trans ?_
    rw [mul_assoc, add_mul]
    refine mul_le_mul_of_nonneg_left (add_le_add ((hD y hy S fun I => (hS I).of_le (by
      exact_mod_cast (by omega : k + i ≤ k + 1 + i))).trans (mul_le_mul_of_nonneg_left ?_ hD0))
      ((hD' y hy S (by rwa [← add_assoc, add_right_comm])).trans
        (mul_le_mul_of_nonneg_left ?_ hD0'))) hC0
    · exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (Nat.le_succ _)) fun j _ _ => h0 _
    · rw [sum_range_succ' _ (k + 1)]
      refine le_add_of_le_of_nonneg (le_of_eq (sum_congr rfl fun j _ => ?_)) (h0 _)
      exact congrArg (fun l => tensorJetNorm 0 (iteratedCovariantDerivative g S l) y) (by ring)

/-- The value of a jet of order zero. -/
private theorem tensorJetNorm_zero (S : CovariantTensor n m) : tensorJetNorm 0 S y = ∑ I, |S I y| :=
  sum_congr rfl fun I _ => by simp [jetNorm]

/-- The norm of a tensor is bounded by its components, uniformly on compact sets. -/
private theorem exists_sqrt_tensorNormSq_le_zero (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m,
      √(tensorNormSq g S y) ≤ C * tensorJetNorm 0 S y := by
  choose G hG using fun p : Fin n × Fin n => hK.exists_bound_of_continuousOn
    ((contDiffOn_inverseMetric hg p.1 p.2).continuousOn.mono hKU)
  have h0 (p) : 0 ≤ |G p| := abs_nonneg _
  set B := ∑ p, |G p|
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => h0 _
  have hB (y) (hy : y ∈ K) (i j) : |inverseMetric g y i j| ≤ B :=
    (hG (i, j) y hy).trans ((le_abs_self _).trans
      (single_le_sum (f := fun p => |G p|) (fun _ _ => h0 _) (mem_univ (i, j))))
  refine ⟨√(B ^ m), Real.sqrt_nonneg _, fun y hy S => ?_⟩
  rw [tensorJetNorm_zero, ← Real.sqrt_sq (sum_nonneg fun I _ => abs_nonneg (S I y)),
    ← Real.sqrt_mul (pow_nonneg hB0 m)]
  refine Real.sqrt_le_sqrt ?_
  rw [tensorNormSq, tensorInner, sq, sum_mul_sum, mul_sum]
  refine sum_le_sum fun I _ => ?_
  rw [mul_sum]
  refine sum_le_sum fun J _ => (le_abs_self _).trans ?_
  rw [abs_mul, abs_mul, abs_prod]
  refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  exact (prod_le_prod (fun _ _ => abs_nonneg _) fun s _ => hB y hy _ _).trans_eq (by simp)

/-- The components of a tensor are bounded by its norm, uniformly on compact sets. -/
private theorem exists_tensorJetNorm_zero_le (hg : IsMetricOn g U) (hK : IsCompact K)
    (hKU : K ⊆ U) (m : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m,
      tensorJetNorm 0 S y ≤ C * √(tensorNormSq g S y) := by
  choose G hG using fun i : Fin n => hK.exists_bound_of_continuousOn (f := fun z =>
    √(g z (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)))
    (((hg.contDiffOn.continuousOn.mono hKU).clm_apply continuousOn_const).clm_apply
      continuousOn_const).sqrt
  have h0 (i) : 0 ≤ |G i| := abs_nonneg _
  set B := ∑ i, |G i|
  have hB0 : 0 ≤ B := sum_nonneg fun _ _ => h0 _
  have hB (y) (hy : y ∈ K) (i) :
      √(g y (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) ≤ B :=
    (le_abs_self _).trans ((hG i y hy).trans ((le_abs_self _).trans
      (single_le_sum (f := fun i => |G i|) (fun _ _ => h0 _) (mem_univ i))))
  refine ⟨n ^ m * B ^ m, by positivity, fun y hy S => ?_⟩
  rw [tensorJetNorm_zero]
  have h (I : Fin m → Fin n) : |S I y| ≤ B ^ m * √(tensorNormSq g S y) := by
    rw [← toForm_single S y I, mul_comm]
    refine (abs_toForm_le (hg.symm y) (hg.pos y (hKU hy)) S _).trans
      (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
    exact (prod_le_prod (fun _ _ => Real.sqrt_nonneg _) fun s _ => hB y hy _).trans_eq (by simp)
  refine (sum_le_card_nsmul _ _ _ fun I _ => h I).trans_eq ?_
  simp [mul_assoc]

/-- **The covariant derivatives of a tensor field are bounded by the derivatives of its components**
up to the same order, uniformly on compact sets. -/
theorem exists_sqrt_tensorNormSq_le (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U)
    (m j : ℕ) : ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m, (∀ I, ContDiffAt ℝ j (S I) y) →
      √(tensorNormSq g (iteratedCovariantDerivative g S j) y) ≤ C * tensorJetNorm j S y := by
  obtain ⟨C, hC0, hC⟩ := exists_sqrt_tensorNormSq_le_zero hg hK hKU (m + j)
  obtain ⟨D, hD0, hD⟩ := exists_tensorJetNorm_iterated_le hg hK hKU m j 0
  refine ⟨C * D, mul_nonneg hC0 hD0, fun y hy S hS => (hC y hy _).trans ?_⟩
  rw [zero_add] at hD
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (hD y hy S hS) hC0

/-- **The derivatives of the components of a tensor field are bounded by its covariant derivatives**
up to the same order, uniformly on compact sets. -/
theorem exists_tensorJetNorm_le (hg : IsMetricOn g U) (hK : IsCompact K) (hKU : K ⊆ U) (m k : ℕ) :
    ∃ C, 0 ≤ C ∧ ∀ y ∈ K, ∀ S : CovariantTensor n m, (∀ I, ContDiffAt ℝ k (S I) y) →
      tensorJetNorm k S y ≤
        C * ∑ j ∈ range (k + 1), √(tensorNormSq g (iteratedCovariantDerivative g S j) y) := by
  obtain ⟨C, hC0, hC⟩ := exists_tensorJetNorm_iterated_le_sum hg hK hKU m k 0
  choose D hD0 hD using fun j => exists_tensorJetNorm_zero_le hg hK hKU (m + j)
  refine ⟨C * ∑ j ∈ range (k + 1), D j, mul_nonneg hC0 (sum_nonneg fun j _ => hD0 j),
    fun y hy S hS => (hC y hy S hS).trans ?_⟩
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC0
  rw [mul_sum]
  refine sum_le_sum fun j hj => ?_
  rw [zero_add]
  exact (hD j y hy _).trans (mul_le_mul_of_nonneg_right
    (single_le_sum (fun i _ => hD0 i) hj) (Real.sqrt_nonneg _))

/-- The components of a field of bilinear forms are bounded by the field. -/
theorem tensorJetNorm_le_jetNorm {f : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : ContDiffAt ℝ k f y) :
    tensorJetNorm k (fun (I : Fin 2 → Fin n) z =>
      f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) y ≤
        n ^ 2 * jetNorm k f y := by
  refine (sum_le_card_nsmul _ _ (jetNorm k f y) fun I _ => sum_le_sum fun i hi => ?_).trans_eq
    (by simp)
  have hi : (i : WithTop ℕ∞) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi)
  have h1 := norm_iteratedFDeriv_clm_apply_const (c := EuclideanSpace.single (I 0) (1 : ℝ)) hf hi
  have h2 := norm_iteratedFDeriv_clm_apply_const (c := EuclideanSpace.single (I 1) (1 : ℝ))
    (hf.clm_apply (contDiffAt_const (c := EuclideanSpace.single (I 0) (1 : ℝ)))) hi
  simp only [PiLp.norm_single, norm_one, one_mul] at h1 h2
  exact h2.trans h1

/-- A field of bilinear forms is bounded by its components. -/
theorem jetNorm_le_tensorJetNorm_components {f : EuclideanSpace ℝ (Fin n) →
      EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ} (hf : ContDiffAt ℝ k f y) :
    jetNorm k f y ≤ tensorJetNorm k (fun (I : Fin 2 → Fin n) z =>
      f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) y := by
  let p (a : Fin n) : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj a
  have hp (a) : ‖p a‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
    simpa [p] using PiLp.norm_apply_le v a
  let L (I : Fin 2 → Fin n) :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ :=
    ContinuousLinearMap.toSpanSingleton ℝ ((p (I 0)).smulRight (p (I 1)))
  have hL (I) : ‖L I‖ ≤ 1 := by
    rw [ContinuousLinearMap.norm_toSpanSingleton, ContinuousLinearMap.norm_smulRight_apply]
    exact mul_le_one₀ (hp _) (norm_nonneg _) (hp _)
  have hd (I : Fin 2 → Fin n) : ContDiffAt ℝ k (fun z =>
      f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) y :=
    (hf.clm_apply contDiffAt_const).clm_apply contDiffAt_const
  have hv (v : EuclideanSpace ℝ (Fin n)) : ∑ a, v a • EuclideanSpace.single a (1 : ℝ) = v := by
    simpa using (EuclideanSpace.basisFun (Fin n) ℝ).sum_repr v
  have e : f = fun z => ∑ I : Fin 2 → Fin n,
      L I (f z (EuclideanSpace.single (I 0) 1) (EuclideanSpace.single (I 1) 1)) := by
    funext z
    ext v w
    conv_lhs => rw [← hv v, ← hv w]
    rw [← (finTwoArrowEquiv (Fin n)).symm.sum_comp, Fintype.sum_prod_type]
    simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, smul_eq_mul]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun b _ => ?_
    simp [L, p]
    ring
  refine (congrArg (jetNorm k · y) e).trans_le ((jetNorm_sum_le univ fun I _ =>
    (L I).contDiff.contDiffAt.comp y (hd I)).trans
      (sum_le_sum fun I _ => sum_le_sum fun i hi => ?_))
  have h1 := (L I).norm_iteratedFDeriv_comp_left (hd I) (n := i)
    (by exact_mod_cast Nat.lt_succ_iff.1 (mem_range.1 hi))
  exact h1.trans ((mul_le_mul_of_nonneg_right (hL I) (norm_nonneg _)).trans_eq (one_mul _))

end Published3.Riemannian
