/-
Limits of Hodge–Riemann forms on the graded space of a weight filtration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Lefschetz.GradedClass
import Mathlib.Topology.Algebra.GroupWithZero
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Limits at a boundary class

Evaluating a Laurent polynomial at `T = 1 / t` replaces the scaling of a splitting: for
`M = c T ^ 2 + l` it gives `t⁻² (c + t² l)`, and the degree of an evaluated product of classes
tends to the form of the graded space as `t → 0`.

* `HodgeRiemann.evalInv`: the evaluation.
* `HodgeRiemann.IsWeightDatum.exists_solution`: an equation that is nondegenerate on the graded
  space has solutions for small `t` that depend continuously on `t`.
* `HodgeRiemann.IsWeightDatum.semidefinite_of_limit`: the form of the graded space is semidefinite
  on primitive classes when the classes near `0` satisfy mixed Hodge–Riemann.
-/

namespace HodgeRiemann

open AddMonoidAlgebra (single)
open Filter Topology
open scoped Matrix

variable {A : Type*} [CommRing A] [Algebra ℝ A]

/-- Evaluation of a Laurent polynomial at `T = t⁻¹`. -/
noncomputable def evalInv (t : ℝ) : AddMonoidAlgebra A ℤ →ₗ[ℝ] A where
  toFun v := v.coeff.sum fun y a => t ^ (-y) • a
  map_add' v w := by
    rw [AddMonoidAlgebra.coeff_add]
    exact Finsupp.sum_add_index' (by simp) (fun _ => smul_add _)
  map_smul' r v := by
    rw [AddMonoidAlgebra.coeff_smul, RingHom.id_apply, Finsupp.sum_smul_index' (by simp),
      Finsupp.smul_sum]
    exact Finsupp.sum_congr fun y _ => smul_comm _ _ _

@[simp]
theorem evalInv_single (t : ℝ) (y : ℤ) (a : A) : evalInv t (single y a) = t ^ (-y) • a := by
  simp [evalInv]

theorem evalInv_mul {t : ℝ} (ht : t ≠ 0) (v w : AddMonoidAlgebra A ℤ) :
    evalInv t (v * w) = evalInv t v * evalInv t w := by
  induction v using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add v v' hv hv' => rw [add_mul, map_add, hv, hv', map_add, add_mul]
  | single y a =>
    induction w using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add w w' hw hw' => rw [mul_add, map_add, hw, hw', map_add, mul_add]
    | single z b =>
      simp only [AddMonoidAlgebra.single_mul_single, evalInv_single, smul_mul_smul_comm]
      rw [neg_add, zpow_add₀ ht]

theorem evalInv_pow {t : ℝ} (ht : t ≠ 0) (v : AddMonoidAlgebra A ℤ) :
    ∀ q, evalInv t (v ^ q) = evalInv t v ^ q
  | 0 => by simp [AddMonoidAlgebra.one_def]
  | q + 1 => by rw [pow_succ, pow_succ, evalInv_mul ht, evalInv_pow ht v q]

variable {L : LefschetzAlgebra A} {C c x : A} {K : Set A} {e k n q : ℕ}
  {M P Q u v : AddMonoidAlgebra A ℤ}

theorem evalInv_mem (hu : u ∈ gradedClasses L C c n) (t : ℝ) : evalInv t u ∈ L.gr n :=
  Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ (hu y).1

/-- Degrees of evaluations tend to the form of the graded space. -/
theorem continuousAt_deg_evalInv (hP : ∀ i, 0 < i → L.deg (C * P.coeff i) = 0) :
    ContinuousAt (fun t => L.deg (C * evalInv t P)) 0 ∧
      L.deg (C * evalInv 0 P) = gradedDeg L C P := by
  have heq : ∀ t : ℝ, L.deg (C * evalInv t P) =
      ∑ y ∈ P.coeff.support, t ^ (-y) * L.deg (C * P.coeff y) := fun t => by
    simp [evalInv, Finsupp.sum, Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · rw [show (fun t => L.deg (C * evalInv t P)) = _ from funext heq]
    refine tendsto_finsetSum _ fun y _ => ?_
    rcases lt_or_ge 0 y with hy | hy
    · simp only [hP y hy, mul_zero]
      exact tendsto_const_nhds
    · exact (continuousAt_zpow₀ _ _ (Or.inr (by omega))).mul continuousAt_const
  · rw [heq, gradedDeg_apply, Finset.sum_eq_single 0]
    · simp
    · intro y _ hy
      rcases lt_or_gt_of_ne hy with h | h
      · rw [zero_zpow _ (by omega), zero_mul]
      · rw [hP y h, mul_zero]
    · intro h
      simp [Finsupp.notMem_support_iff.1 h]

/-- The form of the graded space is continuous on products of classes. -/
theorem continuousAt_deg_evalInv_mul (hu : u ∈ gradedClasses L C c n)
    (hv : v ∈ gradedClasses L C c k) :
    ContinuousAt (fun t => L.deg (C * evalInv t (u * v))) 0 :=
  (continuousAt_deg_evalInv fun _ hi => deg_coeff_mul_eq_zero hu hv hi).1

theorem deg_evalInv_zero (hu : u ∈ gradedClasses L C c n) (hv : v ∈ gradedClasses L C c k) :
    L.deg (C * evalInv 0 (u * v)) = gradedDeg L C (u * v) :=
  (continuousAt_deg_evalInv fun _ hi => deg_coeff_mul_eq_zero hu hv hi).2

theorem mul_sum_smul {ι : Type*} [Fintype ι] (Q : AddMonoidAlgebra A ℤ) (r : ι → ℝ)
    (b : ι → AddMonoidAlgebra A ℤ) : Q * ∑ j, r j • b j = ∑ j, r j • (Q * b j) := by
  simp [Finset.mul_sum]

namespace IsGradedBasis

variable {ι : Type*} [Fintype ι] {b : ι → AddMonoidAlgebra A ℤ}

theorem sum_mem (hb : IsGradedBasis L C c n b) (r : ι → ℝ) :
    ∑ j, r j • b j ∈ gradedClasses L C c n :=
  Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (hb.mem j)

/-- Evaluations of a basis of monomials span everything modulo the annihilator of `C`. -/
theorem exists_evalInv_eq (hd : IsWeightDatum L C c e) (hb : IsGradedBasis L C c n b)
    (hmono : ∀ j, ∃ y z, b j = single y z) {t : ℝ} (ht : t ≠ 0) (hx : x ∈ L.gr n) :
    ∃ w ∈ Submodule.span ℝ (Set.range b), C * x = C * evalInv t w := by
  set p := Submodule.span ℝ (Set.range b) with hp
  have hproj : ∀ w ∈ p, ∀ y : ℤ, single y (w.coeff y) ∈ p := by
    intro w hw y
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨j, rfl⟩ := hw
      obtain ⟨z, a, hj⟩ := hmono j
      by_cases h : z = y
      · subst h
        have : b j ∈ p := Submodule.subset_span (Set.mem_range_self j)
        rw [hj] at this ⊢
        simpa using this
      · rw [hj]
        simp [Finsupp.single_eq_of_ne' h]
    | zero => simp
    | add w w' _ _ hw hw' =>
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.single_add]
      exact add_mem hw hw'
    | smul r w _ hw =>
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, ← AddMonoidAlgebra.smul_single]
      exact p.smul_mem r hw
  suffices h : ∀ d : ℕ, ∀ y : ℤ, (e : ℤ) + 1 ≤ y + d → ∀ z ∈ weightPiece L C c y n,
      ∃ w ∈ p, C * z = C * evalInv t w from
    h (2 * e + 1) (-e) (by push_cast; omega) x (hd.mem_of_le hx le_rfl)
  intro d
  induction d with
  | zero =>
    intro y hy z hz
    exact ⟨0, zero_mem _, by rw [hd.mul_eq_zero hz (by omega), map_zero, mul_zero]⟩
  | succ d ih =>
    intro y hy z hz
    obtain ⟨w, hw, w', hw', hsum⟩ :=
      Submodule.mem_sup.1 (hb.le_span (single_mem_gradedClasses hz))
    have hco : w.coeff y + w'.coeff y = z := by
      have := congrArg (fun v => v.coeff y) hsum
      simpa using this
    obtain ⟨w₁, hw₁, hC⟩ := ih (y + 1) (by push_cast at hy; omega) (z - w.coeff y)
      (by rw [← hco, add_sub_cancel_left]; exact hw' y)
    refine ⟨w₁ + t ^ y • single y (w.coeff y), add_mem hw₁ (p.smul_mem _ (hproj w hw y)), ?_⟩
    rw [map_add, map_smul, evalInv_single, smul_smul, ← zpow_add₀ ht, add_neg_cancel, zpow_zero,
      one_smul, mul_add, ← hC, ← mul_add, sub_add_cancel]

end IsGradedBasis

namespace IsWeightDatum

variable (hd : IsWeightDatum L C c e) {ι : Type*} [Fintype ι] {b : ι → AddMonoidAlgebra A ℤ}

include hd

/-- An equation that is nondegenerate on the graded space has continuous solutions near `0`. -/
theorem exists_solution (hnq : 2 * n + q = e) (hQ : IsGradedMultiplier L C c q Q)
    (hinj : ∀ v ∈ gradedClasses L C c n,
      Q * v ∈ negligibleClasses L C c (q + n) → v ∈ negligibleClasses L C c n)
    (hb : IsGradedBasis L C c n b) (hmono : ∀ j, ∃ y z, b j = single y z)
    (hP : P ∈ gradedClasses L C c (q + n)) :
    ∃ s : ι → ℝ → ℝ, (∀ j, ContinuousAt (s j) 0) ∧
      (∀ᶠ t in 𝓝[≠] 0, C * evalInv t (Q * (∑ j, s j t • b j) - P) = 0) ∧
      (P ∈ negligibleClasses L C c (q + n) → ∀ j, s j 0 = 0) ∧
      Q * (∑ j, s j 0 • b j) - P ∈ negligibleClasses L C c (q + n) := by
  classical
  let G : ℝ → Matrix ι ι ℝ := fun t i j => L.deg (C * evalInv t (Q * b j * b i))
  let ψ : ℝ → ι → ℝ := fun t i => L.deg (C * evalInv t (P * b i))
  have hG : ∀ t (r : ι → ℝ) i,
      (G t *ᵥ r) i = L.deg (C * evalInv t (Q * (∑ j, r j • b j) * b i)) := fun t r i => by
    simp [G, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_comm]
  have hQb : ∀ j, Q * b j ∈ gradedClasses L C c (q + n) := fun j => hQ.mul_mem (hb.mem j)
  have hkey : ∀ u ∈ gradedClasses L C c (q + n),
      (∀ i, gradedDeg L C (u * b i) = 0) → u ∈ negligibleClasses L C c (q + n) := by
    intro u hu h
    refine hd.mem_negligible (k := n) (by omega) hu fun w hw => ?_
    obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Submodule.mem_sup.1 (hb.le_span hw)
    rw [mul_add, map_add, mul_comm u w₂, gradedDeg_mul_eq_zero hw₂ hu, add_zero]
    clear hw
    induction hw₁ using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact h i
    | zero => simp
    | add a a' _ _ ha ha' => rw [mul_add, map_add, ha, ha', add_zero]
    | smul r a _ ha => rw [mul_smul_comm, map_smul, ha, smul_zero]
  have hdet : (G 0).det ≠ 0 := by
    intro h
    obtain ⟨r, hr, hr0⟩ := Matrix.exists_mulVec_eq_zero_iff.2 h
    refine hr (hb.indep r (hinj _ (hb.sum_mem r) (hkey _ (hQ.mul_mem (hb.sum_mem r)) fun i => ?_)))
    rw [← deg_evalInv_zero (hQ.mul_mem (hb.sum_mem r)) (hb.mem i), ← hG 0 r i, hr0]
    rfl
  have hGcont : ContinuousAt G 0 :=
    continuousAt_pi.2 fun i => continuousAt_pi.2 fun j =>
      continuousAt_deg_evalInv_mul (hQb j) (hb.mem i)
  have hinv : ContinuousAt (fun t => (G t)⁻¹) 0 := by
    refine (continuousAt_matrix_inv (G 0) ?_).comp hGcont
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hdet
  refine ⟨fun j t => ((G t)⁻¹ *ᵥ ψ t) j, fun j => ?_, ?_, fun hPI j => ?_, ?_⟩
  · simp only [Matrix.mulVec, dotProduct]
    exact tendsto_finsetSum _ fun i _ =>
      ((continuousAt_pi.1 (continuousAt_pi.1 hinv j) i).mul
        (continuousAt_deg_evalInv_mul hP (hb.mem i)))
  · have hev : ∀ᶠ t in 𝓝 (0 : ℝ), (G t).det ≠ 0 :=
      ((continuous_id.matrix_det).continuousAt.comp hGcont).eventually_ne hdet
    filter_upwards [hev.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t hdet_t ht
    set u := Q * (∑ j, ((G t)⁻¹ *ᵥ ψ t) j • b j) - P
    have hu : u ∈ gradedClasses L C c (q + n) := sub_mem (hQ.mul_mem (hb.sum_mem _)) hP
    have hzero : ∀ i, L.deg (C * evalInv t (u * b i)) = 0 := fun i => by
      simp only [u, sub_mul, map_sub, mul_sub]
      rw [← hG, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet_t),
        Matrix.one_mulVec, sub_self]
    refine L.eq_zero_of_deg_mul_eq_zero (m := n) (L.mul_mem hd.base_mem (evalInv_mem hu t))
      (by have := hd.le_dim; omega) fun y hy => ?_
    obtain ⟨w, hw, hCw⟩ := hb.exists_evalInv_eq hd hmono ht hy
    rw [show C * evalInv t u * y = evalInv t u * (C * y) by ring, hCw,
      show evalInv t u * (C * evalInv t w) = C * (evalInv t u * evalInv t w) by ring,
      ← evalInv_mul ht]
    clear hCw
    induction hw using Submodule.span_induction with
    | mem w hw => obtain ⟨i, rfl⟩ := hw; exact hzero i
    | zero => simp
    | add a a' _ _ ha ha' => rw [mul_add, map_add, mul_add, map_add, ha, ha', add_zero]
    | smul r a _ ha => rw [mul_smul_comm, map_smul, mul_smul_comm, map_smul, ha, smul_zero]
  · have h0 : ψ 0 = 0 := funext fun i => by
      show L.deg (C * evalInv 0 (P * b i)) = 0
      rw [deg_evalInv_zero hP (hb.mem i)]
      exact gradedDeg_mul_eq_zero hPI (hb.mem i)
    simp [h0]
  · refine hkey _ (sub_mem (hQ.mul_mem (hb.sum_mem _)) hP) fun i => ?_
    rw [sub_mul, map_sub, ← deg_evalInv_zero (hQ.mul_mem (hb.sum_mem _)) (hb.mem i), ← hG,
      Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), Matrix.one_mulVec,
      ← deg_evalInv_zero hP (hb.mem i)]
    exact sub_self _

/-- An equation that is nondegenerate on the graded space can be solved there. -/
theorem exists_mul_sub_mem (hnq : 2 * n + q = e) (hQ : IsGradedMultiplier L C c q Q)
    (hinj : ∀ v ∈ gradedClasses L C c n,
      Q * v ∈ negligibleClasses L C c (q + n) → v ∈ negligibleClasses L C c n)
    (hP : P ∈ gradedClasses L C c (q + n)) :
    ∃ u ∈ gradedClasses L C c n, Q * u - P ∈ negligibleClasses L C c (q + n) := by
  obtain ⟨ι, _, b, hb, hmono⟩ := hd.exists_gradedBasis n
  obtain ⟨s, -, -, -, hs⟩ := hd.exists_solution hnq hQ hinj hb hmono hP
  exact ⟨_, hb.sum_mem _, hs⟩

/-- The form of the graded space is semidefinite on primitive classes, as a limit. -/
theorem semidefinite_of_limit (h : IsMixedHR L K C e) (hM : IsGradedMultiplier L C c 1 M)
    (hK : ∀ᶠ t in 𝓝[>] 0, t ^ 2 • evalInv t M ∈ K) (hnq : 2 * n + q = e)
    (hinj : ∀ k, k + 1 = n → ∀ v ∈ gradedClasses L C c k,
      M ^ (q + 2) * v ∈ negligibleClasses L C c (q + 2 + k) → v ∈ negligibleClasses L C c k)
    (hv : v ∈ gradedClasses L C c n)
    (hprim : M ^ (q + 1) * v ∈ negligibleClasses L C c (q + 1 + n)) :
    0 ≤ (-1) ^ n * gradedDeg L C (M ^ q * v * v) := by
  -- it suffices to find corrections `u t` of `v` that are primitive for small `t`
  suffices H : ∃ u : ℝ → AddMonoidAlgebra A ℤ, (∀ t, u t ∈ gradedClasses L C c n) ∧
      (∀ᶠ t in 𝓝[>] 0, C * evalInv t (M ^ (q + 1) * u t) = 0) ∧
      Tendsto (fun t => L.deg (C * evalInv t (M ^ q * u t * u t))) (𝓝[>] 0)
        (𝓝 (gradedDeg L C (M ^ q * v * v))) by
    obtain ⟨u, hu, hprim', hlim⟩ := H
    refine ge_of_tendsto (hlim.const_mul ((-1) ^ n)) ?_
    filter_upwards [hK, hprim', self_mem_nhdsWithin] with t hlK hCu ht
    have ht0 : t ≠ 0 := ne_of_gt ht
    set l := t ^ 2 • evalInv t M
    have hl : ∀ p : ℕ, l ^ p = (t ^ 2) ^ p • evalInv t (M ^ p) := fun p => by
      rw [evalInv_pow ht0, smul_pow]
    have h' := ((h n q hnq (fun _ => l) (fun _ => hlK) _ (evalInv_mem (hu t) t)).2 l hlK ?_).1
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hl] at h'
      rw [evalInv_mul ht0, evalInv_mul ht0]
      simp only [mul_smul_comm, smul_mul_assoc, map_smul, smul_eq_mul] at h'
      rw [mul_left_comm] at h'
      have := nonneg_of_mul_nonneg_right h' (by positivity)
      simpa [mul_assoc] using this
    · rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        show C * l ^ q * l * evalInv t (u t) = C * (l ^ (q + 1) * evalInv t (u t)) by ring, hl,
        smul_mul_assoc, ← evalInv_mul ht0, mul_smul_comm, hCu, smul_zero]
  have hMq := hM.pow
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨fun _ => v, fun _ => hv, Eventually.of_forall fun t => ?_, ?_⟩
    · exact L.eq_zero_of_dim_lt (L.mul_mem hd.base_mem (evalInv_mem ((hMq _).mul_mem hv) t))
        (by have := hd.le_dim; omega)
    · rw [← deg_evalInv_zero ((hMq q).mul_mem hv) hv]
      exact (continuousAt_deg_evalInv_mul ((hMq q).mul_mem hv) hv).tendsto.mono_left
        nhdsWithin_le_nhds
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ι, _, b, hb, hmono⟩ := hd.exists_gradedBasis k
  obtain ⟨s, hs, heq, hs0, -⟩ := hd.exists_solution (q := q + 2) (by omega) (hMq _) (hinj k rfl)
    hb hmono (P := M ^ (q + 1) * v)
    (by simpa [show q + 1 + (k + 1) = q + 2 + k by omega] using (hMq (q + 1)).mul_mem hv)
  have hs0' := hs0 (by simpa [show q + 1 + (k + 1) = q + 2 + k by omega] using hprim)
  have hζ : ∀ t, M * ∑ j, s j t • b j ∈ gradedClasses L C c (k + 1) := fun t => by
    simpa [Nat.add_comm k] using hM.mul_mem (hb.sum_mem fun j => s j t)
  refine ⟨fun t => v - M * ∑ j, s j t • b j, fun t => sub_mem hv (hζ t), ?_, ?_⟩
  · filter_upwards [heq.filter_mono (nhdsWithin_mono _ fun t ht => ne_of_gt ht)] with t ht
    rw [← neg_eq_zero, ← mul_neg, ← map_neg]
    convert ht using 3
    ring
  · have hexp : ∀ t, M ^ q * (v - M * ∑ j, s j t • b j) * (v - M * ∑ j, s j t • b j) =
        M ^ q * v * v - ∑ j, (2 * s j t) • (M ^ (q + 1) * v * b j) +
          ∑ j, ∑ i, (s j t * s i t) • (M ^ (q + 2) * b j * b i) := fun t => by
      rw [show ∀ ζ : AddMonoidAlgebra A ℤ, M ^ q * (v - M * ζ) * (v - M * ζ) = M ^ q * v * v -
        (M ^ (q + 1) * v * ζ + M ^ (q + 1) * v * ζ) + M ^ (q + 2) * ζ * ζ from fun ζ => by ring]
      simp only [mul_sum_smul, Finset.sum_mul, smul_mul_assoc, Finset.smul_sum, smul_smul,
        two_mul, add_smul, Finset.sum_add_distrib]
    refine tendsto_nhdsWithin_of_tendsto_nhds ?_
    have hvk : M ^ (q + 1) * v ∈ gradedClasses L C c (q + 1 + (k + 1)) := (hMq _).mul_mem hv
    have hlim : ContinuousAt (fun t => L.deg (C * evalInv t (M ^ q * v * v)) -
        ∑ j, 2 * s j t * L.deg (C * evalInv t (M ^ (q + 1) * v * b j)) +
        ∑ j, ∑ i, s j t * s i t * L.deg (C * evalInv t (M ^ (q + 2) * b j * b i))) 0 :=
      ((continuousAt_deg_evalInv_mul ((hMq q).mul_mem hv) hv).sub
        (tendsto_finsetSum _ fun j _ => ((continuousAt_const.mul (hs j)).mul
          (continuousAt_deg_evalInv_mul hvk (hb.mem j))))).add
        (tendsto_finsetSum _ fun j _ => tendsto_finsetSum _ fun i _ => (((hs j).mul (hs i)).mul
          (continuousAt_deg_evalInv_mul ((hMq _).mul_mem (hb.mem j)) (hb.mem i))))
    refine Tendsto.congr (fun t => ?_) (show Tendsto _ _ (𝓝 (gradedDeg L C (M ^ q * v * v))) by
      simpa [hs0', deg_evalInv_zero ((hMq q).mul_mem hv) hv] using hlim.tendsto)
    rw [hexp]
    simp [mul_add, mul_sub, Finset.mul_sum]

end IsWeightDatum

end HodgeRiemann
