/-
Truncated series of solutions of the Seiberg-Witten equations.
-/
import Canon.Lemmas.SeibergWitten.LargeField.VacuumSeries

/-!
# Truncated series

The terms up to the order `n` of the series of `LargeField.VacuumSeries` solve the Seiberg-Witten
equations with the perturbation `r v - b` up to terms of size `r⁻¹ ^ n`.

## Main definitions

* `SeibergWitten.LargeField.truncatedSeries`: the pair of a connection and a spinor.

## Main results

* `SeibergWitten.LargeField.norm_bilin_sub_sum_antidiagonal_le`: products of truncated series.
* `SeibergWitten.LargeField.abs_gradient_truncatedSeries_le`: the curvature equation.
* `SeibergWitten.LargeField.norm_gradient_truncatedSeries_le`: the Dirac equation.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix Topology
open Set Filter Manifold MonopoleFloer Manifold.FrameHodge FurtherProofs.MonopoleKnot
open Finset (antidiagonal)

noncomputable section

namespace SeibergWitten.LargeField

section Product

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

open Finset in
/-- The product of two truncated series. -/
theorem norm_bilin_sub_sum_antidiagonal_le (B : E →ₗ[ℝ] F →ₗ[ℝ] G) {K : ℝ} (hK : 0 ≤ K)
    (hB : ∀ x y, ‖B x y‖ ≤ K * (‖x‖ * ‖y‖)) (x : ℕ → E) (y : ℕ → F) (n : ℕ) {τ : ℝ} (h0 : 0 ≤ τ)
    (h1 : τ ≤ 1) :
    ‖B (∑ k ∈ range (n + 1), τ ^ k • x k) (∑ k ∈ range (n + 1), τ ^ k • y k) -
        ∑ m ∈ range (n + 1), τ ^ m • ∑ p ∈ antidiagonal m, B (x p.1) (y p.2)‖ ≤
      τ ^ (n + 1) * (K * ((∑ k ∈ range (n + 1), ‖x k‖) * ∑ k ∈ range (n + 1), ‖y k‖)) := by
  set S := range (n + 1) ×ˢ range (n + 1)
  have h2 : B (∑ k ∈ range (n + 1), τ ^ k • x k) (∑ k ∈ range (n + 1), τ ^ k • y k) =
      ∑ p ∈ S, τ ^ (p.1 + p.2) • B (x p.1) (y p.2) := by
    rw [sum_product_right, map_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, pow_add, mul_comm]
  have h3 : ∑ m ∈ range (n + 1), τ ^ m • ∑ p ∈ antidiagonal m, B (x p.1) (y p.2) =
      ∑ p ∈ S with p.1 + p.2 ≤ n, τ ^ (p.1 + p.2) • B (x p.1) (y p.2) := by
    rw [← sum_fiberwise_of_maps_to (s := S.filter fun p => p.1 + p.2 ≤ n) (t := range (n + 1))
      (g := fun p => p.1 + p.2) fun p hp => ?_]
    · refine sum_congr rfl fun m hm => ?_
      rw [smul_sum]
      refine sum_congr ?_ fun p hp => ?_
      · ext p
        simp only [S, mem_antidiagonal, mem_filter, mem_product, Finset.mem_range] at hm ⊢
        omega
      · rw [(mem_filter.1 hp).2]
    · simp only [mem_filter, Finset.mem_range] at hp ⊢
      omega
  rw [h2, h3, ← sum_filter_add_sum_filter_not S fun p => p.1 + p.2 ≤ n, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans ?_
  have h4 : ∀ p ∈ S.filter fun p => ¬ p.1 + p.2 ≤ n, ‖τ ^ (p.1 + p.2) • B (x p.1) (y p.2)‖ ≤
      τ ^ (n + 1) * (K * (‖x p.1‖ * ‖y p.2‖)) := by
    intro p hp
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h0 _)]
    refine mul_le_mul (pow_le_pow_of_le_one h0 h1 ?_) (hB _ _) (norm_nonneg _)
      (pow_nonneg h0 _)
    have := (mem_filter.1 hp).2
    omega
  refine (sum_le_sum h4).trans ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by
    positivity).trans_eq ?_)
  rw [← mul_sum, ← mul_sum, sum_product, sum_mul_sum]


end Product

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {y : Y}

/-- The Dirac operator for another connection. -/
theorem dirac_add_form (a c : Fin 3 → ℝ) (ψ : ℍ[ℝ]) (dψ : Fin 3 → ℍ[ℝ]) :
    dirac he u y (a + c) ψ dψ =
      dirac he u y a ψ dψ - (1 / 2 : ℝ) • (imQ c * ψ * imQ (direction he u y)) := by
  simp only [dirac, spinorDeriv, clifford, Fin.sum_univ_three, Pi.add_apply]
  generalize spinCoeff he 0 y = s0
  generalize spinCoeff he 1 y = s1
  generalize spinCoeff he 2 y = s2
  generalize frameDeriv e 0 (fun y => imQ (direction he u y)) y = d0
  generalize frameDeriv e 1 (fun y => imQ (direction he u y)) y = d1
  generalize frameDeriv e 2 (fun y => imQ (direction he u y)) y = d2
  have h : imQ c = c 0 • imQ (Pi.single 0 1) + c 1 • imQ (Pi.single 1 1) +
      c 2 • imQ (Pi.single 2 1) := by
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  rw [h]
  simp only [add_mul, mul_add, mul_sub, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add,
    smul_smul, add_div, add_smul]
  module

/-- The Dirac operator on sums. -/
theorem dirac_sum_smul {ι : Type*} (A : Finset ι) (t : ι → ℝ) (a : Fin 3 → ℝ) (ψ : ι → ℍ[ℝ])
    (dψ : ι → Fin 3 → ℍ[ℝ]) :
    dirac he u y a (∑ k ∈ A, t k • ψ k) (fun i => ∑ k ∈ A, t k • dψ k i) =
      ∑ k ∈ A, t k • dirac he u y a (ψ k) (dψ k) := by
  let L : ℍ[ℝ] × (Fin 3 → ℍ[ℝ]) →ₗ[ℝ] ℍ[ℝ] :=
    { toFun := fun p => dirac he u y a p.1 p.2
      map_add' := fun p q => by
        simp only [dirac, spinorDeriv, clifford, Fin.sum_univ_three, Prod.fst_add, Prod.snd_add,
          Pi.add_apply, mul_add, add_mul, smul_add, mul_sub]
        abel
      map_smul' := fun c p => by
        simp only [dirac, spinorDeriv, clifford, Fin.sum_univ_three, Prod.smul_fst, Prod.smul_snd,
          Pi.smul_apply, mul_add, mul_smul_comm, smul_mul_assoc, smul_add, mul_sub, smul_sub,
          smul_comm c, RingHom.id_apply] }
  have h := map_sum L (fun k => t k • (ψ k, dψ k)) A
  simp only [map_smul] at h
  refine Eq.trans ?_ h
  have h1 : ∑ k ∈ A, t k • (ψ k, dψ k) =
      (∑ k ∈ A, t k • ψ k, fun i => ∑ k ∈ A, t k • dψ k i) := by
    refine Prod.ext (by simp [Prod.fst_sum]) (funext fun i => by simp [Prod.snd_sum])
  rw [h1]
  rfl

/-- The curl of a sum. -/
theorem frameCurl_fun_sum_smul {ι : Type*} (A : Finset ι) (t : ι → ℝ) {a : ι → Y → Fin 3 → ℝ}
    (ha : ∀ k ∈ A, MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (a k) y) (i : Fin 3) :
    frameCurl he (fun l x => (∑ k ∈ A, t k • a k x) l) i y =
      ∑ k ∈ A, t k * frameCurl he (fun l x => a k x l) i y := by
  have h (l : Fin 3) (k : ι) (hk : k ∈ A) : MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun x => a k x l) y :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ)
      l).differentiableAt.comp_mdifferentiableAt (ha k hk)
  have h1 (k : ι) (hk : k ∈ A) (j l : Fin 3) :
      frameDeriv e j (fun x => t k * a k x l) y = t k * frameDeriv e j (fun x => a k x l) y :=
    frameDeriv_const_smul j (t k) (h l k hk)
  have h2 : (fun (l : Fin 3) x => (∑ k ∈ A, t k • a k x) l) =
      fun l x => ∑ k ∈ A, t k * a k x l := by
    funext l x
    simp
  rw [h2]
  refine (frameCurl_finsetSum he (μ := fun k l x => t k * a k x l) A
    (fun k hk l => (h l k hk).const_smul (t k)) i).trans (Finset.sum_congr rfl fun k hk => ?_)
  simp only [frameCurl, h1 k hk, Fin.sum_univ_three]
  ring

section Series

variable (a : ℕ → Y → Fin 3 → ℝ) (φ : ℕ → Y → ℍ[ℝ]) (n : ℕ) (r : ℝ)

open Finset in
/-- The pair given by the terms of a series up to the order `n`, for the perturbation `r`. -/
def truncatedSeries : MonopoleFloer.Field Y :=
  (fun y => ∑ k ∈ range (n + 1), r⁻¹ ^ k • a k y,
    fun y => √r • ∑ k ∈ range (n + 1), r⁻¹ ^ k • φ k y)

/-- The vector of two spinors as a bilinear map. -/
def vectorMap (n : Fin 3 → ℝ) (k : Fin 3) : ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun φ ψ => ⟪imQ (Pi.single k 1) * φ, ψ * imQ n⟫)
    (fun _ _ _ => by rw [mul_add, inner_add_left]) (fun _ _ _ => by
      rw [mul_smul_comm, real_inner_smul_left, smul_eq_mul]) (fun _ _ _ => by
      rw [add_mul, inner_add_right]) fun _ _ _ => by
      rw [smul_mul_assoc, real_inner_smul_right, smul_eq_mul]

variable {a φ n r}

/-- The vector of two spinors is bounded by their product. -/
theorem norm_vectorMap_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (k : Fin 3) (φ ψ : ℍ[ℝ]) :
    ‖vectorMap n k φ ψ‖ ≤ 1 * (‖φ‖ * ‖ψ‖) := by
  refine (norm_inner_le_norm (𝕜 := ℝ) (imQ (Pi.single k 1) * φ) (ψ * imQ n)).trans_eq ?_
  have h : ‖imQ (Pi.single k 1)‖ = 1 := norm_imQ (by simp)
  rw [norm_mul, norm_mul, norm_imQ hn, h]
  ring

open Finset in
/-- **The curvature equation** for a truncated series. -/
theorem abs_gradient_truncatedSeries_le (hn : direction he u y ⬝ᵥ direction he u y = 1)
    (ha : ∀ k ≤ n, MDifferentiableAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) (a k) y)
    (h0 : ∀ k, ⟪imQ (Pi.single k 1) * φ 0 y, φ 0 y * imQ (direction he u y)⟫ = v y k)
    (h1 : ∀ m, ∀ k, (if m = 0 then starCurvature he u (a 0) y k - b y k
        else frameCurl he (fun l x => a m x l) k y) = ∑ p ∈ antidiagonal (m + 1),
        ⟪imQ (Pi.single k 1) * φ p.1 y, φ p.2 y * imQ (direction he u y)⟫)
    (hr : 1 ≤ r) (k : Fin 3) :
    |(gradient he u (perturbation v b r) (truncatedSeries a φ n r)).1 y k| ≤
      r⁻¹ ^ n * (2 * (∑ k ∈ range (n + 2), ‖φ k y‖) ^ 2) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  set τ := r⁻¹ with hτ
  have hτ0 : 0 ≤ τ := inv_nonneg.2 hr0.le
  have hτ1 : τ ≤ 1 := inv_le_one_of_one_le₀ hr
  set B := vectorMap (direction he u y) k
  set S : ℕ → ℝ := fun m => ∑ p ∈ antidiagonal m, B (φ p.1 y) (φ p.2 y) with hS
  have hS0 : S 0 = v y k := by
    rw [hS, ← h0 k]
    exact Finset.sum_singleton _ _
  have e1 : starCurvature he u (truncatedSeries a φ n r).1 y k =
      b y k + ∑ m ∈ range (n + 1), τ ^ m * S (m + 1) := by
    have h2 := frameCurl_fun_sum_smul (he := he) (range (n + 1)) (fun k => τ ^ k)
      (fun k hk => ha k (by simpa using hk)) k
    have h3 := h1 0 k
    rw [if_pos rfl, starCurvature_eq_frameCurl_sub] at h3
    have h4 (m : ℕ) : frameCurl he (fun l x => a (m + 1) x l) k y = S (m + 2) := by
      have := h1 (m + 1) k
      rwa [if_neg m.succ_ne_zero] at this
    rw [starCurvature_eq_frameCurl_sub]
    refine (congrArg (· - _) h2).trans ?_
    rw [sum_range_succ', sum_range_succ']
    simp only [h4, pow_zero, one_mul]
    have h5 : S (0 + 1) = _ := h3.symm
    rw [h5]
    ring
  have e2 := norm_bilin_sub_sum_antidiagonal_le B one_pos.le (norm_vectorMap_le hn k)
    (fun k => φ k y) (fun k => φ k y) n hτ0 hτ1
  have e3 : 2 * (quadratic (direction he u y) ((truncatedSeries a φ n r).2 y) (Pi.single k 1)).im =
      r * B (∑ k ∈ range (n + 1), τ ^ k • φ k y) (∑ k ∈ range (n + 1), τ ^ k • φ k y) := by
    rw [two_mul_quadratic_im, truncatedSeries, spinorVector_smul, Real.sq_sqrt hr0.le]
    rfl
  have e4 : ∑ m ∈ range (n + 1), τ ^ m • S m = v y k + τ * ∑ m ∈ range n, τ ^ m * S (m + 1) := by
    rw [sum_range_succ', hS0, pow_zero, one_smul, add_comm, mul_sum]
    refine congrArg _ (sum_congr rfl fun m _ => ?_)
    rw [smul_eq_mul, pow_succ]
    ring
  have e5 : |S (n + 1)| ≤ (∑ k ∈ range (n + 2), ‖φ k y‖) ^ 2 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h6 : ∀ p ∈ antidiagonal (n + 1), |B (φ p.1 y) (φ p.2 y)| ≤ ‖φ p.1 y‖ * ‖φ p.2 y‖ :=
      fun p _ => (norm_vectorMap_le hn k _ _).trans_eq (one_mul _)
    rw [sq, sum_mul_sum, ← sum_product']
    refine (sum_le_sum h6).trans (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => by
      positivity)
    simp only [mem_antidiagonal, mem_product, Finset.mem_range] at hp ⊢
    omega
  have e6 : (gradient he u (perturbation v b r) (truncatedSeries a φ n r)).1 y k =
      τ ^ n * S (n + 1) - r * (B (∑ k ∈ range (n + 1), τ ^ k • φ k y)
        (∑ k ∈ range (n + 1), τ ^ k • φ k y) - ∑ m ∈ range (n + 1), τ ^ m • S m) := by
    change starCurvature he u (truncatedSeries a φ n r).1 y k - 2 * (quadratic (direction he u y)
      ((truncatedSeries a φ n r).2 y) (Pi.single k 1)).im + (r * v y k - b y k) = _
    rw [e1, e3, e4, sum_range_succ, mul_sub, mul_add, ← mul_assoc r τ, hτ, mul_inv_cancel₀ hr0.ne']
    ring
  have e7 : ∑ k ∈ range (n + 1), ‖φ k y‖ ≤ ∑ k ∈ range (n + 2), ‖φ k y‖ :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _
  have e8 : r * τ ^ (n + 1) = τ ^ n := by
    rw [pow_succ, hτ]
    field_simp
  rw [e6]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hτ0 n), abs_of_pos hr0, two_mul, mul_add]
  refine add_le_add (mul_le_mul_of_nonneg_left e5 (pow_nonneg hτ0 n))
    ((mul_le_mul_of_nonneg_left e2 hr0.le).trans ?_)
  rw [← mul_assoc, e8, one_mul, ← sq]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sum_nonneg fun _ _ => norm_nonneg _) e7 2)
    (pow_nonneg hτ0 n)

/-- The product of a vector and a spinor as a bilinear map. -/
def productMap : (Fin 3 → ℝ) →ₗ[ℝ] ℍ[ℝ] →ₗ[ℝ] ℍ[ℝ] :=
  (LinearMap.mul ℝ ℍ[ℝ]).comp imQCLM.toLinearMap

open Finset in
/-- **The Dirac equation** for a truncated series. -/
theorem norm_gradient_truncatedSeries_le (hn : direction he u y ⬝ᵥ direction he u y = 1)
    (hφ : ∀ k ≤ n, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (φ k) y)
    (h1 : ∀ m, dirac he u y (a 0 y) (φ m y) (fun i => frameDeriv e i (φ m) y) =
        ∑ p ∈ (antidiagonal m).filter (·.1 ≠ 0),
          (1 / 2 : ℝ) • (imQ (a p.1 y) * φ p.2 y * imQ (direction he u y)))
    (hr : 1 ≤ r) :
    ‖(gradient he u (perturbation v b r) (truncatedSeries a φ n r)).2 y‖ ≤
      r⁻¹ ^ n * (‖imQCLM‖ * ((∑ k ∈ range (n + 2), ‖a k y‖) *
        ∑ k ∈ range (n + 2), ‖φ k y‖)) := by
  have hr0 : 0 < r := one_pos.trans_le hr
  set τ := r⁻¹ with hτ
  have hτ0 : 0 ≤ τ := inv_nonneg.2 hr0.le
  have hτ1 : τ ≤ 1 := inv_le_one_of_one_le₀ hr
  set x : ℕ → Fin 3 → ℝ := fun k => if k = 0 then 0 else a k y with hx
  have e2 := norm_bilin_sub_sum_antidiagonal_le productMap (norm_nonneg imQCLM) (fun c ψ => by
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (imQCLM.le_opNorm c)
      (norm_nonneg ψ))) x (fun k => φ k y) n hτ0 hτ1
  have e3 : (truncatedSeries a φ n r).1 y = a 0 y + ∑ k ∈ range (n + 1), τ ^ k • x k := by
    change ∑ k ∈ range (n + 1), τ ^ k • a k y = _
    rw [sum_range_succ', sum_range_succ' (fun k => τ ^ k • x k)]
    simp [hx, add_comm]
  have e5 : (truncatedSeries a φ n r).2 =
      fun y => ∑ k ∈ range (n + 1), (√r * τ ^ k) • φ k y := by
    funext y
    simp only [truncatedSeries, smul_sum, smul_smul, hτ]
  have hk {k : ℕ} (hk : k ∈ range (n + 1)) : k ≤ n := by simpa [Nat.lt_succ_iff] using hk
  have e4 (i : Fin 3) : frameDeriv e i (truncatedSeries a φ n r).2 y =
      ∑ k ∈ range (n + 1), (√r * τ ^ k) • frameDeriv e i (φ k) y := by
    rw [e5]
    exact (frameDeriv_finsetSum e i (range (n + 1)) (f := fun k x => (√r * τ ^ k) • φ k x)
      fun k h => (hφ k (hk h)).const_smul _).trans
        (sum_congr rfl fun k h => frameDeriv_const_smul i _ (hφ k (hk h)))
  have e7 (m : ℕ) : dirac he u y (a 0 y) (φ m y) (fun i => frameDeriv e i (φ m) y) =
      (1 / 2 : ℝ) • ((∑ p ∈ antidiagonal m, productMap (x p.1) (φ p.2 y)) *
        imQ (direction he u y)) := by
    rw [h1, sum_filter, sum_mul, smul_sum]
    refine sum_congr rfl fun p _ => ?_
    change _ = (1 / 2 : ℝ) • (imQ (x p.1) * φ p.2 y * imQ (direction he u y))
    by_cases hp : p.1 = 0
    · rw [if_neg (not_not.2 hp), hx]
      simp only [hp, if_true]
      rw [show imQ (0 : Fin 3 → ℝ) = 0 from map_zero imQCLM, zero_mul, zero_mul, smul_zero]
    · simp only [hx, if_neg hp, ne_eq, hp, not_false_eq_true, if_true]
  have e6 : (gradient he u (perturbation v b r) (truncatedSeries a φ n r)).2 y =
      (√r / 2) • ((productMap (∑ k ∈ range (n + 1), τ ^ k • x k)
        (∑ k ∈ range (n + 1), τ ^ k • φ k y) - ∑ m ∈ range (n + 1), τ ^ m •
          ∑ p ∈ antidiagonal m, productMap (x p.1) (φ p.2 y)) * imQ (direction he u y)) := by
    change -dirac he u y ((truncatedSeries a φ n r).1 y) ((truncatedSeries a φ n r).2 y)
      (fun i => frameDeriv e i (truncatedSeries a φ n r).2 y) + 0 = _
    simp only [e4, e3]
    rw [dirac_add_form, e5, dirac_sum_smul]
    have h2 : ∑ k ∈ range (n + 1), (√r * τ ^ k) • φ k y =
        √r • ∑ k ∈ range (n + 1), τ ^ k • φ k y := by
      simp only [smul_sum, smul_smul]
    have h3 (A : ℕ → ℍ[ℝ]) (N : ℍ[ℝ]) :
        ∑ k ∈ range (n + 1), (√r * τ ^ k) • (1 / 2 : ℝ) • (A k * N) =
          (√r / 2) • ((∑ k ∈ range (n + 1), τ ^ k • A k) * N) := by
      rw [sum_mul, smul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [smul_mul_assoc, smul_smul, smul_smul]
      congr 1
      ring
    have h4 (X : Fin 3 → ℝ) (Φ : ℍ[ℝ]) : productMap X Φ = imQ X * Φ := rfl
    simp only [e7, h2, h3, h4, mul_smul_comm, smul_mul_assoc, sub_mul]
    module
  have e8 : ∑ k ∈ range (n + 1), ‖φ k y‖ ≤ ∑ k ∈ range (n + 2), ‖φ k y‖ :=
    sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _
  have e9 : ∑ k ∈ range (n + 1), ‖x k‖ ≤ ∑ k ∈ range (n + 2), ‖a k y‖ := by
    refine (sum_le_sum fun k _ => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) fun _ _ _ => norm_nonneg _)
    by_cases hk : k = 0 <;> simp [hx, hk]
  have e10 : √r / 2 * τ ^ (n + 1) ≤ τ ^ n := by
    have h2 : √r * τ ≤ 1 := by
      rw [hτ, ← div_eq_mul_inv, div_le_one hr0]
      exact Real.sqrt_le_iff.2 ⟨hr0.le, by nlinarith⟩
    rw [pow_succ]
    nlinarith [pow_nonneg hτ0 n]
  rw [e6, norm_smul, norm_mul, norm_imQ hn, mul_one]
  refine (mul_le_mul_of_nonneg_left e2 (norm_nonneg _)).trans ?_
  rw [← mul_assoc, Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul e10 (mul_le_mul_of_nonneg_left (mul_le_mul e9 e8
    (sum_nonneg fun _ _ => norm_nonneg _) (sum_nonneg fun _ _ => norm_nonneg _)) (norm_nonneg _))
    (by positivity) (pow_nonneg hτ0 n)

end Series

end SeibergWitten.LargeField
