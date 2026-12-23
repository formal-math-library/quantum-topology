/-
The filtered Kubo response of a gapped ground state of a Hamiltonian.
-/
import Canon.Lemmas.LatticeDynamics.Heisenberg
import Canon.Lemmas.Quantum.CommutingProjector.EigenprojectionResponse
import Canon.Lemmas.Quantum.Lattice.LimitStates

/-!
# The filtered response of a gapped ground state

An element `x` has frequency `n` for a Hamiltonian `S` when `[S, x] = n • x`. A functional with
the ground state inequality and a gap `γ` on a star subalgebra pairs two such elements in a
commutator only when their frequencies are opposite and of modulus at least `γ`. A filter whose
Fourier transform is `i / ω` there therefore enters the response of two finite sums of such
elements only through the weight `1 / n ^ 2`.

* `Quantum.CommutingProjector.heisenberg_sum_of_frequency`: the evolution of such a sum.
* `Quantum.CommutingProjector.smearedEvolution_sum_of_frequency`: its average in time.
* `Quantum.CommutingProjector.apply_commutator_eq_zero`: a ground state is stationary.
* `Quantum.CommutingProjector.apply_commutator_frequency_eq_zero`: the selection rule.
* `Quantum.CommutingProjector.apply_commutator_smearedEvolution`: the filtered response.
* `Quantum.CommutingProjector.apply_commutator_smearedEvolution_adCalc`: the filtered response
  for a Hamiltonian of integer spectrum.
-/

open MeasureTheory ComplexOrder Finset

namespace Quantum.CommutingProjector

open CStarAlgebra (IsState)
open _root_.CommutingProjector
open LatticeDynamics (heisenberg smearedEvolution)

variable {A : Type*} [CStarAlgebra A] {S x y : A}

/-- An element of frequency `c` evolves by a phase. -/
theorem heisenberg_of_frequency {c : ℂ} (h : S * x - x * S = c • x) (t : ℝ) :
    heisenberg S t x = Complex.exp (Complex.I * t * c) • x := by
  let +nondep : NormedAlgebra ℚ A := .restrictScalars ℚ ℂ A
  set z : ℂ := Complex.I * t with hz
  have hS : S * x = x * S + c • x := by rw [← h, add_sub_cancel]
  have hsemi : SemiconjBy x (z • S + algebraMap ℂ A (z * c)) (z • S) := by
    rw [SemiconjBy, mul_add, mul_smul_comm, smul_mul_assoc, hS, smul_add, smul_smul,
      ← Algebra.commutes, ← Algebra.smul_def]
  have he := hsemi.exp_right.eq
  rw [NormedSpace.exp_add_of_commute (Algebra.commutes (z * c) (z • S)).symm,
    ← NormedSpace.algebraMap_exp_comm, ← Complex.exp_eq_exp_ℂ] at he
  rw [heisenberg, ← hz, ← he, ← Algebra.commutes (Complex.exp _), ← mul_assoc, ← Algebra.commutes,
    mul_assoc _ x, ← Algebra.smul_def, smul_mul_assoc, mul_assoc x,
    ← NormedSpace.exp_add_of_commute ((Commute.refl _).neg_right), add_neg_cancel,
    NormedSpace.exp_zero, mul_one]

/-- The evolution of a finite sum of elements with frequencies. -/
theorem heisenberg_sum_of_frequency {κ : Type*} {s : Finset κ} {j : κ → ℤ} {a : κ → A}
    (ha : ∀ n ∈ s, S * a n - a n * S = (j n : ℂ) • a n) (t : ℝ) :
    heisenberg S t (∑ n ∈ s, a n) = ∑ n ∈ s, Complex.exp (Complex.I * t * j n) • a n := by
  simp only [heisenberg, Finset.mul_sum, Finset.sum_mul]
  exact sum_congr rfl fun n hn => heisenberg_of_frequency (ha n hn) t

/-- The time average of a finite sum of elements with frequencies applies the Fourier transform of
the weight to each of them. -/
theorem smearedEvolution_sum_of_frequency {W : ℝ → ℝ} (hW : Integrable W) {κ : Type*}
    {s : Finset κ} {j : κ → ℤ} {a : κ → A}
    (ha : ∀ n ∈ s, S * a n - a n * S = (j n : ℂ) • a n) :
    smearedEvolution W S (∑ n ∈ s, a n)
      = ∑ n ∈ s, (∫ t, (W t : ℂ) * Complex.exp (Complex.I * t * j n)) • a n := by
  have hphase : ∀ n : ℤ, Integrable fun t => (W t : ℂ) * Complex.exp (Complex.I * t * n) :=
    fun n => hW.ofReal.mul_bdd (c := 1) (by fun_prop) (.of_forall fun t => by
      simp [Complex.norm_exp])
  rw [smearedEvolution, integral_congr_ae (g := fun t => ∑ n ∈ s,
      ((W t : ℂ) * Complex.exp (Complex.I * t * j n)) • a n) (.of_forall fun t => ?_),
    integral_finsetSum s fun n _ => (hphase (j n)).smul_const _]
  · exact sum_congr rfl fun n _ => integral_smul_const _ _
  · dsimp only
    rw [heisenberg_sum_of_frequency ha, smul_sum]
    exact sum_congr rfl fun n _ => by rw [← Complex.coe_smul, smul_smul]

variable {ω : A →ₗ[ℂ] ℂ} {M : StarSubalgebra ℂ A} {γ : ℝ}

/-- A functional with the ground state inequality on a star subalgebra is stationary on it. -/
theorem apply_commutator_eq_zero (hM : ∀ z ∈ M, 0 ≤ ω (star z * (S * z - z * S))) {z : A}
    (hz : z ∈ M) : ω (S * z - z * S) = 0 := by
  set P := ω (star z * (S * z - z * S))
  set Z := ω (S * z - z * S)
  have key : ∀ c : ℂ, 0 ≤ c * Z + (starRingEnd ℂ c * c) * P := fun c => by
    have h := hM (1 + c • z) (add_mem (one_mem M) (SMulMemClass.smul_mem c hz))
    have hcomm : S * (1 + c • z) - (1 + c • z) * S = c • (S * z - z * S) := by
      simp only [mul_add, add_mul, mul_one, one_mul, mul_smul_comm, smul_mul_assoc, smul_sub]
      abel
    rwa [hcomm, star_add, star_one, star_smul, add_mul, one_mul, smul_mul_smul_comm, map_add,
      map_smul, map_smul, smul_eq_mul, smul_eq_mul] at h
  have hP := Complex.nonneg_iff.1 (hM z hz)
  have h1 := (Complex.nonneg_iff.1 (key 1)).2
  have h2 := (Complex.nonneg_iff.1 (key Complex.I)).2
  simp only [map_one, one_mul, Complex.conj_I, neg_mul, Complex.I_mul_I, neg_neg, Complex.add_im,
    Complex.I_mul_im] at h1 h2
  exact Complex.ext (by rw [Complex.zero_re]; linarith [hP.2])
    (by rw [Complex.zero_im]; linarith [hP.2])

/-- The product of elements of frequencies `n` and `m` has frequency `n + m`. -/
theorem frequency_mul {n m : ℂ} (hx : S * x - x * S = n • x) (hy : S * y - y * S = m • y) :
    S * (x * y) - x * y * S = (n + m) • (x * y) := by
  rw [add_smul, ← smul_mul_assoc, ← mul_smul_comm m, ← hx, ← hy, sub_mul, mul_sub]
  simp only [mul_assoc]
  abel

/-- A ground state vanishes on the elements of nonzero frequency. -/
theorem apply_eq_zero_of_frequency (hM : ∀ z ∈ M, 0 ≤ ω (star z * (S * z - z * S))) (hx : x ∈ M)
    {n : ℂ} (hn : n ≠ 0) (hfreq : S * x - x * S = n • x) : ω x = 0 := by
  have h := apply_commutator_eq_zero hM hx
  rw [hfreq, map_smul, smul_eq_mul] at h
  exact (mul_eq_zero.1 h).resolve_left hn

/-- A product with a null element on the right is null. -/
theorem apply_mul_eq_zero (hω : IsState ω) {z : A} (hz : ω (star z * z) = 0) (u : A) :
    ω (u * z) = 0 := by
  have h := hω.norm_apply_star_mul_sq_le (star u) z
  rw [hz, Complex.zero_re, mul_zero, star_star] at h
  exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm h (sq_nonneg _)))

/-- An element of nonzero frequency below the gap is null. -/
theorem apply_star_mul_self_eq_zero (hω : IsState ω)
    (hM : ∀ z ∈ M, 0 ≤ ω (star z * (S * z - z * S)))
    (hgap : ∀ z ∈ M, γ * ((ω (star z * z)).re - ‖ω z‖ ^ 2) ≤ (ω (star z * (S * z - z * S))).re)
    (hx : x ∈ M) {n : ℤ} (hn : n ≠ 0) (hnγ : (n : ℝ) < γ) (hfreq : S * x - x * S = (n : ℂ) • x) :
    ω (star x * x) = 0 := by
  have hx0 : ω x = 0 := apply_eq_zero_of_frequency hM hx (Int.cast_ne_zero.2 hn) hfreq
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 (hω.apply_star_mul_self_nonneg x)
  have hP := (Complex.nonneg_iff.1 (hM x hx)).1
  have hg := hgap x hx
  rw [hfreq, mul_smul_comm, map_smul, smul_eq_mul, Complex.mul_re, Complex.intCast_re,
    Complex.intCast_im, zero_mul, sub_zero] at hP hg
  rw [hx0, norm_zero, zero_pow two_ne_zero, sub_zero] at hg
  refine Complex.ext (le_antisymm ?_ hre) him.symm
  rw [Complex.zero_re]
  nlinarith

/-- Elements of frequency zero are scalars in a gapped ground state. -/
theorem apply_mul_of_frequency_zero (hω : IsState ω) (hγ : 0 < γ)
    (hgap : ∀ z ∈ M, γ * ((ω (star z * z)).re - ‖ω z‖ ^ 2) ≤ (ω (star z * (S * z - z * S))).re)
    (hx : x ∈ M) (hfreq : S * x - x * S = 0) (y : A) : ω (y * x) = ω y * ω x := by
  have hg := hgap x hx
  rw [hfreq, mul_zero, map_zero, Complex.zero_re] at hg
  set w := x - algebraMap ℂ A (ω x) with hw
  have hnull : ω (star w * w) = 0 := by
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 (hω.apply_star_mul_self_nonneg w)
    refine Complex.ext (le_antisymm ?_ hre) him.symm
    have h : ω (star w * w) = ω (star x * x) - starRingEnd ℂ (ω x) * ω x := by
      simp only [hw, Algebra.algebraMap_eq_smul_one, star_sub, star_smul, star_one, sub_mul,
        mul_sub, smul_mul_assoc, mul_smul_comm, one_mul, mul_one, map_sub, map_smul,
        hω.apply_one, hω.apply_star, smul_eq_mul, RCLike.star_def]
      ring
    rw [h, Complex.sub_re, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re,
      Complex.zero_re]
    nlinarith
  have hyw : ω (y * w) = 0 := apply_mul_eq_zero hω hnull y
  rw [hw, mul_sub, map_sub, ← Algebra.commutes, ← Algebra.smul_def, map_smul, smul_eq_mul,
    sub_eq_zero] at hyw
  rw [hyw, mul_comm]

/-- A commutator of elements with frequencies has nonzero expectation only when the frequencies
are opposite and of modulus at least the gap. -/
theorem apply_commutator_frequency_eq_zero (hω : IsState ω) (hγ : 0 < γ)
    (hM : ∀ z ∈ M, 0 ≤ ω (star z * (S * z - z * S)))
    (hgap : ∀ z ∈ M, γ * ((ω (star z * z)).re - ‖ω z‖ ^ 2) ≤ (ω (star z * (S * z - z * S))).re)
    (hx : x ∈ M) (hy : y ∈ M) {n m : ℤ} (hxf : S * x - x * S = (n : ℂ) • x)
    (hyf : S * y - y * S = (m : ℂ) • y) (hnm : n + m ≠ 0 ∨ |(m : ℝ)| < γ) :
    ω (x * y - y * x) = 0 := by
  rcases eq_or_ne (n + m) 0 with hsum | hsum
  · have hmγ : |(m : ℝ)| < γ := hnm.resolve_left (not_not.2 hsum)
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hmγ
    have hn : n = -m := eq_neg_of_add_eq_zero_left hsum
    rcases eq_or_ne m 0 with rfl | hm
    · subst hn
      simp only [neg_zero, Int.cast_zero, zero_smul] at hxf hyf
      rw [map_sub, apply_mul_of_frequency_zero hω hγ hgap hy hyf,
        apply_mul_of_frequency_zero hω hγ hgap hx hxf, mul_comm, sub_self]
    · have hnull : ∀ (z : A) (k : ℤ), z ∈ M → k ≠ 0 → (k : ℝ) < γ →
          S * z - z * S = (k : ℂ) • z → ∀ u, ω (u * z) = 0 := fun z k hz hk hkγ hzf =>
        apply_mul_eq_zero hω (apply_star_mul_self_eq_zero hω hM hgap hz hk hkγ hzf)
      rw [map_sub, hnull y m hy hm hhi hyf,
        hnull x n hx (by omega) (by rw [hn, Int.cast_neg]; linarith) hxf, sub_zero]
  · refine apply_eq_zero_of_frequency hM (sub_mem (mul_mem hx hy) (mul_mem hy hx))
      (n := (n : ℂ) + m) (by exact_mod_cast hsum) ?_
    rw [mul_sub, sub_mul, sub_sub_sub_comm, frequency_mul hxf hyf, frequency_mul hyf hxf,
      add_comm (m : ℂ), ← smul_sub]

/-- The response of two finite sums of elements with frequencies, averaged with weights of Fourier
transform `i / ω` outside the gap, is the response with the weight `1 / n ^ 2` on one of them. -/
theorem apply_commutator_smearedEvolution (hω : IsState ω) (hγ : 0 < γ)
    (hM : ∀ z ∈ M, 0 ≤ ω (star z * (S * z - z * S)))
    (hgap : ∀ z ∈ M, γ * ((ω (star z * z)).re - ‖ω z‖ ^ 2) ≤ (ω (star z * (S * z - z * S))).re)
    {W : ℝ → ℝ} (hW : Integrable W)
    (hfourier : ∀ ν : ℝ, γ ≤ |ν| →
      (∫ t, (W t : ℂ) * Complex.exp (Complex.I * t * ν)) = Complex.I / ν)
    {κ ν : Type*} {s : Finset κ} {u : Finset ν} {j : κ → ℤ} {l : ν → ℤ} {a : κ → A} {b : ν → A}
    (ha : ∀ n ∈ s, a n ∈ M) (hb : ∀ n ∈ u, b n ∈ M)
    (haf : ∀ n ∈ s, S * a n - a n * S = (j n : ℂ) • a n)
    (hbf : ∀ n ∈ u, S * b n - b n * S = (l n : ℂ) • b n) :
    ω (smearedEvolution W S (∑ n ∈ s, a n) * smearedEvolution W S (∑ n ∈ u, b n)
        - smearedEvolution W S (∑ n ∈ u, b n) * smearedEvolution W S (∑ n ∈ s, a n))
      = ω ((∑ n ∈ s, a n) * (∑ n ∈ u, invSq (l n) • b n)
        - (∑ n ∈ u, invSq (l n) • b n) * ∑ n ∈ s, a n) := by
  set w : ℤ → ℂ := fun n => ∫ t, (W t : ℂ) * Complex.exp (Complex.I * t * n)
  have expand : ∀ (f : κ → ℂ) (g : ν → ℂ), ω ((∑ n ∈ s, f n • a n) * (∑ m ∈ u, g m • b m)
      - (∑ m ∈ u, g m • b m) * ∑ n ∈ s, f n • a n)
      = ∑ n ∈ s, ∑ m ∈ u, f n * g m * ω (a n * b m - b m * a n) := fun f g => by
    rw [sum_mul_sum, sum_mul_sum, sum_comm (s := u), ← sum_sub_distrib, map_sum]
    refine sum_congr rfl fun n _ => ?_
    rw [← sum_sub_distrib, map_sum]
    refine sum_congr rfl fun m _ => ?_
    rw [smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (g m), ← smul_sub, map_smul, smul_eq_mul]
  rw [smearedEvolution_sum_of_frequency hW haf, smearedEvolution_sum_of_frequency hW hbf,
    expand (fun n => w (j n)) fun m => w (l m)]
  have := expand (fun _ => 1) fun m => invSq (l m)
  simp only [one_smul] at this
  rw [this]
  refine sum_congr rfl fun n hn => sum_congr rfl fun m hm => ?_
  by_cases h : j n + l m ≠ 0 ∨ |(l m : ℝ)| < γ
  · rw [apply_commutator_frequency_eq_zero hω hγ hM hgap (ha n hn) (hb m hm) (haf n hn) (hbf m hm)
      h, mul_zero, mul_zero]
  · obtain ⟨hsum, hmγ⟩ := not_or.1 h
    have hjl : j n = -l m := eq_neg_of_add_eq_zero_left (not_not.1 hsum)
    have hm' := hfourier (l m) (le_of_not_gt hmγ)
    have hn' := hfourier ((-l m : ℤ) : ℝ) (by rw [Int.cast_neg, abs_neg]; exact le_of_not_gt hmγ)
    push_cast at hm' hn'
    congr 1
    simp only [w, hjl, Int.cast_neg, invSq]
    rw [hm', hn', one_mul, div_mul_div_comm, Complex.I_mul_I, neg_mul, neg_div_neg_eq, ← sq,
      one_div]

variable {N : ℕ}

/-- The filtered response of a gapped ground state of a Hamiltonian `S` of integer spectrum is the
response with the weight `1 / n ^ 2` on one of the observables, when `S` differs from an element
of the subalgebra by one that commutes with it and with both observables. -/
theorem apply_commutator_smearedEvolution_adCalc (hω : IsState ω) (hγ : 0 < γ)
    (hM : ∀ z ∈ M, 0 ≤ ω (star z * (S * z - z * S)))
    (hgap : ∀ z ∈ M, γ * ((ω (star z * z)).re - ‖ω z‖ ^ 2) ≤ (ω (star z * (S * z - z * S))).re)
    {W : ℝ → ℝ} (hW : Integrable W)
    (hfourier : ∀ ν : ℝ, γ ≤ |ν| →
      (∫ t, (W t : ℂ) * Complex.exp (Complex.I * t * ν)) = Complex.I / ν)
    (hS : Polynomial.aeval S (fallPoly N) = 0) {N₀ : ℕ} {S₀ R : A} (hSR : S = S₀ + R)
    (hS₀ : Polynomial.aeval S₀ (fallPoly N₀) = 0) (hS₀M : S₀ ∈ M) (hR : Commute S₀ R) {a b : A}
    (ha : a ∈ M) (hb : b ∈ M) (haR : Commute a R) (hbR : Commute b R) :
    ω (smearedEvolution W S a * smearedEvolution W S b
        - smearedEvolution W S b * smearedEvolution W S a)
      = ω (a * adCalc N S invSq b - adCalc N S invSq b * a) := by
  have hmem : ∀ c ∈ M, ∀ k l : ℕ, eigIdem N₀ S₀ k * c * eigIdem N₀ S₀ l ∈ M := fun c hc k l =>
    mul_mem (mul_mem (aeval_mem_subalgebra (T := M.toSubalgebra) hS₀M _) hc)
      (aeval_mem_subalgebra (T := M.toSubalgebra) hS₀M _)
  set I := range (N₀ + 1) ×ˢ range (N₀ + 1)
  have hsum : ∀ c : A, c = ∑ x ∈ I, eigIdem N₀ S₀ x.1 * c * eigIdem N₀ S₀ x.2 := fun c => by
    rw [sum_product, sum_components]
  have hfreq : ∀ c : A, Commute c R → ∀ x ∈ I,
      S * (eigIdem N₀ S₀ x.1 * c * eigIdem N₀ S₀ x.2)
        - eigIdem N₀ S₀ x.1 * c * eigIdem N₀ S₀ x.2 * S
      = (((x.1 : ℤ) - x.2 : ℤ) : ℂ) • (eigIdem N₀ S₀ x.1 * c * eigIdem N₀ S₀ x.2) :=
    fun c hc x hx => by
    simp only [I, mem_product, mem_range, Nat.lt_succ_iff] at hx
    have hcR : Commute R (eigIdem N₀ S₀ x.1 * c * eigIdem N₀ S₀ x.2) :=
      ((eigIdem_commute hR _).symm.mul_right hc.symm).mul_right (eigIdem_commute hR _).symm
    rw [hSR, add_mul, mul_add, hcR.eq, add_sub_add_right_eq_sub,
      commutator_component hS₀ hx.1 hx.2 c]
  have h := apply_commutator_smearedEvolution hω hγ hM hgap hW hfourier
    (s := I) (u := I) (fun x _ => hmem a ha x.1 x.2) (fun x _ => hmem b hb x.1 x.2)
    (hfreq a haR) (hfreq b hbR)
  rw [← hsum a, ← hsum b] at h
  have hb' : adCalc N S invSq b = adCalc N₀ S₀ invSq b := by
    subst hSR
    exact adCalc_add_left hS₀ hS hR hbR invSq
  rw [h, hb', adCalc_apply, ← sum_product']

end Quantum.CommutingProjector
