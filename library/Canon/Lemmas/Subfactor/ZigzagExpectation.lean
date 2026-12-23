import Canon.Lemmas.Subfactor.ConditionalExpectation
import Canon.Subfactor.Factor
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Analysis.InnerProductSpace.StarOrder

/-!
# The expectation of a zigzag

From dualizability to finite index, first half: let `N ≤ M` on `H`, `N` a factor, let `M` act by
`π` on `K`, let `V : H → K` intertwine the action of `N` and compress `M` into `N`, and let
`W : K → H` satisfy the zigzag identity `W ∘ π x ∘ V = x`. Then `x ↦ V⋆ π(x) V / d`, with
`V⋆ V = d`, is a conditional expectation of `M` onto `N` with the complete inequality of Pimsner
and Popa, that is, for the matrices of all sizes over `M`.

## Main results

* `Subfactor.exists_isExpectation_of_zigzag`: the expectation and its inequality.
-/

open scoped InnerProductSpace

namespace Subfactor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [Nontrivial H] {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {N M : VonNeumannAlgebra H}

/-- A zigzag over a factor gives a conditional expectation `E` with
`‖∑ xᵢ vᵢ‖² ≤ C ∑ ⟪vᵢ, E (xᵢ⋆ xⱼ) vⱼ⟫`. -/
theorem exists_isExpectation_of_zigzag (hNM : N ≤ M) (hN : N.IsFactorB)
    (π : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) (V : H →L[ℂ] K) (W : K →L[ℂ] H)
    (hVN : ∀ (a : H →L[ℂ] H) (ha : a ∈ N), π ⟨a, hNM ha⟩ ∘L V = V ∘L a)
    (hVM : ∀ x, ContinuousLinearMap.adjoint V ∘L π x ∘L V ∈ N)
    (hzig : ∀ x, W ∘L π x ∘L V = (x : H →L[ℂ] H)) :
    ∃ (E : (H →L[ℂ] H) → H →L[ℂ] H) (C : ℝ), IsExpectation N M E ∧ 0 < C ∧
      ∀ (n : ℕ) (x : Fin n → H →L[ℂ] H), (∀ i, x i ∈ M) → ∀ v : Fin n → H,
        ‖∑ i, x i (v i)‖ ^ 2 ≤
          C * (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re := by
  classical
  set Φ : M.toStarSubalgebra → H →L[ℂ] H :=
    fun x => ContinuousLinearMap.adjoint V ∘L π x ∘L V with hΦ
  have hΦinner : ∀ x v w, ⟪v, Φ x w⟫_ℂ = ⟪V v, π x (V w)⟫_ℂ := fun x v w =>
    ContinuousLinearMap.adjoint_inner_right V v (π x (V w))
  have hadjN : ∀ (a : H →L[ℂ] H) (ha : a ∈ N) (u : K),
      a (ContinuousLinearMap.adjoint V u) = ContinuousLinearMap.adjoint V (π ⟨a, hNM ha⟩ u) := by
    intro a ha u
    refine ext_inner_left ℂ fun v => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right,
      ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint]
    have h := congrArg (fun T => T v) (hVN (star a) (star_mem ha))
    simp only [ContinuousLinearMap.comp_apply] at h
    rw [← h, ← ContinuousLinearMap.adjoint_inner_left (π ⟨a, hNM ha⟩),
      ← ContinuousLinearMap.star_eq_adjoint, ← map_star]
    rfl
  have hbim : ∀ (a : H →L[ℂ] H) (ha : a ∈ N) x (b : H →L[ℂ] H) (hb : b ∈ N),
      Φ (⟨a, hNM ha⟩ * x * ⟨b, hNM hb⟩) = a * Φ x * b := fun a ha x b hb => by
    ext v
    have hb' := congrArg (fun T => T v) (hVN b hb)
    simp only [ContinuousLinearMap.comp_apply] at hb'
    simp only [hΦ, map_mul, mul_apply_eq_comp, ContinuousLinearMap.comp_apply, hb']
    exact (hadjN a ha _).symm
  -- the compression of one is a positive scalar
  have h1N : Φ 1 ∈ N.commutant := VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha => by
    have h1 := hbim a ha 1 1 (one_mem N)
    have h2 := hbim 1 (one_mem N) 1 a ha
    have e : (⟨1, hNM (one_mem N)⟩ : M.toStarSubalgebra) = 1 := rfl
    rw [e, mul_one, mul_one, mul_one] at h1
    rw [e, one_mul, one_mul, one_mul] at h2
    exact h1.symm.trans h2
  obtain ⟨d, hd⟩ := hN _ (hVM 1) h1N
  have hVV : ∀ v, ((‖V v‖ ^ 2 : ℝ) : ℂ) = d * ((‖v‖ ^ 2 : ℝ) : ℂ) := fun v => by
    have h := hΦinner 1 v v
    rw [show Φ 1 = d • 1 from hd, smul_apply, one_apply_eq_self, inner_smul_right,
      inner_self_eq_norm_sq_to_K, map_one, one_apply_eq_self, inner_self_eq_norm_sq_to_K] at h
    simpa using h.symm
  obtain ⟨e, he⟩ := exists_ne (0 : H)
  have hne : ‖e‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr he)
  obtain ⟨r, hr, hr0⟩ : ∃ r : ℝ, (r : ℂ) = d ∧ 0 < r := by
    refine ⟨‖V e‖ ^ 2 / ‖e‖ ^ 2, ?_, div_pos (sq_pos_of_pos ?_) (by positivity)⟩
    · rw [Complex.ofReal_div, hVV, mul_div_assoc, div_self (by exact_mod_cast hne), mul_one]
    · refine norm_pos_iff.mpr fun h => he ?_
      have := congrArg (fun T : H →L[ℂ] H => T e) (hzig 1)
      simpa [h] using this.symm
  let E : (H →L[ℂ] H) → H →L[ℂ] H := fun x =>
    if h : x ∈ M then (r⁻¹ : ℂ) • Φ ⟨x, h⟩ else 0
  have hEx : ∀ x (h : x ∈ M), E x = (r⁻¹ : ℂ) • Φ ⟨x, h⟩ := fun x h => dif_pos h
  have hadd : ∀ x y, Φ (x + y) = Φ x + Φ y := fun x y => by ext v; simp [hΦ]
  have hsmul : ∀ (c : ℂ) x, Φ (c • x) = c • Φ x := fun c x => by ext v; simp [hΦ]
  refine ⟨E, (‖W‖ ^ 2 + 1) * r, ⟨hNM, fun x hx => ?_, fun x hx y hy => ?_, fun c x hx => ?_,
    fun x hx h0 => ?_, fun a ha x hx b hb => ?_, fun a ha => ?_⟩, by positivity,
    fun n x hx v => ?_⟩
  · rw [hEx x hx]
    exact N.toStarSubalgebra.smul_mem (hVM _) _
  · rw [hEx x hx, hEx y hy, hEx _ (add_mem hx hy), ← smul_add, ← hadd]
    rfl
  · rw [hEx x hx, hEx _ (M.toStarSubalgebra.smul_mem hx c), smul_comm c, ← hsmul c ⟨x, hx⟩]
    rfl
  · rw [hEx x hx, ← Complex.ofReal_inv, Complex.coe_smul]
    refine smul_nonneg (inv_nonneg.mpr hr0.le) ?_
    obtain ⟨y, hy, rfl⟩ : ∃ y ∈ M, star y * y = x := by
      refine ⟨CFC.sqrt x, ?_, ?_⟩
      · rw [← M.commutant_commutant, VonNeumannAlgebra.mem_commutant_iff]
        intro g hg
        exact ((Commute.cfcₙ_nnreal (VonNeumannAlgebra.mem_commutant_iff.mp hg x hx) _)).symm
      · rw [(IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg x)).star_eq]
        exact CFC.sqrt_mul_sqrt_self x h0
    rw [ContinuousLinearMap.nonneg_iff_isPositive]
    have h : 0 ≤ π ⟨star y * y, hx⟩ := by
      rw [show (⟨star y * y, hx⟩ : M.toStarSubalgebra) = star ⟨y, hy⟩ * ⟨y, hy⟩ from rfl,
        map_mul, map_star]
      exact star_mul_self_nonneg _
    exact ((ContinuousLinearMap.nonneg_iff_isPositive _).mp h).adjoint_conj V
  · rw [hEx x hx, hEx _ (mul_mem (mul_mem (hNM ha) hx) (hNM hb)), mul_smul_comm, smul_mul_assoc,
      ← hbim a ha _ b hb]
    rfl
  · rw [hEx a (hNM ha)]
    have h := hbim a ha 1 1 (one_mem N)
    have e : (⟨1, hNM (one_mem N)⟩ : M.toStarSubalgebra) = 1 := rfl
    rw [e, mul_one, mul_one, mul_one, show Φ 1 = d • 1 from hd, ← hr, mul_smul_comm, mul_one] at h
    rw [h, smul_smul, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), one_smul]
  · have hz : ∀ i, W (π ⟨x i, hx i⟩ (V (v i))) = x i (v i) := fun i =>
      congrArg (fun T : H →L[ℂ] H => T (v i)) (hzig ⟨x i, hx i⟩)
    have hterm : ∀ i j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ =
        (r⁻¹ : ℂ) * ⟪π ⟨x i, hx i⟩ (V (v i)), π ⟨x j, hx j⟩ (V (v j))⟫_ℂ := fun i j => by
      rw [hEx _ (mul_mem (star_mem (hx i)) (hx j)), smul_apply, inner_smul_right, hΦinner,
        show (⟨star (x i) * x j, mul_mem (star_mem (hx i)) (hx j)⟩ : M.toStarSubalgebra) =
          star ⟨x i, hx i⟩ * ⟨x j, hx j⟩ from rfl, map_mul, map_star, mul_apply_eq_comp,
        ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    have hsum : (∑ i, ∑ j, ⟪v i, E (star (x i) * x j) (v j)⟫_ℂ).re =
        r⁻¹ * ‖∑ i, π ⟨x i, hx i⟩ (V (v i))‖ ^ 2 := by
      simp only [hterm, ← Finset.mul_sum, ← inner_sum]
      rw [← sum_inner, inner_self_eq_norm_sq_to_K, ← Complex.ofReal_inv, Complex.re_ofReal_mul]
      simp [← Complex.ofReal_pow]
    have h : ‖∑ i, x i (v i)‖ ^ 2 ≤ ‖W‖ ^ 2 * ‖∑ i, π ⟨x i, hx i⟩ (V (v i))‖ ^ 2 := by
      rw [← mul_pow, ← Finset.sum_congr rfl fun i _ => hz i, ← map_sum]
      exact pow_le_pow_left₀ (norm_nonneg _) (W.le_opNorm _) 2
    rw [hsum]
    refine h.trans ?_
    rw [← mul_assoc, mul_assoc (‖W‖ ^ 2 + 1), mul_inv_cancel₀ hr0.ne', mul_one]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (sq_nonneg _)

end Subfactor
