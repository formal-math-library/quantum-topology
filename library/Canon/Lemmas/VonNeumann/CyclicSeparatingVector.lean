import Canon.Lemmas.VonNeumann.Modular.Duality
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-!
# Cyclic separating vectors of properly infinite algebras

An algebra on a separable space with two isometries of orthogonal ranges has, arbitrarily close to
each vector `ζ`, a cyclic one: remove from `ζ` its small part in the range of a suitable isometry
`W` of the algebra and put there a combination of the `W wₖ eₖ`, the `wₖ` isometries with
orthogonal ranges and the `eₖ` a dense sequence. The cyclic vectors form a `Gδ` set, so if the
commutant has such isometries too, some vector is cyclic for both.

## Main results

* `VonNeumannAlgebra.dense_setOf_cyclic`: the cyclic vectors are dense.
* `VonNeumannAlgebra.exists_isCyclicSeparating_of_isometries`: a cyclic separating vector.
-/

open Filter Topology TopologicalSpace TomitaTakesaki
open scoped InnerProductSpace

noncomputable section

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The isometries `sᵏ t` of two isometries with orthogonal ranges have orthogonal ranges. -/
theorem star_pow_mul_pow_mul {s t : H →L[ℂ] H} (hs : star s * s = 1) (ht : star t * t = 1)
    (hst : star s * t = 0) (i j : ℕ) :
    star (s ^ i * t) * (s ^ j * t) = if i = j then 1 else 0 := by
  have hp : ∀ n : ℕ, star (s ^ n) * s ^ n = 1 := fun n => by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', star_mul, mul_assoc, ← mul_assoc (star s), hs, one_mul, ih]
  have hts : star t * s = 0 := by simpa using congrArg star hst
  have hlt : ∀ i j, i < j → star (s ^ i * t) * (s ^ j * t) = 0 := fun i j hij => by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hij
    rw [star_mul, show i + k + 1 = i + (k + 1) from add_assoc i k 1, pow_add, pow_succ']
    simp only [mul_assoc]
    rw [← mul_assoc (star (s ^ i)), hp, one_mul, ← mul_assoc (star t), hts, zero_mul]
  rcases lt_trichotomy i j with h | rfl | h
  · rw [if_neg h.ne, hlt i j h]
  · rw [if_pos rfl, star_mul, mul_assoc, ← mul_assoc (star (s ^ i)), hp, one_mul, ht]
  · rw [if_neg h.ne']
    simpa using congrArg star (hlt j i h)

/-- Some isometry `sᵏ t` has a range almost orthogonal to a given vector. -/
theorem exists_norm_star_pow_mul_apply_lt {s t : H →L[ℂ] H} (hs : star s * s = 1)
    (ht : star t * t = 1) (hst : star s * t = 0) (ξ : H) {δ : ℝ} (hδ : 0 < δ) :
    ∃ k : ℕ, ‖star (s ^ k * t) ξ‖ < δ := by
  by_contra! h
  obtain ⟨n, hn⟩ := exists_nat_gt (‖ξ‖ ^ 2 / δ ^ 2)
  rw [div_lt_iff₀ (pow_pos hδ 2)] at hn
  set y := ∑ k ∈ Finset.range n, (s ^ k * t) (star (s ^ k * t) ξ) with hy
  have e : ∀ k ∈ Finset.range n, star (s ^ k * t) y = star (s ^ k * t) ξ := fun k hk => by
    rw [hy, map_sum, Finset.sum_eq_single k (fun j _ hjk => by
      rw [← mul_apply_eq_comp, star_pow_mul_pow_mul hs ht hst, if_neg hjk.symm, zero_apply])
      (fun h => absurd hk h), ← mul_apply_eq_comp, star_pow_mul_pow_mul hs ht hst, if_pos rfl,
      one_apply_eq_self]
  have h₁ : ⟪ξ, y⟫_ℂ = ((∑ k ∈ Finset.range n, ‖star (s ^ k * t) ξ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hy, inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  have h₂ : ⟪y, y⟫_ℂ = ((∑ k ∈ Finset.range n, ‖star (s ^ k * t) ξ‖ ^ 2 : ℝ) : ℂ) := by
    conv_lhs => enter [3]; rw [hy]
    rw [inner_sum, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← ContinuousLinearMap.adjoint_inner_left, ← ContinuousLinearMap.star_eq_adjoint, e k hk,
      inner_self_eq_norm_sq_to_K]
    norm_cast
  set σ := ∑ k ∈ Finset.range n, ‖star (s ^ k * t) ξ‖ ^ 2
  have hσ : (n : ℝ) * δ ^ 2 ≤ σ := by
    have := Finset.card_nsmul_le_sum (Finset.range n) (fun k => ‖star (s ^ k * t) ξ‖ ^ 2) (δ ^ 2)
      fun k _ => pow_le_pow_left₀ hδ.le (h k) 2
    rw [Finset.card_range, nsmul_eq_mul] at this
    exact this
  have hy2 : ‖y‖ ^ 2 = σ := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), h₂]
    exact Complex.ofReal_re σ
  have hc : σ ≤ ‖ξ‖ * ‖y‖ := by
    have h₀ := norm_inner_le_norm (𝕜 := ℂ) ξ y
    rw [h₁, Complex.norm_real, Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => sq_nonneg _)] at h₀
    exact h₀
  nlinarith [sq_nonneg (‖ξ‖ - ‖y‖)]

/-- An algebra is cyclic at a vector that only zero in the commutant kills. -/
theorem dense_orbit_of_separating_commutant (M : VonNeumannAlgebra H) {ξ : H}
    (h : ∀ x ∈ M.commutant, x ξ = 0 → x = 0) :
    Dense ((fun x : H →L[ℂ] H => x ξ) '' (M : Set (H →L[ℂ] H))) := by
  set S := M.toStarSubalgebra
  set p := (Bicommutant.orbitClosure S ξ).starProjection with hp
  have hpM : p ∈ M.commutant := mem_commutant_iff.2 fun g hg => by
    have hc := Bicommutant.starProjection_orbitClosure_mem_centralizer S ξ g hg
    exact hc
  have h1 : (1 : H →L[ℂ] H) - p = 0 := by
    refine h _ (sub_mem (one_mem _) hpM) ?_
    rw [sub_apply, one_apply_eq_self, hp,
      Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure S ξ), sub_self]
  intro v
  exact Submodule.starProjection_eq_self_iff.1
    (sub_eq_zero.1 (congrArg (fun T : H →L[ℂ] H => T v) h1)).symm

/-- **Cyclic vectors are dense** in the presence of two isometries with orthogonal ranges. -/
theorem dense_setOf_cyclic [SeparableSpace H] (M : VonNeumannAlgebra H)
    {s t : H →L[ℂ] H} (hsM : s ∈ M) (htM : t ∈ M) (hs : star s * s = 1) (ht : star t * t = 1)
    (hst : star s * t = 0) :
    Dense {ξ : H | Dense ((fun x : H →L[ℂ] H => x ξ) '' (M : Set (H →L[ℂ] H)))} := by
  intro ζ
  refine Metric.mem_closure_iff.2 fun ε hε => ?_
  obtain ⟨u, hu⟩ := exists_dense_seq H
  obtain ⟨m, hm⟩ := exists_norm_star_pow_mul_apply_lt hs ht hst ζ (half_pos hε)
  set W := s ^ m * t with hW
  let w : ℕ → H →L[ℂ] H := fun k => s ^ k * t
  have hwM : ∀ k, w k ∈ M := fun k => mul_mem (pow_mem hsM k) htM
  have hWW : star W * W = 1 := by rw [hW, star_pow_mul_pow_mul hs ht hst, if_pos rfl]
  have hiso : ∀ (T : H →L[ℂ] H), star T * T = 1 → ∀ v, ‖T v‖ = ‖v‖ := fun T hT v => by
    have h := ContinuousLinearMap.apply_norm_sq_eq_inner_adjoint_left T v
    rw [← ContinuousLinearMap.star_eq_adjoint, ← ContinuousLinearMap.mul_def, hT] at h
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h, ← inner_self_eq_norm_sq (𝕜 := ℂ)]
    rfl
  let c : ℕ → ℝ := fun k => ε / 8 * (1 / 2) ^ k / (1 + ‖u k‖)
  have hc : ∀ k, 0 < c k := fun k => by positivity
  let f : ℕ → H := fun k => (c k : ℂ) • W (w k (u k))
  have hf : ∀ k, ‖f k‖ ≤ ε / 8 * (1 / 2) ^ k := fun k => by
    simp only [f, norm_smul, Complex.norm_real, Real.norm_of_nonneg (hc k).le, hiso W hWW,
      hiso (w k) (by rw [star_pow_mul_pow_mul hs ht hst, if_pos rfl])]
    simp only [c]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hsum : HasSum (fun k : ℕ => ε / 8 * (1 / 2 : ℝ) ^ k) (ε / 8 * 2) :=
    hasSum_geometric_two.mul_left _
  have hfs : Summable f := Summable.of_norm_bounded hsum.summable hf
  set η := ζ - W (star W ζ) + ∑' k, f k with hη
  refine ⟨η, dense_orbit_of_separating_commutant M fun x hx hx0 => ?_, ?_⟩
  · refine ContinuousLinearMap.ext fun v => congrFun
      (hu.equalizer x.continuous (continuous_const (y := (0 : H))) (funext fun k => ?_)) v
    set V := W * w k with hV
    have hVM : V ∈ M := mul_mem (mul_mem (pow_mem hsM m) htM) (hwM k)
    have hcomm : star V * x = x * star V := mem_commutant_iff.1 hx _ (star_mem hVM)
    have hVη : star V η = (c k : ℂ) • u k := by
      have h₀ : star W (ζ - W (star W ζ)) = 0 := by
        rw [map_sub, ← mul_apply_eq_comp (star W) W, hWW, one_apply_eq_self, sub_self]
      rw [hη, map_add, hV, star_mul, mul_apply_eq_comp, h₀, map_zero, zero_add,
        (star (w k) * star W).map_tsum hfs, tsum_eq_single k fun j hj => ?_]
      · simp only [f, map_smul, mul_apply_eq_comp]
        rw [← mul_apply_eq_comp (star W) W, hWW, one_apply_eq_self, ← mul_apply_eq_comp,
          star_pow_mul_pow_mul hs ht hst, if_pos rfl, one_apply_eq_self]
      · simp only [f, map_smul, mul_apply_eq_comp]
        rw [← mul_apply_eq_comp (star W) W, hWW, one_apply_eq_self, ← mul_apply_eq_comp,
          star_pow_mul_pow_mul hs ht hst, if_neg hj.symm, zero_apply, smul_zero]
    have e := congrArg (fun T : H →L[ℂ] H => T η) hcomm
    simp only [mul_apply_eq_comp, hx0, map_zero, hVη, map_smul] at e
    show x (u k) = 0
    exact (smul_eq_zero.1 e.symm).resolve_left (Complex.ofReal_ne_zero.2 (hc k).ne')
  · rw [dist_eq_norm, hη, show ζ - (ζ - W (star W ζ) + ∑' k, f k) = W (star W ζ) - ∑' k, f k by abel]
    refine (norm_sub_le _ _).trans_lt ?_
    rw [hiso W hWW]
    linarith [tsum_of_norm_bounded hsum hf]

/-- The cyclic vectors of an algebra on a separable space form a `Gδ` set. -/
theorem isGδ_setOf_cyclic [SeparableSpace H] (M : VonNeumannAlgebra H) :
    IsGδ {ξ : H | Dense ((fun x : H →L[ℂ] H => x ξ) '' (M : Set (H →L[ℂ] H)))} := by
  obtain ⟨u, hu⟩ := exists_dense_seq H
  have e : {ξ : H | Dense ((fun x : H →L[ℂ] H => x ξ) '' (M : Set (H →L[ℂ] H)))} =
      ⋂ p : ℕ × ℕ, ⋃ a ∈ (M : Set (H →L[ℂ] H)),
        {ξ : H | dist (a ξ) (u p.1) < 1 / ((p.2 : ℝ) + 1)} := by
    ext ξ
    simp only [Set.mem_iInter, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun hξ p => ?_, fun hξ v => Metric.mem_closure_iff.2 fun ε hε => ?_⟩
    · obtain ⟨_, ⟨a, ha, rfl⟩, h⟩ := hξ.exists_dist_lt (u p.1)
        (show (0 : ℝ) < 1 / ((p.2 : ℝ) + 1) by positivity)
      exact ⟨a, ha, by rwa [dist_comm]⟩
    · obtain ⟨k, hk⟩ := hu.exists_dist_lt v (half_pos hε)
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (half_pos hε)
      obtain ⟨a, ha, h⟩ := hξ (k, n)
      refine ⟨_, ⟨a, ha, rfl⟩, ?_⟩
      linarith [dist_triangle_right v (a ξ) (u k)]
  rw [e]
  exact IsGδ.iInter_of_isOpen fun p => isOpen_biUnion fun a _ =>
    isOpen_lt (a.continuous.dist continuous_const) continuous_const

/-- **A cyclic separating vector.** An algebra on a separable space such that it and its commutant
both contain two isometries with orthogonal ranges has a cyclic separating vector. -/
theorem exists_isCyclicSeparating_of_isometries [SeparableSpace H] (M : VonNeumannAlgebra H)
    {s t s' t' : H →L[ℂ] H} (hsM : s ∈ M) (htM : t ∈ M) (hs : star s * s = 1)
    (ht : star t * t = 1) (hst : star s * t = 0) (hsM' : s' ∈ M.commutant)
    (htM' : t' ∈ M.commutant) (hs' : star s' * s' = 1) (ht' : star t' * t' = 1)
    (hst' : star s' * t' = 0) : ∃ Ω, IsCyclicSeparating M Ω := by
  obtain ⟨Ω, h₁, h₂⟩ := ((M.dense_setOf_cyclic hsM htM hs ht hst).inter_of_Gδ
    M.isGδ_setOf_cyclic M.commutant.isGδ_setOf_cyclic
    (M.commutant.dense_setOf_cyclic hsM' htM' hs' ht' hst')).nonempty
  exact ⟨Ω, h₁, h₂⟩

end VonNeumannAlgebra
