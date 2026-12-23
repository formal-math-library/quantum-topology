/-
Green operators on short windows of time for a path of symmetric operators that is continuous
relative to each of its values.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingEnd
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.VaryingWeak
import Mathlib.Order.Interval.Set.Infinite

/-!
# Windows for a path of symmetric operators

Let the operators `A t` be symmetric, each with an eigenbasis, and let `A t - A t₀` be small
relative to `A t₀` for `t` near `t₀`.  Symmetry makes the transpose of the difference as small as
the difference, so near each time a multiple of the inclusion gives an equation with a Green
operator: kernel and cokernel of the moving equation have finite dimension once the ends do.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_window_pathOperator`: the window.
* `FarTopology.InstantonClosed.Cylinder.exists_finiteDimensional_solutions_symmetric`,
  `exists_finiteDimensional_cokernel_symmetric`: kernel and cokernel.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H}
  {G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)}

/-- A multiple of the inclusion moves from the operator to the term of order zero. -/
theorem IsPathOperator.absorb_smul {c : ℝ}
    (hG : IsPathOperator i (fun t => A t + c • i) (fun _ => 0) G) :
    IsPathOperator i A (fun _ => c • ContinuousLinearMap.id ℝ H) G := by
  have h : ∀ f v : ℝ → H, IsWeakPath i (fun t => A t + c • i) (fun _ => 0) f v ↔
      IsWeakPath i A (fun _ => c • ContinuousLinearMap.id ℝ H) f v := fun f v => by
    refine forall₂_congr fun φ t => iff_of_eq (congrArg (HasDerivAt _ · t) ?_)
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_apply,
      ContinuousLinearMap.id_apply, zero_apply, inner_zero_left, inner_add_right,
      inner_smul_right, real_inner_smul_left]
    ring
  exact ⟨fun f => (h _ _).1 (hG.isWeak f), fun v hv => hG.eq_zero v ((h _ _).2 hv), hG.exists_low⟩

variable {ι : Type*} {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {e : ι → S} {t₀ : ℝ}
  (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
  (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
  (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A t₀ (e k) = lam k • b k)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

/-- Operators which depend relatively continuously on a parameter are continuous on each test
vector. -/
theorem continuous_apply_of_relative {Y : Type*} [TopologicalSpace Y] {A : Y → S →ₗ[ℝ] H}
    (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖)) (φ : S) :
    Continuous fun t => A t φ :=
  continuous_iff_continuousAt.2 fun s => Metric.tendsto_nhds.2 fun ε hε =>
    (hrel s (ε / (‖A s φ‖ + ‖i φ‖ + 1)) (by positivity)).mono fun t ht => by
      rw [dist_eq_norm]
      refine (ht φ).trans_lt ?_
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      exact mul_lt_mul_of_pos_left (lt_add_one _) hε

include hfin in
/-- A shift by which the eigenvalues stay away from zero. -/
theorem exists_shift_gap :
    ∃ c μ : ℝ, c ∈ Icc (0 : ℝ) 1 ∧ 0 < μ ∧ μ ≤ 1 ∧ ∀ k, μ ≤ |lam k + c| := by
  classical
  obtain ⟨F, hF⟩ := hfin 2
  obtain ⟨c, hc, hcF⟩ := (Ioo_infinite (zero_lt_one' ℝ)).exists_notMem_finset
    (F.image fun k => -lam k)
  refine ⟨c, ((F.image fun k => |lam k + c|) ∪ {1}).min' (by simp), Ioo_subset_Icc_self hc, ?_,
    Finset.min'_le _ _ (by simp), fun k => ?_⟩
  · refine (Finset.lt_min'_iff _ _).2 fun x hx => ?_
    rcases Finset.mem_union.1 hx with h | h
    · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 h
      exact abs_pos.2 fun h0 => hcF (Finset.mem_image.2 ⟨k, hk, by linarith⟩)
    · rw [Finset.mem_singleton.1 h]
      exact zero_lt_one
  · by_cases hk : k ∈ F
    · exact Finset.min'_le _ _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hk))
    · refine (Finset.min'_le _ 1 (by simp)).trans ?_
      have := hF k hk
      have := abs_sub (lam k + c) c
      rw [add_sub_cancel_right, abs_of_nonneg hc.1.le] at this
      linarith [hc.2]

variable [CompleteSpace H]

include hsymm hrel hie hAe hfin in
/-- **The window.**  Near `t₀` the path agrees with one that has a Green operator. -/
theorem exists_window_pathOperator :
    ∃ η > 0, ∃ (A' : ℝ → S →ₗ[ℝ] H) (B' : ℝ →ᵇ (H →L[ℝ] H))
      (G : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)), IsPathOperator i A' B' G ∧
        ∀ t, |t - t₀| < η → A t = A' t := by
  obtain ⟨c, μ, hc, hμ, hμ1, hgap⟩ := exists_shift_gap hfin
  set K := 1 + 2 / μ with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 (hrel t₀ (1 / (4 * K)) (by positivity))
  set s : ℝ → ℝ := fun t => max (t₀ - r / 2) (min (t₀ + r / 2) t) with hs
  have hsc : Continuous s := by fun_prop
  have hsr : ∀ t, dist (s t) t₀ < r := fun t => by
    rw [Real.dist_eq, abs_lt]
    constructor
    · linarith [le_max_left (t₀ - r / 2) (min (t₀ + r / 2) t)]
    · linarith [max_le (by linarith : t₀ - r / 2 ≤ t₀ + r / 2) (min_le_left (t₀ + r / 2) t)]
  set Q : ℝ → ι → H := fun t k => A (s t) (e k) - A t₀ (e k) with hQ
  have hsum : ∀ (F : Finset ι) (a : ι → ℝ) (w : ι → ℝ),
      ‖∑ k ∈ F, (w k * a k) • b k‖ ^ 2 = ∑ k ∈ F, (w k * a k) ^ 2 := fun F a w => by
    rw [← real_inner_self_eq_norm_sq, b.orthonormal.inner_sum]
    simp [sq]
  have hbound : ∀ t (F : Finset ι) (a : ι → ℝ),
      ‖∑ k ∈ F, a k • Q t k‖ ^ 2 ≤ (1 / 4) ^ 2 * ∑ k ∈ F, ((lam k + c) * a k) ^ 2 := fun t F a => by
    set S₀ := ∑ k ∈ F, ((lam k + c) * a k) ^ 2
    have hS0 : 0 ≤ S₀ := Finset.sum_nonneg fun k _ => sq_nonneg _
    have hle : ∀ (w : ι → ℝ) (L : ℝ), 0 ≤ L → (∀ k, |w k| ≤ L * |lam k + c|) →
        ‖∑ k ∈ F, (w k * a k) • b k‖ ≤ L * √S₀ := fun w L hL hw => by
      refine (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
      rw [hsum, mul_pow, sq_sqrt hS0, Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [mul_pow, mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← mul_pow]
      exact sq_le_sq.2 (by rw [abs_mul, abs_of_nonneg hL]; exact hw k)
    set x := ∑ k ∈ F, a k • e k with hx
    have h1 : ‖A t₀ x‖ ≤ (1 + 1 / μ) * √S₀ := by
      rw [hx, map_sum, show ∑ k ∈ F, A t₀ (a k • e k) = ∑ k ∈ F, (lam k * a k) • b k from
        Finset.sum_congr rfl fun k _ => by rw [map_smul, hAe, smul_smul, mul_comm]]
      refine hle lam _ (by positivity) fun k => ?_
      have h := abs_sub (lam k + c) c
      rw [add_sub_cancel_right, abs_of_nonneg hc.1] at h
      rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
      linarith [(one_le_div hμ).2 (hgap k), hc.2]
    have h2 : ‖i x‖ ≤ 1 / μ * √S₀ := by
      rw [hx, map_sum, show ∑ k ∈ F, i (a k • e k) = ∑ k ∈ F, ((1 : ℝ) * a k) • b k from
        Finset.sum_congr rfl fun k _ => by rw [map_smul, hie, one_mul]]
      refine hle (fun _ => 1) _ (by positivity) fun k => ?_
      rw [abs_one, div_mul_eq_mul_div, one_mul]
      exact (one_le_div hμ).2 (hgap k)
    have h3 : ‖∑ k ∈ F, a k • Q t k‖ ≤ 1 / 4 * √S₀ := by
      rw [show ∑ k ∈ F, a k • Q t k = A (s t) x - A t₀ x by
        simp [hQ, hx, map_sum, smul_sub, Finset.sum_sub_distrib]]
      refine ((hball (hsr t)) x).trans ((mul_le_mul_of_nonneg_left (add_le_add h1 h2)
        (by positivity)).trans_eq ?_)
      rw [hK]
      field_simp
      ring
    exact (pow_le_pow_left₀ (norm_nonneg _) h3 2).trans_eq (by rw [mul_pow, sq_sqrt hS0])
  have hT : IsSmallTerm b (fun k => lam k + c) Q (1 / 4) := by
    refine ⟨fun k => ?_, fun t F G a => ?_, fun t F a => hbound t F a⟩
    · exact ((continuous_apply_of_relative hrel (e k)).comp hsc).sub continuous_const
    · refine le_trans (le_of_eq ?_) ((sum_inner_sq_le (b := b) G
        (∑ k ∈ F, a k • Q t k)).trans (hbound t F a))
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [inner_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [inner_smul_right]
      simp only [hQ, inner_sub_left, inner_sub_right, ← hie, hsymm]
  obtain ⟨G, hG1, hG2, hG3⟩ := exists_isWeakPath_green (A₀ := A t₀ + c • i)
    (A := fun t => A (s t) + c • i) hie
    (fun k => by simp [hie, hAe, add_smul])
    (fun φ ψ => by simp [inner_add_left, inner_add_right, hsymm, inner_smul_right,
      real_inner_smul_left])
    (fun t k => by
      simp only [hQ, LinearMap.add_apply, LinearMap.smul_apply, hie, hAe, add_smul]
      abel)
    (fun t k => ⟨A (s t) (e k) + c • b k, fun φ => by
      simp [← hie, inner_add_left, inner_add_right, hsymm, inner_smul_right,
        real_inner_smul_left]⟩)
    hT (by norm_num) hμ hgap fun N => by
      obtain ⟨F, hF⟩ := hfin (N + 1)
      refine ⟨F, fun k hk => ?_⟩
      have := abs_sub (lam k + c) c
      rw [add_sub_cancel_right, abs_of_nonneg hc.1] at this
      linarith [hF k hk, hc.2]
  refine ⟨r / 2, half_pos hr, fun t => A (s t),
    BoundedContinuousFunction.const ℝ (c • ContinuousLinearMap.id ℝ H), G,
    IsPathOperator.absorb_smul ⟨hG1, hG2, hG3⟩, fun t ht => ?_⟩
  rw [abs_lt] at ht
  show A t = A (s t)
  rw [hs]
  simp only [min_eq_right (by linarith : t ≤ t₀ + r / 2),
    max_eq_right (by linarith : t₀ - r / 2 ≤ t)]

section Ends

variable {a : ℝ} {Ap Am : S →ₗ[ℝ] H} {B : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}
  {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} (hp : IsEndOperator i Ap Bp Gp)
  (hm : IsEndOperator i Am Bm Gm) (hAp : ∀ t, a ≤ t → A t = Ap) (hAm : ∀ t, t ≤ -a → A t = Am)
  (hBp : ∀ η > 0, ∃ c, ∀ t, c ≤ t → ‖B t - Bp‖ ≤ η)
  (hBm : ∀ η > 0, ∃ c, ∀ t, t ≤ -c → ‖B t - Bm‖ ≤ η)
  (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
    (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
      ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)

include hsymm hrel hp hm hAp hAm hBp hBm heig in
/-- **The kernel** of a relatively continuous path of symmetric operators with ends. -/
theorem exists_finiteDimensional_solutions_symmetric :
    ∃ K : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ K ∧
      ∀ v : ℝ →ᵇ H, IsWeakPath i A B 0 v → v ∈ K :=
  exists_finiteDimensional_solutions_moving hp hm hAp hAm hBp hBm fun t _ =>
    let ⟨_, _, _, _, hie, hAe, hfin⟩ := heig t
    exists_window_pathOperator hsymm hrel hie hAe hfin

include hsymm hrel hp hm hAp hAm hBp hBm heig in
/-- **The cokernel** of a relatively continuous path of symmetric operators with ends. -/
theorem exists_finiteDimensional_cokernel_symmetric :
    ∃ V : Submodule ℝ (ℝ →ᵇ H), FiniteDimensional ℝ V ∧
      ∀ f : ℝ →ᵇ H, ∃ v g : ℝ →ᵇ H, IsWeakPath i A B g v ∧ f - g ∈ V :=
  exists_finiteDimensional_cokernel_moving hp hm hAp hAm hBp hBm fun t _ =>
    let ⟨_, _, _, _, hie, hAe, hfin⟩ := heig t
    exists_window_pathOperator hsymm hrel hie hAe hfin

end Ends

end FarTopology.InstantonClosed.Cylinder
