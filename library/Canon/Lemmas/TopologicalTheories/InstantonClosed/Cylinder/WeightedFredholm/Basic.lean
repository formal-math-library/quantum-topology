/-
Exponential weights and the shifted end.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndGap
import Mathlib.LinearAlgebra.Isomorphisms
import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Exponential weights and the shifted end

* `FarTopology.InstantonClosed.Cylinder.exists_isEndOperator_shift`: the shifted end.
* `FarTopology.InstantonClosed.Cylinder.IsEndGap.exists_norm_le_exp_atTop`, `…_atBot`: decay.
* `FarTopology.InstantonClosed.Cylinder.IsWeak.expSmul`: an exponential weight moves the term of
  order zero by the derivative of its exponent.
* `FarTopology.InstantonClosed.Cylinder.IsWeak.of_expSmul`: the weight is removed by the opposite
  exponent.
* `FarTopology.InstantonClosed.Cylinder.weightedBounded`: the continuous paths which are bounded
  after multiplication by `exp φ`.
* `FarTopology.InstantonClosed.Cylinder.weightedKernel`: the weighted solutions of the homogeneous
  equation.
* `FarTopology.InstantonClosed.Cylinder.weightedRange`: the right hand sides of the weighted paths.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i A : S →ₗ[ℝ] H}

section End

variable [CompleteSpace H] {b : HilbertBasis ι ℝ H} {lam : ι → ℝ} {e : ι → S}
  {B₁ : H →L[ℝ] H} (hie : ∀ k, i (e k) = b k)
  (hAe : ∀ k, A (e k) + B₁ (b k) = lam k • b k)
  (hsymm : ∀ φ ψ, ⟪A φ, i ψ⟫ = ⟪i φ, A ψ⟫) (hB₁ : ∀ x y, ⟪B₁ x, y⟫ = ⟪x, B₁ y⟫)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

include hie hAe hsymm hB₁ hfin in
/-- **The shifted end.**  An operator with an eigenbasis shifted by a number which is no
eigenvalue has a Green operator. -/
theorem exists_isEndOperator_shift {c : ℝ} (hc : ∀ k, lam k ≠ c) :
    ∃ G, IsEndOperator i A (B₁ - c • ContinuousLinearMap.id ℝ H) G := by
  set T := B₁ - c • ContinuousLinearMap.id ℝ H with hT
  have hTs : ∀ x y, ⟪T x, y⟫ = ⟪x, T y⟫ := fun x y => by
    simp [hT, inner_sub_left, inner_sub_right, real_inner_smul_left, inner_smul_right, hB₁]
  have hT0 : ∀ φ ψ, ⟪(A + T.toLinearMap ∘ₗ i) φ, i ψ⟫ = ⟪i φ, (A + T.toLinearMap ∘ₗ i) ψ⟫ :=
    fun φ ψ => by simp [inner_add_left, inner_add_right, hsymm φ ψ, hTs]
  have hTe : ∀ k, (A + T.toLinearMap ∘ₗ i) (e k) = (lam k - c) • b k := fun k => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, ContinuousLinearMap.coe_coe, hie, hT,
      sub_apply, smul_apply, ContinuousLinearMap.id_apply, sub_smul, ← hAe k]
    abel
  obtain ⟨G, hG⟩ := exists_isEndOperator_diagonal hie hTe hT0 (fun k => sub_ne_zero.2 (hc k))
    fun N => by
      obtain ⟨F, hF⟩ := hfin (N + |c|)
      exact ⟨F, fun k hk => by linarith [hF k hk, abs_sub_abs_le_abs_sub (lam k) c]⟩
  refine ⟨G, IsEndOperator.absorb hTs ?_⟩
  rwa [sub_self]

end End

section Weight

variable {B : ℝ → H →L[ℝ] H} {φ d : ℝ → ℝ} {f v : ℝ → H}

/-- An exponential weight moves the term of order zero by the derivative of its exponent. -/
theorem IsWeak.expSmul (h : IsWeak i A B f v) (hφ : ∀ t, HasDerivAt φ (d t) t) :
    IsWeak i A (fun t => B t - d t • ContinuousLinearMap.id ℝ H)
      (fun t => exp (φ t) • f t) (fun t => exp (φ t) • v t) := by
  convert (h.timeSmul fun t => (hφ t).exp).change fun t => B t - d t • ContinuousLinearMap.id ℝ H
    using 1
  funext t
  simp only [sub_sub_cancel_left, neg_apply, smul_apply, ContinuousLinearMap.id_apply, smul_smul,
    mul_comm (d t)]
  abel

/-- The weight is removed by the opposite exponent. -/
theorem IsWeak.of_expSmul (hφ : ∀ t, HasDerivAt φ (d t) t)
    (h : IsWeak i A (fun t => B t - d t • ContinuousLinearMap.id ℝ H)
      (fun t => exp (φ t) • f t) (fun t => exp (φ t) • v t)) :
    IsWeak i A B f v := by
  have h' := h.expSmul (φ := fun t => -φ t) (d := fun t => -d t) fun t => (hφ t).neg
  simpa [smul_smul, ← exp_add, neg_smul] using h'

/-- The continuous paths which are bounded after multiplication by `exp φ`. -/
def weightedBounded (φ : ℝ → ℝ) : Submodule ℝ (ℝ → H) where
  carrier := {v | Continuous v ∧ ∃ C, ∀ t, ‖exp (φ t) • v t‖ ≤ C}
  zero_mem' := ⟨continuous_const, 0, fun t => by simp⟩
  add_mem' := fun {x y} hx hy => ⟨hx.1.add hy.1, hx.2.choose + hy.2.choose, fun t => by
    rw [Pi.add_apply, smul_add]
    exact (norm_add_le _ _).trans (add_le_add (hx.2.choose_spec t) (hy.2.choose_spec t))⟩
  smul_mem' := fun a x hx => ⟨hx.1.const_smul a, |a| * hx.2.choose, fun t => by
    rw [Pi.smul_apply, smul_comm, norm_smul a, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hx.2.choose_spec t) (abs_nonneg a)⟩

variable (i A B φ) in
/-- The weighted solutions of the homogeneous equation. -/
def weightedKernel : Submodule ℝ (ℝ → H) where
  carrier := {v | v ∈ weightedBounded φ ∧ IsWeak i A B 0 v}
  zero_mem' := ⟨zero_mem _, fun ψ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
  add_mem' := fun {x y} hx hy => ⟨add_mem hx.1 hy.1, by simpa using hx.2.add hy.2⟩
  smul_mem' := fun a x hx => ⟨Submodule.smul_mem _ a hx.1, by simpa using hx.2.smul a⟩

variable (i A B φ) in
/-- The right hand sides of the weighted paths. -/
def weightedRange : Submodule ℝ (ℝ → H) where
  carrier := {f | ∃ v ∈ weightedBounded φ, IsWeak i A B f v}
  zero_mem' := ⟨0, zero_mem _, fun ψ t => by simpa using hasDerivAt_const t (0 : ℝ)⟩
  add_mem' := fun {x y} ⟨u, hu, hx⟩ ⟨w, hw, hy⟩ => ⟨u + w, add_mem hu hw, hx.add hy⟩
  smul_mem' := fun a x ⟨u, hu, hx⟩ => ⟨a • u, Submodule.smul_mem _ a hu, hx.smul a⟩

end Weight

section Gap

variable {B : ℝ → H →L[ℝ] H} {B₀ : H →L[ℝ] H} {μ : ℝ} {f v : ℝ → H}

/-- The end with the shift `-a`, in the form in which a weight `exp (a t)` produces it. -/
theorem IsWeak.expSmul_const (h : IsWeak i A (fun _ => B₀) f v) (a : ℝ) :
    IsWeak i A (fun _ => B₀ + (-a) • ContinuousLinearMap.id ℝ H)
      (fun t => exp (a * t) • f t) (fun t => exp (a * t) • v t) := by
  have h' := h.expSmul (φ := fun t => a * t) (d := fun _ => a) fun t => by
    simpa using (hasDerivAt_id t).const_mul a
  simpa only [sub_eq_add_neg, neg_smul] using h'

/-- A solution at an end which is bounded for one weight in the gap is bounded for every other
one for which its right hand side is. -/
theorem IsEndGap.exists_norm_exp_smul_le (hg : IsEndGap i A B₀ μ) {a b C : ℝ} (ha : |a| < μ)
    (hb : |b| < μ) (h : IsWeak i A (fun _ => B₀) f v) (hfc : Continuous f) (hvc : Continuous v)
    (hva : ∀ t, ‖exp (a * t) • v t‖ ≤ C) (hfa : ∀ t, ‖exp (a * t) • f t‖ ≤ C)
    (hfb : ∀ t, ‖exp (b * t) • f t‖ ≤ C) :
    ∃ C', ∀ t, ‖exp (b * t) • v t‖ ≤ C' := by
  obtain ⟨G, hG⟩ := hg.exists_end (-b) (by rwa [abs_neg])
  let g : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (a * t) • f t) (by fun_prop) C hfa
  let k : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (b * t) • f t) (by fun_prop) C hfb
  let u : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup
    (fun t => exp (a * t) • v t) (by fun_prop) C hva
  have hu : IsWeak i A (fun _ => B₀ + (-a) • ContinuousLinearMap.id ℝ H) g u := h.expSmul_const a
  have heq := hg.eq_exp_smul (-a) (-b) (by rwa [abs_neg]) (by rwa [abs_neg]) g k u (G k) hu
    (hG.isWeak k) fun t => by
      show exp (b * t) • f t = exp ((-a - -b) * t) • exp (a * t) • f t
      rw [smul_smul, ← exp_add]
      ring_nf
  refine ⟨‖G k‖, fun t => ?_⟩
  have : exp (b * t) • v t = G k t := by
    rw [heq t]
    show exp (b * t) • v t = exp ((-a - -b) * t) • exp (a * t) • v t
    rw [smul_smul, ← exp_add]
    ring_nf
  rw [this]
  exact (G k).norm_coe_le_norm t

variable {χ d : ℝ → ℝ} {T : Set ℝ} {a b C : ℝ}

/-- Weighted by `exp (a t)` with the weaker weight on `T`, a product with a bound for `exp (b t)`
is bounded. -/
theorem norm_exp_smul_le_of_le (hw : ∀ t ∈ T, a * t ≤ b * t) {t : ℝ} (ht : t ∈ T) (x : H) :
    ‖exp (a * t) • x‖ ≤ ‖exp (b * t) • x‖ := by
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_exp, abs_exp]
  exact mul_le_mul_of_nonneg_right (exp_le_exp.2 (hw t ht)) (norm_nonneg _)

/-- At one end, cut out by `χ`, a solution bounded for a weight in the gap is bounded for the
stronger weight of the right hand side, when the operator converges that fast. -/
theorem IsEndGap.exists_norm_exp_smul_cut_le (hg : IsEndGap i A B₀ μ) (ha : |a| < μ)
    (hb : |b| < μ) (hχ : ∀ t, HasDerivAt χ (d t) t) (hdc : Continuous d)
    (hχ1 : ∀ t, |χ t| ≤ 1) (hT : ∀ t, t ∉ T → χ t = 0 ∧ d t = 0) (hw : ∀ t ∈ T, a * t ≤ b * t)
    {D K : ℝ} (hD : ∀ t, |d t| * exp ((b - a) * t) ≤ D)
    (hK : ∀ t ∈ T, exp ((b - a) * t) * ‖B t - B₀‖ ≤ K) (hBc : Continuous B)
    (hv : IsWeak i A B f v) (hfc : Continuous f) (hvc : Continuous v)
    (hva : ∀ t ∈ T, ‖exp (a * t) • v t‖ ≤ C) (hfb : ∀ t ∈ T, ‖exp (b * t) • f t‖ ≤ C) :
    ∃ C', ∀ t, ‖exp (b * t) • χ t • v t‖ ≤ C' := by
  have hχc : Continuous χ := continuous_iff_continuousAt.2 fun t => (hχ t).continuousAt
  have hu := (hv.timeSmul hχ).change fun _ => B₀
  set g := fun t => (χ t • f t + d t • v t) + (B₀ - B t) (χ t • v t) with hgdef
  set R := max C 0 + max D 0 * max C 0 + max K 0 * max C 0 with hR
  have hR0 : 0 ≤ R := by positivity
  have hCR : max C 0 ≤ R := by
    nlinarith [le_max_right C 0, le_max_right D 0, le_max_right K 0]
  have hgb : ∀ t, ‖exp (b * t) • g t‖ ≤ R := fun t => by
    by_cases ht : t ∈ T
    · have h0 : exp (b * t) = exp ((b - a) * t) * exp (a * t) := by
        rw [← exp_add]
        ring_nf
      have hv' : ‖exp (a * t) • v t‖ ≤ max C 0 := (hva t ht).trans (le_max_left _ _)
      simp only [hgdef, smul_add]
      refine norm_add₃_le.trans (add_le_add (add_le_add ?_ ?_) ?_)
      · rw [smul_comm, norm_smul, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)).trans
          ((hfb t ht).trans (le_max_left _ _))
      · rw [smul_comm, norm_smul, Real.norm_eq_abs, h0, mul_smul, norm_smul, Real.norm_eq_abs,
          abs_exp, ← mul_assoc]
        exact mul_le_mul ((hD t).trans (le_max_left _ _)) hv' (norm_nonneg _) (le_max_right _ _)
      · rw [← map_smul, smul_comm, map_smul, norm_smul, Real.norm_eq_abs, h0, mul_smul, map_smul,
          norm_smul, Real.norm_eq_abs, abs_exp]
        refine (mul_le_of_le_one_left (by positivity) (hχ1 t)).trans ?_
        refine (mul_le_mul_of_nonneg_left ((B₀ - B t).le_opNorm _) (exp_nonneg _)).trans ?_
        rw [← mul_assoc, norm_sub_rev]
        exact mul_le_mul ((hK t ht).trans (le_max_left _ _)) hv' (norm_nonneg _) (le_max_right _ _)
    · simp [hgdef, (hT t ht).1, (hT t ht).2, hR0]
  refine hg.exists_norm_exp_smul_le (C := R) ha hb hu (by fun_prop) (by fun_prop) (fun t => ?_)
    (fun t => ?_) hgb
  · by_cases ht : t ∈ T
    · rw [smul_comm, norm_smul, Real.norm_eq_abs]
      exact ((mul_le_of_le_one_left (norm_nonneg _) (hχ1 t)).trans
        ((hva t ht).trans (le_max_left _ _))).trans hCR
    · simp [(hT t ht).1, hR0]
  · by_cases ht : t ∈ T
    · exact (norm_exp_smul_le_of_le hw ht _).trans (hgb t)
    · simp [hgdef, (hT t ht).1, (hT t ht).2, hR0]

/-- A continuous function which vanishes outside a compact interval is bounded. -/
theorem exists_norm_le_of_eq_zero {E : Type*} [SeminormedAddCommGroup E] {g : ℝ → E}
    (hg : Continuous g) {p q : ℝ} (h : ∀ t, t < p ∨ q < t → g t = 0) : ∃ D, ∀ t, ‖g t‖ ≤ D := by
  obtain ⟨D, hD⟩ := (isCompact_Icc (a := p) (b := q)).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨max D 0, fun t => ?_⟩
  by_cases ht : p ≤ t ∧ t ≤ q
  · exact (hD t ht).trans (le_max_left _ _)
  · rw [h t ((not_and_or.1 ht).imp not_le.1 not_le.1), norm_zero]
    exact le_max_right _ _

variable {κ K : ℝ}

/-- **Decay at `∞`.**  A solution which grows at most like `exp (a t)` at an end with a gap grows
at most like `exp (b t)`, when its right hand side does and the operator converges fast enough. -/
theorem IsEndGap.exists_norm_le_exp_atTop (hg : IsEndGap i A B₀ μ) (ha : |a| < μ) (hb : |b| < μ)
    (hba : b ≤ a) (hκ : a - b ≤ κ) (hBc : Continuous B)
    (hK : ∀ t, 0 ≤ t → ‖B t - B₀‖ ≤ K * exp (-κ * t)) (hv : IsWeak i A B f v)
    (hfc : Continuous f) (hvc : Continuous v) (hva : ∀ t, 0 ≤ t → ‖v t‖ ≤ C * exp (a * t))
    (hfb : ∀ t, 0 ≤ t → ‖f t‖ ≤ C * exp (b * t)) :
    ∃ C', ∀ t, 0 ≤ t → ‖v t‖ ≤ C' * exp (b * t) := by
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep 0
  have hmul : ∀ {s t : ℝ} {x : H} {R : ℝ}, ‖x‖ ≤ R * exp (s * t) → ‖exp (-s * t) • x‖ ≤ R :=
    fun {s t x R} h => by
      rw [norm_smul, Real.norm_eq_abs, abs_exp, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)]
      rwa [mul_comm] at h
  obtain ⟨D, hD⟩ := exists_norm_le_of_eq_zero
    (g := fun t => |d t| * exp ((-b - -a) * t)) (by fun_prop) (p := 0) (q := 1)
    (fun t ht => by simp [hd0 t (by simpa using ht)])
  obtain ⟨C', hC'⟩ := hg.exists_norm_exp_smul_cut_le (a := -a) (b := -b) (T := Ici 0) (C := C)
    (D := D) (K := |K|) (by rwa [abs_neg]) (by rwa [abs_neg]) hχ hd
    (fun t => abs_le.2 ⟨by linarith [(hχ01 t).1], (hχ01 t).2⟩)
    (fun t ht => ⟨hχ0 t (le_of_not_ge ht), hd0 t (.inl (not_le.1 ht))⟩)
    (fun t (ht : 0 ≤ t) => by nlinarith)
    (fun t => (le_abs_self _).trans (hD t))
    (fun t (ht : 0 ≤ t) => by
      refine (mul_le_mul_of_nonneg_left ((hK t ht).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (exp_nonneg _))) (exp_nonneg _)).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_of_le_one_right (abs_nonneg K) (exp_le_one_iff.2 (by nlinarith)))
    hBc hv hfc hvc (fun t ht => hmul (hva t ht)) (fun t ht => hmul (hfb t ht))
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (f := fun t => exp (-b * t) • v t) (by fun_prop)
  refine ⟨max C' C₁, fun t ht => ?_⟩
  have h : ‖exp (-b * t) • v t‖ ≤ max C' C₁ := by
    rcases le_total t 1 with h | h
    · exact (hC₁ t ⟨ht, h⟩).trans (le_max_right _ _)
    · have := hC' t
      rw [hχ1 t (by linarith), one_smul] at this
      exact this.trans (le_max_left _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_exp, neg_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h
  rwa [mul_comm] at h

/-- **Decay at `-∞`.**  A solution which grows at most like `exp (a |t|)` at an end with a gap
grows at most like `exp (b |t|)`, when its right hand side does and the operator converges fast
enough. -/
theorem IsEndGap.exists_norm_le_exp_atBot (hg : IsEndGap i A B₀ μ) (ha : |a| < μ) (hb : |b| < μ)
    (hba : b ≤ a) (hκ : a - b ≤ κ) (hBc : Continuous B)
    (hK : ∀ t, t ≤ 0 → ‖B t - B₀‖ ≤ K * exp (κ * t)) (hv : IsWeak i A B f v)
    (hfc : Continuous f) (hvc : Continuous v) (hva : ∀ t, t ≤ 0 → ‖v t‖ ≤ C * exp (-a * t))
    (hfb : ∀ t, t ≤ 0 → ‖f t‖ ≤ C * exp (-b * t)) :
    ∃ C', ∀ t, t ≤ 0 → ‖v t‖ ≤ C' * exp (-b * t) := by
  obtain ⟨Cd, hCd, hstep⟩ := exists_step
  obtain ⟨χ, d, hχ, hd, hχ01, hχ0, hχ1, hdC, hd0⟩ := hstep (-1)
  have hmul : ∀ {s t : ℝ} {x : H} {R : ℝ}, ‖x‖ ≤ R * exp (-s * t) → ‖exp (s * t) • x‖ ≤ R :=
    fun {s t x R} h => by
      rw [norm_smul, Real.norm_eq_abs, abs_exp]
      rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm] at h
      exact h
  obtain ⟨D, hD⟩ := exists_norm_le_of_eq_zero
    (g := fun t => |d t| * exp ((b - a) * t)) (by fun_prop) (p := -1) (q := 0)
    (fun t ht => by simp [hd0 t (by simpa using ht)])
  obtain ⟨C', hC'⟩ := hg.exists_norm_exp_smul_cut_le (χ := fun t => 1 - χ t) (d := fun t => -d t)
    (T := Iic 0) (C := C) (D := D) (K := |K|) ha hb (fun t => by simpa using (hχ t).const_sub 1)
    hd.neg (fun t => abs_le.2 ⟨by linarith [(hχ01 t).2], by linarith [(hχ01 t).1]⟩)
    (fun t ht => ⟨by rw [hχ1 t (by linarith [not_le.1 (mt Set.mem_Iic.2 ht)]), sub_self],
      by rw [hd0 t (.inr (by linarith [not_le.1 (mt Set.mem_Iic.2 ht)])), neg_zero]⟩)
    (fun t (ht : t ≤ 0) => by nlinarith)
    (fun t => by simpa using (le_abs_self _).trans (hD t))
    (fun t (ht : t ≤ 0) => by
      refine (mul_le_mul_of_nonneg_left ((hK t ht).trans
        (mul_le_mul_of_nonneg_right (le_abs_self K) (exp_nonneg _))) (exp_nonneg _)).trans ?_
      rw [mul_left_comm, ← exp_add]
      exact mul_le_of_le_one_right (abs_nonneg K) (exp_le_one_iff.2 (by nlinarith)))
    hBc hv hfc hvc (fun t ht => hmul (hva t ht)) (fun t ht => hmul (hfb t ht))
  obtain ⟨C₁, hC₁⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 0)).exists_bound_of_continuousOn
    (f := fun t => exp (b * t) • v t) (by fun_prop)
  refine ⟨max C' C₁, fun t ht => ?_⟩
  have h : ‖exp (b * t) • v t‖ ≤ max C' C₁ := by
    rcases le_total (-1) t with h | h
    · exact (hC₁ t ⟨h, ht⟩).trans (le_max_right _ _)
    · have := hC' t
      rw [hχ0 t h, sub_zero, one_smul] at this
      exact this.trans (le_max_left _ _)
  rw [norm_smul, Real.norm_eq_abs, abs_exp] at h
  rw [neg_mul, exp_neg, ← div_eq_mul_inv, le_div_iff₀ (exp_pos _), mul_comm]
  exact h

end Gap

section Slow

variable {B : ℝ → H →L[ℝ] H} {φ d : ℝ → ℝ} {Bp Bm : H →L[ℝ] H} {cp cm μ κ K : ℝ}

/-- The continuous paths which, multiplied by `exp φ`, grow more slowly than `exp (μ |t|)`. -/
def slowBounded (φ : ℝ → ℝ) (μ : ℝ) : Submodule ℝ (ℝ → H) where
  carrier := {v | Continuous v ∧ ∃ s < μ, ∃ C, ∀ t, ‖exp (φ t) • v t‖ ≤ C * exp (s * |t|)}
  zero_mem' := ⟨continuous_const, μ - 1, by linarith, 0, fun t => by simp⟩
  add_mem' := by
    rintro x y ⟨hx, s, hs, C, hC⟩ ⟨hy, s', hs', C', hC'⟩
    refine ⟨hx.add hy, max s s', max_lt hs hs', max C 0 + max C' 0, fun t => ?_⟩
    rw [Pi.add_apply, smul_add, add_mul]
    refine (norm_add_le _ _).trans (add_le_add ((hC t).trans ?_) ((hC' t).trans ?_)) <;>
      refine mul_le_mul (le_max_left _ _) (exp_le_exp.2
        (mul_le_mul_of_nonneg_right ?_ (abs_nonneg t))) (exp_nonneg _) (le_max_right _ _)
    · exact le_max_left _ _
    · exact le_max_right _ _
  smul_mem' := by
    rintro r x ⟨hx, s, hs, C, hC⟩
    refine ⟨hx.const_smul r, s, hs, |r| * C, fun t => ?_⟩
    rw [Pi.smul_apply, smul_comm, norm_smul, Real.norm_eq_abs, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hC t) (abs_nonneg r)

end Slow

end FarTopology.InstantonClosed.Cylinder
