/-
Bounded weak solutions on the cylinder lie in every order and are smooth in time.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BoundedSmooth
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EndOperator
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Regularity on the cylinder

An order of a scale is the image of an injective operator `R` that is diagonal in the eigenbasis of
`A`.  Off a wide window of the spectrum the equation `v' + A v + B v = f` is a contraction in order
zero and in that order alike, and the finitely many modes of the window lie in every order.  So a
bounded solution with right hand side in an order lies in it, and the equation then gives its
derivatives in time, whatever `B` is.

## Main results

* `FarTopology.InstantonClosed.Cylinder.isWeak_lift_iff`: the equation in an order.
* `FarTopology.InstantonClosed.Cylinder.exists_lift`: the gain of orders.
* `FarTopology.InstantonClosed.Cylinder.exists_smooth_lift`: smoothness in every order.
-/

open Set Filter Topology Real
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {ι S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {b : HilbertBasis ι ℝ H} {lam ρ : ι → ℝ} {i A : S →ₗ[ℝ] H} {e : ι → S}

/-- Vectors with the same coefficients are equal. -/
theorem ext_inner {x y : H} (h : ∀ k, ⟪b k, x⟫ = ⟪b k, y⟫) : x = y :=
  sub_eq_zero.1 (norm_le_zero_iff.1 (norm_le_of_sum_sq_le (b := b) le_rfl fun F => by
    simp [inner_sub_right, h]))

/-- Removing finitely many modes shortens a vector. -/
theorem norm_sub_cut_le_norm (F : Finset ι) (x : H) : ‖x - cut b F x‖ ≤ ‖x‖ := by
  classical
  refine norm_le_of_sum_sq_le (b := b) (norm_nonneg _) fun K => ?_
  refine (Finset.sum_le_sum fun k _ => ?_).trans (sum_inner_sq_le (b := b) K x)
  rw [inner_sub_right, inner_cut]
  split_ifs <;> simp [sq_nonneg]

/-- A path is smooth from its weak derivative, tested after an injective operator. -/
theorem hasDerivAt_of_weak [CompleteSpace H] (hdense : DenseRange i) {L : H →L[ℝ] H}
    (hL : Function.Injective L) {u g : ℝ → H} (hg : Continuous g)
    (h : ∀ φ t, HasDerivAt (fun s => ⟪L (u s), i φ⟫) ⟪L (g t), i φ⟫ t) (t : ℝ) :
    HasDerivAt u (g t) t := by
  set V := fun s => u 0 + ∫ r in (0 : ℝ)..s, g r with hV
  have hVd : ∀ s, HasDerivAt V (g s) s := fun s =>
    ((hg.integral_hasStrictDerivAt 0 s).hasDerivAt).const_add _
  have hVc : Continuous V := continuous_iff_continuousAt.2 fun s => (hVd s).continuousAt
  have heq : ∀ s, u s = V s := fun s =>
    hL (sub_eq_zero.1 (hdense.eq_zero_of_inner_left ℝ fun φ => by
    have hd : ∀ r, HasDerivAt (fun r => ⟪L (u r) - L (V r), i φ⟫) 0 r := fun r => by
      simp only [inner_sub_left]
      refine ((h φ r).sub ((L.hasFDerivAt.comp_hasDerivAt r (hVd r)).inner ℝ
        (hasDerivAt_const r (i φ)))).congr_deriv ?_
      simp
    have := is_const_of_deriv_eq_zero (fun r => (hd r).differentiableAt) (fun r => (hd r).deriv) s 0
    simpa [hV] using this))
  rw [show u = V from funext heq]
  exact hVd t

/-- **The equation in an order.**  Let a symmetric operator `L` map the test vectors and their
images under `A` to all test vectors and their images, by `σ`.  Then a path solves with a lifted
term of order zero exactly if its image solves with the term itself. -/
theorem isWeak_lift_iff {L : H →L[ℝ] H} (hL : ∀ x y, ⟪L x, y⟫ = ⟪x, L y⟫) {σ : S → S}
    (hσ : Function.Surjective σ) (hi : ∀ φ, i (σ φ) = L (i φ)) (hA : ∀ φ, A (σ φ) = L (A φ))
    {B B' : ℝ → H →L[ℝ] H} (hB : ∀ t x, L (B' t x) = B t (L x)) {f v : ℝ → H} :
    IsWeak i A B' f v ↔ IsWeak i A B (fun t => L (f t)) fun t => L (v t) := by
  refine ⟨fun h φ t => ?_, fun h φ t => ?_⟩
  · have h' := h (σ φ) t
    simp only [hi, hA, ← hL, hB] at h'
    exact h'
  · obtain ⟨φ, rfl⟩ := hσ φ
    have h' := h φ t
    simp only [← hB, hL, ← hi, ← hA] at h'
    exact h'

variable (hie : ∀ k, i (e k) = b k) (hAe : ∀ k, A (e k) = lam k • b k)
  (hfin : ∀ N, ∃ F : Finset ι, ∀ k ∉ F, N ≤ |lam k|)

include hie hAe hfin in
/-- **Gain of orders.**  A bounded solution whose right hand side and whose term of order zero
lie in the order of `R` lies in it. -/
theorem exists_lift [CompleteSpace H] {R : H →L[ℝ] H} (hR : Function.Injective R)
    (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫) {B B' : ℝ →ᵇ (H →L[ℝ] H)}
    (hB : ∀ t x, R (B' t x) = B t (R x)) {v f f' : ℝ →ᵇ H} (hf : ∀ t, R (f' t) = f t)
    (hv : IsWeak i A B f v) : ∃ v' : ℝ →ᵇ H, ∀ t, R (v' t) = v t := by
  classical
  set N := 4 * (‖B‖ + ‖B'‖ + 1) with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨F, hF⟩ := hfin N
  set lam' := fun k => if k ∈ F then N else lam k with hlam'
  have hgap : ∀ k, N ≤ |lam' k| := fun k => by
    simp only [hlam']
    split_ifs with h
    exacts [le_abs_self N, hF k h]
  have hfin' : ∀ M, ∃ K : Finset ι, ∀ k ∉ K, M ≤ |lam' k| := fun M => by
    obtain ⟨K, hK⟩ := hfin M
    refine ⟨K ∪ F, fun k hk => ?_⟩
    rw [Finset.notMem_union] at hk
    simpa only [hlam', if_neg hk.2] using hK k hk.1
  set G := diagGreen (b := b) hN0 hgap hfin'
  have hGn : ‖G‖ ≤ 2 / N := LinearMap.mkContinuous_norm_le _ (by positivity) _
  set Q : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) :=
    mulOp (BoundedContinuousFunction.const ℝ (ContinuousLinearMap.id ℝ H - cut b F)) with hQ'
  have hQ : ∀ (g : ℝ →ᵇ H) t, Q g t = g t - cut b F (g t) := fun g t => by simp [hQ']
  have hQn : ‖Q‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun g =>
    (BoundedContinuousFunction.norm_le (by positivity)).2 fun t => by
      rw [hQ, one_mul]
      exact (norm_sub_cut_le_norm F _).trans (g.norm_coe_le_norm t)
  set RR : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) := mulOp (BoundedContinuousFunction.const ℝ R) with hRR'
  have hRR : ∀ (g : ℝ →ᵇ H) t, RR g t = R (g t) := fun g t => rfl
  have hGR : ∀ g, G (RR g) = RR (G g) := fun g => by
    refine IsSolution.ext hN0 hgap (isSolution_diagGreen hN0 hgap hfin' (RR g)) fun k t => ?_
    simp only [hRR, hρ]
    exact ((isSolution_diagGreen hN0 hgap hfin' g k t).const_mul (ρ k)).congr_deriv (by ring)
  have hQR : ∀ g, Q (RR g) = RR (Q g) := fun g => BoundedContinuousFunction.ext fun t => by
    simp only [hQ, hRR, map_sub]
    refine congrArg (R (g t) - ·) (ext_inner (b := b) fun k => ?_)
    rw [inner_cut, hρ, hρ, inner_cut]
    split_ifs <;> ring
  have hBR : ∀ g, mulOp B (RR g) = RR (mulOp B' g) := fun g =>
    BoundedContinuousFunction.ext fun t => by simp [hRR, hB]
  -- the low modes
  have hρ0 : ∀ k, ρ k ≠ 0 := fun k h0 => by
    have h1 : R (b k) = 0 := ext_inner (b := b) fun j => by
      rw [hρ, inner_zero_right, orthonormal_iff_ite.1 b.orthonormal]
      split_ifs with hj
      · rw [hj, h0, zero_mul]
      · rw [mul_zero]
    exact b.orthonormal.ne_zero k (hR (h1.trans (map_zero R).symm))
  set P : H →L[ℝ] H := ∑ k ∈ F, ((ρ k)⁻¹ • innerSL ℝ (b k)).smulRight (b k) with hP
  have hRP : ∀ x, R (P x) = cut b F x := fun x => ext_inner (b := b) fun j => by
    rw [hρ, inner_cut, hP]
    simp [inner_sum, inner_smul_right, orthonormal_iff_ite.1 b.orthonormal,
      mul_left_comm (ρ j)]
    split_ifs with hj
    · rw [← mul_assoc, inv_mul_cancel₀ (hρ0 j), one_mul]
    · rfl
  set w' := mulOp (BoundedContinuousFunction.const ℝ P) v
  set w := mulOp (BoundedContinuousFunction.const ℝ (cut b F)) v
  have hw : RR w' = w := BoundedContinuousFunction.ext fun t => by simp [hRR, w, w', hRP]
  -- the high modes
  set q := v - w
  have hsol : IsSolution b lam (fun t => f t + (0 - B t) (v t)) v :=
    IsWeak.isSolution hie hAe (hv.change fun _ => 0)
  have hq : q = G (Q (f - mulOp B v)) := by
    refine IsSolution.ext hN0 hgap (f := Q (f - mulOp B v)) (fun k t => ?_)
      (isSolution_diagGreen hN0 hgap hfin' _)
    simp only [q, w, BoundedContinuousFunction.coe_sub, Pi.sub_apply, mulOp_apply,
      BoundedContinuousFunction.const_apply, inner_sub_right, inner_cut, hQ, hlam']
    by_cases hk : k ∈ F
    · simpa [hk] using hasDerivAt_const t (0 : ℝ)
    · simpa [hk, inner_sub_right, inner_add_right, sub_eq_add_neg] using hsol k t
  set T' := G ∘L Q ∘L mulOp B'
  set T := G ∘L Q ∘L mulOp B
  have hsmall : ∀ (C : ℝ →ᵇ (H →L[ℝ] H)), ‖C‖ ≤ ‖B‖ + ‖B'‖ → ‖G ∘L Q ∘L mulOp C‖ ≤ 1 / 2 :=
    fun C hC => by
      refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul hGn
        ((ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul hQn
          ((norm_mulOp_le C).trans hC) (norm_nonneg (mulOp C)) zero_le_one))
        (norm_nonneg (Q ∘L mulOp C)) (by positivity)).trans ?_)
      rw [div_mul_eq_mul_div, div_le_iff₀ hN0]
      linarith [norm_nonneg B, norm_nonneg B']
  have hT' : ‖-T'‖ < 1 := by
    rw [ContinuousLinearMap.opNorm_neg]
    linarith [hsmall B' (le_add_of_nonneg_left (norm_nonneg B))]
  set U := Units.oneSub (-T') hT'
  set r := G (Q (f' - mulOp B' w')) with hr
  set q' := (↑U⁻¹ : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)) r
  have hq' : q' + T' q' = r := by
    have h := congrArg (fun L : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H) => L r) U.mul_inv
    simpa [U, q', mul_apply_eq_comp] using h
  have hfR : RR f' = f := BoundedContinuousFunction.ext fun t => hf t
  have h2 : RR q' + T (RR q') = G (Q (f - mulOp B w)) := by
    have h3 : T (RR q') = RR (T' q') := by
      simp only [T, T', ContinuousLinearMap.comp_apply, hBR, hQR, hGR]
    rw [h3, ← map_add, hq', hr, ← hGR, ← hQR, map_sub, hfR, ← hBR, hw]
  have h1 : q + T q = G (Q (f - mulOp B w)) := by
    nth_rewrite 1 [hq]
    simp only [T, ContinuousLinearMap.comp_apply, q, ← map_add]
    congr 2
    rw [map_sub]
    abel
  have heq : RR q' = q := by
    refine sub_eq_zero.1 (norm_le_zero_iff.1 ?_)
    set d := RR q' - q
    have hd : d + T d = 0 := by
      simp only [d, map_sub]
      rw [sub_add_sub_comm, h2, h1, sub_self]
    have h3 : ‖d‖ ≤ 1 / 2 * ‖d‖ := by
      conv_lhs => rw [eq_neg_of_add_eq_zero_left hd, norm_neg]
      exact (T.le_opNorm d).trans (mul_le_mul_of_nonneg_right
        (hsmall B (le_add_of_nonneg_right (norm_nonneg B'))) (norm_nonneg d))
    linarith
  refine ⟨w' + q', fun t => ?_⟩
  have h := congrArg (fun g : ℝ →ᵇ H => g t) (congrArg₂ (· + ·) hw heq)
  simpa [q, hRR] using h

include hie hAe hfin in
/-- **Smoothness.**  With a right hand side and a term of order zero that are bounded smooth in
every high order, a bounded solution is bounded smooth in every order. -/
theorem exists_smooth_lift [CompleteSpace H] (hdense : DenseRange i) {R M : H →L[ℝ] H}
    (hR : Function.Injective R) (hρ : ∀ k x, ⟪b k, R x⟫ = ρ k * ⟪b k, x⟫)
    (hMR : ∀ x, R (M x) = M (R x)) (hM : ∀ y φ, ⟪M y, i φ⟫ = ⟪R y, A φ⟫) {k₀ : ℕ}
    {B : ℝ →ᵇ (H →L[ℝ] H)} {Bs : ℕ → ℝ → H →L[ℝ] H}
    (hBs : ∀ n, k₀ ≤ n → ∀ j, IsBddSmooth j (Bs n))
    (hB : ∀ n, k₀ ≤ n → ∀ t x, (R ^ n) (Bs n t x) = B t ((R ^ n) x))
    {f v : ℝ →ᵇ H} {fs : ℕ → ℝ → H} (hfs : ∀ n j, IsBddSmooth j (fs n))
    (hf : ∀ n t, (R ^ n) (fs n t) = f t) (hv : IsWeak i A B f v) (n : ℕ) :
    ∃ u : ℝ → H, (∀ t, (R ^ n) (u t) = v t) ∧ ∀ j, IsBddSmooth j u := by
  have hinj : ∀ m, Function.Injective (R ^ m : H →L[ℝ] H) := fun m => by
    induction m with
    | zero => exact fun a b h => h
    | succ m ih =>
      intro x y h
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp] at h
      exact ih (hR h)
  have hpow : ∀ m k x, ⟪b k, (R ^ m) x⟫ = ρ k ^ m * ⟪b k, x⟫ := fun m k => by
    induction m with
    | zero => simp
    | succ m ih => intro x; rw [pow_succ' R, mul_apply_eq_comp, hρ, ih, pow_succ']; ring
  have hMpow : ∀ m x, (R ^ m) (M x) = M ((R ^ m) x) := fun m => by
    induction m with
    | zero => exact fun x => rfl
    | succ m ih => intro x; rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih, hMR]
  have hdown : ∀ m (u : ℝ → H), (∀ t, (R ^ (m + k₀)) (u t) = v t) →
      ∀ t, (R ^ m) ((R ^ k₀) (u t)) = v t := fun m u hu t => by
    rw [← mul_apply_eq_comp, ← pow_add, hu]
  have main : ∀ j m, ∃ u : ℝ → H, (∀ t, (R ^ m) (u t) = v t) ∧ IsBddSmooth j u := by
    intro j
    induction j with
    | zero =>
      intro m
      obtain ⟨Cb, hCb⟩ := (hBs (m + k₀) (Nat.le_add_left k₀ m) 0).exists_bound
      obtain ⟨Cf, hCf⟩ := (hfs (m + k₀) 0).exists_bound
      obtain ⟨v', hv'⟩ := exists_lift hie hAe hfin (hinj (m + k₀)) (hpow (m + k₀))
        (B' := BoundedContinuousFunction.ofNormedAddCommGroup (Bs (m + k₀))
          (hBs (m + k₀) (Nat.le_add_left k₀ m) 0).continuous Cb hCb)
        (fun t x => hB (m + k₀) (Nat.le_add_left k₀ m) t x)
        (f' := BoundedContinuousFunction.ofNormedAddCommGroup (fs (m + k₀))
          (hfs (m + k₀) 0).continuous Cf hCf) (hf (m + k₀)) hv
      exact ⟨fun t => (R ^ k₀) (v' t), hdown m v' hv',
        IsBddSmooth.map (j := 0) ⟨v'.continuous, ‖v'‖, v'.norm_coe_le_norm⟩ (R ^ k₀)⟩
    | succ j ih =>
      intro m
      obtain ⟨u, hu, huj⟩ := ih (m + k₀)
      obtain ⟨u₁, hu₁, hu₁j⟩ := ih (m + k₀ + 1)
      have hBm := hBs (m + k₀) (Nat.le_add_left k₀ m) j
      set g := fun t => fs (m + k₀) t - M (u₁ t) - Bs (m + k₀) t (u t)
      have hg : IsBddSmooth j g := ((hfs (m + k₀) j).sub (hu₁j.map M)).sub (hBm.clmApply huj)
      have hd : ∀ t, HasDerivAt u (g t) t := hasDerivAt_of_weak hdense (hinj (m + k₀))
        hg.continuous fun φ t => by
          simp only [hu]
          refine (hv φ t).congr_deriv ?_
          simp only [g, map_sub, inner_sub_left, hf, hMpow, hM,
            hB (m + k₀) (Nat.le_add_left k₀ m), hu]
          rw [← mul_apply_eq_comp R, ← pow_succ', hu₁]
      exact ⟨fun t => (R ^ k₀) (u t), hdown m u hu,
        IsBddSmooth.map (j := j + 1) ⟨huj.exists_bound, g, hd, hg⟩ (R ^ k₀)⟩
  obtain ⟨u, hu, -⟩ := main 0 n
  refine ⟨u, hu, fun j => ?_⟩
  obtain ⟨u', hu', hj⟩ := main j n
  rwa [show u = u' from funext fun t => hinj n ((hu t).trans (hu' t).symm)]

end FarTopology.InstantonClosed.Cylinder
