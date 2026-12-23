/-
Adjoint solutions of an equation bordered by a column of a parameter and one function.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.BorderedOpen
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.MovingCokernel
import Mathlib.MeasureTheory.Function.StronglyMeasurable.Inner

/-!
# The adjoint of an equation bordered by a parameter

Let the moving equation with a column `col` of a parameter, bordered by the function
`b τ + ∫ ⟪q, v⟫`, be solvable with values bounded by `c`.  For a functional
`(τ, v) ↦ ∫ ⟪g, v⟫ + σ τ` the value on the solution of the bordered equation is the pairing of the
right hand side with a solution of the reversed equation: its right hand side is `g` up to a
multiple `m` of the test path `q`, its pairing with the column is `σ - b m`, and its integral is
bounded by `c` times that of `g` and `σ`.  With `g = 0`, `σ = 1` this is the row of the parameter,
with `σ = 0` a row which does not see the parameter, whether or not the parameter moves along the
line of solutions.  Where the equation with the column has only one solution, no function is
needed and the test path drops out.

## Main results

* `FarTopology.InstantonClosed.integral_inner_eq_of_forced`: the pairing identity.
* `FarTopology.InstantonClosed.exists_reversed_of_functional`: a functional as a solution.
* `FarTopology.InstantonClosed.exists_adjoint_of_parameter`: the adjoint solutions.
* `FarTopology.InstantonClosed.exists_adjoint_of_unique`: those of an equation without kernel.
* `FarTopology.InstantonClosed.exists_bound_of_column_line`: the bordered equation from a line of
  solutions with the parameter.
* `FarTopology.InstantonClosed.exists_bound_of_column_unique`: the equation without kernel.
-/

open Set Filter Topology Module MeasureTheory
open scoped RealInnerProductSpace BoundedContinuousFunction

noncomputable section

namespace FarTopology.InstantonClosed

open Cylinder

variable {S H : Type*} [AddCommGroup S] [Module ℝ S] [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] {i : S →ₗ[ℝ] H} {A : ℝ → S →ₗ[ℝ] H} {B B' : ℝ → H →L[ℝ] H}

/-- The bounded paths pair integrably with the integrable ones. -/
theorem integrable_inner_bounded {g : ℝ → H} (hg : Integrable g) (v : ℝ →ᵇ H) :
    Integrable fun t => ⟪g t, v t⟫ :=
  (hg.norm.const_mul ‖v‖).mono' (hg.aestronglyMeasurable.inner v.continuous.aestronglyMeasurable)
    (.of_forall fun t => (norm_inner_le_norm _ _).trans
      ((mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t) (norm_nonneg _)).trans_eq (mul_comm _ _)))

/-- **The pairing identity.**  A decaying solution of the reversed equation in the norm, with
right hand side `h`, pairs with the right hand side of a bounded solution as the solution with
`h`. -/
theorem integral_inner_eq_of_forced (hadj : ∀ t p q, ⟪B' t p, q⟫ = ⟪p, B (-t) q⟫) {z h : ℝ → H}
    {κ : ℝ} (hκ : 0 < κ) (hd : IsDecayingPath κ z) {w : ℝ → S} (hw : ∀ t, i (w t) = z t)
    (hz : ∀ t, HasDerivAt z (h t - (A (-t) (w t) + B' t (z t))) t)
    (hh : Integrable fun t => h (-t)) {f v : ℝ →ᵇ H} (hv : IsWeakPath i A B f v) :
    ∫ t, ⟪f t, z (-t)⟫ = ∫ t, ⟪h (-t), v t⟫ := by
  have hc : Continuous z := continuous_iff_continuousAt.2 fun t => (hz t).continuousAt
  have hderiv : ∀ t, HasDerivAt (fun s => ⟪v s, z (-s)⟫)
      (⟪f t, z (-t)⟫ - ⟪h (-t), v t⟫) t := fun t => by
    have hr : HasDerivAt (fun s => i (w (-s)))
        (A t (w (-t)) + B' (-t) (z (-t)) - h (-t)) t := by
      have h' := (hz (-t)).scomp t (hasDerivAt_neg t)
      simpa [Function.comp_def, hw, add_comm] using h'
    have h' := hv.hasDerivAt_inner v.continuous (w := fun s => w (-s)) hr
    simp only [hw] at h'
    refine h'.congr_deriv ?_
    rw [inner_sub_right, inner_add_right, real_inner_comm (B' (-t) (z (-t))) (v t), hadj, neg_neg,
      real_inner_comm (B t (v t)) (z (-t)), real_inner_comm (h (-t)) (v t)]
    ring
  have hfi := integrable_inner_reverse hc hκ hd f
  have hhi := integrable_inner_bounded hh v
  obtain ⟨D, hD⟩ := hd.reverse
  have hlim : ∀ {l : Filter ℝ}, Tendsto (fun t => |t|) l atTop →
      Tendsto (fun t => ⟪v t, z (-t)⟫) l (𝓝 0) := fun {l} hl => by
    refine squeeze_zero_norm (a := fun t => ‖v‖ * (D * Real.exp (-κ * |t|))) (fun t => ?_) ?_
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (v.norm_coe_le_norm t) (hD t) (norm_nonneg _) (norm_nonneg _))
    · simpa using ((Real.tendsto_exp_atBot.comp
        (hl.const_mul_atTop_of_neg (neg_neg_iff_pos.2 hκ))).const_mul D).const_mul ‖v‖
  rw [← sub_eq_zero, ← integral_sub hfi hhi]
  rw [integral_of_hasDerivAt_of_tendsto hderiv (hfi.sub hhi) (hlim tendsto_abs_atBot_atTop)
    (hlim tendsto_abs_atTop_atTop), sub_zero]

variable [CompleteSpace H] {D D' : ℝ →ᵇ (H →L[ℝ] H)} {Bp Bm : H →L[ℝ] H}
  {Gp Gm : (ℝ →ᵇ H) →L[ℝ] (ℝ →ᵇ H)} {a c₁ : ℝ}

/-- **A functional as a solution of the reversed equation.**  A bounded linear functional of
right hand sides whose value on the right hand side of a bounded solution is the pairing of the
solution with `h` is the pairing with a solution of the reversed equation with right hand side
`h`, of integral at most the bound of the functional. -/
theorem exists_reversed_of_functional (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
    (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
    (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    (hBp : Tendsto D atTop (𝓝 Bp)) (hBm : Tendsto D atBot (𝓝 Bm))
    (hBp' : Tendsto D' atTop (𝓝 Bm)) (hBm' : Tendsto D' atBot (𝓝 Bp)) (ha : 0 ≤ a)
    (hAl : ∀ t, t ≤ -a → A t = A (-a)) (hAr : ∀ t, a ≤ t → A t = A a)
    (hker : ∀ t ∈ Icc (-a) a, ∀ φ, A t φ + c₁ • i φ = 0 → i φ = 0)
    (hp : IsEndOperator i (A a) Bp Gp) (hm : IsEndOperator i (A (-a)) Bm Gm)
    (hadj : ∀ t p q, ⟪D' t p, q⟫ = ⟪p, D (-t) q⟫)
    (hv : ∀ v : ℝ →ᵇ H, IsWeakPath i A D 0 v → IsStrongPath i A D v)
    (hv' : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' 0 v →
      IsStrongPath i (fun t => A (-t)) D' v)
    {h : ℝ →ᵇ H} (hhi : Integrable fun t => h (-t)) (L : (ℝ →ᵇ H) →ₗ[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hLb : ∀ f, |L f| ≤ C * ‖f‖)
    (hrange : ∀ f x : ℝ →ᵇ H, IsWeakPath i A D f x → L f = ∫ t, ⟪h (-t), x t⟫)
    (hreg : ∀ z : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' h z →
      ∃ κ > 0, IsDecayingPath κ z ∧ ∃ w : ℝ → S, (∀ t, i (w t) = z t) ∧
        ∀ t, HasDerivAt z (h t - (A (-t) (w t) + D' t (z t))) t) :
    ∃ z : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' h z ∧
      (∀ f : ℝ →ᵇ H, ∫ t, ⟪f t, z (-t)⟫ = L f) ∧
      ∀ R, 0 ≤ R → ∫ t in -R..R, ‖z (-t)‖ ≤ C := by
  -- solvability of the reversed equation
  have hmem : h ∈ pathRightHandSides i (fun t => A (-t)) D' := by
    by_contra hmem
    obtain ⟨Λ, hΛh, hΛ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hmem inferInstance
    have hrel' : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s,
        ∀ φ, ‖A (-t) φ - A (-s) φ‖ ≤ ε * (‖A (-s) φ‖ + ‖i φ‖) := fun s ε hε =>
      (continuous_neg.tendsto s).eventually (hrel (-s) ε hε)
    obtain ⟨x, hx, hxΛ⟩ := exists_solution_of_annihilates (A := fun t => A (-t)) (a := a)
      (c := c₁) (D := D') (D' := D) (fun t => hsymm _) hrel' (fun s => heig _) hBp' hBm' hBp hBm
      ha (fun t ht => by rw [neg_neg, hAr (-t) (by linarith)])
      (fun t ht => hAl (-t) (by linarith))
      (fun t ht => hker (-t) ⟨by linarith [ht.2], by linarith [ht.1]⟩) hm
      (by simpa only [neg_neg] using hp)
      (fun t p r => by rw [real_inner_comm, real_inner_comm _ p, hadj, neg_neg]) hv'
      (fun v h' => by simp only [neg_neg] at h' ⊢; exact hv v h')
      (Λ := Λ) (LinearMap.le_ker_iff_map.2 hΛ)
    simp only [neg_neg] at hx
    refine hΛh ((hxΛ h).trans ?_)
    rw [← integral_neg_eq_self fun t => ⟪h t, x (-t)⟫]
    simp only [neg_neg]
    rw [← hrange 0 x hx, map_zero]
  obtain ⟨z₀, hz₀⟩ := mem_pathRightHandSides.1 hmem
  -- the correction by the solutions of the reversed equation
  obtain ⟨κ, hκ, hd, w, hw, hderiv⟩ := hreg z₀ hz₀
  have hzc : ∀ f : ℝ →ᵇ H, Integrable fun t => ⟪f t, z₀ (-t)⟫ :=
    integrable_inner_reverse z₀.continuous hκ hd
  let Λ' : (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    { toFun := fun f => L f - ∫ t, ⟪f t, z₀ (-t)⟫
      map_add' := fun f f' => by
        simp only [map_add, BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_left]
        rw [integral_add (hzc f) (hzc f')]
        ring
      map_smul' := fun r f => by
        simp only [map_smul, BoundedContinuousFunction.coe_smul, real_inner_smul_left,
          integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  obtain ⟨x, hx, hxΛ⟩ := exists_solution_of_annihilates hsymm hrel heig hBp hBm hBp' hBm' ha hAl
    hAr hker hp hm hadj hv hv' (Λ := Λ') (fun f hf => by
      obtain ⟨v, hfv⟩ := mem_pathRightHandSides.1 hf
      show L f - ∫ t, ⟪f t, z₀ (-t)⟫ = 0
      rw [integral_inner_eq_of_forced hadj hκ hd hw hderiv hhi hfv, hrange f v hfv, sub_self])
  have hz : IsWeakPath i (fun t => A (-t)) D' h (⇑(z₀ + x)) := by
    convert (show IsWeakPath i (fun t => A (-t)) D' h z₀ from hz₀).add hx using 1
    all_goals funext t
    all_goals simp
  set z := z₀ + x
  obtain ⟨κ', hκ', hd', -⟩ := hreg z hz
  have hzL : ∀ f : ℝ →ᵇ H, ∫ t, ⟪f t, z (-t)⟫ = L f := fun f => by
    obtain ⟨⟨κx, hκx, hdx⟩, -⟩ := hv' x hx
    have h' : L f - ∫ t, ⟪f t, z₀ (-t)⟫ = ∫ t, ⟪f t, x (-t)⟫ := hxΛ f
    simp only [z, BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_right]
    rw [integral_add (hzc f) (integrable_inner_reverse x.continuous hκx hdx f)]
    linarith
  refine ⟨z, hz, hzL, fun R hR => ?_⟩
  refine le_of_forall_pos_le_add fun ζ hζ => ?_
  set ε := ζ / (2 * R + 1)
  have hε : 0 < ε := by positivity
  set n : ℝ → ℝ := fun t => √(‖z (-t)‖ ^ 2 + ε ^ 2)
  have hn : ∀ t, 0 < n t := fun t => Real.sqrt_pos.2 (by positivity)
  have hnle : ∀ t, n t ≤ ‖z (-t)‖ + ε := fun t =>
    Real.sqrt_le_iff.2 ⟨by positivity, by nlinarith [norm_nonneg (z (-t))]⟩
  have hzn : Continuous fun t => z (-t) := z.continuous.comp continuous_neg
  have hnc : Continuous n := ((hzn.norm.pow 2).add continuous_const).sqrt
  set φ : ℝ →ᵇ H := BoundedContinuousFunction.ofNormedAddCommGroup (fun t => (n t)⁻¹ • z (-t))
    ((hnc.inv₀ fun t => (hn t).ne').smul hzn) 1 fun t => by
      rw [norm_smul, norm_inv, Real.norm_of_nonneg (hn t).le, inv_mul_le_one₀ (hn t)]
      exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ε))
  have hi := integrable_inner_reverse z.continuous hκ' hd' φ
  have hφ : ∀ t, ⟪φ t, z (-t)⟫ = (n t)⁻¹ * ‖z (-t)‖ ^ 2 := fun t => by
    simp [φ, real_inner_smul_left]
  have hle : ∫ t in -R..R, ⟪φ t, z (-t)⟫ ≤ C := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    refine (setIntegral_le_integral hi (.of_forall fun t => ?_)).trans ?_
    · show 0 ≤ ⟪φ t, z (-t)⟫
      rw [hφ]
      have := hn t
      positivity
    · rw [hzL φ]
      exact ((le_abs_self _).trans (hLb φ)).trans (mul_le_of_le_one_right hC
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _ zero_le_one _))
  have hlow' := intervalIntegral.integral_mono_on (μ := volume) (show -R ≤ R by linarith)
    ((hzn.norm.sub continuous_const).intervalIntegrable _ _)
    ((φ.continuous.inner hzn).intervalIntegrable _ _) fun t _ =>
      show ‖z (-t)‖ - ε ≤ ⟪φ t, z (-t)⟫ by
        rw [hφ, le_inv_mul_iff₀ (hn t)]
        rcases le_or_gt (‖z (-t)‖ - ε) 0 with h' | h'
        · nlinarith [hn t, sq_nonneg ‖z (-t)‖]
        · nlinarith [mul_le_mul_of_nonneg_right (hnle t) h'.le]
  simp only [Pi.sub_apply] at hlow'
  rw [intervalIntegral.integral_sub (hzn.norm.intervalIntegrable _ _)
    intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul] at hlow'
  have hRε : (R - -R) * ε ≤ ζ := by
    simp only [ε]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    nlinarith
  linarith

/-- **The adjoint solutions with a parameter.**  If the equation with a column, bordered by one
function, is solvable with values bounded by `c`, every pair of a right hand side `g` and a
number `σ` has a decaying solution of the reversed equation with the reversed right hand side
`g - m q`, pairing with the column to `σ - b m`, of integral at most `c (∫ ‖g‖ + |σ|)`. -/
theorem exists_adjoint_of_parameter (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
    (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
    (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    (hBp : Tendsto D atTop (𝓝 Bp)) (hBm : Tendsto D atBot (𝓝 Bm))
    (hBp' : Tendsto D' atTop (𝓝 Bm)) (hBm' : Tendsto D' atBot (𝓝 Bp)) (ha : 0 ≤ a)
    (hAl : ∀ t, t ≤ -a → A t = A (-a)) (hAr : ∀ t, a ≤ t → A t = A a)
    (hker : ∀ t ∈ Icc (-a) a, ∀ φ, A t φ + c₁ • i φ = 0 → i φ = 0)
    (hp : IsEndOperator i (A a) Bp Gp) (hm : IsEndOperator i (A (-a)) Bm Gm)
    (hadj : ∀ t p q, ⟪D' t p, q⟫ = ⟪p, D (-t) q⟫)
    (hv : ∀ v : ℝ →ᵇ H, IsWeakPath i A D 0 v → IsStrongPath i A D v)
    (hv' : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' 0 v →
      IsStrongPath i (fun t => A (-t)) D' v)
    {col q g : ℝ →ᵇ H} (hq : Integrable q) (hg : Integrable g) {b c σ G : ℝ}
    (hlow : ∀ (f : ℝ →ᵇ H) (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A D (⇑(f - τ • col)) v →
      |τ| + ‖v‖ ≤ c * (‖f‖ + |b * τ + ∫ t, ⟪q t, v t⟫|))
    (hex : ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ (τ : ℝ) (v : ℝ →ᵇ H),
      IsWeakPath i A D (⇑(f - τ • col)) v ∧ b * τ + ∫ t, ⟪q t, v t⟫ = y)
    (hG : ∫ t, ‖g t‖ ≤ G)
    (hreg : ∀ (m : ℝ) (z : ℝ →ᵇ H),
      IsWeakPath i (fun t => A (-t)) D' (fun t => g (-t) - m • q (-t)) z →
        ∃ κ > 0, IsDecayingPath κ z ∧ ∃ w : ℝ → S, (∀ t, i (w t) = z t) ∧
          ∀ t, HasDerivAt z (g (-t) - m • q (-t) - (A (-t) (w t) + D' t (z t))) t) :
    ∃ (m : ℝ) (z : ℝ →ᵇ H), |m| ≤ c * (G + |σ|) ∧
      IsWeakPath i (fun t => A (-t)) D' (fun t => g (-t) - m • q (-t)) z ∧
      ∫ t, ⟪col t, z (-t)⟫ = σ - b * m ∧
      ∀ R, 0 ≤ R → ∫ t in -R..R, ‖z (-t)‖ ≤ c * (G + |σ|) := by
  choose T V hTV hℓ using hex
  have huniq : ∀ (f : ℝ →ᵇ H) (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A D (⇑(f - τ • col)) v →
      τ = T f (b * τ + ∫ t, ⟪q t, v t⟫) ∧ v = V f (b * τ + ∫ t, ⟪q t, v t⟫) := fun f τ v h => by
    set y := b * τ + ∫ t, ⟪q t, v t⟫
    have hw : IsWeakPath i A D (⇑((0 : ℝ →ᵇ H) - (τ - T f y) • col)) (⇑(v - V f y)) := by
      convert h.sub (hTV f y) using 1
      all_goals funext t
      all_goals simp [sub_smul]
    have hz := hlow 0 _ _ hw
    have hy : b * (τ - T f y) + ∫ t, ⟪q t, (v - V f y) t⟫ = 0 := by
      simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply, inner_sub_right]
      rw [integral_sub (integrable_inner_bounded hq v) (integrable_inner_bounded hq _)]
      linarith [hℓ f y]
    rw [hy, norm_zero, abs_zero, add_zero, mul_zero] at hz
    have h1 := norm_nonneg (v - V f y)
    have h2 := abs_nonneg (τ - T f y)
    exact ⟨sub_eq_zero.1 (abs_eq_zero.1 (by linarith)),
      sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))⟩
  have hval : ∀ (f : ℝ →ᵇ H) (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A D (⇑(f - τ • col)) v →
      b * τ + ∫ t, ⟪q t, v t⟫ = 0 → T f 0 = τ ∧ V f 0 = v := fun f τ v h h0 => by
    have h' := huniq f τ v h
    rw [h0] at h'
    exact ⟨h'.1.symm, h'.2.symm⟩
  -- the functional
  set L : (ℝ →ᵇ H) → ℝ := fun f => (∫ t, ⟪g t, V f 0 t⟫) + σ * T f 0
  have hLb : ∀ f, |L f| ≤ c * (G + |σ|) * ‖f‖ := fun f => by
    have h := hlow f _ _ (hTV f 0)
    rw [hℓ f 0, abs_zero, add_zero] at h
    have h1 : |∫ t, ⟪g t, V f 0 t⟫| ≤ G * ‖V f 0‖ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hg.norm.const_mul ‖V f 0‖) (.of_forall fun t =>
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((V f 0).norm_coe_le_norm t)
          (norm_nonneg _)).trans_eq (mul_comm _ _)))).trans ?_
      rw [integral_const_mul, mul_comm G]
      exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
    have hG0 : 0 ≤ G := (integral_nonneg fun t => norm_nonneg _).trans hG
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [norm_nonneg (V f 0), abs_nonneg (T f 0), abs_nonneg σ]
  set m := (∫ t, ⟪g t, V 0 1 t⟫) + σ * T 0 1
  have hm' : |m| ≤ c * (G + |σ|) := by
    have h := hlow 0 _ _ (hTV 0 1)
    rw [hℓ 0 1, norm_zero, zero_add, abs_one, mul_one] at h
    have h1 : |∫ t, ⟪g t, V 0 1 t⟫| ≤ G * ‖V 0 1‖ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hg.norm.const_mul ‖V 0 1‖) (.of_forall fun t =>
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((V 0 1).norm_coe_le_norm t)
          (norm_nonneg _)).trans_eq (mul_comm _ _)))).trans ?_
      rw [integral_const_mul, mul_comm G]
      exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
    have hG0 : 0 ≤ G := (integral_nonneg fun t => norm_nonneg _).trans hG
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [norm_nonneg (V 0 1), abs_nonneg (T 0 1), abs_nonneg σ]
  -- a solution of the equation gives the value of the functional at its right hand side
  have hrange : ∀ f x : ℝ →ᵇ H, IsWeakPath i A D f x →
      (∫ t, ⟪g t, x t⟫) - m * ∫ t, ⟪q t, x t⟫ = L f := fun f x hx => by
    set ℓ := ∫ t, ⟪q t, x t⟫
    have hw : IsWeakPath i A D (⇑(f - (-(ℓ * T 0 1)) • col)) (⇑(x - ℓ • V 0 1)) := by
      convert hx.sub ((hTV 0 1).smul ℓ) using 1
      all_goals funext t
      all_goals simp [smul_smul]
    obtain ⟨h1, h2⟩ := hval f _ _ hw (by
      simp only [BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
        Pi.sub_apply, inner_sub_right, real_inner_smul_right]
      rw [integral_sub (integrable_inner_bounded hq x)
        ((integrable_inner_bounded hq (V 0 1)).const_mul ℓ), integral_const_mul]
      linear_combination -ℓ * hℓ 0 1)
    simp only [L, h1, h2, BoundedContinuousFunction.coe_sub, BoundedContinuousFunction.coe_smul,
      Pi.sub_apply, inner_sub_right, real_inner_smul_right]
    rw [integral_sub (integrable_inner_bounded hg x)
      ((integrable_inner_bounded hg (V 0 1)).const_mul ℓ), integral_const_mul]
    simp only [m]
    ring
  set h : ℝ →ᵇ H := (g - m • q).compContinuous ⟨fun t => -t, continuous_neg⟩
  have hh : ∀ t, h t = g (-t) - m • q (-t) := fun t => by simp [h]
  have hhi : Integrable fun t => h (-t) := by
    simp only [hh, neg_neg]
    exact hg.sub (hq.smul m)
  have hpair : ∀ x : ℝ →ᵇ H, ∫ t, ⟪h (-t), x t⟫ =
      (∫ t, ⟪g t, x t⟫) - m * ∫ t, ⟪q t, x t⟫ := fun x => by
    simp only [hh, neg_neg, inner_sub_left, real_inner_smul_left]
    rw [integral_sub (integrable_inner_bounded hg x)
      ((integrable_inner_bounded hq x).const_mul m), integral_const_mul]
  -- the functional is linear
  have hLadd : ∀ f f', L (f + f') = L f + L f' := fun f f' => by
    obtain ⟨h1, h2⟩ := hval (f + f') (T f 0 + T f' 0) (V f 0 + V f' 0)
      (by
        convert (hTV f 0).add (hTV f' 0) using 1
        all_goals funext t
        all_goals simp [add_smul]
        all_goals abel)
      (by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_right]
        rw [integral_add (integrable_inner_bounded hq _) (integrable_inner_bounded hq _)]
        linarith [hℓ f 0, hℓ f' 0])
    simp only [L, h1, h2, BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_right]
    rw [integral_add (integrable_inner_bounded hg _) (integrable_inner_bounded hg _)]
    ring
  have hLsmul : ∀ (r : ℝ) f, L (r • f) = r * L f := fun r f => by
    obtain ⟨h1, h2⟩ := hval (r • f) (r * T f 0) (r • V f 0)
      (by
        convert (hTV f 0).smul r using 1
        all_goals funext t
        all_goals simp [smul_sub, smul_smul])
      (by
        simp only [BoundedContinuousFunction.coe_smul, real_inner_smul_right, integral_const_mul]
        linear_combination r * hℓ f 0)
    simp only [L, h1, h2, BoundedContinuousFunction.coe_smul, real_inner_smul_right,
      integral_const_mul]
    ring
  obtain ⟨z, hz, hzL, hzR⟩ := exists_reversed_of_functional hsymm hrel heig hBp hBm hBp' hBm' ha
    hAl hAr hker hp hm hadj hv hv' hhi
    { toFun := L, map_add' := hLadd, map_smul' := hLsmul }
    (C := c * (G + |σ|)) ((abs_nonneg m).trans hm') hLb
    (fun f x hx => ((hpair x).trans (hrange f x hx)).symm)
    (fun z hz => by
      obtain ⟨κ, hκ, hd, w, hw, hderiv⟩ := hreg m z (by simpa only [← hh] using hz)
      exact ⟨κ, hκ, hd, w, hw, fun t => by simpa only [hh] using hderiv t⟩)
  refine ⟨m, z, hm', by simpa only [← hh] using hz, ?_, hzR⟩
  obtain ⟨h1, h2⟩ := hval col (1 - b * T 0 1) (-(b • V 0 1)) (by
    convert ((hTV 0 1).smul (-b)) using 1
    all_goals funext t
    all_goals simp [sub_smul, smul_smul])
    (by
      simp only [BoundedContinuousFunction.coe_neg, BoundedContinuousFunction.coe_smul,
        Pi.neg_apply, inner_neg_right, real_inner_smul_right, integral_neg, integral_const_mul]
      linear_combination -b * hℓ 0 1)
  rw [hzL col]
  simp only [LinearMap.coe_mk, AddHom.coe_mk, L, h1, h2, m, BoundedContinuousFunction.coe_neg, BoundedContinuousFunction.coe_smul,
    Pi.neg_apply, inner_neg_right, real_inner_smul_right, integral_neg, integral_const_mul]
  ring

/-- **The adjoint solutions without kernel.**  If the equation with a column has exactly one
solution for each right hand side, with values bounded by `c`, every pair of a right hand side `g`
and a number `σ` has a decaying solution of the reversed equation with the reversed right hand side
`g`, pairing with the column to `σ`, of integral at most `c (∫ ‖g‖ + |σ|)`. -/
theorem exists_adjoint_of_unique (hsymm : ∀ t φ ψ, ⟪A t φ, i ψ⟫ = ⟪i φ, A t ψ⟫)
    (hrel : ∀ s ε, 0 < ε → ∀ᶠ t in 𝓝 s, ∀ φ, ‖A t φ - A s φ‖ ≤ ε * (‖A s φ‖ + ‖i φ‖))
    (heig : ∀ s, ∃ (κ : Type) (b : HilbertBasis κ ℝ H) (e : κ → S) (lam : κ → ℝ),
      (∀ k, i (e k) = b k) ∧ (∀ k, A s (e k) = lam k • b k) ∧
        ∀ N, ∃ F : Finset κ, ∀ k ∉ F, N ≤ |lam k|)
    (hBp : Tendsto D atTop (𝓝 Bp)) (hBm : Tendsto D atBot (𝓝 Bm))
    (hBp' : Tendsto D' atTop (𝓝 Bm)) (hBm' : Tendsto D' atBot (𝓝 Bp)) (ha : 0 ≤ a)
    (hAl : ∀ t, t ≤ -a → A t = A (-a)) (hAr : ∀ t, a ≤ t → A t = A a)
    (hker : ∀ t ∈ Icc (-a) a, ∀ φ, A t φ + c₁ • i φ = 0 → i φ = 0)
    (hp : IsEndOperator i (A a) Bp Gp) (hm : IsEndOperator i (A (-a)) Bm Gm)
    (hadj : ∀ t p q, ⟪D' t p, q⟫ = ⟪p, D (-t) q⟫)
    (hv : ∀ v : ℝ →ᵇ H, IsWeakPath i A D 0 v → IsStrongPath i A D v)
    (hv' : ∀ v : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' 0 v →
      IsStrongPath i (fun t => A (-t)) D' v)
    {col g : ℝ →ᵇ H} (hg : Integrable g) {c σ G : ℝ} (hc : 0 ≤ c)
    (hlow : ∀ (f : ℝ →ᵇ H) (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A D (⇑(f - τ • col)) v →
      |τ| + ‖v‖ ≤ c * ‖f‖)
    (hex : ∀ f : ℝ →ᵇ H, ∃ (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A D (⇑(f - τ • col)) v)
    (hG : ∫ t, ‖g t‖ ≤ G)
    (hreg : ∀ z : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' (fun t => g (-t)) z →
      ∃ κ > 0, IsDecayingPath κ z ∧ ∃ w : ℝ → S, (∀ t, i (w t) = z t) ∧
        ∀ t, HasDerivAt z (g (-t) - (A (-t) (w t) + D' t (z t))) t) :
    ∃ z : ℝ →ᵇ H, IsWeakPath i (fun t => A (-t)) D' (fun t => g (-t)) z ∧
      ∫ t, ⟪col t, z (-t)⟫ = σ ∧ ∀ R, 0 ≤ R → ∫ t in -R..R, ‖z (-t)‖ ≤ c * (G + |σ|) := by
  choose T V hTV using hex
  have hG0 : 0 ≤ G := (integral_nonneg fun t => norm_nonneg _).trans hG
  have hval : ∀ (f : ℝ →ᵇ H) (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A D (⇑(f - τ • col)) v →
      T f = τ ∧ V f = v := fun f τ v h => by
    have hw : IsWeakPath i A D (⇑((0 : ℝ →ᵇ H) - (τ - T f) • col)) (⇑(v - V f)) := by
      convert h.sub (hTV f) using 1
      all_goals funext t
      all_goals simp [sub_smul]
    have hz := hlow 0 _ _ hw
    rw [norm_zero, mul_zero] at hz
    have h1 := norm_nonneg (v - V f)
    have h2 := abs_nonneg (τ - T f)
    exact ⟨(sub_eq_zero.1 (abs_eq_zero.1 (by linarith))).symm,
      (sub_eq_zero.1 (norm_le_zero_iff.1 (by linarith))).symm⟩
  let L : (ℝ →ᵇ H) →ₗ[ℝ] ℝ :=
    { toFun := fun f => (∫ t, ⟪g t, V f t⟫) + σ * T f
      map_add' := fun f f' => by
        obtain ⟨h1, h2⟩ := hval (f + f') (T f + T f') (V f + V f') (by
          convert (hTV f).add (hTV f') using 1
          all_goals funext t
          all_goals simp [add_smul]
          all_goals abel)
        simp only [h1, h2, BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_right]
        rw [integral_add (integrable_inner_bounded hg _) (integrable_inner_bounded hg _)]
        ring
      map_smul' := fun r f => by
        obtain ⟨h1, h2⟩ := hval (r • f) (r * T f) (r • V f) (by
          convert (hTV f).smul r using 1
          all_goals funext t
          all_goals simp [smul_sub, smul_smul])
        simp only [h1, h2, BoundedContinuousFunction.coe_smul, real_inner_smul_right,
          integral_const_mul, RingHom.id_apply, smul_eq_mul]
        ring }
  have hLb : ∀ f, |L f| ≤ c * (G + |σ|) * ‖f‖ := fun f => by
    have h := hlow f _ _ (hTV f)
    have h1 : |∫ t, ⟪g t, V f t⟫| ≤ G * ‖V f‖ := by
      rw [← Real.norm_eq_abs]
      refine (norm_integral_le_of_norm_le (hg.norm.const_mul ‖V f‖) (.of_forall fun t =>
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left ((V f).norm_coe_le_norm t)
          (norm_nonneg _)).trans_eq (mul_comm _ _)))).trans ?_
      rw [integral_const_mul, mul_comm G]
      exact mul_le_mul_of_nonneg_left hG (norm_nonneg _)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul]
    nlinarith [norm_nonneg (V f), abs_nonneg (T f), abs_nonneg σ]
  obtain ⟨z, hz, hzL, hzR⟩ := exists_reversed_of_functional hsymm hrel heig hBp hBm hBp' hBm' ha
    hAl hAr hker hp hm hadj hv hv' (h := g.compContinuous ⟨fun t => -t, continuous_neg⟩)
    (by simpa using hg) L (by positivity) hLb (fun f x hx => by
      obtain ⟨h1, h2⟩ := hval f 0 x (by simpa using hx)
      simp [L, h1, h2]) hreg
  refine ⟨z, hz, (hzL col).trans ?_, hzR⟩
  obtain ⟨h1, h2⟩ := hval col 1 0 (by
    intro φ t
    simpa using hasDerivAt_const t (0 : ℝ))
  simp [L, h1, h2]

/-- **The bordered equation with a parameter.**  If the right hand sides and the column of the
parameter give all bounded paths and the solutions with the parameter are the multiples of one,
not sent to zero by the function, then the equation bordered by the function is solvable with
values bounded by a constant times the data. -/
theorem exists_bound_of_column_line {B₀ : ℝ →ᵇ (H →L[ℝ] H)}
    (hA : ∀ φ, Continuous fun t => A t φ) {col q : ℝ →ᵇ H} (hq : Integrable q) {b : ℝ}
    (hsurj : ∀ f : ℝ →ᵇ H, ∃ (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B₀ (⇑(f - τ • col)) v)
    {τ₀ : ℝ} {k₀ : ℝ →ᵇ H} (hk₀ : IsWeakPath i A B₀ (⇑(-(τ₀ • col))) k₀)
    (huniq : ∀ (τ : ℝ) (x : ℝ →ᵇ H), IsWeakPath i A B₀ (⇑(-(τ • col))) x →
      ∃ r : ℝ, τ = r * τ₀ ∧ x = r • k₀)
    (hne : b * τ₀ + ∫ t, ⟪q t, k₀ t⟫ ≠ 0) :
    ∃ c, 0 ≤ c ∧
      (∀ (f : ℝ →ᵇ H) (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B₀ (⇑(f - τ • col)) v →
        |τ| + ‖v‖ ≤ c * (‖f‖ + |b * τ + ∫ t, ⟪q t, v t⟫|)) ∧
      ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ (τ : ℝ) (v : ℝ →ᵇ H),
        IsWeakPath i A B₀ (⇑(f - τ • col)) v ∧ b * τ + ∫ t, ⟪q t, v t⟫ = y := by
  set ℓ₀ := b * τ₀ + ∫ t, ⟪q t, k₀ t⟫
  have hex : ∀ (f : ℝ →ᵇ H) (y : ℝ), ∃ (τ : ℝ) (v : ℝ →ᵇ H),
      IsWeakPath i A B₀ (⇑(f - τ • col)) v ∧ b * τ + ∫ t, ⟪q t, v t⟫ = y := fun f y => by
    obtain ⟨τ, v, hv⟩ := hsurj f
    set r := (y - (b * τ + ∫ t, ⟪q t, v t⟫)) / ℓ₀
    refine ⟨τ + r * τ₀, v + r • k₀, ?_, ?_⟩
    · convert hv.add (hk₀.smul r) using 1
      all_goals funext t
      all_goals simp [add_smul, smul_smul]
      all_goals abel
    simp only [BoundedContinuousFunction.coe_add, BoundedContinuousFunction.coe_smul, Pi.add_apply,
      inner_add_right, real_inner_smul_right]
    rw [integral_add (integrable_inner_bounded hq v)
      ((integrable_inner_bounded hq k₀).const_mul r), integral_const_mul]
    have hr : r * ℓ₀ = y - (b * τ + ∫ t, ⟪q t, v t⟫) := div_mul_cancel₀ _ hne
    linear_combination hr
  let Q : (ℝ →ᵇ H) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun v => ∫ t, ⟪q t, v t⟫
      map_add' := fun v v' => by
        simp only [BoundedContinuousFunction.coe_add, Pi.add_apply, inner_add_right]
        exact integral_add (integrable_inner_bounded hq v) (integrable_inner_bounded hq v')
      map_smul' := fun r v => by
        simp [real_inner_smul_right, integral_const_mul] }
    (∫ t, ‖q t‖) fun v => by
      refine (norm_integral_le_of_norm_le (hq.norm.mul_const ‖v‖) (.of_forall fun t =>
        (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (v.norm_coe_le_norm t)
          (norm_nonneg _)))).trans_eq ?_
      rw [integral_mul_const]
  have hfin : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B₀) := by
    refine Module.Finite.of_surjective
      (LinearMap.toSpanSingleton ℝ _ ((pathRightHandSides i A B₀).mkQ col)) ?_
    rintro ⟨f⟩
    obtain ⟨τ, v, hv⟩ := hsurj f
    refine ⟨τ, ((Submodule.Quotient.eq _).2 (mem_pathRightHandSides.2 ⟨v, ?_⟩)).symm⟩
    exact hv
  obtain ⟨R, hR⟩ := exists_solutionOperator (i := i) (A := A) (B := B₀) (T₀ := ⊤) (Y := ℝ) (P := ℝ)
    (Ψ := (ContinuousLinearMap.id ℝ ℝ).smulRight col) (Q := Q)
    (M := b • ContinuousLinearMap.id ℝ ℝ) hA hfin
    (fun x p hw hy => by
      obtain ⟨r, hp, hx⟩ := huniq p x (by simpa using hw)
      have h0 : r * ℓ₀ = 0 := by
        rw [← hy, hp, hx]
        simp [Q, ℓ₀]
        ring
      rcases mul_eq_zero.1 h0 with h | h
      · simp [hx, hp, h]
      · exact absurd h hne)
    fun f _ y => by
      obtain ⟨τ, v, hv, hy⟩ := hex f y
      exact ⟨v, trivial, τ, by simpa using hv, by simp [Q]; linarith⟩
  refine ⟨2 * ‖R‖, by positivity, fun f τ v hv => ?_, hex⟩
  have hmem : ∀ g : ℝ →ᵇ H, g ∈ (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure := fun g =>
    Submodule.le_topologicalClosure _ trivial
  have h := (hR (⟨f, hmem f⟩, b * τ + ∫ t, ⟪q t, v t⟫) (⟨v, hmem v⟩, τ)).1
    ⟨by simpa using hv, by simp [Q]; ring⟩
  have hle := R.le_opNorm (⟨f, hmem f⟩, b * τ + ∫ t, ⟪q t, v t⟫)
  rw [← h] at hle
  set w : (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure × ℝ := (⟨v, hmem v⟩, τ)
  have h1 : ‖v‖ ≤ _ := (norm_fst_le w).trans hle
  have h2 : |τ| ≤ _ := (norm_snd_le w).trans hle
  have hmax : ‖((⟨f, hmem f⟩ : (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure),
      b * τ + ∫ t, ⟪q t, v t⟫)‖ ≤ ‖f‖ + |b * τ + ∫ t, ⟪q t, v t⟫| :=
    max_le_add_of_nonneg (norm_nonneg _) (norm_nonneg _)
  nlinarith [norm_nonneg R]

/-- **The equation with a column without kernel.**  If the right hand sides and the column give all
bounded paths and only zero solves with the parameter, the equation with the column is uniquely
solvable with values bounded by a constant times the data. -/
theorem exists_bound_of_column_unique {B₀ : ℝ →ᵇ (H →L[ℝ] H)}
    (hA : ∀ φ, Continuous fun t => A t φ) {col : ℝ →ᵇ H}
    (hsurj : ∀ f : ℝ →ᵇ H, ∃ (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B₀ (⇑(f - τ • col)) v)
    (huniq : ∀ (τ : ℝ) (x : ℝ →ᵇ H), IsWeakPath i A B₀ (⇑(-(τ • col))) x → τ = 0 ∧ x = 0) :
    ∃ c, 0 ≤ c ∧ ∀ (f : ℝ →ᵇ H) (τ : ℝ) (v : ℝ →ᵇ H), IsWeakPath i A B₀ (⇑(f - τ • col)) v →
      |τ| + ‖v‖ ≤ c * ‖f‖ := by
  have hfin : FiniteDimensional ℝ ((ℝ →ᵇ H) ⧸ pathRightHandSides i A B₀) := by
    refine Module.Finite.of_surjective
      (LinearMap.toSpanSingleton ℝ _ ((pathRightHandSides i A B₀).mkQ col)) ?_
    rintro ⟨f⟩
    obtain ⟨τ, v, hv⟩ := hsurj f
    exact ⟨τ, ((Submodule.Quotient.eq _).2 (mem_pathRightHandSides.2 ⟨v, hv⟩)).symm⟩
  obtain ⟨R, hR⟩ := exists_solutionOperator (i := i) (A := A) (B := B₀) (T₀ := ⊤) (Y := Fin 0 → ℝ)
    (P := ℝ) (Ψ := (ContinuousLinearMap.id ℝ ℝ).smulRight col) (Q := 0) (M := 0) hA hfin
    (fun x p hw _ => (huniq p x (by simpa using hw)).symm)
    fun f _ y => by
      obtain ⟨τ, v, hv⟩ := hsurj f
      exact ⟨v, trivial, τ, by simpa using hv, Subsingleton.elim _ _⟩
  refine ⟨2 * ‖R‖, by positivity, fun f τ v hv => ?_⟩
  have hmem : ∀ g : ℝ →ᵇ H, g ∈ (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure := fun g =>
    Submodule.le_topologicalClosure _ trivial
  have h := (hR (⟨f, hmem f⟩, 0) (⟨v, hmem v⟩, τ)).1 ⟨by simpa using hv, Subsingleton.elim _ _⟩
  have hle := R.le_opNorm (⟨f, hmem f⟩, (0 : Fin 0 → ℝ))
  rw [← h] at hle
  set w : (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure × ℝ := (⟨v, hmem v⟩, τ)
  have h1 : ‖v‖ ≤ _ := (norm_fst_le w).trans hle
  have h2 : |τ| ≤ _ := (norm_snd_le w).trans hle
  have hmax : ‖((⟨f, hmem f⟩ : (⊤ : Submodule ℝ (ℝ →ᵇ H)).topologicalClosure),
      (0 : Fin 0 → ℝ))‖ ≤ ‖f‖ := max_le le_rfl (norm_zero.trans_le (norm_nonneg _))
  nlinarith [norm_nonneg R]

end FarTopology.InstantonClosed

end
