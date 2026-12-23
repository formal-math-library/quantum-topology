import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Limits
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Flows of fields below a proper height

Let the sublevels of a function below some value be compact. A smooth field cut off above a level
has a flow. If the derivative of the function along a field is at most a multiple
of the distance of the function to that value, an orbit needs infinite time to reach it, so the
field itself has a flow; in particular when a proper function changes at a bounded rate.

## Main definitions

* `Canon.cutOffField f V a b`: the field cut off between the levels `a` and `b`.

## Main results

* `Canon.exists_isFlowOf_cutOffField`: cut off fields have flows;
* `Canon.exists_isFlowOf_of_abs_le`, `Canon.exists_isFlowOf_of_le`: completeness from the bound
  on the derivative;
* `Canon.exists_isFlowOf_of_bound`: completeness from a proper function of bounded rate.
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  {f : M → ℝ} {V : M → EuclideanSpace ℝ (Fin n)}

/-- The field `V` kept on the sublevel `a` of `f` and turned off above the level `b`. -/
def cutOffField (f : M → ℝ) (V : M → EuclideanSpace ℝ (Fin n)) (a b : ℝ) (x : M) :
    EuclideanSpace ℝ (Fin n) :=
  Real.smoothTransition ((b - f x) / (b - a)) • V x

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace M] in
/-- Below the lower level the field is unchanged. -/
theorem cutOffField_of_le {a b : ℝ} (hab : a < b) {x : M} (hx : f x ≤ a) :
    cutOffField f V a b x = V x := by
  rw [cutOffField, Real.smoothTransition.one_of_one_le, one_smul]
  rw [le_div_iff₀ (sub_pos.2 hab)]
  linarith

omit [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [TopologicalSpace M] in
/-- Above the upper level the field vanishes. -/
theorem cutOffField_of_ge {a b : ℝ} (hab : a < b) {x : M} (hx : b ≤ f x) :
    cutOffField f V a b x = 0 := by
  rw [cutOffField, Real.smoothTransition.zero_of_nonpos, zero_smul]
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

variable [IsManifold (𝓡 n) ∞ M]

/-- A cut off smooth field is smooth. -/
theorem contMDiff_cutOffField (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M))
    (a b : ℝ) :
    ContMDiff (𝓡 n) (𝓡 n).tangent ∞
      fun x => (⟨x, cutOffField f V a b x⟩ : TangentBundle (𝓡 n) M) :=
  ((Real.smoothTransition.contDiff.comp
    ((contDiff_const.sub contDiff_id).div_const (b - a))).contMDiff.comp hf).smul_section hV

variable [T2Space M]

/-- A field cut off above a level with compact sublevel has a flow. -/
theorem exists_isFlowOf_cutOffField (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M))
    {a b : ℝ} (hab : a < b) (hK : IsCompact {x | f x ≤ b}) :
    ∃ φ, IsFlowOf φ (cutOffField f V a b) := by
  have hY := contMDiff_cutOffField hf hV a b
  have h0 : ∀ x ∉ {x | f x ≤ b}, cutOffField f V a b x = 0 := fun x hx =>
    cutOffField_of_ge hab (le_of_lt (not_le.1 hx))
  obtain ⟨Φ, hΦ0, hadd, hint, -⟩ := exists_flow_of_eq_zero hY hK h0
  exact ⟨Φ, contMDiff_flow_of_eq_zero hY hΦ0 hint hK h0, hΦ0, hadd, hint⟩

omit [T2Space M] in
/-- Along a cut off field the distance to the height shrinks at most exponentially fast. -/
private theorem le_height_cutOff {a b top K : ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hle : ∀ x, |differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x)| ≤ K * (top - f x))
    {φ : ℝ → M → M} (hφ : IsFlowOf φ (cutOffField f V a b)) (x : M) (t : ℝ) :
    (top - f x) * Real.exp (-(K * |t|)) ≤ top - f (φ t x) := by
  have hd : ∀ s, HasDerivAt (fun u => f (φ u x))
      (differential (𝓡 n) 𝓘(ℝ, ℝ) f (φ s x) (cutOffField f V a b (φ s x))) s := fun s =>
    hφ.hasDerivAt_comp (hf.mdifferentiable (by simp)) x s
  have hval : ∀ y, |differential (𝓡 n) 𝓘(ℝ, ℝ) f y (cutOffField f V a b y)| ≤
      K * (top - f y) := fun y => by
    rw [show differential (𝓡 n) 𝓘(ℝ, ℝ) f y (cutOffField f V a b y) =
      Real.smoothTransition ((b - f y) / (b - a)) * differential (𝓡 n) 𝓘(ℝ, ℝ) f y (V y) from
      (map_smul (differential (𝓡 n) 𝓘(ℝ, ℝ) f y) _ _).trans rfl,
      abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg _)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (Real.smoothTransition.le_one _)).trans (hle y)
  rcases le_or_gt 0 t with ht | ht
  · have hg : Monotone fun u => (top - f (φ u x)) * Real.exp (K * u) := by
      refine monotone_of_hasDerivAt_nonneg
        (fun u => ((hd u).const_sub top).mul (((hasDerivAt_id u).const_mul K).exp)) fun u => ?_
      have h1 := (abs_le.1 (hval (φ u x))).2
      have h2 := Real.exp_pos (K * u)
      simp only [id_eq, mul_one, Pi.zero_apply]
      nlinarith
    have h := hg ht
    simp only [hφ.map_zero, mul_zero, Real.exp_zero, mul_one] at h
    rw [abs_of_nonneg ht, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    exact h
  · have hg : Monotone fun u => -((top - f (φ u x)) * Real.exp (-(K * u))) := by
      refine monotone_of_hasDerivAt_nonneg
        (fun u => (((hd u).const_sub top).mul (((hasDerivAt_id u).const_mul K).neg.exp)).neg)
        fun u => ?_
      have h1 := (abs_le.1 (hval (φ u x))).1
      have h2 := Real.exp_pos (-(K * u))
      simp only [id_eq, mul_one, Pi.zero_apply, Pi.neg_apply]
      nlinarith
    have h := hg ht.le
    simp only [hφ.map_zero, mul_zero, neg_zero, Real.exp_zero, mul_one, neg_le_neg_iff] at h
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _)] at h
    rw [abs_of_neg ht, mul_neg, neg_neg]
    exact h

/-- If below the height `top` the sublevels are compact and along a field the function changes no
faster than a multiple of its distance to `top`, the field has a flow. -/
theorem exists_isFlowOf_of_abs_le {top K : ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hlt : ∀ x, f x < top) (hsub : ∀ b < top, IsCompact {x | f x ≤ b}) (hK : 0 ≤ K)
    (hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M))
    (hle : ∀ x, |differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x)| ≤ K * (top - f x)) :
    ∃ φ, IsFlowOf φ V := by
  classical
  -- the truncated flows
  set lvl : ℕ → ℝ := fun k => top - 1 / (k + 1) with hlvl
  have hlvl_lt : ∀ k, lvl k < lvl (k + 1) := fun k => by
    have : (1 : ℝ) / ((k + 1 : ℕ) + 1) < 1 / (k + 1) :=
      one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
    simp only [hlvl]
    linarith
  have hlvl_top : ∀ k, lvl k < top := fun k => by
    have : (0 : ℝ) < 1 / (k + 1) := by positivity
    simp only [hlvl]
    linarith
  choose Φ hΦ using fun k => exists_isFlowOf_cutOffField hf hV (hlvl_lt k) (hsub _ (hlvl_top _))
  -- the set on which the `k`-th flow is that of `V`
  let U : ℕ → Set (ℝ × M) := fun k =>
    {q | top - (top - f q.2) * Real.exp (-(K * |q.1|)) < lvl k}
  have hUo : ∀ k, IsOpen (U k) := fun k => isOpen_lt (by
    have := hf.continuous
    fun_prop) continuous_const
  have hUs : ∀ k t s x, (t, x) ∈ U k → |s| ≤ |t| → (s, x) ∈ U k := fun k t s x h hst => by
    simp only [U, mem_ofPred_eq] at h ⊢
    refine lt_of_le_of_lt ?_ h
    have : Real.exp (-(K * |t|)) ≤ Real.exp (-(K * |s|)) :=
      Real.exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hst hK))
    have := mul_le_mul_of_nonneg_left this (sub_nonneg.2 (hlt x).le)
    linarith
  have hin : ∀ k t x, (t, x) ∈ U k → cutOffField f V (lvl k) (lvl (k + 1)) (Φ k t x) =
      V (Φ k t x) := fun k t x h => by
    refine cutOffField_of_le (hlvl_lt k) ?_
    have := le_height_cutOff hf hle (hΦ k) x t
    simp only [U, mem_ofPred_eq] at h
    linarith
  have hcurve : ∀ k T x, (T, x) ∈ U k →
      IsMIntegralCurveOn (I := 𝓡 n) (fun t => Φ k t x) (fun y => V y) (Ioo (-|T|) |T|) :=
    fun k T x h t ht => by
      have := (hΦ k).isIntegralCurve x t
      beta_reduce at this
      rw [show (cutOffField f V (lvl k) (lvl (k + 1)) (Φ k t x)) = V (Φ k t x) from
        hin k t x (hUs k T t x h (abs_le.2 ⟨ht.1.le, ht.2.le⟩))] at this
      exact this.hasMFDerivWithinAt
  have heq : ∀ j k t x, (t, x) ∈ U j → (t, x) ∈ U k → Φ j t x = Φ k t x := fun j k t x hj hk => by
    -- both truncations keep the curve for a slightly longer time
    obtain ⟨T, hT, hTj, hTk⟩ : ∃ T, |t| < T ∧ (T, x) ∈ U j ∧ (T, x) ∈ U k := by
      have h1 : ∀ i, (t, x) ∈ U i → ∀ᶠ T in 𝓝 |t|, (T, x) ∈ U i := fun i hi =>
        ((hUo i).preimage (continuous_id.prodMk continuous_const)).mem_nhds
          (hUs i t |t| x hi (le_of_eq (abs_abs t)))
      obtain ⟨ε, hε, hb⟩ := Metric.eventually_nhds_iff.1 ((h1 j hj).and (h1 k hk))
      exact ⟨|t| + ε / 2, by linarith,
        hb (by rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith)⟩
    have hT0 : 0 ≤ T := (abs_nonneg t).trans hT.le
    have hab : Ioo (-|T|) |T| = Ioo (-T) T := by rw [abs_of_nonneg hT0]
    have hv1 : ContMDiff (𝓡 n) (𝓡 n).tangent 1
        (fun y => (⟨y, V y⟩ : TangentBundle (𝓡 n) M)) := hV.of_le (by simp)
    exact isMIntegralCurveOn_Ioo_eqOn_of_contMDiff_boundaryless (t₀ := 0)
      (⟨neg_lt_zero.2 ((abs_nonneg t).trans_lt hT), (abs_nonneg t).trans_lt hT⟩) hv1
      (hab ▸ hcurve j T x hTj) (hab ▸ hcurve k T x hTk)
      (((hΦ j).map_zero x).trans ((hΦ k).map_zero x).symm) (abs_lt.1 hT)
  have hex : ∀ q : ℝ × M, ∃ k, q ∈ U k := fun q => by
    set δ := (top - f q.2) * Real.exp (-(K * |q.1|))
    have hδ : 0 < δ := mul_pos (sub_pos.2 (hlt _)) (Real.exp_pos _)
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    exact ⟨k, by simp only [U, hlvl, mem_ofPred_eq]; linarith⟩
  choose κ hκ using hex
  let φ : ℝ → M → M := fun t x => Φ (κ (t, x)) t x
  have hφ : ∀ k t x, (t, x) ∈ U k → φ t x = Φ k t x := fun k t x h => heq _ k t x (hκ _) h
  have hint : ∀ x, IsMIntegralCurve (I := 𝓡 n) (fun t => φ t x) fun y => V y := fun x t => by
    set k := κ (t, x)
    have hev : (fun s => φ s x) =ᶠ[𝓝 t] fun s => Φ k s x :=
      eventually_of_mem (((hUo k).preimage (continuous_id.prodMk continuous_const)).mem_nhds
        (hκ (t, x))) fun s hs => hφ k s x hs
    have := (hΦ k).isIntegralCurve x t
    beta_reduce at this
    rw [show cutOffField f V (lvl k) (lvl (k + 1)) (Φ k t x) = V (Φ k t x) from
      hin k t x (hκ (t, x))] at this
    exact this.congr_of_eventuallyEq hev
  refine ⟨φ, fun q => ?_, fun x => (hΦ _).map_zero x,
    integralFlow_add hV (fun x => (hΦ _).map_zero x) hint, hint⟩
  exact (hΦ (κ q)).contMDiff.contMDiffAt.congr_of_eventuallyEq
    (eventually_of_mem ((hUo _).mem_nhds (hκ q)) fun r hr => hφ _ r.1 r.2 hr)

/-- If below the height `top` the sublevels are compact and along a field the function rises no
faster than a multiple of its distance to `top`, the field has a flow. -/
theorem exists_isFlowOf_of_le {top K : ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    (hlt : ∀ x, f x < top) (hsub : ∀ b < top, IsCompact {x | f x ≤ b}) (hK : 0 ≤ K)
    (hV : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, V x⟩ : TangentBundle (𝓡 n) M))
    (hpos : ∀ x, 0 ≤ differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x))
    (hle : ∀ x, differential (𝓡 n) 𝓘(ℝ, ℝ) f x (V x) ≤ K * (top - f x)) :
    ∃ φ, IsFlowOf φ V :=
  exists_isFlowOf_of_abs_le hf hlt hsub hK hV fun x => (abs_of_nonneg (hpos x)).trans_le (hle x)

/-- A field along which a proper function changes at a bounded rate has a flow. -/
theorem exists_isFlowOf_of_bound {X : M → EuclideanSpace ℝ (Fin n)}
    (hX : ContMDiff (𝓡 n) (𝓡 n).tangent ∞ fun x => (⟨x, X x⟩ : TangentBundle (𝓡 n) M))
    {H : M → ℝ} (hH : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ H) (hK : ∀ b, IsCompact {x | H x ≤ b})
    {C : ℝ} (hC : ∀ x, |differential (𝓡 n) 𝓘(ℝ, ℝ) H x (X x)| ≤ C) : ∃ φ, IsFlowOf φ X := by
  rcases isEmpty_or_nonempty M with hM | ⟨⟨x₀⟩⟩
  · exact ⟨fun _ x => x, fun q => hM.elim q.2, fun x => hM.elim x, fun _ _ x => hM.elim x,
      fun x => hM.elim x⟩
  have hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ fun x => -Real.exp (-H x) :=
    (Real.contDiff_exp.comp contDiff_neg).neg.contMDiff.comp hH
  refine exists_isFlowOf_of_abs_le hf (top := 0) (K := C) (fun x => by simp [Real.exp_pos])
    (fun b hb => ?_) ((abs_nonneg _).trans (hC x₀)) hX fun x => ?_
  · have : {x | -Real.exp (-H x) ≤ b} = {x | H x ≤ -Real.log (-b)} := by
      ext x
      show -Real.exp (-H x) ≤ b ↔ H x ≤ -Real.log (-b)
      rw [neg_le, le_neg (a := H x), Real.log_le_iff_le_exp (neg_pos.2 hb)]
    rw [this]
    exact hK _
  · have h : HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) ((fun r => -Real.exp (-r)) ∘ H) x _ :=
      (((Real.hasDerivAt_exp (-H x)).comp (H x)
        (hasDerivAt_neg (H x))).neg.hasFDerivAt.hasMFDerivAt).comp x
          (hH.mdifferentiableAt (by simp)).hasMFDerivAt
    have hval : differential (𝓡 n) 𝓘(ℝ, ℝ) (fun y => -Real.exp (-H y)) x (X x) =
        Real.exp (-H x) * differential (𝓡 n) 𝓘(ℝ, ℝ) H x (X x) := by
      show mfderiv (𝓡 n) 𝓘(ℝ, ℝ) ((fun r => -Real.exp (-r)) ∘ H) x (X x) = _
      rw [h.mfderiv]
      show differential (𝓡 n) 𝓘(ℝ, ℝ) H x (X x) * -(Real.exp (-H x) * -1) = _
      ring
    rw [hval, abs_mul, abs_of_pos (Real.exp_pos _), zero_sub, neg_neg, mul_comm]
    exact mul_le_mul_of_nonneg_right (hC x) (Real.exp_pos _).le

end Canon

end
