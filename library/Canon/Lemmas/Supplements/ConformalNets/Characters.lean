/-
Continuous characters of the diffeomorphisms of an interval.
-/
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Continuous characters of the diffeomorphisms of an interval

The diffeomorphisms of the line supported inside an open interval have no continuous characters
except the trivial one.

Such a character `χ` is Lipschitz at the identity, since the powers of a diffeomorphism near the
identity stay near it. Call it flat along a function `ψ` if `χ (id + s ψ) = 1 + o(s)`. The functions
with this property form a linear space that is closed under limits. It contains the derivatives of
the families that translations and scalings make of `ψ`, since `χ` does not see conjugations. These
are `-ψ'` and `ψ - x ψ'`, so `2 ψ = (ψ - x ψ') + (x ψ)'` belongs to it. Hence `χ` is constant on the
segment from the identity to any diffeomorphism.

## Main definitions and results

* `Supplements.IsSupportedDiffeo`: diffeomorphisms that are the identity outside an interval.
* `Supplements.eq_one_of_continuous_character`: a continuous character is trivial.
-/

open Filter Topology Set Asymptotics
open scoped ContDiff

noncomputable section

namespace Supplements

/-! ### Smooth functions supported in an interval -/

/-- The function `ψ` is smooth and vanishes outside `[a, b]`. -/
structure IsSupportedField (a b : ℝ) (ψ : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ ψ
  /-- It vanishes outside `[a, b]`. -/
  eq_zero : ∀ x ∉ Icc a b, ψ x = 0

namespace IsSupportedField

variable {a b : ℝ} {φ ψ : ℝ → ℝ}

theorem add (hφ : IsSupportedField a b φ) (hψ : IsSupportedField a b ψ) :
    IsSupportedField a b (φ + ψ) :=
  ⟨hφ.contDiff.add hψ.contDiff, fun x hx => by simp [hφ.eq_zero x hx, hψ.eq_zero x hx]⟩

theorem const_smul (hψ : IsSupportedField a b ψ) (c : ℝ) : IsSupportedField a b (c • ψ) :=
  ⟨hψ.contDiff.const_smul c, fun x hx => by simp [hψ.eq_zero x hx]⟩

theorem sub (hφ : IsSupportedField a b φ) (hψ : IsSupportedField a b ψ) :
    IsSupportedField a b (φ - ψ) := by
  simpa [sub_eq_add_neg] using hφ.add (hψ.const_smul (-1))

/-- The product with the coordinate. -/
theorem id_mul (hψ : IsSupportedField a b ψ) : IsSupportedField a b (id * ψ) :=
  ⟨contDiff_id.mul hψ.contDiff, fun x hx => by simp [hψ.eq_zero x hx]⟩

theorem mono {a' b' : ℝ} (hψ : IsSupportedField a b ψ) (ha : a' ≤ a) (hb : b ≤ b') :
    IsSupportedField a' b' ψ :=
  ⟨hψ.contDiff, fun x hx => hψ.eq_zero x fun h => hx ⟨ha.trans h.1, h.2.trans hb⟩⟩

theorem hasDerivAt (hψ : IsSupportedField a b ψ) (x : ℝ) : HasDerivAt ψ (deriv ψ x) x :=
  (hψ.contDiff.differentiable (by simp) x).hasDerivAt

/-- Near a point outside the interval the function is zero. -/
theorem eventuallyEq_zero (hψ : IsSupportedField a b ψ) {x : ℝ} (hx : x ∉ Icc a b) :
    ψ =ᶠ[𝓝 x] fun _ => 0 :=
  (isClosed_Icc.isOpen_compl.eventually_mem hx).mono hψ.eq_zero

protected theorem deriv (hψ : IsSupportedField a b ψ) : IsSupportedField a b (deriv ψ) :=
  ⟨(contDiff_infty_iff_deriv.1 hψ.contDiff).2, fun x hx => by
    rw [(hψ.eventuallyEq_zero hx).deriv_eq, deriv_const]⟩

end IsSupportedField

/-! ### Bounds of derivatives -/

/-- The derivatives of `φ` up to order `m` are at most `ε`. -/
def DerivBound (m : ℕ) (ε : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ i ≤ m, ∀ x, ‖iteratedDeriv i φ x‖ ≤ ε

/-- The iterates of a smooth map are smooth. -/
theorem contDiff_iterate {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) : ∀ k : ℕ, ContDiff ℝ ∞ f^[k]
  | 0 => contDiff_id
  | k + 1 => (contDiff_iterate hf k).comp hf

namespace DerivBound

variable {m : ℕ} {ε δ : ℝ} {φ ψ u : ℝ → ℝ}

theorem mono (h : DerivBound m ε φ) (hε : ε ≤ δ) : DerivBound m δ φ :=
  fun i hi x => (h i hi x).trans hε

theorem nonneg (h : DerivBound m ε φ) : 0 ≤ ε :=
  (norm_nonneg _).trans (h 0 m.zero_le 0)

theorem add (hφ : ContDiff ℝ ∞ φ) (hψ : ContDiff ℝ ∞ ψ) (h : DerivBound m ε φ)
    (h' : DerivBound m δ ψ) : DerivBound m (ε + δ) (φ + ψ) := fun i hi x => by
  rw [iteratedDeriv_add ((hφ.of_le (by exact_mod_cast le_top)).contDiffAt)
    ((hψ.of_le (by exact_mod_cast le_top)).contDiffAt)]
  exact (norm_add_le _ _).trans (add_le_add (h i hi x) (h' i hi x))

theorem const_smul (h : DerivBound m ε φ) (c : ℝ) : DerivBound m (|c| * ε) (c • φ) :=
  fun i hi x => by
    rw [iteratedDeriv_const_smul_field, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (h i hi x) (abs_nonneg c)

/-- The derivatives of a function after a map that is close to the identity. -/
theorem comp (hφ : ContDiff ℝ ∞ φ) (hu : ContDiff ℝ ∞ u) (h : DerivBound m ε φ)
    (h1 : DerivBound m 1 (u - id)) : DerivBound m (m.factorial * 2 ^ m * ε) (φ ∘ u) := by
  intro i hi x
  have hε := h.nonneg
  rw [← norm_iteratedFDeriv_eq_norm_iteratedDeriv]
  refine (norm_iteratedFDeriv_comp_le (N := ∞) hφ hu (by exact_mod_cast le_top) x (C := ε) (D := 2)
    (fun j hj => ?_) fun j hj1 hj => ?_).trans ?_
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    exact h j (hj.trans hi) _
  · rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv]
    have hsub := iteratedDeriv_add (x := x) (n := j) (f := u - id) (g := id)
      (((hu.sub contDiff_id).of_le (by exact_mod_cast le_top)).contDiffAt) contDiff_id.contDiffAt
    rw [sub_add_cancel] at hsub
    rw [hsub]
    have h2 : ‖iteratedDeriv j id x‖ ≤ 1 := by
      rw [iteratedDeriv_id, if_neg (by omega)]
      split_ifs <;> simp
    calc _ ≤ 1 + 1 := (norm_add_le _ _).trans (add_le_add (h1 j (hj.trans hi) x) h2)
      _ = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ j := pow_le_pow_right₀ one_le_two hj1
  · calc (i.factorial : ℝ) * ε * 2 ^ i ≤ m.factorial * ε * 2 ^ m := by
          gcongr
          · exact one_le_two
      _ = _ := by ring

/-- The derivatives of the iterates of a map that is close to the identity. -/
theorem iterate (hφ : ContDiff ℝ ∞ φ) (h : DerivBound m ε φ) (k : ℕ)
    (hk : k * (m.factorial * 2 ^ m * ε) ≤ 1) :
    DerivBound m (k * (m.factorial * 2 ^ m * ε)) ((id + φ)^[k] - id) := by
  have hK : 0 ≤ m.factorial * 2 ^ m * ε := mul_nonneg (by positivity) h.nonneg
  induction k with
  | zero => intro i hi x; simp
  | succ k ih =>
    have hk' : (k : ℝ) * (m.factorial * 2 ^ m * ε) ≤ 1 := by
      refine le_trans ?_ hk
      push_cast
      nlinarith
    have hs : ContDiff ℝ ∞ ((id + φ)^[k]) := contDiff_iterate (contDiff_id.add hφ) k
    have h1 := ih hk'
    have h2 := add (φ := (id + φ)^[k] - id) (hs.sub contDiff_id) (hφ.comp hs) h1
      (h.comp hφ hs (h1.mono hk'))
    have heq : (id + φ)^[k] - id + φ ∘ (id + φ)^[k] = (id + φ)^[k + 1] - id := by
      ext x
      simp only [Function.iterate_succ_apply', Pi.add_apply, Pi.sub_apply, Function.comp_apply, id]
      ring
    rw [heq] at h2
    refine h2.mono (le_of_eq ?_)
    push_cast
    ring

end DerivBound

/-- A smooth function that vanishes to second order in its first variable has quadratic bounds. -/
theorem exists_norm_le_sq {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f (0, x) = 0)
    (h1 : ∀ x, fderiv ℝ f (0, x) = 0) (R : ℝ) :
    ∃ C, ∀ s x, |s| ≤ 1 → |x| ≤ R → ‖f (s, x)‖ ≤ C * s ^ 2 := by
  have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
  obtain ⟨C, hC⟩ : ∃ C, ∀ p ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-R) R, ‖fderiv ℝ (fderiv ℝ f) p‖ ≤ C := by
    have hn : Continuous fun p => ‖fderiv ℝ (fderiv ℝ f) p‖ :=
      (hf'.continuous_fderiv (by simp)).norm (E := (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) →L[ℝ] ℝ)
    obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hn.continuousOn
    exact ⟨C, fun p hp => hC ⟨p, hp, rfl⟩⟩
  refine ⟨C, fun s x hs hx => ?_⟩
  have hK (t : ℝ) (ht : |t| ≤ |s|) : (t, x) ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (-R) R :=
    ⟨abs_le.1 (ht.trans hs), abs_le.1 hx⟩
  have hC0 : 0 ≤ C := (norm_nonneg (fderiv ℝ (fderiv ℝ f) (s, x))).trans (hC _ (hK s le_rfl))
  have hbd (t : ℝ) (ht : |t| ≤ |s|) : ‖fderiv ℝ f (t, x)‖ ≤ C * |s| := by
    have h := ((convex_Icc (-1) 1).prod (convex_Icc (-R) R)).norm_image_sub_le_of_norm_fderiv_le
      (fun p _ => hf'.differentiable (by simp) p) hC (hK 0 (by simp)) (hK t ht)
    rw [h1, sub_zero, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _), Real.norm_eq_abs] at h
    exact h.trans (mul_le_mul_of_nonneg_left ht hC0)
  have h := ((convex_Icc (-|s|) |s|).prod (convex_singleton x)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜 := ℝ) (f := f) (C := C * |s|) (fun p _ => hf.differentiable (by simp) p)
    (fun p hp => by
      obtain ⟨t, y⟩ := p
      obtain rfl : y = x := hp.2
      exact hbd t (abs_le.2 hp.1)) (x := (0, x)) (y := (s, x)) (by simp)
    (by simp [neg_abs_le, le_abs_self])
  rw [h0, sub_zero, Prod.mk_sub_mk, sub_self, sub_zero, Prod.norm_mk, norm_zero,
      max_eq_left (norm_nonneg _), Real.norm_eq_abs s, mul_assoc, abs_mul_abs_self] at h
  rwa [sq]

/-- So have its derivatives in the second variable. -/
theorem exists_iteratedDeriv_le_sq (k : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x, f (0, x) = 0) (h1 : ∀ x, fderiv ℝ f (0, x) = 0) (R : ℝ) :
    ∃ C, ∀ s x, |s| ≤ 1 → |x| ≤ R → ‖iteratedDeriv k (fun y => f (s, y)) x‖ ≤ C * s ^ 2 := by
  induction k generalizing f with
  | zero => simpa using exists_norm_le_sq hf h0 h1 R
  | succ k ih =>
    have hf' : ContDiff ℝ ∞ (fderiv ℝ f) := hf.fderiv_right (by simp)
    obtain ⟨C, hC⟩ := ih (f := fun p => fderiv ℝ f p (0, 1)) (hf'.clm_apply contDiff_const)
      (fun x => by rw [h1, zero_apply]) fun x => by
        have h2 : fderiv ℝ (fderiv ℝ f) (0, x) (0, 1) = 0 := by
          have h3 := ((hf'.differentiable (by simp) (0, x)).hasFDerivAt.comp_hasDerivAt x
            ((hasDerivAt_const x (0 : ℝ)).prodMk (hasDerivAt_id x)))
          exact h3.unique ((hasDerivAt_const x 0).congr_of_eventuallyEq (.of_forall fun y => h1 y))
        refine ContinuousLinearMap.ext fun v => ?_
        rw [fderiv_clm_apply (hf'.differentiable (by simp) _) (differentiableAt_const _)]
        have h4 := (hf.contDiffAt (x := (0, x))).isSymmSndFDerivAt
          (minSmoothness_of_isRCLikeNormedField.trans_le (WithTop.coe_le_coe.2 le_top)) v (0, 1)
        simp [h2, h4]
    refine ⟨C, fun s x hs hx => ?_⟩
    have hd : deriv (fun y => f (s, y)) = fun y => fderiv ℝ f (s, y) (0, 1) := by
      ext y
      exact ((hf.differentiable (by simp) (s, y)).hasFDerivAt.comp_hasDerivAt y
        ((hasDerivAt_const y s).prodMk (hasDerivAt_id y))).deriv
    rw [iteratedDeriv_succ', hd]
    exact hC s x hs hx

/-- A smooth family of functions supported in one interval that is zero to first order has quadratic
bounds. -/
theorem exists_derivBound_sq (m : ℕ) {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    (h0 : ∀ x, f (0, x) = 0) (h1 : ∀ x, HasDerivAt (fun s => f (s, x)) 0 0) {a b r : ℝ}
    (hr : r ≤ 1) (hab : ∀ s, |s| ≤ r → ∀ x ∉ Icc a b, f (s, x) = 0) :
    ∃ C, 0 < C ∧ ∀ s, |s| ≤ r → DerivBound m (C * s ^ 2) (fun x => f (s, x)) := by
  have hfd (x : ℝ) : fderiv ℝ f (0, x) = 0 := by
    have hd := (hf.differentiable (by simp) (0, x)).hasFDerivAt
    have h2 := (hd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk
      (hasDerivAt_const (0 : ℝ) x))).unique (h1 x)
    have h3 := (hd.comp_hasDerivAt x ((hasDerivAt_const x (0 : ℝ)).prodMk
      (hasDerivAt_id x))).unique
        ((hasDerivAt_const x 0).congr_of_eventuallyEq (.of_forall fun y => h0 y))
    refine ContinuousLinearMap.ext fun v => ?_
    rw [show v = v.1 • (1, 0) + v.2 • (0, 1) by ext <;> simp, map_add, map_smul, map_smul, h2, h3]
    simp
  choose C hC using fun k => exists_iteratedDeriv_le_sq k hf h0 hfd (max |a| |b|)
  refine ⟨∑ i ∈ Finset.range (m + 1), |C i| + 1, by positivity, fun s hs i hi x => ?_⟩
  by_cases hx : x ∈ Icc a b
  · refine (hC i s x (hs.trans hr) (abs_le_max_abs_abs hx.1 hx.2)).trans ?_
    gcongr
    exact (le_abs_self _).trans ((Finset.single_le_sum (f := fun i => |C i|)
      (fun _ _ => abs_nonneg _) (Finset.mem_range.2 (Nat.lt_succ_of_le hi))).trans (by simp))
  · have hs' : IsSupportedField a b fun y => f (s, y) :=
      ⟨hf.comp (contDiff_const.prodMk contDiff_id), hab s hs⟩
    rw [(hs'.eventuallyEq_zero hx).iteratedDeriv_eq, iteratedDeriv_const]
    simp only [ite_self, norm_zero]
    positivity

/-- The derivatives of a smooth function with bounded support are bounded. -/
theorem IsSupportedField.exists_derivBound {a b : ℝ} {ψ : ℝ → ℝ} (hψ : IsSupportedField a b ψ)
    (m : ℕ) : ∃ C, 0 < C ∧ DerivBound m C ψ := by
  obtain ⟨C, hC, h⟩ := exists_derivBound_sq m (f := fun p => p.1 ^ 2 * ψ p.2) (a := a) (b := b)
    ((contDiff_fst.pow 2).mul (hψ.contDiff.comp contDiff_snd)) (by simp)
    (fun x => by simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (ψ x)) le_rfl
    fun s _ x hx => by simp [hψ.eq_zero x hx]
  exact ⟨C, hC, by simpa using h 1 (by simp)⟩

/-! ### Diffeomorphisms supported in an interval -/

/-- The function `w` is an increasing diffeomorphism of the line that is the identity outside
`[a, b]`. -/
structure IsSupportedDiffeo (a b : ℝ) (w : ℝ → ℝ) : Prop where
  /-- It is smooth. -/
  contDiff : ContDiff ℝ ∞ w
  /-- Its derivative is positive. -/
  deriv_pos : ∀ x, 0 < deriv w x
  /-- It is the identity outside `[a, b]`. -/
  eq_self : ∀ x ∉ Set.Icc a b, w x = x

namespace IsSupportedDiffeo

variable {a b : ℝ} {v w : ℝ → ℝ}

protected theorem id (a b : ℝ) : IsSupportedDiffeo a b id :=
  ⟨contDiff_id, fun x => by simp, fun _ _ => rfl⟩

theorem comp (hv : IsSupportedDiffeo a b v) (hw : IsSupportedDiffeo a b w) :
    IsSupportedDiffeo a b (v ∘ w) := by
  refine ⟨hv.contDiff.comp hw.contDiff, fun x => ?_, fun x hx => ?_⟩
  · rw [deriv_comp _ (hv.contDiff.differentiable (by simp) _)
      (hw.contDiff.differentiable (by simp) _)]
    exact mul_pos (hv.deriv_pos _) (hw.deriv_pos _)
  · rw [Function.comp_apply, hw.eq_self x hx, hv.eq_self x hx]

theorem iterate (hw : IsSupportedDiffeo a b w) : ∀ k : ℕ, IsSupportedDiffeo a b w^[k]
  | 0 => .id a b
  | k + 1 => (hw.iterate k).comp hw

/-- A diffeomorphism has a smooth inverse. -/
theorem exists_leftInverse (hw : IsSupportedDiffeo a b w) :
    ∃ v, ContDiff ℝ ∞ v ∧ Function.LeftInverse v w := by
  have hmono : StrictMono w := strictMono_of_deriv_pos hw.deriv_pos
  have hsurj : Function.Surjective w := by
    refine hw.contDiff.continuous.surjective (tendsto_id.congr' ?_) (tendsto_id.congr' ?_)
    · filter_upwards [eventually_gt_atTop b] with x hx
      exact (hw.eq_self x fun h => h.2.not_gt hx).symm
    · filter_upwards [eventually_lt_atBot a] with x hx
      exact (hw.eq_self x fun h => h.1.not_gt hx).symm
  let e := (hmono.orderIsoOfSurjective w hsurj).toHomeomorph
  exact ⟨e.symm, e.contDiff_symm_deriv (fun x => (hw.deriv_pos x).ne')
    (fun x => (hw.contDiff.differentiable (by simp) x).hasDerivAt) hw.contDiff, e.symm_apply_apply⟩

end IsSupportedDiffeo

namespace IsSupportedField

variable {a b : ℝ} {ψ : ℝ → ℝ}

/-- The identity plus a function with derivative above `-1` is a diffeomorphism. -/
theorem id_add (hψ : IsSupportedField a b ψ) (h : ∀ x, -1 < deriv ψ x) :
    IsSupportedDiffeo a b (id + ψ) := by
  refine ⟨contDiff_id.add hψ.contDiff, fun x => ?_, fun x hx => by simp [hψ.eq_zero x hx]⟩
  rw [deriv_add differentiableAt_id (hψ.hasDerivAt x).differentiableAt, deriv_id]
  linarith [h x]

/-- The identity plus a function with small derivatives is a diffeomorphism. -/
theorem id_add_of_derivBound {m : ℕ} {ε : ℝ} (hψ : IsSupportedField a b ψ) (hm : 1 ≤ m)
    (h : DerivBound m ε ψ) (hε : ε < 1) : IsSupportedDiffeo a b (id + ψ) :=
  hψ.id_add fun x => by
    have := h 1 hm x
    rw [iteratedDeriv_one, Real.norm_eq_abs, abs_le] at this
    linarith

/-- Small multiples of a function give diffeomorphisms. -/
theorem eventually_isSupportedDiffeo (hψ : IsSupportedField a b ψ) :
    ∀ᶠ s : ℝ in 𝓝 0, IsSupportedDiffeo a b (id + s • ψ) := by
  obtain ⟨C, hC, h⟩ := hψ.exists_derivBound 1
  have ht : Tendsto (fun s : ℝ => |s| * C) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => |s| * C := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [ht.eventually_lt_const one_pos] with s hs
  exact (hψ.const_smul s).id_add_of_derivBound le_rfl (h.const_smul s) hs

end IsSupportedField

/-! ### Characters -/

/-- The character `χ` is constant to first order along `ψ`. -/
def IsFlat (χ : (ℝ → ℝ) → ℂ) (ψ : ℝ → ℝ) : Prop :=
  (fun s : ℝ => χ (id + s • ψ) - 1) =o[𝓝 0] fun s => s

/-- Then also along the multiples of `ψ`. -/
theorem IsFlat.const_smul {χ : (ℝ → ℝ) → ℂ} {ψ : ℝ → ℝ} (h : IsFlat χ ψ) (c : ℝ) :
    IsFlat χ (c • ψ) := by
  have ht : Tendsto (fun s : ℝ => s * c) (𝓝 0) (𝓝 0) :=
    (continuous_id.mul continuous_const).tendsto' (0 : ℝ) 0 (zero_mul c)
  refine isLittleO_iff.2 fun ε hε => ?_
  filter_upwards [ht.eventually (isLittleO_iff.1 h (show 0 < ε / (|c| + 1) by positivity))]
    with s hs
  rw [smul_smul]
  refine hs.trans ?_
  rw [norm_mul, Real.norm_eq_abs c, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [norm_nonneg s, abs_nonneg c, mul_nonneg hε.le (norm_nonneg s)]

/-- A continuous character of the diffeomorphisms supported inside the interval `(lo, hi)`. -/
structure IsIntervalCharacter (lo hi : ℝ) (χ : (ℝ → ℝ) → ℂ) : Prop where
  /-- Its values have norm one. -/
  norm_eq : ∀ {a b w}, lo < a → b < hi → IsSupportedDiffeo a b w → ‖χ w‖ = 1
  /-- It is multiplicative. -/
  map_comp : ∀ {a b v w}, lo < a → b < hi → IsSupportedDiffeo a b v → IsSupportedDiffeo a b w →
    χ (v ∘ w) = χ v * χ w
  /-- It is continuous at the identity. -/
  tendsto : ∀ {a b} {w : ℕ → ℝ → ℝ}, lo < a → b < hi → (∀ n, IsSupportedDiffeo a b (w n)) →
    (∀ k, TendstoUniformly (fun n => iteratedDeriv k (w n)) (iteratedDeriv k id) atTop) →
    Tendsto (fun n => χ (w n)) atTop (𝓝 1)

namespace IsIntervalCharacter

variable {lo hi a b : ℝ} {χ : (ℝ → ℝ) → ℂ} {w φ ψ θ : ℝ → ℝ}

theorem map_id (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi) : χ id = 1 := by
  have h1 := hχ.map_comp ha hb (.id a b) (.id a b)
  have h2 := hχ.norm_eq ha hb (.id a b)
  rw [Function.comp_id] at h1
  exact (mul_eq_left₀ fun h => by simp [h] at h2).1 h1.symm

theorem map_iterate (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hw : IsSupportedDiffeo a b w) (k : ℕ) : χ w^[k] = χ w ^ k := by
  induction k with
  | zero => rw [pow_zero, Function.iterate_zero, hχ.map_id ha hb]
  | succ k ih => rw [Function.iterate_succ, hχ.map_comp ha hb (hw.iterate k) hw, ih, pow_succ]

theorem eventually_norm_eq (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hψ : IsSupportedField a b ψ) : ∀ᶠ s : ℝ in 𝓝 0, ‖χ (id + s • ψ)‖ = 1 :=
  hψ.eventually_isSupportedDiffeo.mono fun _ h => hχ.norm_eq ha hb h

/-- Near the identity, in some norm of derivatives, the values are near one. -/
theorem exists_derivBound (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi) :
    ∃ m : ℕ, 1 ≤ m ∧ ∃ δ : ℝ, 0 < δ ∧ δ < 1 ∧ ∀ w, IsSupportedDiffeo a b w →
      DerivBound m δ (w - id) → ‖χ w - 1‖ ≤ 1 / 2 := by
  by_contra! H
  have h (n : ℕ) := H (n + 1) (by omega) (1 / ((n : ℝ) + 2)) (by positivity)
    (by rw [div_lt_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)])
  choose w hw hbd hlt using h
  have ht := hχ.tendsto ha hb hw fun k => by
    rw [Metric.tendstoUniformly_iff]
    intro ε hε
    filter_upwards [eventually_ge_atTop k,
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const hε] with n hn hn' x
    have h1 := hbd n k (by omega) x
    rw [iteratedDeriv_sub (((hw n).contDiff.of_le (by exact_mod_cast le_top)).contDiffAt)
      contDiff_id.contDiffAt] at h1
    rw [dist_comm, dist_eq_norm]
    refine (h1.trans ?_).trans_lt hn'
    gcongr
    norm_num
  obtain ⟨n, hn⟩ := ((Metric.tendsto_nhds.1 ht) (1 / 2) (by norm_num)).exists
  rw [dist_eq_norm] at hn
  exact (hlt n).not_gt hn

/-- **A continuous character is Lipschitz at the identity**, in some norm of derivatives. -/
theorem exists_lipschitz (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi) :
    ∃ m : ℕ, ∃ C δ : ℝ, 0 < C ∧ 0 < δ ∧ ∀ ψ ε, IsSupportedField a b ψ → DerivBound m ε ψ →
      0 < ε → ε ≤ δ → ‖χ (id + ψ) - 1‖ ≤ C * ε := by
  obtain ⟨m, hm, δ, hδ, hδ1, H⟩ := hχ.exists_derivBound ha hb
  set M : ℝ := m.factorial * 2 ^ m with hM
  have hM1 : 1 ≤ M := one_le_mul_of_one_le_of_one_le (by exact_mod_cast m.factorial_pos)
    (one_le_pow₀ one_le_two)
  refine ⟨m, 2 * M / δ, δ / M, by positivity, by positivity, fun ψ ε hψ h hε hεδ => ?_⟩
  have hε1 : ε < 1 := hεδ.trans_lt (by rw [div_lt_one (by positivity)]; linarith)
  have hw := hψ.id_add_of_derivBound hm h hε1
  set n := ⌊δ / (M * ε)⌋₊ with hn
  have hn1 : 1 ≤ δ / (M * ε) := by
    rw [le_div_iff₀ (by positivity)]
    rw [le_div_iff₀ (by positivity)] at hεδ
    linarith
  have hnle : (n : ℝ) * (M * ε) ≤ δ := by
    rw [← le_div_iff₀ (by positivity)]
    exact Nat.floor_le (by positivity)
  have hnge : δ / (M * ε) ≤ 2 * n := by
    have h1 := Nat.lt_floor_add_one (δ / (M * ε))
    have h2 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_floor_iff _ |>.2 hn1
    linarith
  have hpow (k : ℕ) (hk : k ≤ n) : ‖χ (id + ψ) ^ k - 1‖ ≤ 1 / 2 := by
    have hkn : (k : ℝ) * (M * ε) ≤ δ := le_trans (by gcongr) hnle
    rw [← hχ.map_iterate ha hb hw]
    exact H _ (hw.iterate k) ((h.iterate hψ.contDiff k (hkn.trans hδ1.le)).mono hkn)
  generalize χ (id + ψ) = z at hpow
  have hsum : (n : ℝ) / 2 ≤ ‖∑ k ∈ Finset.range n, z ^ k‖ := by
    have h1 : ‖∑ k ∈ Finset.range n, (z ^ k - 1)‖ ≤ n * (1 / 2) := by
      refine (norm_sum_le_of_le _ fun k hk => hpow k (Finset.mem_range.1 hk).le).trans_eq ?_
      simp
    rw [Finset.sum_sub_distrib] at h1
    have h2 := norm_sub_norm_le (n : ℂ) (n - ∑ k ∈ Finset.range n, z ^ k)
    rw [sub_sub_cancel, Complex.norm_natCast] at h2
    rw [norm_sub_rev] at h1
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at h1
    linarith
  have hmul : ‖∑ k ∈ Finset.range n, z ^ k‖ * ‖z - 1‖ ≤ 1 / 2 := by
    rw [← norm_mul, geom_sum_mul]
    exact hpow n le_rfl
  have h1 : (n : ℝ) / 2 * ‖z - 1‖ ≤ 1 / 2 :=
    (mul_le_mul_of_nonneg_right hsum (norm_nonneg _)).trans hmul
  have h2 : δ / (M * ε) * ‖z - 1‖ ≤ 2 := by
    refine (mul_le_mul_of_nonneg_right hnge (norm_nonneg _)).trans ?_
    linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h2
  rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
  linarith

/-- The values on a smooth family of diffeomorphisms that is constant to first order. -/
theorem isLittleO_family (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f (0, x) = 0)
    (h1 : ∀ x, HasDerivAt (fun s => f (s, x)) 0 0) (hab : ∀ s, ∀ x ∉ Icc a b, f (s, x) = 0) :
    (fun s => χ (id + fun x => f (s, x)) - 1) =o[𝓝 0] fun s => s := by
  obtain ⟨m, C, δ, hC, hδ, H⟩ := hχ.exists_lipschitz ha hb
  obtain ⟨D, hD, hbd⟩ := exists_derivBound_sq m hf h0 h1 le_rfl fun s _ => hab s
  refine (IsBigO.of_bound (C * D) ?_).trans_isLittleO (isLittleO_pow_id one_lt_two)
  have hsq : Tendsto (fun s : ℝ => D * s ^ 2) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => D * s ^ 2 := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [hsq.eventually_le_const hδ, Metric.closedBall_mem_nhds (0 : ℝ) one_pos]
    with s hs hs1
  rcases eq_or_ne s 0 with rfl | hs0
  · have : (id + fun x => f (0, x)) = id := by ext x; simp [h0]
    simp [this, hχ.map_id ha hb]
  · rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hs1
    refine (H _ _ ⟨hf.comp (contDiff_const.prodMk contDiff_id), hab s⟩ (hbd s hs1)
      (by positivity) hs).trans_eq ?_
    rw [norm_pow, Real.norm_eq_abs, sq_abs]
    ring

/-- To first order, the values along three functions with sum zero have product one. -/
theorem isLittleO_mul_mul (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hψ : IsSupportedField a b ψ) (hφ : IsSupportedField a b φ) (hθ : IsSupportedField a b θ)
    (hsum : ψ + φ + θ = 0) :
    (fun s : ℝ => χ (id + s • ψ) * χ (id + s • φ) * χ (id + s • θ) - 1) =o[𝓝 0] fun s => s := by
  have hd {φ u : ℝ → ℝ} {u' : ℝ} (hφ : IsSupportedField a b φ) (hu : HasDerivAt u u' 0) :
      HasDerivAt (fun s => u s + s * φ (u s)) (u' + φ (u 0)) 0 :=
    (hu.add ((hasDerivAt_id (0 : ℝ)).mul ((hφ.hasDerivAt (u 0)).comp 0 hu))).congr_deriv (by simp)
  obtain ⟨hψ1, hφ1, hθ1⟩ := And.intro hψ.contDiff (And.intro hφ.contDiff hθ.contDiff)
  have h := hχ.isLittleO_family ha hb (f := fun p =>
    p.2 + p.1 * θ p.2 + p.1 * φ (p.2 + p.1 * θ p.2) +
      p.1 * ψ (p.2 + p.1 * θ p.2 + p.1 * φ (p.2 + p.1 * θ p.2)) - p.2) (by fun_prop) (by simp)
    (fun x => by
      have h2 := congrFun hsum x
      simp only [Pi.add_apply, Pi.zero_apply] at h2
      refine ((hd hψ (hd hφ (hd hθ (hasDerivAt_const (0 : ℝ) x)))).sub_const x).congr_deriv ?_
      simp only [zero_mul, add_zero, zero_add]
      linarith)
    (fun s x hx => by simp [hψ.eq_zero x hx, hφ.eq_zero x hx, hθ.eq_zero x hx])
  refine h.congr' ?_ .rfl
  filter_upwards [hψ.eventually_isSupportedDiffeo, hφ.eventually_isSupportedDiffeo,
    hθ.eventually_isSupportedDiffeo] with s h1 h2 h3
  rw [← hχ.map_comp ha hb h1 h2, ← hχ.map_comp ha hb (h1.comp h2) h3]
  congr 2
  ext x
  simp

/-- If the values along two functions have product one to first order, the character is flat along
their sum. -/
theorem isFlat_add_of_isLittleO (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hψ : IsSupportedField a b ψ) (hφ : IsSupportedField a b φ)
    (h : (fun s : ℝ => χ (id + s • ψ) * χ (id + s • φ) - 1) =o[𝓝 0] fun s => s) :
    IsFlat χ (ψ + φ) := by
  have hθ := (hψ.add hφ).const_smul (-1)
  suffices IsFlat χ ((-1 : ℝ) • (ψ + φ)) by simpa using this.const_smul (-1)
  have h1 := hχ.isLittleO_mul_mul ha hb hψ hφ hθ (by module)
  refine isLittleO_iff.2 fun c hc => ?_
  filter_upwards [isLittleO_iff.1 h (half_pos hc), isLittleO_iff.1 h1 (half_pos hc),
    hχ.eventually_norm_eq ha hb hθ] with s h2 h3 h4
  generalize χ (id + s • ψ) * χ (id + s • φ) = A at *
  generalize χ (id + s • (-1 : ℝ) • (ψ + φ)) = D at *
  calc ‖D - 1‖ = ‖(A * D - 1) - (A - 1) * D‖ := by ring_nf
    _ ≤ ‖A * D - 1‖ + ‖(A - 1) * D‖ := norm_sub_le _ _
    _ = ‖A * D - 1‖ + ‖A - 1‖ := by rw [norm_mul, h4, mul_one]
    _ ≤ c * ‖s‖ := by linarith

theorem isFlat_add (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hψ : IsSupportedField a b ψ) (hφ : IsSupportedField a b φ) (h : IsFlat χ ψ)
    (h' : IsFlat χ φ) : IsFlat χ (ψ + φ) := by
  refine hχ.isFlat_add_of_isLittleO ha hb hψ hφ (isLittleO_iff.2 fun c hc => ?_)
  filter_upwards [isLittleO_iff.1 h (half_pos hc), isLittleO_iff.1 h' (half_pos hc),
    hχ.eventually_norm_eq ha hb hφ] with s h2 h3 h4
  generalize χ (id + s • ψ) = A at *
  generalize χ (id + s • φ) = B at *
  calc ‖A * B - 1‖ = ‖(A - 1) * B + (B - 1)‖ := by ring_nf
    _ ≤ ‖(A - 1) * B‖ + ‖B - 1‖ := norm_add_le _ _
    _ = ‖A - 1‖ + ‖B - 1‖ := by rw [norm_mul, h4, mul_one]
    _ ≤ c * ‖s‖ := by linarith

/-- A character with the same values along two functions is flat along their difference. -/
theorem isFlat_sub (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hψ : IsSupportedField a b ψ) (hφ : IsSupportedField a b φ)
    (h : ∀ᶠ s : ℝ in 𝓝 0, χ (id + s • ψ) = χ (id + s • φ)) : IsFlat χ (ψ - φ) := by
  have h1 := hχ.isLittleO_mul_mul ha hb hφ (hφ.const_smul (-1)) (hφ.const_smul 0) (by simp)
  rw [show ψ - φ = ψ + (-1 : ℝ) • φ by simp [sub_eq_add_neg]]
  refine hχ.isFlat_add_of_isLittleO ha hb hψ (hφ.const_smul (-1)) (h1.congr' ?_ .rfl)
  filter_upwards [h] with s hs
  rw [hs, zero_smul, smul_zero, add_zero, hχ.map_id ha hb, mul_one]

/-- The functions along which a character is flat are closed under limits. -/
theorem exists_isFlat_of_forall (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi) :
    ∃ m : ℕ, ∀ ψ, IsSupportedField a b ψ → (∀ ε > 0, ∃ φ, IsSupportedField a b φ ∧ IsFlat χ φ ∧
      DerivBound m ε (ψ - φ)) → IsFlat χ ψ := by
  obtain ⟨m, C, δ, hC, hδ, H⟩ := hχ.exists_lipschitz ha hb
  refine ⟨m, fun ψ hψ h => ?_⟩
  have hψ' := hψ.const_smul (-1)
  suffices IsFlat χ ((-1 : ℝ) • ψ) by simpa using this.const_smul (-1)
  refine isLittleO_iff.2 fun c hc => ?_
  obtain ⟨φ, hφ, hflat, hbd⟩ := h (c / (3 * C)) (by positivity)
  have hc3 : 0 < c / 3 := by positivity
  have h1 := hχ.isLittleO_mul_mul ha hb (hψ.sub hφ) hφ hψ' (by simp)
  have hs0 : Tendsto (fun s : ℝ => |s| * (c / (3 * C))) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => |s| * (c / (3 * C)) := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [isLittleO_iff.1 hflat hc3, isLittleO_iff.1 h1 hc3,
    hχ.eventually_norm_eq ha hb hφ, hχ.eventually_norm_eq ha hb hψ', hs0.eventually_le_const hδ]
    with s h2 h3 h4 h5 h6
  rcases eq_or_ne s 0 with rfl | hs
  · simp [hχ.map_id ha hb]
  have h7 := H (s • (ψ - φ)) _ ((hψ.sub hφ).const_smul s) (hbd.const_smul s) (by positivity) h6
  have h8 : C * (|s| * (c / (3 * C))) = c / 3 * ‖s‖ := by
    rw [Real.norm_eq_abs]
    field_simp
  rw [h8] at h7
  generalize χ (id + s • (ψ - φ)) = A at *
  generalize χ (id + s • φ) = B at *
  generalize χ (id + s • (-1 : ℝ) • ψ) = D at *
  calc ‖D - 1‖ = ‖(A * B * D - 1) - (A - 1) * (B * D) - (B - 1) * D‖ := by ring_nf
    _ ≤ ‖A * B * D - 1‖ + ‖(A - 1) * (B * D)‖ + ‖(B - 1) * D‖ :=
      (norm_sub_le _ _).trans (add_le_add_left (norm_sub_le _ _) _)
    _ = ‖A * B * D - 1‖ + ‖A - 1‖ + ‖B - 1‖ := by simp [h4, h5]
    _ ≤ c * ‖s‖ := by linarith

/-- If the values of a character do not change along a smooth family of functions, the character is
flat along the derivative of the family. -/
theorem isFlat_of_family (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hψ : IsSupportedField a b ψ) (hθ : IsSupportedField a b θ) {f : ℝ × ℝ → ℝ}
    (hf : ContDiff ℝ ∞ f) (h0 : ∀ x, f (0, x) = ψ x)
    (h1 : ∀ x, HasDerivAt (fun t => f (t, x)) (θ x) 0)
    (h : ∀ᶠ t in 𝓝 0, (∀ x ∉ Icc a b, f (t, x) = 0) ∧
      ∀ᶠ s : ℝ in 𝓝 0, χ (id + s • fun x => f (t, x)) = χ (id + s • ψ)) : IsFlat χ θ := by
  obtain ⟨m, H⟩ := hχ.exists_isFlat_of_forall ha hb
  obtain ⟨r, hr, hr1, h⟩ : ∃ r > 0, r ≤ 1 ∧ ∀ t, |t| ≤ r → (∀ x ∉ Icc a b, f (t, x) = 0) ∧
      ∀ᶠ s : ℝ in 𝓝 0, χ (id + s • fun x => f (t, x)) = χ (id + s • ψ) := by
    obtain ⟨r, hr, h⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 h
    exact ⟨min r 1, lt_min hr one_pos, min_le_right _ _, fun t ht =>
      h (by simpa using ht.trans (min_le_left _ _))⟩
  obtain ⟨C, hC, hbd⟩ := exists_derivBound_sq m (f := fun p => f p - ψ p.2 - p.1 * θ p.2)
    (a := a) (b := b) ((hf.sub (hψ.contDiff.comp contDiff_snd)).sub
      (contDiff_fst.mul (hθ.contDiff.comp contDiff_snd))) (fun x => by simp [h0])
    (fun x => (((h1 x).sub_const (ψ x)).sub ((hasDerivAt_id (0 : ℝ)).mul_const (θ x))).congr_deriv
      (by simp)) hr1 fun t ht x hx => by simp [(h t ht).1 x hx, hψ.eq_zero x hx, hθ.eq_zero x hx]
  refine H θ hθ fun ε hε => ?_
  set t := min r (ε / C) with ht
  have ht0 : 0 < t := lt_min hr (by positivity)
  have htr : |t| ≤ r := by rw [abs_of_pos ht0]; exact min_le_left _ _
  have hft : IsSupportedField a b fun x => f (t, x) :=
    ⟨hf.comp (contDiff_const.prodMk contDiff_id), (h t htr).1⟩
  refine ⟨t⁻¹ • ((fun x => f (t, x)) - ψ), (hft.sub hψ).const_smul t⁻¹,
    (hχ.isFlat_sub ha hb hft hψ (h t htr).2).const_smul _, ?_⟩
  have h2 := (hbd t htr).const_smul (-t⁻¹)
  have h3 : (-t⁻¹) • (fun x => f (t, x) - ψ x - t * θ x) = θ - t⁻¹ • ((fun x => f (t, x)) - ψ) := by
    ext x
    simp only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    field_simp
    ring
  rw [h3] at h2
  refine h2.mono ?_
  rw [abs_neg, abs_of_pos (inv_pos.2 ht0)]
  calc t⁻¹ * (C * t ^ 2) = C * t := by field_simp
    _ ≤ C * (ε / C) := by gcongr; exact min_le_right _ _
    _ = ε := by field_simp

/-- Conjugation by an affine map that is cut off outside an interval does not change the values. -/
theorem exists_forall_affine (hχ : IsIntervalCharacter lo hi χ) {a' b' : ℝ} (ha : lo < a')
    (ha' : a' < a) (hab : a ≤ b) (hb' : b < b') (hb : b' < hi) :
    ∃ δ > 0, ∀ p q : ℝ, |p| ≤ δ → |q| ≤ δ → ∀ ψ, IsSupportedField a b ψ →
      (∀ x ∉ Icc a' b', (1 + p) * ψ ((x - q) / (1 + p)) = 0) ∧ ∀ᶠ s : ℝ in 𝓝 0,
        χ (id + s • fun x => (1 + p) * ψ ((x - q) / (1 + p))) = χ (id + s • ψ) := by
  obtain ⟨r, hr, hra, hrb⟩ : ∃ r > 0, a' ≤ a - 2 * r ∧ b + 2 * r ≤ b' :=
    ⟨min (a - a') (b' - b) / 2, half_pos (lt_min (by linarith) (by linarith)),
      by linarith [min_le_left (a - a') (b' - b)], by linarith [min_le_right (a - a') (b' - b)]⟩
  let β : ContDiffBump ((a + b) / 2) :=
    ⟨(b - a) / 2 + r, (b - a) / 2 + 2 * r, by linarith, by linarith⟩
  have hβ1 (x : ℝ) (hx : x ∈ Icc (a - r) (b + r)) : β x = 1 := by
    refine β.one_of_mem_closedBall ?_
    rw [Metric.mem_closedBall, Real.dist_eq, abs_le]
    constructor <;> simp only [β] <;> linarith [hx.1, hx.2]
  have hβ : IsSupportedField a' b' β := by
    refine ⟨β.contDiff, fun x hx => β.zero_of_le_dist (le_of_not_gt fun h => hx ?_)⟩
    rw [Real.dist_eq, abs_lt] at h
    simp only [β] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  obtain ⟨C, hC, hbC⟩ := hβ.id_mul.exists_derivBound 1
  obtain ⟨D, hD, hbD⟩ := hβ.exists_derivBound 1
  obtain ⟨δ, hδ, hδ1, hδ2, hδ3⟩ : ∃ δ > 0, δ ≤ 1 / 2 ∧ δ * (C + D) < 1 ∧
      δ * (|a| + |b| + 1) ≤ r := by
    refine ⟨min (1 / 2) (min (1 / (2 * (C + D))) (r / (|a| + |b| + 1))), by positivity,
      min_le_left _ _, ?_, ?_⟩
    · calc _ ≤ 1 / (2 * (C + D)) * (C + D) := by
            gcongr
            exact (min_le_right _ _).trans (min_le_left _ _)
        _ < 1 := by
          field_simp
          norm_num
    · calc _ ≤ r / (|a| + |b| + 1) * (|a| + |b| + 1) := by
            gcongr
            exact (min_le_right _ _).trans (min_le_right _ _)
        _ = r := by field_simp
  refine ⟨δ, hδ, fun p q hp hq ψ hψ => ?_⟩
  have hp1 : 0 < 1 + p := by linarith [(abs_le.1 hp).1]
  obtain ⟨S, hS, hSx⟩ : ∃ S, IsSupportedDiffeo a' b' S ∧
      ∀ x ∈ Icc (a - r) (b + r), S x = (1 + p) * x + q := by
    have hpβ := hβ.id_mul.const_smul p
    have hqβ := hβ.const_smul q
    refine ⟨id + (p • (id * ⇑β) + q • ⇑β), (hpβ.add hqβ).id_add_of_derivBound le_rfl
      (.add hpβ.contDiff hqβ.contDiff (hbC.const_smul p) (hbD.const_smul q)) ?_, fun x hx => ?_⟩
    · nlinarith [mul_le_mul_of_nonneg_right hp hC.le, mul_le_mul_of_nonneg_right hq hD.le]
    · simp [hβ1 x hx]
      ring
  have hmono : StrictMono S := strictMono_of_deriv_pos hS.deriv_pos
  have hψS (x : ℝ) : ψ ((S x - q) / (1 + p)) = ψ x := by
    by_cases hx : x ∈ Icc (a - r) (b + r)
    · rw [hSx x hx, add_sub_cancel_right, mul_div_cancel_left₀ _ hp1.ne']
    · rw [hψ.eq_zero x fun h => hx ⟨by linarith [h.1], by linarith [h.2]⟩]
      refine hψ.eq_zero _ fun h => hx ?_
      rw [mem_Icc, le_div_iff₀ hp1, div_le_iff₀ hp1] at h
      constructor
      · refine hmono.le_iff_le.1 ?_
        rw [hSx (a - r) ⟨le_rfl, by linarith⟩]
        nlinarith [h.1]
      · refine hmono.le_iff_le.1 ?_
        rw [hSx (b + r) ⟨by linarith, le_rfl⟩]
        nlinarith [h.2]
  have hT0 : ∀ x ∉ Icc a' b', (1 + p) * ψ ((x - q) / (1 + p)) = 0 := by
    intro x hx
    rw [hψ.eq_zero _ fun h => hx ?_, mul_zero]
    set z := (x - q) / (1 + p) with hz
    have hxz : x = z + (p * z + q) := by
      rw [hz]
      field_simp
      ring
    have h1 : |p * z + q| ≤ r := by
      refine (abs_add_le _ _).trans (le_trans ?_ hδ3)
      have h2 : |z| ≤ |a| + |b| :=
        (abs_le_max_abs_abs h.1 h.2).trans (max_le_add_of_nonneg (abs_nonneg _) (abs_nonneg _))
      rw [abs_mul, mul_add δ, mul_one]
      gcongr
    rw [abs_le] at h1
    exact ⟨by linarith [h.1, h1.1], by linarith [h.2, h1.2]⟩
  refine ⟨hT0, ?_⟩
  have hT : IsSupportedField a' b' fun x => (1 + p) * ψ ((x - q) / (1 + p)) :=
    ⟨contDiff_const.mul (hψ.contDiff.comp (by fun_prop)), hT0⟩
  obtain ⟨E, hE, hbE⟩ := hψ.exists_derivBound 0
  have hs0 : Tendsto (fun s : ℝ => |s| * E) (𝓝 0) (𝓝 0) := by
    have : Continuous fun s : ℝ => |s| * E := by fun_prop
    simpa using this.tendsto 0
  filter_upwards [(hψ.mono ha'.le hb'.le).eventually_isSupportedDiffeo,
    hT.eventually_isSupportedDiffeo, hs0.eventually_le_const hr] with s h1 h2 h3
  have hne : χ S ≠ 0 := fun h => by simpa [h] using hχ.norm_eq ha hb hS
  refine mul_right_cancel₀ hne ?_
  rw [mul_comm (χ (id + s • ψ)), ← hχ.map_comp ha hb hS h1, ← hχ.map_comp ha hb h2 hS]
  congr 1
  ext x
  simp only [Function.comp_apply, Pi.add_apply, id, Pi.smul_apply, smul_eq_mul, hψS]
  by_cases hx : x ∈ Icc a b
  · have h4 : |s * ψ x| ≤ r := by
      rw [abs_mul]
      refine le_trans ?_ h3
      gcongr
      simpa using hbE 0 le_rfl x
    rw [abs_le] at h4
    rw [hSx x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
      hSx _ ⟨by linarith [hx.1, h4.1], by linarith [hx.2, h4.2]⟩]
    ring
  · simp [hψ.eq_zero x hx]

/-- **A continuous character is flat along every function.** -/
theorem isFlat (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hab : a ≤ b) (hb : b < hi)
    (hψ : IsSupportedField a b ψ) : IsFlat χ ψ := by
  obtain ⟨a', ha1, ha2⟩ := exists_between ha
  obtain ⟨b', hb1, hb2⟩ := exists_between hb
  obtain ⟨δ, hδ, H⟩ := hχ.exists_forall_affine ha1 ha2 hab hb1 hb2
  have hs0 {u : ℝ → ℝ} (hu : Continuous u) (hu0 : u 0 = 0) : ∀ᶠ t : ℝ in 𝓝 0, |u t| ≤ δ := by
    have h : Tendsto (fun t => |u t|) (𝓝 0) (𝓝 0) := by simpa [hu0] using hu.abs.tendsto 0
    exact h.eventually_le_const hδ
  -- translations
  have h1 {φ : ℝ → ℝ} (hφ : IsSupportedField a b φ) : IsFlat χ ((-1 : ℝ) • deriv φ) :=
    hχ.isFlat_of_family ha1 hb2 (hφ.mono ha2.le hb1.le)
      ((hφ.deriv.const_smul (-1)).mono ha2.le hb1.le) (f := fun p => φ (p.2 - p.1))
      (hφ.contDiff.comp (by fun_prop)) (by simp)
      (fun x => ((hφ.hasDerivAt (x - 0)).comp (0 : ℝ)
        ((hasDerivAt_id (0 : ℝ)).const_sub x)).congr_deriv (by simp))
      ((hs0 continuous_id rfl).mono fun t ht => by simpa using H 0 t (by simpa using hδ.le) ht φ hφ)
  -- scalings
  have h2 : IsFlat χ (ψ - id * deriv ψ) := by
    refine hχ.isFlat_of_family ha1 hb2 (hψ.mono ha2.le hb1.le)
      ((hψ.sub hψ.deriv.id_mul).mono ha2.le hb1.le)
      (f := fun p => Real.exp p.1 * ψ (p.2 * Real.exp (-p.1)))
      ((Real.contDiff_exp.comp contDiff_fst).mul (hψ.contDiff.comp (by fun_prop))) (by simp)
      (fun x => ?_) ?_
    · have h3 : HasDerivAt (fun t => x * Real.exp (-t)) (-x) 0 :=
        ((hasDerivAt_neg (0 : ℝ)).exp.const_mul x).congr_deriv (by simp)
      exact ((Real.hasDerivAt_exp 0).mul ((hψ.hasDerivAt _).comp (0 : ℝ) h3)).congr_deriv
        (by simp; ring)
    · filter_upwards [hs0 (u := fun t => Real.exp t - 1) (by fun_prop) (by simp)] with t ht
      simpa [Real.exp_neg, div_eq_mul_inv] using
        H (Real.exp t - 1) 0 ht (by simpa using hδ.le) ψ hψ
  have h3 := (hχ.isFlat_add ha hb (hψ.sub hψ.deriv.id_mul) hψ.id_mul.deriv h2
    (by simpa using (h1 hψ.id_mul).const_smul (-1))).const_smul (1 / 2)
  convert h3 using 1
  ext x
  have h4 : deriv (id * ψ) x = ψ x + x * deriv ψ x :=
    (((hasDerivAt_id x).mul (hψ.hasDerivAt x)).congr_deriv (by simp)).deriv
  simp only [Pi.smul_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, h4, smul_eq_mul, id]
  ring

/-- **A continuous character is trivial.** -/
theorem eq_one (hχ : IsIntervalCharacter lo hi χ) (ha : lo < a) (hb : b < hi)
    (hw : IsSupportedDiffeo a b w) : χ w = 1 := by
  rcases lt_or_ge b a with hab | hab
  · rw [show w = id from funext fun x => hw.eq_self x (by simp [hab])]
    exact hχ.map_id ha hb
  obtain ⟨φ, rfl⟩ : ∃ φ, w = id + φ := ⟨w - id, by simp⟩
  have hφ : IsSupportedField a b φ :=
    ⟨by simpa using hw.contDiff.sub contDiff_id, fun x hx => by simpa using hw.eq_self x hx⟩
  have hd (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivAt (fun t : ℝ => χ (id + t • φ)) 0 t := by
    have hwt : IsSupportedDiffeo a b (id + t • φ) := by
      refine (hφ.const_smul t).id_add fun x => ?_
      have h1 := hw.deriv_pos x
      rw [deriv_add differentiableAt_id (hφ.hasDerivAt x).differentiableAt, deriv_id] at h1
      rw [deriv_const_smul_field, smul_eq_mul]
      rcases ht.1.eq_or_lt with rfl | h0
      · simp
      · nlinarith [mul_pos h0 h1, ht.2]
    obtain ⟨v, hv, hvw⟩ := hwt.exists_leftInverse
    have hφv : IsSupportedField a b (φ ∘ v) := ⟨hφ.contDiff.comp hv, fun x hx => by
      have h1 := hvw x
      rw [hwt.eq_self x hx] at h1
      rw [Function.comp_apply, h1, hφ.eq_zero x hx]⟩
    rw [hasDerivAt_iff_isLittleO_nhds_zero]
    have h1 : (fun s : ℝ => (χ (id + s • (φ ∘ v)) - 1) * χ (id + t • φ)) =o[𝓝 0] fun s => s := by
      refine isLittleO_iff.2 fun c hc => ?_
      filter_upwards [isLittleO_iff.1 (hχ.isFlat ha hab hb hφv) hc] with s hs
      rwa [norm_mul, hχ.norm_eq ha hb hwt, mul_one]
    refine h1.congr' ?_ .rfl
    filter_upwards [hφv.eventually_isSupportedDiffeo] with s hs
    rw [smul_zero, sub_zero, sub_mul, one_mul, ← hχ.map_comp ha hb hs hwt]
    congr 2
    ext x
    have h2 := hvw x
    simp only [Pi.add_apply, Pi.smul_apply, id, smul_eq_mul] at h2
    simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, id, smul_eq_mul, h2]
    ring
  have h := constant_of_has_deriv_right_zero (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t ⟨ht.1, ht.2.le⟩).hasDerivWithinAt) 1 ⟨zero_le_one, le_rfl⟩
  simpa [hχ.map_id ha hb] using h

end IsIntervalCharacter

/-- **A continuous character of the diffeomorphisms supported inside an open interval is
trivial.** -/
theorem eq_one_of_continuous_character {lo hi : ℝ} (χ : (ℝ → ℝ) → ℂ)
    (norm_eq : ∀ {a b w}, lo < a → b < hi → IsSupportedDiffeo a b w → ‖χ w‖ = 1)
    (map_comp : ∀ {a b v w}, lo < a → b < hi → IsSupportedDiffeo a b v → IsSupportedDiffeo a b w →
      χ (v ∘ w) = χ v * χ w)
    (tendsto : ∀ {a b} {w : ℕ → ℝ → ℝ}, lo < a → b < hi → (∀ n, IsSupportedDiffeo a b (w n)) →
      (∀ k, TendstoUniformly (fun n => iteratedDeriv k (w n)) (iteratedDeriv k id) atTop) →
      Tendsto (fun n => χ (w n)) atTop (𝓝 1))
    {a b : ℝ} {w : ℝ → ℝ} (ha : lo < a) (hb : b < hi) (hw : IsSupportedDiffeo a b w) :
    χ w = 1 :=
  IsIntervalCharacter.eq_one ⟨norm_eq, map_comp, tendsto⟩ ha hb hw

end Supplements

end
