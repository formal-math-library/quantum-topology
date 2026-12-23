/-
Curves in the pillowcase that avoid the representations of a knot group.
-/
import Canon.Lemmas.LowDimensionalTopology.PropertyP.NearCentral
import Canon.Lemmas.Gauge.TorusSU2
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.GroupTheory.Abelianization.Defs

/-!
# From curves in the pillowcase to representations killing a slope

Let `G` be a finitely generated group with a normal generator `μ` and an element `lam` of the
commutator subgroup, such as the group of a knot with its meridian and longitude.  The angles
`(α, β)` of the commuting images of `μ` and `lam` under a representation in `SU(2)` are a point
of the pillowcase.  Suppose that every graph `β = π + g α`, for `g` smooth, odd and
`2π`-periodic, meets the image of the representations.  Then for `0 < |p / q| ≤ 2` some
representation with non-commutative image kills `μ ^ p * lam ^ q`.

Otherwise such a graph could be laid along the line `p α + q β ∈ 2πℤ` away from the ends of
`[0, π]`, near which only representations with `β = 0` occur, and kept strictly between `β = 0`
and `β = 2π`; it would then miss every representation.

## Main result

* `LowDimensionalTopology.exists_noncommutative_of_forall_curve`.
-/

open Matrix Gauge
open scoped ContDiff Matrix.Norms.L2Operator

namespace LowDimensionalTopology

variable {G : Type*} [Group G]

/-- The inclusion of `SU(2)` in `U(2)`. -/
private def toUnitary :
    specialUnitaryGroup (Fin 2) ℂ →* unitary (Matrix (Fin 2) (Fin 2) ℂ) :=
  Submonoid.inclusion fun _ h => (mem_specialUnitaryGroup_iff.1 h).1

/-- The squared distance of `e^{iα}` to a sign. -/
private theorem norm_exp_sub_sq (α c : ℝ) :
    ‖Complex.exp (α * Complex.I) - c‖ ^ 2 = 1 + c ^ 2 - 2 * c * Real.cos α := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  linear_combination Real.sin_sq_add_cos_sq α

/-- The distance of a diagonal element to a sign. -/
private theorem norm_torusSU2_exp_sub_lt {α c δ : ℝ} (hδ : 0 < δ) (hc : c ^ 2 = 1)
    (h : 2 - 2 * c * Real.cos α < δ ^ 2) :
    ‖(torusSU2 (Circle.exp α) : Matrix (Fin 2) (Fin 2) ℂ) - diagonal fun _ => (c : ℂ)‖ < δ := by
  rw [coe_torusSU2_exp, diagonal_sub, l2_opNorm_diagonal, pi_norm_lt_iff hδ, Fin.forall_fin_two]
  have key : ∀ a : ℝ, Real.cos a = Real.cos α → ‖Complex.exp (a * Complex.I) - c‖ < δ :=
    fun a ha => lt_of_pow_lt_pow_left₀ 2 hδ.le (by rw [norm_exp_sub_sq, ha, hc]; linarith)
  exact ⟨by simpa using key α rfl, by simpa using key (-α) (Real.cos_neg α)⟩

/-- Near the ends of the pillowcase every representation kills the commutator subgroup: if the
image of a normal generator is conjugate to a diagonal element whose cosine is close to `±1`,
the image is commutative. -/
private theorem exists_pos_forall_commute [Group.FG G] {μ : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) :
    ∃ δ > 0, ∀ (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
      ρ μ = torusSU2 (Circle.exp α) → 1 - δ < |Real.cos α| → ∀ a b, Commute (ρ a) (ρ b) := by
  have hcomm : ∀ c : ℂ, ∀ M : Matrix (Fin 2) (Fin 2) ℂ, Commute (diagonal fun _ => c) M :=
    fun c M => by
      rw [← smul_one_eq_diagonal]
      exact (Commute.one_left M).smul_left c
  obtain ⟨δ₁, hδ₁, h₁⟩ := exists_pos_forall_mem_zpowers_of_norm_sub_lt (G := G) hμ
    (hcomm ((1 : ℝ) : ℂ))
  obtain ⟨δ₂, hδ₂, h₂⟩ := exists_pos_forall_mem_zpowers_of_norm_sub_lt (G := G) hμ
    (hcomm ((-1 : ℝ) : ℂ))
  refine ⟨min (δ₁ ^ 2) (δ₂ ^ 2) / 2, by positivity, fun ρ α hα hcos a b => ?_⟩
  suffices hsuf : ∀ x, toUnitary (ρ x) ∈ Subgroup.zpowers (toUnitary (ρ μ)) by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hsuf a)
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hsuf b)
    have h : Commute (toUnitary (ρ a)) (toUnitary (ρ b)) := by
      rw [← hm, ← hn]
      exact Commute.zpow_zpow_self _ _ _
    exact Submonoid.inclusion_injective _ (by simpa [toUnitary] using h.eq)
  have hval : ((toUnitary.comp ρ μ : unitary _) : Matrix (Fin 2) (Fin 2) ℂ) =
      torusSU2 (Circle.exp α) := by
    simp [toUnitary, hα]
  rcases le_or_gt 0 (Real.cos α) with hpos | hneg
  · refine h₁ (toUnitary.comp ρ) ?_
    rw [hval]
    refine norm_torusSU2_exp_sub_lt hδ₁ (by norm_num) ?_
    rw [abs_of_nonneg hpos] at hcos
    linarith [min_le_left (δ₁ ^ 2) (δ₂ ^ 2)]
  · refine h₂ (toUnitary.comp ρ) ?_
    rw [hval]
    refine norm_torusSU2_exp_sub_lt hδ₂ (by norm_num) ?_
    rw [abs_of_neg hneg] at hcos
    linarith [min_le_right (δ₁ ^ 2) (δ₂ ^ 2)]

/-- A smooth odd periodic function which on the middle of `[0, π]` is the given affine function
`L`, and which stays inside `(-π, π)` when `L` does so on `(0, π)`. -/
private theorem exists_odd_periodic_eq_affine {A B η : ℝ} (hη : 0 < η)
    (hL : ∀ t ∈ Set.Ioo 0 Real.pi, |A + B * t| < Real.pi) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ Function.Odd g ∧ Function.Periodic g (2 * Real.pi) ∧
      (∀ α, |g α| < Real.pi) ∧
      ∀ α, |Real.cos α| ≤ 1 - η → ∃ (s : ℤ) (t : ℝ), (s = 1 ∨ s = -1) ∧
        Circle.exp α = Circle.exp (s * t) ∧ g α = s * (A + B * t) := by
  set r : ℝ := max (1 - η) (1 / 2) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hr1 : r < 1 := max_lt (by linarith) (by norm_num)
  let χ : ContDiffBump (0 : ℝ) := ⟨r, (1 + r) / 2, hr0, by linarith⟩
  let F : ℝ → ℝ := fun u => χ u * ((A + B * Real.arccos u) / √(1 - u ^ 2))
  have hsupp : ∀ u : ℝ, (1 + r) / 2 < |u| → χ u = 0 := fun u hu =>
    χ.zero_of_le_dist (by simpa [Real.dist_eq, χ] using hu.le)
  have hF : ContDiff ℝ ∞ F := by
    refine contDiff_iff_contDiffAt.2 fun u => ?_
    rcases lt_or_ge |u| 1 with hu | hu
    · obtain ⟨hu1, hu2⟩ := abs_lt.1 hu
      have hsq : 0 < 1 - u ^ 2 := by nlinarith
      exact χ.contDiff.contDiffAt.mul ((contDiffAt_const.add
        (contDiffAt_const.mul (Real.contDiffAt_arccos hu1.ne' hu2.ne))).div
        ((contDiffAt_const.sub (contDiffAt_id.pow 2)).sqrt hsq.ne') (Real.sqrt_pos.2 hsq).ne')
    · refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const continuous_abs).mem_nhds
        (show (1 + r) / 2 < |u| by linarith)] with v hv
      simp [F, hsupp v hv]
  have hval : ∀ α, |Real.cos α| < 1 → ∃ (s : ℤ) (t : ℝ), (s = 1 ∨ s = -1) ∧
      t ∈ Set.Ioo 0 Real.pi ∧ Circle.exp α = Circle.exp (s * t) ∧
      F (Real.cos α) * Real.sin α = χ (Real.cos α) * (s * (A + B * t)) := by
    intro α hα
    obtain ⟨h1, h2⟩ := abs_lt.1 hα
    set t := Real.arccos (Real.cos α)
    have hcos : Real.cos t = Real.cos α := Real.cos_arccos h1.le h2.le
    have hmem : t ∈ Set.Ioo 0 Real.pi :=
      ⟨Real.arccos_pos.2 h2, lt_of_le_of_ne (Real.arccos_le_pi _)
        fun h => h1.not_ge (Real.arccos_eq_pi.1 h)⟩
    have hsin : Real.sin t = √(1 - Real.cos α ^ 2) := Real.sin_arccos _
    have hpos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi hmem.1 hmem.2
    have hfac : (Real.sin α - Real.sin t) * (Real.sin α + Real.sin t) = 0 := by
      linear_combination Real.sin_sq_add_cos_sq α - Real.sin_sq_add_cos_sq t +
        (Real.cos t + Real.cos α) * hcos
    obtain ⟨s, hs, hsα⟩ : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ Real.sin α = s * Real.sin t := by
      rcases mul_eq_zero.1 hfac with h | h
      · exact ⟨1, .inl rfl, by simpa using sub_eq_zero.1 h⟩
      · exact ⟨-1, .inr rfl, by simpa using eq_neg_of_add_eq_zero_left h⟩
    refine ⟨s, t, hs, hmem, ?_, ?_⟩
    · have hc : Real.cos ((s : ℝ) * t) = Real.cos α := by
        rcases hs with rfl | rfl <;> simp [hcos]
      have hs' : Real.sin ((s : ℝ) * t) = Real.sin α := by
        rcases hs with rfl | rfl <;> simp [hsα]
      generalize (s : ℝ) * t = θ at hc hs'
      apply Circle.ext
      apply Complex.ext <;>
        simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs']
    · have h : √(1 - Real.cos α ^ 2) ≠ 0 := hsin ▸ hpos.ne'
      simp only [F]
      rw [hsα, hsin]
      field_simp
      ring
  refine ⟨fun α => F (Real.cos α) * Real.sin α, (hF.comp Real.contDiff_cos).mul Real.contDiff_sin,
    fun α => by simp, fun α => by simp, fun α => ?_, fun α hα => ?_⟩
  · rcases lt_or_ge |Real.cos α| 1 with h | h
    · obtain ⟨s, t, hs, ht, -, heq⟩ := hval α h
      change |F (Real.cos α) * Real.sin α| < _
      rw [heq, abs_mul, abs_of_nonneg χ.nonneg]
      have hs1 : |((s : ℝ))| = 1 := by rcases hs with rfl | rfl <;> simp
      rw [abs_mul, hs1, one_mul]
      exact lt_of_le_of_lt (mul_le_of_le_one_left (abs_nonneg _) χ.le_one) (hL t ht)
    · simp [F, hsupp (Real.cos α) (by linarith), Real.pi_pos]
  · have hle : |Real.cos α| ≤ r := hα.trans (le_max_left _ _)
    obtain ⟨s, t, hs, -, hexp, heq⟩ := hval α (hle.trans_lt hr1)
    refine ⟨s, t, hs, hexp, ?_⟩
    change F (Real.cos α) * Real.sin α = _
    rw [heq, χ.one_of_mem_closedBall (by simpa [Real.dist_eq, χ] using hle), one_mul]

/-- **Representations from the curves of the pillowcase.**  Let `μ` normally generate the
finitely generated group `G`, let `lam` lie in its commutator subgroup, and suppose that for
every smooth odd `2π`-periodic `g` some representation in `SU(2)` carries `μ` and `lam`, after
conjugation, to diagonal elements of angles `α` and `π + g α`.  Then for integers `p ≠ 0` and
`q > 0` with `|p / q| ≤ 2` some representation with non-commutative image kills
`μ ^ p * lam ^ q`. -/
theorem exists_noncommutative_of_forall_curve [Group.FG G] {μ lam : G}
    (hμ : Subgroup.normalClosure {μ} = ⊤) (hlam : lam ∈ commutator G)
    (H : ∀ g : ℝ → ℝ, ContDiff ℝ ∞ g → Function.Odd g → Function.Periodic g (2 * Real.pi) →
      ∃ (ρ : G →* specialUnitaryGroup (Fin 2) ℂ) (u : specialUnitaryGroup (Fin 2) ℂ) (α : ℝ),
        u * ρ μ * u⁻¹ = torusSU2 (Circle.exp α) ∧
        u * ρ lam * u⁻¹ = torusSU2 (Circle.exp (Real.pi + g α)))
    {p q : ℤ} (hq : 0 < q) (hp : p ≠ 0) (hr : |(p : ℚ) / q| ≤ 2) :
    ∃ ρ : G →* specialUnitaryGroup (Fin 2) ℂ,
      (∃ a b, ρ a * ρ b ≠ ρ b * ρ a) ∧ ρ μ ^ p * ρ lam ^ q = 1 := by
  by_contra hcon
  obtain ⟨δ, hδ, hnear⟩ := exists_pos_forall_commute hμ
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have habs : |(p : ℝ)| ≤ 2 * q := by
    rw [abs_div, abs_of_pos (show (0 : ℚ) < q by exact_mod_cast hq),
      div_le_iff₀ (by exact_mod_cast hq)] at hr
    exact_mod_cast hr
  obtain ⟨hlow, hhigh⟩ := abs_le.1 habs
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ∀ t ∈ Set.Ioo (0 : ℝ) Real.pi,
      |2 * Real.pi * k - Real.pi + -((p : ℝ) / q) * t| < Real.pi := by
    refine ⟨if 0 < p then 1 else 0, fun t ht => ?_⟩
    rw [abs_lt]
    have hmul : (p : ℝ) / q * t * q = p * t := by field_simp
    split_ifs with h
    · have : (0 : ℝ) < p := by exact_mod_cast h
      push_cast
      constructor <;> nlinarith [mul_pos this ht.1, ht.2, Real.pi_pos]
    · have : (p : ℝ) < 0 := by exact_mod_cast lt_of_le_of_ne (not_lt.1 h) hp
      push_cast
      constructor <;> nlinarith [mul_neg_of_neg_of_pos this ht.1, ht.2, Real.pi_pos]
  obtain ⟨g, hg, hodd, hper, hlt, hline⟩ := exists_odd_periodic_eq_affine hδ hk
  obtain ⟨ρ, u, α, hρμ, hρlam⟩ := H g hg hodd hper
  set σ : G →* specialUnitaryGroup (Fin 2) ℂ := (MulAut.conj u).toMonoidHom.comp ρ
  have hσμ : σ μ = torusSU2 (Circle.exp α) := by simpa [σ] using hρμ
  have hσlam : σ lam = torusSU2 (Circle.exp (Real.pi + g α)) := by simpa [σ] using hρlam
  have hfalse : (∀ a b, Commute (σ a) (σ b)) → False := fun hcomm => by
    have h1 : σ lam = 1 := by
      suffices hker : commutator G ≤ σ.ker from hker hlam
      rw [commutator_def, Subgroup.commutator_le]
      intro a _ b _
      rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
      exact hcomm a b
    have hentry : ((Circle.exp (Real.pi + g α) : Circle) : ℂ) = 1 := by
      have h := congrArg (fun M : specialUnitaryGroup (Fin 2) ℂ =>
        (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) (hσlam.symm.trans h1)
      simpa only [coe_torusSU2, diagonal_apply_eq, Matrix.cons_val_zero, OneMemClass.coe_one,
        one_apply_eq] using h
    obtain ⟨n, hn⟩ := Circle.exp_eq_one.1 (Circle.ext hentry : Circle.exp (Real.pi + g α) = 1)
    obtain ⟨hg1, hg2⟩ := abs_lt.1 (hlt α)
    have hn1 : (0 : ℝ) < n := by nlinarith [Real.pi_pos]
    have hn2 : (n : ℝ) < 1 := by nlinarith [Real.pi_pos]
    have : (0 : ℤ) < n := by exact_mod_cast hn1
    have : n < 1 := by exact_mod_cast hn2
    omega
  rcases lt_or_ge (1 - δ) |Real.cos α| with hend | hmid
  · exact hfalse (hnear σ α hσμ hend)
  · obtain ⟨s, t, hs, hexp, hgt⟩ := hline α hmid
    have hkill : σ μ ^ p * σ lam ^ q = 1 := by
      rw [hσμ, hσlam, hexp, ← map_zpow torusSU2, ← map_zpow torusSU2, ← map_mul torusSU2]
      suffices h : Circle.exp ((s : ℝ) * t) ^ p * Circle.exp (Real.pi + g α) ^ q = 1 by
        rw [h, map_one]
      rw [← Circle.exp_intCast_mul, ← Circle.exp_intCast_mul, ← Circle.exp_add]
      refine Circle.exp_eq_one.2 ?_
      rcases hs with rfl | rfl
      · refine ⟨q * k, ?_⟩
        rw [hgt]
        push_cast
        field_simp
        ring
      · refine ⟨q - q * k, ?_⟩
        rw [hgt]
        push_cast
        field_simp
        ring
    refine hfalse fun a b => by_contra fun hab => hcon ⟨σ, ⟨a, b, hab⟩, hkill⟩

end LowDimensionalTopology
