/-
Asymptotic expansions of forms sewn twice along a path of parameters.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommUniform
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Glueing.CommRegroup
import Mathlib.NumberTheory.Real.Irrational

/-!
# The expansion of sewing twice

Where sewing twice has a uniform range, along parameters `(s, t) = (x ^ b, x ^ a)` a form sewn twice
divided by the factors is, up to any power of `x`, a finite sum of double coefficients times
powers of `x`.  If that sum vanishes in every order for incommensurable `a` and `b`, the form
vanishes.

## Main results

* `FarTopology.ConformalBlocks.IsUniformSewing.isBigO_sub_sum`: the expansion.
* `FarTopology.ConformalBlocks.IsUniformSewing.eq_zero_of_flat`: it determines the form.
-/

noncomputable section

open scoped TensorProduct Manifold ContDiff Topology
open BordismB BordismB.MarkedSurface CFT ModularFunctor Metric Set Filter Asymptotics

namespace FarTopology.ConformalBlocks

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {S S₁ S₁₂ : MarkedSurface} {m : ℕ}
  {p q a b : S.points} {a₁ b₁ : S₁.points}
  {c : Module.RaySpace (TangentSpace (𝓡 2) (p : S.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (q : S.surface.carrier))}
  {d₁ : Module.RaySpace (TangentSpace (𝓡 2) (a₁ : S₁.surface.carrier)) →
    Module.RaySpace (TangentSpace (𝓡 2) (b₁ : S₁.surface.carrier))}

/-- The exponent of a label and a degree. -/
abbrev sewingExponent (i : LevelLabel hN K × ℕ) : ℝ :=
  conformalWeight i.1.weight + i.2

/-- Exponents are not negative. -/
theorem sewingExponent_nonneg (i : LevelLabel hN K × ℕ) : 0 ≤ sewingExponent i :=
  add_nonneg (conformalWeight_nonneg hN _) (Nat.cast_nonneg _)

/-- There are finitely many exponents below a bound, times a positive number. -/
theorem finite_setOf_mul_sewingExponent_lt {κ : ℝ} (hκ : 0 < κ) (E : ℝ) :
    {i : LevelLabel hN K × ℕ | κ * sewingExponent i < E}.Finite := by
  refine ((finite_univ (α := LevelLabel hN K)).prod (finite_Iio (⌈E / κ⌉₊ + 1))).subset
    fun i hi => ⟨trivial, ?_⟩
  have h1 : (i.2 : ℝ) ≤ sewingExponent i :=
    le_add_of_nonneg_left (conformalWeight_nonneg hN _)
  have h2 : sewingExponent i < E / κ := by
    rw [lt_div_iff₀ hκ, mul_comm]
    exact hi
  have h3 := (h1.trans_lt h2).trans_le (Nat.le_ceil _)
  exact mem_Iio.2 (Nat.lt_succ_of_lt (by exact_mod_cast h3))

/-- Exponents are rational. -/
theorem exists_rat_eq_sewingExponent (i : LevelLabel hN K × ℕ) :
    ∃ r : ℚ, (r : ℝ) = sewingExponent i := by
  refine ⟨(∑ x : Fin (N - 1), ∑ y : Fin (N - 1),
    (((min x.val y.val + 1 : ℕ) : ℚ) - ((x.val + 1) * (y.val + 1) : ℕ) / (N : ℚ)) *
      (i.1.weight.1 x : ℚ) * ((i.1.weight.1 y : ℚ) + 2)) / (2 * ((K : ℚ) + N)) + i.2, ?_⟩
  simp only [sewingExponent, conformalWeight]
  push_cast
  rfl

/-- The double coefficient of a pair of labels and degrees. -/
def doubleCoefficient (G₁ : S.Glueing p q c S₁) (G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂)
    (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (γ : SewingFamily hN K)
    (l : S₁₂.points → LevelLabel hN K) (k : PointedCurve S m)
    (Ψ : ∀ ν μ, FormFamily hN (labelWeight (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))))
    (u : ∀ ν μ n, slModule hN (pointWeight (m := m) hN
      (labelWeight (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) n))
    (i j : LevelLabel hN K × ℕ) : ℂ :=
  Ψ i.1 j.1 m k (doubleTensor G₁ G₁₂ ha hb γ l i.1 j.1 (i.2, j.2) (u i.1 j.1))

variable {G₁ : S.Glueing p q c S₁} {G₁₂ : S₁.Glueing a₁ b₁ d₁ S₁₂} {γ : SewingFamily hN K}
  {k : PointedCurve S m}
  {E₁ : ∀ l : S₁.points → LevelLabel hN K,
    sectionSpace (Labeled.mk S₁ l) ≃ₗ[ℂ] ∀ μ, sectionSpace (Labeled.mk S (G₁.label l μ))}
  {E₁₂ : ∀ l : S₁₂.points → LevelLabel hN K,
    sectionSpace (Labeled.mk S₁₂ l) ≃ₗ[ℂ] ∀ ν, sectionSpace (Labeled.mk S₁ (G₁₂.label l ν))}
  {k₁ : ℝ → PointedCurve S₁ m} {h₁ : ℂ → ℂ} {h₁₂ : ℝ → ℂ → ℂ} {s₁ t₁ B : ℝ}

namespace IsUniformSewing

variable (hU : IsUniformSewing G₁ G₁₂ γ k E₁ E₁₂ k₁ h₁ h₁₂ s₁ t₁ B)

include hU

/-- Along powers of a parameter the products of the two factors tend to one. -/
theorem tendsto_factor {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') :
    Tendsto (fun x : ℝ => h₁₂ (x ^ κ') ((x ^ κ : ℝ) : ℂ) * h₁ ((x ^ κ' : ℝ) : ℂ)) (𝓝[>] 0)
      (𝓝 1) := by
  have hlim : ∀ {e : ℝ}, 0 < e → Tendsto (fun x : ℝ => x ^ e) (𝓝[>] 0) (𝓝[>] 0) := fun he =>
    tendsto_nhdsWithin_iff.2
      ⟨by simpa [Real.zero_rpow he.ne'] using
          ((Real.continuous_rpow_const he.le).tendsto 0).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun x hx => Real.rpow_pos_of_pos hx _⟩
  have h1 : Tendsto (fun x : ℝ => h₁ ((x ^ κ' : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    have := (hU.factor.1.continuousAt.comp_of_eq Complex.continuous_ofReal.continuousAt
      Complex.ofReal_zero).tendsto.comp ((hlim hκ').mono_right nhdsWithin_le_nhds)
    rwa [Function.comp_apply, Complex.ofReal_zero, hU.factor.2] at this
  have h2 : Tendsto (fun x : ℝ => h₁₂ (x ^ κ') ((x ^ κ : ℝ) : ℂ)) (𝓝[>] 0) (𝓝 1) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero_norm' ?_
      (by simpa using ((hlim hκ).mono_right nhdsWithin_le_nhds).const_mul B))
    filter_upwards [(hlim hκ).eventually (Ioo_mem_nhdsGT hU.pos'),
      (hlim hκ').eventually (Ioo_mem_nhdsGT hU.pos)] with x hx hx'
    rw [norm_norm]
    exact hU.factor_near' _ hx' _ hx
  simpa using h2.mul h1

/-- The factors of the first step do not vanish. -/
theorem factor_ne_zero {s : ℝ} (hs : s ∈ Ioo 0 s₁) : h₁ s ≠ 0 := fun e => by
  have := hU.factor_near s hs
  rw [e, zero_sub, norm_neg, norm_one] at this
  norm_num at this

variable (ha : G₁.collapse a₁ = a) (hb : G₁.collapse b₁ = b) (l : S₁₂.points → LevelLabel hN K)
  (Φ : sectionSpace (Labeled.mk S₁₂ l))
  {u' : ∀ i, slModule hN (pointWeight (m := m) hN (labelWeight (Labeled.mk S₁₂ l)) i)}
  {u₁ : ∀ ν i, slModule hN
    (pointWeight (m := m) hN (labelWeight (Labeled.mk S₁ (G₁₂.label l ν))) i)}
  {u : ∀ ν μ i, slModule hN
    (pointWeight (m := m) hN (labelWeight (Labeled.mk S (G₁.label (G₁₂.label l ν) μ))) i)}
  (hu₁ : ∀ ν, IsUnder G₁₂ l ν u' (u₁ ν))
  (hu : ∀ ν μ, IsUnder G₁ (G₁₂.label l ν) μ (u₁ ν) (u ν μ))

/-- The coefficient of the second step at `s`, without the factor of the first. -/
theorem hasSum_inner (hu : ∀ ν μ, IsUnder G₁ (G₁₂.label l ν) μ (u₁ ν) (u ν μ)) {s : ℝ}
    (hs : s ∈ Ioo 0 s₁) (i : LevelLabel hN K × ℕ) :
    HasSum (fun j : LevelLabel hN K × ℕ =>
        doubleCoefficient G₁ G₁₂ ha hb γ l k (fun ν μ => (E₁ _ (E₁₂ l Φ ν) μ).1) u i j *
          ((s ^ sewingExponent j : ℝ) : ℂ))
      ((E₁₂ l Φ i.1).1 m (k₁ s) (sewingTensor G₁₂ γ l i.1 i.2 (u₁ i.1)) / h₁ s) := by
  have hT := (hU.sewn s hs _ (E₁₂ l Φ i.1)).hasSum_insertPair (hU.plumbed s hs) ha hb
    (fun e => G₁₂.isGlueingMap.1 (Sum.inl_injective e)) (inl_ne_inl_of_collapse G₁ G₁₂ ha hb)
    (fun μ => (hu i.1 μ).1) (fun μ => (hu i.1 μ).2) (sewingElementAt G₁₂ γ l i.1 i.2)
  refine (hT.div_const (h₁ s)).congr_fun fun j => ?_
  simp only [doubleCoefficient, doubleTensor, sewingCoefficient, sewingExponent]
  rw [mul_div_assoc, mul_comm (h₁ (s : ℂ)) _, mul_assoc, ← mul_div_assoc,
    mul_div_cancel_left₀ _ (hU.factor_ne_zero hs)]
  ring

include hu₁ hu in
/-- **The expansion.**  Along `(s, t) = (x ^ κ', x ^ κ)` the form over the two factors agrees up
to `x ^ M` with the finite sum of the double coefficients of exponent below `M`. -/
theorem isBigO_sub_sum {κ κ' : ℝ} (hκ : 0 < κ) (hκ' : 0 < κ') (C : ℝ → PointedCurve S₁₂ m)
    (hC : ∀ᶠ x in 𝓝[>] (0 : ℝ), PointedCurve.IsPlumbed G₁₂ (k₁ (x ^ κ')) (x ^ κ) (C x))
    (M : ℝ) (P : Finset ((LevelLabel hN K × ℕ) × LevelLabel hN K × ℕ))
    (hP : ∀ i, i ∈ P ↔ κ * sewingExponent i.1 + κ' * sewingExponent i.2 < M) :
    (fun x => Φ.1 m (C x) (PiTensorProduct.tprod ℂ u') /
        (h₁₂ (x ^ κ') ((x ^ κ : ℝ) : ℂ) * h₁ ((x ^ κ' : ℝ) : ℂ)) -
      ∑ i ∈ P, doubleCoefficient G₁ G₁₂ ha hb γ l k (fun ν μ => (E₁ _ (E₁₂ l Φ ν) μ).1) u
          i.1 i.2 * ((x ^ (κ * sewingExponent i.1 + κ' * sewingExponent i.2) : ℝ) : ℂ))
      =O[𝓝[>] 0] fun x : ℝ => x ^ M := by
  classical
  have : Fintype (LevelLabel hN K) := Fintype.ofFinite _
  set f : LevelLabel hN K × ℕ → ℝ → ℂ := fun i x =>
    (E₁₂ l Φ i.1).1 m (k₁ (x ^ κ')) (sewingTensor G₁₂ γ l i.1 i.2 (u₁ i.1)) /
      h₁ ((x ^ κ' : ℝ) : ℂ) with hf
  have hgrow : ∀ ν, ∃ A, ∀ s ∈ Ioo 0 s₁, ∀ D : ℕ,
      ‖(E₁₂ l Φ ν).1 m (k₁ s) (sewingTensor G₁₂ γ l ν D (u₁ ν))‖ ≤ A * t₁⁻¹ ^ D := fun ν => by
    obtain ⟨A, hA⟩ := hU.growth l ν (E₁₂ l Φ ν) (PiTensorProduct.tprod ℂ u')
    refine ⟨A, fun s hs D => ?_⟩
    rw [← sewnCoeff_tprod (D : ℤ) ((E₁₂ l Φ ν).1 m (k₁ s)) (hu₁ ν).1 (hu₁ ν).2]
    exact hA s hs D
  choose A hA using hgrow
  have hroot : ∀ {y e : ℝ}, 0 < y → 0 < e → (y ^ e⁻¹) ^ e = y := fun hy he => by
    rw [← Real.rpow_mul hy.le, inv_mul_cancel₀ he.ne', Real.rpow_one]
  set R := min ((s₁ / 2) ^ κ'⁻¹) ((t₁ / 2) ^ κ⁻¹) with hR
  have hR0 : 0 < R := lt_min (Real.rpow_pos_of_pos (half_pos hU.pos) _)
    (Real.rpow_pos_of_pos (half_pos hU.pos') _)
  have hRs : R ^ κ' ≤ s₁ / 2 := (Real.rpow_le_rpow hR0.le (min_le_left _ _) hκ'.le).trans_eq
    (hroot (half_pos hU.pos) hκ')
  have hRt : R ^ κ ≤ t₁ / 2 := (Real.rpow_le_rpow hR0.le (min_le_right _ _) hκ.le).trans_eq
    (hroot (half_pos hU.pos') hκ)
  have hmem : ∀ x ∈ Ioc 0 R, x ^ κ' ∈ Ioo 0 s₁ ∧ x ^ κ ∈ Ioo 0 t₁ := fun x hx =>
    ⟨⟨Real.rpow_pos_of_pos hx.1 _, ((Real.rpow_le_rpow hx.1.le hx.2 hκ'.le).trans hRs).trans_lt
      (half_lt_self hU.pos)⟩, ⟨Real.rpow_pos_of_pos hx.1 _,
      ((Real.rpow_le_rpow hx.1.le hx.2 hκ.le).trans hRt).trans_lt (half_lt_self hU.pos')⟩⟩
  set g : LevelLabel hN K × ℕ → ℝ := fun i =>
    2 * A i.1 * (R ^ κ) ^ conformalWeight i.1.weight * (R ^ κ / t₁) ^ i.2 with hg
  have hRκ : 0 < R ^ κ := Real.rpow_pos_of_pos hR0 _
  have hgsum : Summable g := by
    have hq : ‖R ^ κ / t₁‖ < 1 := by
      rw [Real.norm_of_nonneg (div_nonneg hRκ.le hU.pos'.le), div_lt_one hU.pos']
      exact hRt.trans_lt (half_lt_self hU.pos')
    exact summable_mul_of_summable_norm (f := fun ν : LevelLabel hN K =>
      2 * A ν * (R ^ κ) ^ conformalWeight ν.weight) Summable.of_finite
      (summable_geometric_of_norm_lt_one hq).norm
  refine isBigO_sub_sum_doubleSeries (α := fun i => κ * sewingExponent i)
    (β := fun j => κ' * sewingExponent j) (finite_setOf_mul_sewingExponent_lt hκ)
    (finite_setOf_mul_sewingExponent_lt hκ') hR0 hgsum (fun i => ?_) (f := f) (fun i => ?_)
    (fun i x hx => ?_) ?_ M P hP
  · have h := (hU.hasSum_inner ha hb l Φ hu (s := R ^ κ')
      ((hmem R ⟨hR0, le_rfl⟩).1) i).summable.norm
    refine h.congr fun j => ?_
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg hR0.le _) _), ← Real.rpow_mul hR0.le]
  · filter_upwards [Ioc_mem_nhdsGT hR0] with x hx
    refine (hU.hasSum_inner ha hb l Φ hu (hmem x hx).1 i).congr_fun fun j => ?_
    rw [← Real.rpow_mul hx.1.le]
  · obtain ⟨hxs, -⟩ := hmem x (Ioo_subset_Ioc_self hx)
    have hh : 1 / 2 ≤ ‖h₁ ((x ^ κ' : ℝ) : ℂ)‖ := by
      have := norm_le_norm_add_norm_sub (h₁ ((x ^ κ' : ℝ) : ℂ)) 1
      rw [norm_one] at this
      linarith [hU.factor_near _ hxs]
    have hval := hA i.1 _ hxs i.2
    simp only [hf, hg]
    rw [norm_div, Real.rpow_mul hR0.le, sewingExponent, Real.rpow_add hRκ, Real.rpow_natCast]
    have hw : 0 ≤ (R ^ κ) ^ conformalWeight i.1.weight := Real.rpow_nonneg hRκ.le _
    calc _ ≤ 2 * (A i.1 * t₁⁻¹ ^ i.2) * ((R ^ κ) ^ conformalWeight i.1.weight * (R ^ κ) ^ i.2) := by
          refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hw (pow_nonneg hRκ.le _))
          rw [div_le_iff₀ (by linarith)]
          nlinarith [norm_nonneg ((E₁₂ l Φ i.1).1 m (k₁ (x ^ κ'))
            (sewingTensor G₁₂ γ l i.1 i.2 (u₁ i.1)))]
      _ = _ := by rw [div_pow, inv_pow]; ring
  · filter_upwards [hC, Ioc_mem_nhdsGT hR0,
      (hU.tendsto_factor hκ hκ').eventually_ne one_ne_zero] with x hpl hx hne
    obtain ⟨hxs, hxt⟩ := hmem x hx
    refine ((hU.sewn' _ hxs _ hxt l Φ _ hpl u' u₁ (fun ν => (hu₁ ν).1)
      fun ν => (hu₁ ν).2).div_const _).congr_fun fun i => ?_
    simp only [hf, sewnTerm, sewingCoefficient, sewingExponent]
    rw [Real.rpow_mul hx.1.le]
    field_simp [hne, hU.factor_ne_zero hxs, left_ne_zero_of_mul hne]

include ha hb hu₁ hu in
/-- **The expansion determines the form**: if for incommensurable exponents the form over the
factors is flat, it vanishes at all small parameters of the path. -/
theorem eq_zero_of_flat {κ : ℝ} (hκ : 0 < κ) (hirr : Irrational κ) (C : ℝ → PointedCurve S₁₂ m)
    (hC : ∀ᶠ x in 𝓝[>] (0 : ℝ), PointedCurve.IsPlumbed G₁₂ (k₁ (x ^ κ)) x (C x))
    (hflat : ∀ n : ℕ,
      (fun x => Φ.1 m (C x) (PiTensorProduct.tprod ℂ u')) =O[𝓝[>] 0] fun x : ℝ => x ^ n)
    {x : ℝ} (hx : x ∈ Ioo 0 t₁) (hx' : x ^ κ ∈ Ioo 0 s₁) (hne : h₁₂ (x ^ κ) (x : ℂ) ≠ 0)
    (hpl : PointedCurve.IsPlumbed G₁₂ (k₁ (x ^ κ)) x (C x)) :
    Φ.1 m (C x) (PiTensorProduct.tprod ℂ u') = 0 := by
  classical
  have : Fintype (LevelLabel hN K) := Fintype.ofFinite _
  set cf := doubleCoefficient G₁ G₁₂ ha hb γ l k (fun ν μ => (E₁ _ (E₁₂ l Φ ν) μ).1) u with hcf
  -- the groups of the coefficients vanish
  have hzero : ∀ (i : LevelLabel hN K × ℕ) (Fi Fj : Finset (LevelLabel hN K × ℕ)) (y : ℝ),
      (∀ i', i' ∈ Fi ↔ sewingExponent i' = sewingExponent i) →
      (∀ j, j ∈ Fj ↔ κ * sewingExponent j = y) → ∑ j ∈ Fj, ∑ i' ∈ Fi, cf i' j = 0 := by
    intro i Fi Fj y hFi hFj
    rcases Fj.eq_empty_or_nonempty with rfl | ⟨j, hj⟩
    · simp
    set E := sewingExponent i + y
    obtain ⟨n, hn⟩ := exists_nat_gt E
    have hfin : {z : (LevelLabel hN K × ℕ) × LevelLabel hN K × ℕ |
        1 * sewingExponent z.1 + κ * sewingExponent z.2 < (n : ℝ)}.Finite :=
      ((finite_setOf_mul_sewingExponent_lt one_pos n).prod
        (finite_setOf_mul_sewingExponent_lt hκ n)).subset fun z hz =>
        ⟨lt_of_le_of_lt (le_add_of_nonneg_right (mul_nonneg hκ.le (sewingExponent_nonneg _))) hz,
          lt_of_le_of_lt (le_add_of_nonneg_left (mul_nonneg zero_le_one
            (sewingExponent_nonneg _))) hz⟩
    have hexp := hU.isBigO_sub_sum ha hb l Φ hu₁ hu one_pos hκ C
      (hC.mono fun x hx => by rwa [Real.rpow_one]) n hfin.toFinset fun z => hfin.mem_toFinset
    have hdiv : (fun x : ℝ => Φ.1 m (C x) (PiTensorProduct.tprod ℂ u') /
        (h₁₂ (x ^ κ) ((x ^ (1 : ℝ) : ℝ) : ℂ) * h₁ ((x ^ κ : ℝ) : ℂ))) =O[𝓝[>] 0]
        fun x : ℝ => x ^ (n : ℝ) := by
      simp only [Real.rpow_natCast, div_eq_mul_inv]
      refine ((hflat n).mul (((hU.tendsto_factor one_pos hκ).inv₀ one_ne_zero).isBigO_one ℝ)
        ).congr_right fun x => mul_one _
    have hs := sum_eq_zero_of_isBigO hfin.toFinset
      (fun z => 1 * sewingExponent z.1 + κ * sewingExponent z.2) (fun z => cf z.1 z.2) (E := E) hn
      ((hdiv.sub hexp).congr_left fun x => sub_sub_cancel _ _)
    rw [← hs, Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_congr (Finset.ext fun z => ?_) fun _ _ => rfl
    simp only [Finset.mem_product, Finset.mem_filter, Set.Finite.mem_toFinset, hFi, hFj, one_mul,
      Set.mem_ofPred_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2]; exact hn, by rw [h1, h2]⟩
    · rintro ⟨-, h⟩
      obtain ⟨r₁, hr₁⟩ := exists_rat_eq_sewingExponent z.1
      obtain ⟨r₂, hr₂⟩ := exists_rat_eq_sewingExponent z.2
      obtain ⟨r₃, hr₃⟩ := exists_rat_eq_sewingExponent i
      obtain ⟨r₄, hr₄⟩ := exists_rat_eq_sewingExponent j
      have hj' : y = κ * r₄ := by rw [hr₄]; exact ((hFj j).1 hj).symm
      have he : (r₁ : ℝ) + κ * r₂ = r₃ + κ * r₄ := by rw [hr₁, hr₂, hr₃, ← hj']; exact h
      by_cases h24 : r₂ = r₄
      · rw [← hr₁, ← hr₂, ← hr₃, hj', h24]
        rw [h24] at he
        exact ⟨by linarith, rfl⟩
      · exact absurd (show κ = (((r₃ - r₁) / (r₂ - r₄) : ℚ) : ℝ) by
          push_cast
          rw [eq_div_iff (sub_ne_zero.2 (by exact_mod_cast h24))]
          linarith) (hirr.ne_rat _)
  -- so each group of the second step vanishes at the parameter
  set f : LevelLabel hN K × ℕ → ℂ := fun i =>
    (E₁₂ l Φ i.1).1 m (k₁ (x ^ κ)) (sewingTensor G₁₂ γ l i.1 i.2 (u₁ i.1)) /
      h₁ ((x ^ κ : ℝ) : ℂ) with hf
  have houter : ∀ E (F : Finset (LevelLabel hN K × ℕ)),
      (∀ i, i ∈ F ↔ sewingExponent i = E) → ∑ i ∈ F, f i = 0 := by
    intro E F hF
    rcases F.eq_empty_or_nonempty with rfl | ⟨i, hi⟩
    · simp
    refine eq_zero_of_hasSum_grouped (e := fun j => κ * sewingExponent j) (t := x)
      (a := fun j => ∑ i' ∈ F, cf i' j) (finite_setOf_mul_sewingExponent_lt hκ)
      (fun y Fj hFj => hzero i F Fj y (fun i' => by rw [hF i', (hF i).1 hi]) hFj) ?_
    refine (hasSum_sum fun i' _ => hU.hasSum_inner ha hb l Φ hu hx' i').congr_fun fun j => ?_
    rw [Finset.sum_mul, Real.rpow_mul hx.1.le]
  -- and so does their sum
  have hsum : HasSum (fun i => f i * ((x ^ sewingExponent i : ℝ) : ℂ))
      (Φ.1 m (C x) (PiTensorProduct.tprod ℂ u') /
        (h₁₂ (x ^ κ) (x : ℂ) * h₁ ((x ^ κ : ℝ) : ℂ))) := by
    refine ((hU.sewn' _ hx' _ hx l Φ _ hpl u' u₁ (fun ν => (hu₁ ν).1)
      fun ν => (hu₁ ν).2).div_const _).congr_fun fun i => ?_
    simp only [hf, sewnTerm, sewingCoefficient, sewingExponent]
    field_simp [hU.factor_ne_zero hx']
  have := eq_zero_of_hasSum_grouped (fun E => by
    simpa using finite_setOf_mul_sewingExponent_lt (hN := hN) (K := K) one_pos E) houter hsum
  exact (div_eq_zero_iff.1 this).resolve_right (mul_ne_zero hne (hU.factor_ne_zero hx'))

end IsUniformSewing

end FarTopology.ConformalBlocks

end
