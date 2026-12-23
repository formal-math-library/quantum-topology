/-
The sheets of a curve near an end at an orbit that carries multiple cylinders.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.Exponents
import Canon.Lemmas.SeibergWitten.VortexEnd.SlowChange
import Canon.Lemmas.SeibergWitten.VortexEnd.SurfaceSection
import Canon.Lemmas.SeibergWitten.VortexLine.Cutoff

/-!
# The sheets at a multiple core

Near an end a current or a surface is given by the roots of polynomials in the tubes about closed
orbits. If it contains the cylinder over the core of a tube with the multiplicity `k`, then zero is
a root of order `k` of these polynomials. Hence exactly `k` of the sheets vanish, and for bounded
times the others stay away from the core.

## Main definition

* `SeibergWitten.VortexEnd.HasCoreSheets`: sheets of which some are zero.

## Main results

* `SeibergWitten.VortexSurface.IsPolynomialEnd.exists_card_eq`: the sheets of a current.
* `SeibergWitten.VortexEnd.IsSurfaceSection.exists_isSheets`: the sheets of a surface.
-/

open Complex Filter Polynomial SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexEnd

/-- The order of a zero at the origin. -/
private theorem le_of_mul_pow_eq {f g : ℂ → ℂ} (hf : ContinuousAt f 0) (hg : ContinuousAt g 0)
    (h0 : g 0 ≠ 0) {k r : ℕ} (h : ∀ᶠ z in 𝓝 0, g z * z ^ r = f z * z ^ k) : k ≤ r := by
  by_contra! hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hk
  have h1 : Tendsto (fun z => f z * z ^ (n + 1)) (𝓝[≠] 0) (𝓝 (f 0 * 0 ^ (n + 1))) :=
    (hf.mul (continuousAt_id.pow _)).tendsto.mono_left nhdsWithin_le_nhds
  rw [zero_pow n.succ_ne_zero, mul_zero] at h1
  refine h0 (tendsto_nhds_unique (hg.tendsto.mono_left nhdsWithin_le_nhds) (h1.congr' ?_))
  filter_upwards [nhdsWithin_le_nhds h, self_mem_nhdsWithin] with z h2 hz
  refine mul_right_cancel₀ (pow_ne_zero r hz) (Eq.trans ?_ h2.symm)
  ring

/-- The order of a root of a polynomial, from its size near the root. -/
private theorem rootMultiplicity_zero_eq {P : ℂ[X]} (hP : P ≠ 0) {f : ℂ → ℂ}
    (hf : ContinuousAt f 0) (h0 : f 0 ≠ 0) {k : ℕ} (h : ∀ᶠ z in 𝓝 0, P.eval z = f z * z ^ k) :
    P.rootMultiplicity 0 = k := by
  obtain ⟨Q, hQ, hQ0⟩ := P.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hP 0
  rw [dvd_iff_isRoot, IsRoot.def] at hQ0
  have h1 : ∀ᶠ z in 𝓝 0, Q.eval z * z ^ P.rootMultiplicity 0 = f z * z ^ k := by
    filter_upwards [h] with z hz
    rw [← hz]
    nth_rw 2 [hQ]
    rw [eval_mul, eval_pow, eval_sub, eval_X, eval_C, sub_zero, mul_comm]
  exact le_antisymm (le_of_mul_pow_eq Q.continuous.continuousAt hf h0 (h1.mono fun z hz => hz.symm))
    (le_of_mul_pow_eq hf Q.continuous.continuousAt hQ0 h1)

/-- Of the sheets `a` exactly `k` are zero. The others stay away from zero for bounded times. -/
def HasCoreSheets (k : ℕ) (S : ℝ) {m : ℕ} (a : Fin m → ℂ → ℂ) : Prop :=
  ∃ J : Finset (Fin m), J.card = k ∧ (∀ j ∈ J, ∀ b : ℂ, S < b.re → a j b = 0) ∧
    ∃ S₀, S ≤ S₀ ∧ ∀ S₁, ∃ d > 0, ∀ j ∉ J, ∀ b : ℂ, S₀ < b.re → b.re < S₁ → d ≤ ‖a j b‖

/-- Such sheets further out. -/
private theorem HasCoreSheets.mono {k : ℕ} {S S' : ℝ} {m : ℕ} {a : Fin m → ℂ → ℂ}
    (h : HasCoreSheets k S a) (hS : S ≤ S') : HasCoreSheets k S' a := by
  obtain ⟨J, hJ, h0, S₀, -, h1⟩ := h
  refine ⟨J, hJ, fun j hj b hb => h0 j hj b (hS.trans_lt hb), max S₀ S', le_max_right _ _,
    fun S₁ => ?_⟩
  obtain ⟨d, hd, h2⟩ := h1 S₁
  exact ⟨d, hd, fun j hj b hb => h2 j hj b ((le_max_left _ _).trans_lt hb)⟩

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}

/-- The sheets at a multiple core, from the order of the root of the polynomials there. -/
private theorem hasCoreSheets_of_eventually {T : LinearTube e} {k m : ℕ} {ν ς : ℝ}
    (hς : ς = 1 ∨ ς = -1) {c : Fin m → ℝ × ℝ → ℂ}
    (key : ∀ᶠ s in atTop, ∀ t, ∃ f : ℂ → ℂ, ContinuousAt f 0 ∧ f 0 ≠ 0 ∧
      ∀ᶠ z in 𝓝 0, z ^ m + ∑ j, c j (s, t) * z ^ (j : ℕ) = f z * z ^ k) :
    k ≤ m ∧ ∀ {S : ℝ} {a : Fin m → ℂ → ℂ}, HasSheets T ν ς S c a → HasCoreSheets k S a := by
  have hςς (x : ℝ) : ς * (ς * x) = x := by
    obtain rfl | rfl := hς <;> ring
  obtain ⟨S₁, hS₁⟩ := eventually_atTop.1 key
  refine ⟨?_, fun {S a} ha => ?_⟩
  · obtain ⟨f, hf, hf0, h⟩ := hS₁ S₁ le_rfl 0
    have h1 := degree_sum_fin_lt fun j => c j (S₁, 0)
    refine (rootMultiplicity_zero_eq (monic_X_pow_add h1).ne_zero hf hf0
      (by simpa [eval_finsetSum] using h)).symm.trans_le ?_
    rw [← count_roots]
    refine (Multiset.count_le_card _ _).trans ((card_roots' _).trans_eq ?_)
    rw [natDegree_add_eq_left_of_degree_lt (by rwa [degree_X_pow]), natDegree_X_pow]
  -- the number of sheets at the core
  have hcard (b : ℂ) (hb : max S S₁ < b.re) :
      ({j | a j b = 0} : Finset (Fin (m))).card = k := by
    obtain ⟨f, hf, hf0, h⟩ := hS₁ b.re ((le_max_right _ _).trans hb.le) (ς * b.im)
    have h1 := ha.eval_eq b.re (ς * b.im)
    rw [hςς] at h1
    have h2 := exp_ne_zero (-(ν * (ς * b.im : ℝ) * I))
    set E := exp (-(ν * (ς * b.im : ℝ) * I))
    set E' := exp (-(m * ν * (ς * b.im : ℝ) * I))
    have h3 : Tendsto (fun w => E⁻¹ * w) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_const_mul E⁻¹).tendsto 0
    have h4 := rootMultiplicity_zero_eq (P := sheetPolynomial 1 a b)
      (f := fun w => E' * f (E⁻¹ * w) * E⁻¹ ^ k)
      (monic_prod_of_monic _ _ fun j _ => monic_X_sub_C _).ne_zero ?_ ?_ (k := k) ?_
    · have h5 : sheetPolynomial 1 a b =
          ((Finset.univ.val.map fun j => a j b).map fun z => X - C z).prod := by
        rw [Multiset.map_map]
        exact Finset.prod_congr rfl fun j _ => by simp
      rw [← h4, ← count_roots, h5, roots_multiset_prod_X_sub_C, Multiset.count_map,
        ← Finset.filter_val, Finset.card_val]
      exact congrArg _ (Finset.filter_congr fun j _ => eq_comm)
    · exact (continuousAt_const.mul (hf.comp_of_eq (by fun_prop) (mul_zero _))).mul
        continuousAt_const
    · exact mul_ne_zero (mul_ne_zero (exp_ne_zero _) (by rwa [mul_zero]))
        (pow_ne_zero _ (inv_ne_zero h2))
    · filter_upwards [h3.eventually h] with w hw
      have h5 := h1 (E⁻¹ * w) ((le_max_left _ _).trans_lt hb)
      rw [mul_inv_cancel_left₀ h2, hw, mul_pow] at h5
      exact h5.trans (by ring)
  classical
  set J : Finset (Fin (m)) := {j | ∀ b, S < b.re → a j b = 0} with hJ
  have h1 : ∀ᶠ S₀ in atTop, ∀ j, j ∉ J → ∀ S₁, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ b : ℂ, S₀ < b.re →
      b.re < S₁ → d ≤ ‖a j b‖ := by
    refine eventually_all.2 fun j => ?_
    obtain h | ⟨μ, K, S', -, -, hμ, -, -, -, h⟩ := ha.isSheets.exists_exponent T.period_pos j
    · exact .of_forall fun S₀ hj => absurd (by simpa [hJ] using h) hj
    · filter_upwards [eventually_ge_atTop S'] with S₀ hS _ S₁
      filter_upwards [Ioc_mem_nhdsGT (by positivity : 0 < Real.exp (-(μ * S₁)) / (|K| + 1))]
        with d hd b hb hb'
      refine hd.2.trans ((div_le_iff₀' (by positivity)).2 ?_)
      calc Real.exp (-(μ * S₁)) ≤ Real.exp (-(μ * b.re)) := by gcongr
        _ ≤ K * ‖a j b‖ := (h b (hS.trans_lt hb)).1
        _ ≤ (|K| + 1) * ‖a j b‖ := by
          gcongr
          linarith [le_abs_self K]
  obtain ⟨S₀, h1, hS₀⟩ := (h1.and (eventually_ge_atTop (max S S₁))).exists
  have h2 (S' : ℝ) : ∃ d > 0, ∀ j ∉ J, ∀ b : ℂ, S₀ < b.re → b.re < S' → d ≤ ‖a j b‖ := by
    have h3 : ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ j, j ∉ J → ∀ b : ℂ, S₀ < b.re → b.re < S' → d ≤ ‖a j b‖ :=
      eventually_all.2 fun j => eventually_imp_distrib_left.2 fun hj => h1 j hj S'
    obtain ⟨d, h3, hd⟩ := (h3.and self_mem_nhdsWithin).exists
    exact ⟨d, hd, h3⟩
  refine ⟨J, ?_, fun j hj => (Finset.mem_filter.1 hj).2, S₀, (le_max_left _ _).trans hS₀, h2⟩
  have hb : max S S₁ < ((S₀ + 1 : ℝ) : ℂ).re := hS₀.trans_lt (lt_add_one S₀)
  obtain ⟨d, hd, h3⟩ := h2 (S₀ + 2)
  rw [← hcard _ hb]
  refine congrArg _ (Finset.filter_congr fun j _ => ⟨fun hj => hj _ ((le_max_left _ _).trans_lt hb),
    fun hj => by_contra fun hj' => hd.not_ge ?_⟩)
  have h4 := h3 j (fun h => hj' (Finset.mem_filter.1 h).2) (S₀ + 1 : ℝ) (by simp) (by simp)
  rwa [hj, norm_zero] at h4

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {ι : Type*} {T : ι → LinearTube e} {k m : ι → ℕ}
  {ν : ι → ℝ} {Z : Set (ℝ × Y)} {ς : ℝ}

/-- **The sheets at a multiple core**: as many as the multiplicity are zero, and the others stay
away from the core for bounded times. -/
theorem _root_.SeibergWitten.VortexSurface.IsPolynomialEnd.exists_card_eq {v : Y → Fin 3 → ℝ}
    (hς : ς = 1 ∨ ς = -1) {c : (i : ι) → Fin (m i) → ℝ × ℝ → ℂ}
    (hc : IsPolynomialEnd he u v T k Z ς c) {i : ι} (hi : 0 < k i) :
    k i ≤ m i ∧ ∀ {S : ℝ} {a : Fin (m i) → ℂ → ℂ},
      HasSheets (T i) (ν i) ς S (c i) a → HasCoreSheets (k i) S a := by
  have hr := (T i).radius_pos
  refine hasCoreSheets_of_eventually hς ?_
  filter_upwards [hc.eventually_isSectionAt i] with s hs t
  obtain ⟨f, hf0, hf⟩ := (hs (t, 0) (by simpa using hr)).exists_eq i t hi.ne' rfl
  refine ⟨fun z => f (ς * s, t, z), ?_, hf0, ?_⟩
  · exact ContinuousAt.comp (g := f) hf.self_of_nhds.1.continuousAt (by fun_prop)
  · have h1 : Tendsto (fun z : ℂ => (ς * s, t, z)) (𝓝 0) (𝓝 (ς * s, t, 0)) :=
      Continuous.tendsto (by fun_prop) 0
    filter_upwards [h1.eventually hf, Metric.closedBall_mem_nhds (0 : ℂ)
      (by positivity : 0 < (T i).radius / 6)] with z hz hz'
    rw [mem_closedBall_zero_iff] at hz'
    have h2 := hz.2
    have h4 : ς * (ς * s) = s := by
      obtain rfl | rfl := hς <;> ring
    rw [(T i).extend_apply (fun t z => by simp only [endPolynomial, hc.periodic])
      (by linarith : ‖z‖ < (T i).radius), h4] at h2
    have h3 := Complex.ext (congrArg QuaternionAlgebra.imJ h2)
      (neg_injective (congrArg QuaternionAlgebra.imK h2))
    rwa [endPolynomial, (T i).cutoff_eq_one, one_smul] at h3
    rw [norm_mul, Complex.norm_two]
    linarith

variable {v : ℝ → Y → Fin 3 → ℝ} {σ : ℝ → Y → ℍ[ℝ]}

/-- The sheets of a surface at one end. -/
private theorem IsSheetedEnd.exists_isSheets {a : (i : ι) → Fin (m i) → ℂ → ℂ}
    (h : IsSheetedEnd T ν ς a σ) (hς : ς = 1 ∨ ς = -1)
    (hσ : ∀ s i t, IsMovingSectionAt he u T k Z v σ (s, T i (t, 0))) :
    ∃ S : ℝ, ∀ i, (1 < m i → IsSheets (T i).period (ς * ν i * (T i).period) S (a i)) ∧
      (1 < k i → 1 < m i ∧ HasCoreSheets (k i) S (a i)) := by
  obtain ⟨c, d, S, h⟩ := h
  refine ⟨S, fun i => ⟨fun hi => ((h i).2.1 hi).isSheets, fun hi => ?_⟩⟩
  have hr := (T i).radius_pos
  have h1 := hasCoreSheets_of_eventually (T := T i) (k := k i) (ν := ν i) hς (c := c i) ?_
  · exact ⟨hi.trans_le h1.1, h1.2 ((h i).2.1 (hi.trans_le h1.1))⟩
  filter_upwards [eventually_gt_atTop S] with s hs t
  obtain ⟨f, hf0, hf⟩ := (hσ (ς * s) i t).exists_eq i t (by omega) rfl
  set E := exp (2 * Real.pi * I * d i * t / (T i).period) with hE
  have hE0 : E ≠ 0 := exp_ne_zero _
  refine ⟨fun z => E⁻¹ * f (ς * s, t, z), ?_, mul_ne_zero (inv_ne_zero hE0) hf0, ?_⟩
  · exact continuousAt_const.mul
      (ContinuousAt.comp (g := f) hf.self_of_nhds.1.continuousAt (by fun_prop))
  · have h1 : Tendsto (fun z : ℂ => (ς * s, t, z)) (𝓝 0) (𝓝 (ς * s, t, 0)) :=
      Continuous.tendsto (by fun_prop) 0
    filter_upwards [h1.eventually hf, Metric.closedBall_mem_nhds (0 : ℂ)
      (by positivity : 0 < (T i).radius / 6)] with z hz hz'
    rw [mem_closedBall_zero_iff] at hz'
    have h2 := hz.2
    rw [(h i).2.2 s (t, z) hs (by linarith : ‖z‖ < (T i).radius / 2)] at h2
    have h3 := Complex.ext (congrArg QuaternionAlgebra.imJ h2)
      (neg_injective (congrArg QuaternionAlgebra.imK h2))
    rw [endPolynomial, (T i).cutoff_eq_one (by
      rw [norm_mul, Complex.norm_two]
      linarith), one_smul] at h3
    rw [mul_assoc, ← h3, ← hE, inv_mul_cancel_left₀ hE0]

/-- **The sheets of a surface** in the tubes. -/
theorem IsSurfaceSection.exists_isSheets {m' : ι → ℕ} {V : Set Y}
    {a : (i : ι) → Fin (m i) → ℂ → ℂ} {a' : (i : ι) → Fin (m' i) → ℂ → ℂ}
    (h : IsSurfaceSection he u v T k m m' ν V Z a a' σ)
    (hV : ∀ i, Disjoint V ((T i).image (T i).radius)) : ∃ S : ℝ, ∀ i,
      (1 < m i → IsSheets (T i).period (-1 * ν i * (T i).period) S (a i)) ∧
      (1 < m' i → IsSheets (T i).period (1 * ν i * (T i).period) S (a' i)) ∧
      (1 < k i → 1 < m i ∧ 1 < m' i ∧ HasCoreSheets (k i) S (a i) ∧
        HasCoreSheets (k i) S (a' i)) := by
  have h1 (s : ℝ) (i : ι) (t : ℝ) : IsMovingSectionAt he u T k Z v σ (s, T i (t, 0)) :=
    h.isMovingSectionAt _ fun h1 => disjoint_left.1 (hV i) h1
      ⟨(t, 0), by simpa using (T i).radius_pos, rfl⟩
  obtain ⟨S, hS⟩ := h.isSheetedEnd_left.exists_isSheets (.inr rfl) h1
  obtain ⟨S', hS'⟩ := h.isSheetedEnd_right.exists_isSheets (.inl rfl) h1
  refine ⟨max S S', fun i => ⟨fun hi => ((hS i).1 hi).mono (le_max_left _ _),
    fun hi => ((hS' i).1 hi).mono (le_max_right _ _), fun hi => ?_⟩⟩
  obtain ⟨h2, h3⟩ := (hS i).2 hi
  obtain ⟨h2', h3'⟩ := (hS' i).2 hi
  exact ⟨h2, h2', h3.mono (le_max_left _ _), h3'.mono (le_max_right _ _)⟩

end SeibergWitten.VortexEnd
