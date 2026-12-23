/-
The spectral flow of finitely many coupled modes.
-/
import Canon.Lemmas.SpectralFlow.Conjugation
import Canon.Lemmas.SpectralFlow.DirectSum
import Canon.Lemmas.SpectralFlow.RegularFamily
import Canon.Lemmas.SpectralFlow.TrialSpaces
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Topology.MetricSpace.Sequences

/-!
# The spectral flow of finitely many modes

If the operators of a family are reduced by a fixed subspace and have no small eigenvalues on a
complement, the spectral flow is that on the subspace.

On finitely many complex coordinates that an involution pairs, a diagonal operator with real
entries is deformed by a conjugate-linear coupling of the paired coordinates.  At the end the
coupling dominates, and half of the eigenvalues are positive.

## Main results

* `SpectralFlow.IsSpectralFlow.of_reduction`: the reduction to a subspace.
* `SpectralFlow.eigenCount_Icc_eq_finrank`: the law of inertia.
* `SpectralFlow.isSpectralFlow_coupledModes`: the flow of coupled modes.
-/

open Filter Module Set
open scoped ComplexConjugate RealInnerProductSpace Topology

noncomputable section

namespace SpectralFlow

/-- **Reduction to a subspace.**  If `s` embeds `E` in `V`, `F` is a projection onto it, both
intertwine the two families, and the operators have no small eigenvalues on the kernel of `F`, the
spectral flows agree. -/
theorem IsSpectralFlow.of_reduction {V E : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup E]
    [Module ℝ E] {F : V →ₗ[ℝ] E} {s : E →ₗ[ℝ] V} (hFs : ∀ c, F (s c) = c) {T : ℝ → End ℝ V}
    {M : ℝ → End ℝ E} (hs : ∀ u c, T u (s c) = s (M u c)) (hF : ∀ u b, F (T u b) = M u (F b))
    {g α β : ℝ} (hg : 0 < g) (h : ∀ u ∈ Icc α β, ∀ μ ∈ Icc (-g) g, ∀ b, F b = 0 → T u b = μ • b →
      b = 0) {n : ℤ} (hn : IsSpectralFlow (fun u => (M u).toPMap ⊤) α β n) :
    IsSpectralFlow (fun u => (T u).toPMap ⊤) α β n := by
  let R : ℝ → End ℝ (LinearMap.ker F) := fun u => (T u).restrict fun b hb => by
    rw [LinearMap.mem_ker, hF, LinearMap.mem_ker.1 hb, map_zero]
  let U : (E × LinearMap.ker F) ≃ₗ[ℝ] V :=
    { toFun x := s x.1 + x.2
      map_add' x y := by
        rw [Prod.fst_add, Prod.snd_add, map_add, Submodule.coe_add, add_add_add_comm]
      map_smul' r x := by
        rw [Prod.smul_fst, Prod.smul_snd, map_smul, Submodule.coe_smul, ← smul_add,
          RingHom.id_apply]
      invFun b := (F b, ⟨b - s (F b), by rw [LinearMap.mem_ker, map_sub, hFs, sub_self]⟩)
      left_inv x := by
        have h1 : F (s x.1 + x.2) = x.1 := by rw [map_add, hFs, LinearMap.mem_ker.1 x.2.2, add_zero]
        exact Prod.ext h1 (Subtype.ext (by simp [h1]))
      right_inv b := add_sub_cancel _ _ }
  have hR : ∀ u ∈ Icc α β, ∀ r ⊆ Icc (-g) g, spectralSubspace ((R u).toPMap ⊤) r = ⊥ :=
    fun u hu r hr => iSup₂_eq_bot.2 fun μ hμ => (Submodule.eq_bot_iff _).2 fun b hb => by
      rw [eigenspace_toPMap, End.mem_eigenspace_iff] at hb
      exact Subtype.ext (h u hu μ (hr hμ) b b.2 (congrArg Subtype.val hb))
  have hR0 : ∀ u ∈ Icc α β, ∀ r ⊆ Icc (-g) g, eigenCount ((R u).toPMap ⊤) r = 0 :=
    fun u hu r hr => by rw [eigenCount, hR u hu r hr, finrank_bot]
  have hR1 : ∀ u ∈ Icc α β, ∀ μ ∈ Icc (-g) g, eigenspace ((R u).toPMap ⊤) μ = ⊥ :=
    fun u hu μ hμ => by
      rw [← spectralSubspace_Icc_self]
      exact hR u hu _ (Icc_subset_Icc hμ.1 hμ.2)
  have hgap : IsGapLevel (fun u => (R u).toPMap ⊤) α β g := by
    refine ⟨hg, fun u hu => ⟨hR1 u hu g (right_mem_Icc.2 (by linarith)),
      hR1 u hu (-g) (left_mem_Icc.2 (by linarith)), ?_, fun x hx y hy _ _ => ?_⟩⟩
    · rw [hR u hu _ subset_rfl]
      infer_instance
    · have hxy : Icc x y ⊆ Icc (-g) g := Icc_subset_Icc hx.1 hy.2
      filter_upwards [self_mem_nhdsWithin] with v hv
      rw [hR0 v hv _ hxy, hR0 u hu _ hxy]
  have hαβ := hn.isPartitionCount.left_le
  have h0 := hgap.isSpectralFlow hαβ
  have hsub : Icc 0 g ⊆ Icc (-g) g := Icc_subset_Icc (by linarith) le_rfl
  rw [hR0 β (right_mem_Icc.2 hαβ) _ hsub, hR0 α (left_mem_Icc.2 hαβ) _ hsub, sub_self] at h0
  have h1 := hn.directSum h0
  rw [add_zero] at h1
  refine h1.of_eigenspace_eq_map U fun u μ => ?_
  have hU : ∀ x, T u (U x) = U (M u x.1, R u x.2) := fun x => by
    change T u (s x.1 + x.2) = s (M u x.1) + T u x.2
    rw [map_add, hs]
  ext b
  obtain ⟨x, rfl⟩ := U.surjective b
  rw [directSum_toPMap, eigenspace_toPMap, eigenspace_toPMap, End.mem_eigenspace_iff, hU,
    ← map_smul, U.injective.eq_iff]
  simp only [Submodule.mem_map, End.mem_eigenspace_iff]
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, hxy⟩
    rw [← U.injective hxy]
    exact hy

section Inertia

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {T : End ℝ E}

/-- A symmetric operator on a finite-dimensional space is regular. -/
theorem RegularOperator.of_finiteDimensional (hT : T.IsSymmetric) : RegularOperator T where
  isSymmetric := hT
  exists_cauchySeq_subseq C u hu _ := by
    obtain ⟨a, -, φ, hφ, h⟩ := tendsto_subseq_of_bounded
      (Metric.isBounded_closedBall (x := (0 : E)) (r := C)) fun n => by simpa using hu n
    exact ⟨φ, hφ, h.cauchySeq⟩
  exists_tendsto _ u hu _ := by
    have := FiniteDimensional.complete ℝ E
    exact cauchySeq_tendsto_of_complete hu

/-- **The law of inertia.**  If the form of a symmetric operator is positive on `P` and negative on
`Q`, of complementary dimensions, the operator has as many non-negative eigenvalues as the
dimension of `P`. -/
theorem eigenCount_Icc_eq_finrank (hT : T.IsSymmetric) {P Q : Submodule ℝ E}
    (hPQ : finrank ℝ E ≤ finrank ℝ P + finrank ℝ Q) {m K a : ℝ} (ha : 0 < a)
    (hP : ∀ v ∈ P, m * ‖v‖ ^ 2 ≤ ⟪T v, v⟫) (hQ : ∀ v ∈ Q, m * ‖v‖ ^ 2 ≤ -⟪T v, v⟫)
    (hK : ∀ v, ‖T v‖ ≤ K * ‖v‖) (hKa : K ^ 2 < a * m) :
    eigenCount (T.toPMap ⊤) (Icc 0 a) = finrank ℝ P := by
  have hR := RegularOperator.of_finiteDimensional hT
  have key : ∀ v : E, v ≠ 0 → ‖T v‖ ^ 2 < a * (m * ‖v‖ ^ 2) := fun v hv => by
    have h0 : 0 < ‖v‖ ^ 2 := by positivity
    have h1 := pow_le_pow_left₀ (norm_nonneg _) (hK v) 2
    rw [mul_pow] at h1
    nlinarith
  have h1 := hR.finrank_le_eigenCount_Ioc ha (X := P) fun v hv hv0 =>
    (key v hv0).trans_le (mul_le_mul_of_nonneg_left (hP v hv) ha.le)
  have h2 := hR.finrank_le_eigenCount_Ico ha (X := Q) fun v hv hv0 => by
    have := (key v hv0).trans_le (mul_le_mul_of_nonneg_left (hQ v hv) ha.le)
    linarith
  obtain ⟨h3, h4⟩ := hR.eigenCount_Icc_eq_add_add ha.le
  have h5 : eigenCount (T.toPMap ⊤) (Icc (-a) a) ≤ finrank ℝ E := Submodule.finrank_le _
  omega

end Inertia

variable {ι : Type*} [Fintype ι] {τ : ι → ι} {κ ρ : ι → ℝ}
  {M : ℝ → End ℝ (PiLp 2 fun _ : ι => ℂ)}

/-- The coordinates in a set. -/
def supported (s : Set ι) : Submodule ℝ (PiLp 2 fun _ : ι => ℂ) where
  carrier := {c | ∀ p ∉ s, c p = 0}
  zero_mem' _ _ := rfl
  add_mem' hx hy p hp := by rw [PiLp.add_apply, hx p hp, hy p hp, add_zero]
  smul_mem' r x hx p hp := by rw [PiLp.smul_apply, hx p hp, smul_zero]

theorem finrank_modes : finrank ℝ (PiLp 2 fun _ : ι => ℂ) = 2 * Fintype.card ι := by
  rw [(WithLp.linearEquiv 2 ℝ (ι → ℂ)).finrank_eq, Module.finrank_pi_fintype, Finset.sum_const,
    Complex.finrank_real_complex, smul_eq_mul, Finset.card_univ, mul_comm]

theorem finrank_supported (s : Set ι) : finrank ℝ (supported s) = 2 * ncard s := by
  classical
  let e : supported s ≃ₗ[ℝ] (s → ℂ) :=
    { toFun c q := c.1 q
      map_add' _ _ := rfl
      map_smul' _ _ := rfl
      invFun x := ⟨WithLp.toLp 2 fun p => if h : p ∈ s then x ⟨p, h⟩ else 0, fun p hp =>
        dif_neg hp⟩
      left_inv c := Subtype.ext <| PiLp.ext fun p => by
        by_cases h : p ∈ s
        · exact dif_pos h
        · exact (dif_neg h).trans (c.2 p h).symm
      right_inv x := funext fun q => dif_pos q.2 }
  rw [e.finrank_eq, Module.finrank_pi_fintype, Finset.sum_const, Complex.finrank_real_complex,
    smul_eq_mul, Finset.card_univ, mul_comm, ← Nat.card_eq_fintype_card]
  rfl

/-- The vectors that the conjugate-linear exchange of paired coordinates multiplies by `r`. -/
def exchangeSpace (τ : ι → ι) (r : ℝ) : Submodule ℝ (PiLp 2 fun _ : ι => ℂ) where
  carrier := {c | ∀ p, conj (c (τ p)) = r * c p}
  zero_mem' _ := by simp
  add_mem' hx hy p := by rw [PiLp.add_apply, PiLp.add_apply, map_add, hx p, hy p, mul_add]
  smul_mem' s x hx p := by
    rw [PiLp.smul_apply, PiLp.smul_apply, Complex.real_smul, Complex.real_smul, map_mul, hx p,
      Complex.conj_ofReal, mul_left_comm]

theorem finrank_exchangeSpace (hτ : Function.Involutive τ) :
    finrank ℝ (exchangeSpace τ 1) = Fintype.card ι ∧
      finrank ℝ (exchangeSpace τ (-1)) = Fintype.card ι := by
  let J : (PiLp 2 fun _ : ι => ℂ) →ₗ[ℝ] PiLp 2 fun _ : ι => ℂ :=
    { toFun c := WithLp.toLp 2 fun p => Complex.I * c p
      map_add' x y := PiLp.ext fun p => mul_add _ _ _
      map_smul' r x := PiLp.ext fun p => mul_smul_comm r Complex.I (x p) }
  have hJ : Function.Injective J := fun x y h => PiLp.ext fun p =>
    mul_left_cancel₀ Complex.I_ne_zero (congrArg (fun c : PiLp 2 fun _ : ι => ℂ => c p) h)
  have hJm : ∀ r : ℝ, ∀ x ∈ exchangeSpace τ r, J x ∈ exchangeSpace τ (-r) := fun r x hx p => by
    change conj (Complex.I * x (τ p)) = ((-r : ℝ) : ℂ) * (Complex.I * x p)
    rw [map_mul, Complex.conj_I, hx p]
    push_cast
    ring
  have hle : ∀ r : ℝ, finrank ℝ (exchangeSpace τ r) ≤ finrank ℝ (exchangeSpace τ (-r)) := fun r =>
    LinearMap.finrank_le_finrank_of_injective (f := J.restrict (hJm r)) fun x y h =>
      Subtype.ext (hJ (congrArg Subtype.val h))
  have hc : IsCompl (exchangeSpace τ 1) (exchangeSpace τ (-1)) := by
    refine IsCompl.of_eq (Submodule.eq_bot_iff _ |>.2 fun x hx => PiLp.ext fun p => ?_)
      (Submodule.eq_top_iff'.2 fun x => ?_)
    · have h1 := hx.1 p
      rw [hx.2 p] at h1
      push_cast at h1
      exact self_eq_neg.1 (by linear_combination -h1)
    · have hs : ∀ r : ℝ, r * r = 1 → (1 / 2 : ℝ) • (WithLp.toLp 2 fun p =>
          x p + r * conj (x (τ p)) : PiLp 2 fun _ : ι => ℂ) ∈ exchangeSpace τ r := fun r hr =>
        Submodule.smul_mem _ _ fun p => by
          have hr' : (r : ℂ) * r = 1 := by exact_mod_cast hr
          change conj (x (τ p) + r * conj (x (τ (τ p)))) = r * (x p + r * conj (x (τ p)))
          rw [hτ p, map_add, map_mul, Complex.conj_conj, Complex.conj_ofReal, mul_add, ← mul_assoc,
            hr', one_mul, add_comm]
      refine Submodule.mem_sup.2 ⟨_, hs 1 (by norm_num), _, hs (-1) (by norm_num),
        PiLp.ext fun p => ?_⟩
      change (1 / 2 : ℝ) • (x p + (1 : ℝ) * conj (x (τ p))) +
        (1 / 2 : ℝ) • (x p + ((-1 : ℝ) : ℂ) * conj (x (τ p))) = x p
      simp only [Complex.real_smul]
      push_cast
      ring
  have h1 := Submodule.finrank_add_eq_of_isCompl hc
  have h2 := hle 1
  have h3 := hle (-1)
  rw [neg_neg] at h3
  rw [finrank_modes] at h1
  omega

/-- **The spectral flow of coupled modes.** -/
theorem isSpectralFlow_coupledModes (hτ : Function.Involutive τ) (hκ : ∀ p, κ p ≠ 0)
    (hρ : ∀ p, ρ (τ p) = ρ p) (hκρ : ∀ p, |κ p + κ (τ p)| < 2 * ρ p)
    (hM : ∀ u c p, M u c p = κ p * c p - (u * ρ p : ℝ) * conj (c (τ p))) :
    IsSpectralFlow (fun u => (M u).toPMap ⊤) 0 1
      (Fintype.card ι - 2 * ncard {p | 0 < κ p}) := by
  obtain ⟨m, hm, hm0⟩ : ∃ m : ℝ, (∀ p, m ≤ |κ p| ∧ |κ p + κ (τ p)| + 2 * m ≤ 2 * ρ p) ∧
      0 < m := by
    have h : ∀ p, ∀ᶠ m in 𝓝[>] (0 : ℝ), m ≤ |κ p| ∧ |κ p + κ (τ p)| + 2 * m ≤ 2 * ρ p :=
      fun p => by
        have h1 : 0 < min |κ p| ((2 * ρ p - |κ p + κ (τ p)|) / 2) :=
          lt_min (abs_pos.2 (hκ p)) (by linarith [hκρ p])
        filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds h1)] with m hm
        have h2 := lt_min_iff.1 (mem_Iio.1 hm)
        exact ⟨h2.1.le, by linarith [h2.2]⟩
    exact ((eventually_all.2 h).and self_mem_nhdsWithin).exists
  have hB : ∀ u v, M u v = M 0 v + u • (M 1 v - M 0 v) := fun u v => PiLp.ext fun p => by
    rw [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, hM, hM, hM, Complex.real_smul]
    push_cast
    ring
  have hin : ∀ u x y, ⟪M u x, y⟫ =
      ∑ p, κ p * ⟪x p, y p⟫ - u * ∑ p, ρ p * ⟪conj (x (τ p)), y p⟫ := fun u x y => by
    rw [PiLp.inner_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [hM, inner_sub_left, ← Complex.real_smul, ← Complex.real_smul, real_inner_smul_left,
      real_inner_smul_left, mul_assoc]
  have hsymm : ∀ u, (M u).IsSymmetric := fun u x y => by
    rw [hin, ← real_inner_comm, hin]
    congr 2
    · exact funext fun p => by rw [real_inner_comm]
    · refine Fintype.sum_equiv (Equiv.ofBijective τ hτ.bijective) _ _ fun p => ?_
      simp only [Equiv.ofBijective_apply, hτ p, hρ, Complex.inner, Complex.conj_conj,
        Complex.mul_re]
      ring
  obtain ⟨K, hK0, hK⟩ : ∃ K, 0 ≤ K ∧ ∀ v, ‖M 0 v‖ ≤ K * ‖v‖ ∧ ‖M 1 v - M 0 v‖ ≤ K * ‖v‖ := by
    have h : ∀ L : End ℝ (PiLp 2 fun _ : ι => ℂ), ∃ K, 0 ≤ K ∧ ∀ v, ‖L v‖ ≤ K * ‖v‖ := fun L =>
      ⟨‖LinearMap.toContinuousLinearMap L‖, norm_nonneg _,
        (LinearMap.toContinuousLinearMap L).le_opNorm⟩
    obtain ⟨K, hK0, hK⟩ := h (M 0)
    obtain ⟨L, hL0, hL⟩ := h (M 1 - M 0)
    exact ⟨K + L, add_nonneg hK0 hL0, fun v => ⟨(hK v).trans (by gcongr; linarith),
      (hL v).trans (by gcongr; linarith)⟩⟩
  have hKu : ∀ u ∈ Icc (0 : ℝ) 1, ∀ v, ‖M u v‖ ≤ 2 * K * ‖v‖ := fun u hu v => by
    rw [hB, two_mul, add_mul]
    refine (norm_add_le _ _).trans (add_le_add (hK v).1 ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hu.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hu.2).trans (hK v).2
  set a := (2 * K) ^ 2 / m + 2 * K + 1 with ha
  have ha0 : 0 < a := by positivity
  have ham : (2 * K) ^ 2 < a * m := by
    have : (2 * K) ^ 2 / m * m = (2 * K) ^ 2 := div_mul_cancel₀ _ hm0.ne'
    rw [ha]
    nlinarith
  have haK : 2 * K < a := by
    have : 0 ≤ (2 * K) ^ 2 / m := by positivity
    linarith
  have hgap : IsGapLevel (fun u => (M u).toPMap ⊤) 0 1 a := by
    refine isGapLevel_of_regularOperator ha0 (fun u _ => .of_finiteDimensional (hsymm u))
      (fun u hu ε hε => ?_) fun u hu => ?_
    · filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds u (ε := ε / (K + 1))
        (by positivity))] with s hs v
      have h1 : M s v - M u v = (s - u) • (M 1 v - M 0 v) := by
        rw [hB s, hB u, sub_smul]
        abel
      rw [Metric.mem_ball, Real.dist_eq, lt_div_iff₀ (by positivity)] at hs
      rw [h1, norm_smul, Real.norm_eq_abs]
      calc |s - u| * ‖M 1 v - M 0 v‖ ≤ |s - u| * (K * ‖v‖) := by gcongr; exact (hK v).2
        _ ≤ ε * ‖v‖ := by nlinarith [norm_nonneg v, abs_nonneg (s - u)]
        _ ≤ ε * (‖v‖ + ‖M u v‖) := by gcongr; linarith [norm_nonneg (M u v)]
    · have h0 : ∀ b : ℝ, |b| = a → eigenspace ((M u).toPMap ⊤) b = ⊥ := fun b hb => by
        refine (Submodule.eq_bot_iff _).2 fun v hv => ?_
        have h1 := hKu u hu v
        rw [mem_eigenspace_toPMap_iff.1 hv, norm_smul, Real.norm_eq_abs, hb] at h1
        by_contra hv0
        exact absurd (le_of_mul_le_mul_right h1 (norm_pos_iff.2 hv0)) (not_le.2 haK)
      exact ⟨h0 a (abs_of_pos ha0), h0 (-a) (by rw [abs_neg, abs_of_pos ha0])⟩
  obtain ⟨hf1, hf2⟩ := finrank_exchangeSpace hτ
  -- the forms at the ends
  have h0 : ∀ v, ⟪M 0 v, v⟫ = ∑ p, κ p * ‖v p‖ ^ 2 := fun v => by
    simp only [hin, zero_mul, sub_zero, real_inner_self_eq_norm_sq]
  have h1 : ∀ r : ℝ, r * r = 1 → ∀ v ∈ exchangeSpace τ r,
      2 * ⟪M 1 v, v⟫ = ∑ p, (κ p + κ (τ p) - 2 * r * ρ p) * ‖v p‖ ^ 2 := fun r hr v hv => by
    have hn : ∀ p, ‖v (τ p)‖ ^ 2 = ‖v p‖ ^ 2 := fun p => by
      rw [← Complex.norm_conj, hv p, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
        sq r, hr, one_mul]
    have h2 : ∑ p, κ p * ‖v p‖ ^ 2 = ∑ p, κ (τ p) * ‖v p‖ ^ 2 :=
      Fintype.sum_equiv (Equiv.ofBijective τ hτ.bijective) _ _ fun p => by
        simp only [Equiv.ofBijective_apply, hτ p, hn]
    have h3 : ∀ p, ⟪conj (v (τ p)), v p⟫ = r * ‖v p‖ ^ 2 := fun p => by
      rw [hv p, ← Complex.real_smul, real_inner_smul_left, real_inner_self_eq_norm_sq]
    simp only [hin, real_inner_self_eq_norm_sq, h3, one_mul]
    rw [mul_sub, two_mul, Finset.mul_sum]
    nth_rewrite 2 [h2]
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => by ring
  have e1 : eigenCount ((M 1).toPMap ⊤) (Icc 0 a) = Fintype.card ι := by
    rw [← hf2]
    refine eigenCount_Icc_eq_finrank (hsymm 1) (Q := exchangeSpace τ 1)
      (by rw [hf1, hf2, finrank_modes, two_mul]) ha0 (fun v hv => ?_) (fun v hv => ?_)
      (hKu 1 (right_mem_Icc.2 zero_le_one)) ham
    · have h2 : ∑ p, 2 * m * ‖v p‖ ^ 2 ≤
          ∑ p, (κ p + κ (τ p) - 2 * (-1) * ρ p) * ‖v p‖ ^ 2 := Finset.sum_le_sum fun p _ => by
        gcongr
        linarith [(hm p).2, neg_abs_le (κ p + κ (τ p))]
      rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, ← h1 (-1) (by norm_num) v hv] at h2
      linarith
    · have h2 : ∑ p, (κ p + κ (τ p) - 2 * 1 * ρ p) * ‖v p‖ ^ 2 ≤ ∑ p, -(2 * m) * ‖v p‖ ^ 2 :=
        Finset.sum_le_sum fun p _ => by
          gcongr
          linarith [(hm p).2, le_abs_self (κ p + κ (τ p))]
      rw [← Finset.mul_sum, ← PiLp.norm_sq_eq_of_L2, ← h1 1 (by norm_num) v hv] at h2
      linarith
  have e0 : eigenCount ((M 0).toPMap ⊤) (Icc 0 a) = 2 * ncard {p | 0 < κ p} := by
    rw [← finrank_supported]
    refine eigenCount_Icc_eq_finrank (hsymm 0) (Q := supported {p | 0 < κ p}ᶜ) ?_ ha0
      (fun v hv => ?_) (fun v hv => ?_) (hKu 0 (left_mem_Icc.2 zero_le_one)) ham
    · rw [finrank_modes, finrank_supported, finrank_supported, ← mul_add, ncard_add_ncard_compl,
        Nat.card_eq_fintype_card]
    · rw [h0, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : 0 < κ p
      · gcongr
        exact (hm p).1.trans_eq (abs_of_pos hp)
      · simp [hv p hp]
    · rw [h0, PiLp.norm_sq_eq_of_L2, Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_le_sum fun p _ => ?_
      by_cases hp : 0 < κ p
      · simp [hv p (not_not.2 hp)]
      · rw [← neg_mul]
        gcongr
        exact (hm p).1.trans_eq (abs_of_nonpos (not_lt.1 hp))
  have key := hgap.isSpectralFlow zero_le_one
  rw [e1, e0] at key
  exact_mod_cast key

end SpectralFlow
