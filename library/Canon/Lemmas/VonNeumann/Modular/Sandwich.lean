import Canon.Lemmas.VonNeumann.Modular.Subspace
import Canon.Lemmas.VonNeumann.Modular.WeakLimit
import Canon.Lemmas.VonNeumann.Comparison
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.InnerProductSpace.Dual

/-!
# The sandwich identity of the bounded approach to modular theory

Let `Ω` be cyclic and separating for `M`, with bounded modular data `R`, `T` and `J`. For a
self-adjoint `b` in the commutant and a complex `l` with positive real part there is a self-adjoint
`x` in `M` with `T (J b J) T = l (2 - R) x R + conj l R x (2 - R)`. The element `x` comes from a
Radon–Nikodym argument: separation of a convex set from a point in the real Hilbert space.

## Main results

* `TomitaTakesaki.IsCyclicSeparating.exists_mem_P_smul_eq`: the Radon–Nikodym lemma.
* `TomitaTakesaki.IsCyclicSeparating.exists_sandwich`: the identity.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

attribute [local instance] InnerProductSpace.complexToReal

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator `J b J`, complex linear. -/
noncomputable def StandardSubspace.conjOp (K : StandardSubspace H) (b : H →L[ℂ] H) :
    H →L[ℂ] H where
  toFun v := K.J (b (K.J v))
  map_add' u v := by simp only [map_add]
  map_smul' c v := by rw [K.J_smul, map_smul, K.J_smul, star_star, RingHom.id_apply]
  cont := K.J.continuous.comp (b.continuous.comp K.J.continuous)

/-- The value of `J b J`. -/
theorem StandardSubspace.conjOp_apply (K : StandardSubspace H) (b : H →L[ℂ] H) (v : H) :
    K.conjOp b v = K.J (b (K.J v)) := rfl

/-- A positive element below one has norm at most one. -/
theorem norm_le_one_of_nonneg_of_le_one {x : H →L[ℂ] H} (h0 : 0 ≤ x) (h1 : x ≤ 1) : ‖x‖ ≤ 1 :=
  (CStarAlgebra.norm_le_norm_of_nonneg_of_le h0 h1).trans (by
    exact ContinuousLinearMap.norm_id_le)

namespace IsCyclicSeparating

variable {M : VonNeumannAlgebra H} {Ω : H} (hΩ : IsCyclicSeparating M Ω)
include hΩ

/-- The images of `μ x Ω` in the subspace, for `0 ≤ x ≤ 1` in `M`, form a closed set. -/
theorem isClosed_image_P_smul (μ : ℂ) :
    IsClosed ((fun x : H →L[ℂ] H => hΩ.subspace.P (μ • x Ω)) ''
      {x | x ∈ M ∧ 0 ≤ x ∧ x ≤ 1}) := by
  refine IsSeqClosed.isClosed fun w ξ hw hlim => ?_
  choose x hx hxw using hw
  set l : Ultrafilter ℕ := Ultrafilter.of atTop
  obtain ⟨a, ha⟩ := exists_weakLimit l x (C := 1)
    fun n => norm_le_one_of_nonneg_of_le_one (hx n).2.1 (hx n).2.2
  have hpos : ∀ (y : ℕ → H →L[ℂ] H) (c : H →L[ℂ] H), (∀ n, 0 ≤ y n) →
      (∀ u v, Tendsto (fun n => ⟪u, y n v⟫_ℂ) l (𝓝 ⟪u, c v⟫_ℂ)) → 0 ≤ c := by
    intro y c hy hc
    rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
    intro u
    have h : 0 ≤ ⟪u, c u⟫_ℂ := ge_of_tendsto (hc u u) (Eventually.of_forall fun n =>
      ((ContinuousLinearMap.nonneg_iff_isPositive _).1 (hy n)).inner_nonneg_right u)
    obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 h
    have e : ⟪c u, u⟫_ℂ = ⟪u, c u⟫_ℂ := by
      rw [← inner_conj_symm (c u) u, Complex.conj_eq_iff_im.2 him.symm]
    rw [e, RCLike.re_to_complex]
    exact ⟨Complex.ext (by simp) (by simp [← him]), hre⟩
  refine ⟨a, ⟨weakLimit_mem M (fun n => (hx n).1) ha, hpos x a (fun n => (hx n).2.1) ha,
    sub_nonneg.1 (hpos (fun n => 1 - x n) (1 - a) (fun n => sub_nonneg.2 (hx n).2.2) fun u v => ?_)⟩,
    ?_⟩
  · simpa [inner_sub_right] using (tendsto_const_nhds (x := ⟪u, v⟫_ℂ)).sub (ha u v)
  · refine ext_re_inner fun v => ?_
    have h1 : Tendsto (fun n => (⟪v, w n⟫_ℂ).re) l (𝓝 (⟪v, ξ⟫_ℂ).re) :=
      (((Complex.continuous_re.comp (continuous_const.inner continuous_id)).tendsto ξ).comp
        hlim).mono_left (Ultrafilter.of_le atTop)
    refine tendsto_nhds_unique ?_ h1
    have h2 := (Complex.continuous_re.tendsto _).comp
      (((ha (hΩ.subspace.P v) Ω).const_mul μ))
    simp only [← hxw, ← StandardSubspace.re_inner_P, inner_smul_right]
    exact h2

omit hΩ in
/-- The expectation bound that excludes separation. -/
theorem exists_re_inner_le {a b : H →L[ℂ] H} (ha : a ∈ M) (has : IsSelfAdjoint a)
    (hb : b ∈ M.commutant) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) {μ : ℂ} (hμ : μ.re = 1) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ x ∈ M, (0 ≤ x ∧ x ≤ 1) ∧
      (⟪a Ω, b Ω⟫_ℂ).re ≤ (⟪a Ω, μ • x Ω⟫_ℂ).re + δ * ‖Ω‖ ^ 2 := by
  set f : ℝ → ℝ := fun t => max 0 (min 1 (t / δ)) with hf
  set x := cfc f a with hx
  have hfc : Continuous f := by fun_prop
  refine ⟨x, VonNeumannAlgebra.cfc_mem M ha f, ⟨cfc_nonneg fun t _ => le_max_left _ _,
    cfc_le_one f a fun t _ => max_le zero_le_one (min_le_left _ _)⟩, ?_⟩
  set p := cfc (fun t => t * f t + δ) a with hp
  have hpe : p = a * x + algebraMap ℝ _ δ := by
    rw [hp, cfc_add a (fun t => t * f t) (fun _ => δ), cfc_mul (fun t => t) f a, cfc_id' ℝ a,
      cfc_const δ a]
  have hp0 : 0 ≤ p := cfc_nonneg fun t _ => by
    rcases le_total t 0 with h | h
    · rw [hf]
      have : t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h hδ.le
      simp only [max_eq_left (min_le_of_right_le this), mul_zero, zero_add]
      exact hδ.le
    · have : 0 ≤ t * f t := mul_nonneg h (le_max_left _ _)
      linarith
  have hpa : 0 ≤ p - a := by
    rw [hp]
    nth_rewrite 2 [← cfc_id' ℝ a]
    rw [← cfc_sub _ _ a]
    refine cfc_nonneg fun t _ => ?_
    rcases le_total t δ with h | h
    · rcases le_total t 0 with h' | h'
      · have : t / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg h' hδ.le
        simp only [hf, max_eq_left (min_le_of_right_le this), mul_zero, zero_add]
        linarith
      · have : 0 ≤ t * f t := mul_nonneg h' (le_max_left _ _)
        linarith
    · have : 1 ≤ t / δ := by rw [le_div_iff₀ hδ]; linarith
      simp only [hf, min_eq_left this, max_eq_right zero_le_one, mul_one]
      linarith
  have hpM : p ∈ M := VonNeumannAlgebra.cfc_mem M ha _
  have hcomm : ∀ c ∈ M, Commute c b := fun c hc => VonNeumannAlgebra.mem_commutant_iff.1 hb c hc
  have hkey : 0 ≤ p - a * b := by
    have e : p - a * b = p * (1 - b) + (p - a) * b := by
      rw [mul_sub, mul_one, sub_mul]; abel
    rw [e]
    exact add_nonneg (Commute.mul_nonneg hp0 (sub_nonneg.2 hb1)
      ((Commute.one_right _).sub_right (hcomm p hpM)))
      (Commute.mul_nonneg hpa hb0 (hcomm _ (sub_mem hpM ha)))
  have h := ((ContinuousLinearMap.nonneg_iff_isPositive _).1 hkey).re_inner_nonneg_right Ω
  rw [hpe, sub_apply, add_apply, Algebra.algebraMap_eq_smul_one, inner_sub_right, inner_add_right]
    at h
  simp only [mul_apply_eq_comp, smul_apply, one_apply_eq_self, ← inner_isSelfAdjoint has,
    map_sub, map_add, RCLike.re_to_complex] at h
  rw [← Complex.coe_smul δ Ω, inner_smul_right, inner_self_eq_norm_sq_to_K] at h
  have him : (⟪a Ω, x Ω⟫_ℂ).im = 0 := by
    refine Complex.conj_eq_iff_im.1 ?_
    rw [inner_conj_symm, inner_isSelfAdjoint (IsSelfAdjoint.cfc : IsSelfAdjoint x),
      inner_isSelfAdjoint has, ← mul_apply_eq_comp, ← mul_apply_eq_comp]
    exact congrArg (fun T : H →L[ℂ] H => ⟪Ω, T Ω⟫_ℂ)
      (((Commute.refl a).cfc_real f).eq)
  rw [inner_smul_right, Complex.mul_re, hμ, him, mul_zero, sub_zero, one_mul]
  norm_cast at h
  simp only [RCLike.ofReal_eq_complex_ofReal, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero] at h
  linarith

/-- Radon–Nikodym, for a positive contraction in the commutant. -/
theorem exists_mem_P_smul_eq_of_le_one {b : H →L[ℂ] H} (hb : b ∈ M.commutant) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) {μ : ℂ} (hμ : μ.re = 1) :
    ∃ x ∈ M, IsSelfAdjoint x ∧ hΩ.subspace.P (μ • x Ω) = hΩ.subspace.P (b Ω) := by
  set C := {x : H →L[ℂ] H | x ∈ M ∧ 0 ≤ x ∧ x ≤ 1} with hC
  set D := (fun x : H →L[ℂ] H => hΩ.subspace.P (μ • x Ω)) '' C with hD
  by_cases hmem : hΩ.subspace.P (b Ω) ∈ D
  · obtain ⟨x, ⟨hx, hx0, -⟩, he⟩ := hmem
    exact ⟨x, hx, IsSelfAdjoint.of_nonneg hx0, he⟩
  exfalso
  have hconv : Convex ℝ D := by
    rintro _ ⟨x, ⟨hx, hx0, hx1⟩, rfl⟩ _ ⟨y, ⟨hy, hy0, hy1⟩, rfl⟩ s t hs ht hst
    refine ⟨(s : ℂ) • x + (t : ℂ) • y, ⟨add_mem (VonNeumannAlgebra.smul_mem M _ hx)
      (VonNeumannAlgebra.smul_mem M _ hy), ?_, ?_⟩, ?_⟩
    · rw [Complex.coe_smul, Complex.coe_smul]
      exact add_nonneg (smul_nonneg hs hx0) (smul_nonneg ht hy0)
    · rw [Complex.coe_smul, Complex.coe_smul]
      calc s • x + t • y ≤ s • (1 : H →L[ℂ] H) + t • (1 : H →L[ℂ] H) :=
            add_le_add (smul_le_smul_of_nonneg_left hx1 hs) (smul_le_smul_of_nonneg_left hy1 ht)
        _ = 1 := by rw [← add_smul, hst, one_smul]
    · show hΩ.subspace.P _ = _
      simp only [add_apply, smul_apply, smul_add, Complex.coe_smul, smul_comm μ s, smul_comm μ t,
        map_add, map_smul]
  obtain ⟨f, u, hlt, hu⟩ :=
    geometric_hahn_banach_closed_point hconv (hΩ.isClosed_image_P_smul μ) hmem
  set η := hΩ.subspace.P ((InnerProductSpace.toDual ℝ H).symm f) with hη
  have hfη : ∀ v, f (hΩ.subspace.P v) = (⟪η, v⟫_ℂ).re := fun v => by
    rw [← InnerProductSpace.toDual_symm_apply (𝕜 := ℝ), hη, StandardSubspace.re_inner_P]
    rfl
  rw [hfη] at hu
  set m := (⟪η, b Ω⟫_ℂ).re - u with hm
  have hm0 : 0 < m := by linarith
  set N := (‖μ‖ + 1) * ‖Ω‖ + ‖Ω‖ ^ 2 + 1 with hN
  have hN0 : 0 < N := by positivity
  obtain ⟨_, ⟨a, ha, has, rfl⟩, hd⟩ := Metric.mem_closure_iff.1
    (hΩ.subspace.P_mem _ : η ∈ closure (selfAdjointOrbit M Ω : Set H)) (m / N)
    (div_pos hm0 hN0)
  rw [dist_eq_norm] at hd
  obtain ⟨x, hx, hx01, hle⟩ := exists_re_inner_le (Ω := Ω) ha has hb hb0 hb1 hμ (div_pos hm0 hN0)
  have hlx := hlt _ ⟨x, ⟨hx, hx01⟩, rfl⟩
  rw [hfη] at hlx
  have hnb : ‖b Ω‖ ≤ ‖Ω‖ := by
    simpa using b.le_of_opNorm_le (norm_le_one_of_nonneg_of_le_one hb0 hb1) Ω
  have hnx : ‖μ • x Ω‖ ≤ ‖μ‖ * ‖Ω‖ := by
    rw [norm_smul]; gcongr
    simpa using x.le_of_opNorm_le (norm_le_one_of_nonneg_of_le_one hx01.1 hx01.2) Ω
  have habs : ∀ v, |(⟪η, v⟫_ℂ).re - (⟪a Ω, v⟫_ℂ).re| ≤ m / N * ‖v‖ := fun v => by
    rw [← Complex.sub_re, ← inner_sub_left]
    exact (Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right hd.le (norm_nonneg _)))
  have h1 := (abs_le.1 (habs (b Ω))).2
  have h2 := (abs_le.1 (habs (μ • x Ω))).1
  have hδ : 0 ≤ m / N := (div_pos hm0 hN0).le
  have h3 : m / N * (‖μ • x Ω‖ + ‖b Ω‖ + ‖Ω‖ ^ 2) ≤ m / N * N - m / N := by
    rw [← mul_sub_one]
    gcongr
    rw [hN]; linarith
  rw [div_mul_cancel₀ _ hN0.ne'] at h3
  have := div_pos hm0 hN0
  linarith

/-- **Radon–Nikodym lemma.** For a self-adjoint `b` in the commutant and a scalar `μ` with
positive real part some self-adjoint `x` in `M` has `P (μ x Ω) = P (b Ω)`. -/
theorem exists_mem_P_smul_eq {b : H →L[ℂ] H} (hb : b ∈ M.commutant) (hbs : IsSelfAdjoint b)
    {μ : ℂ} (hμ : 0 < μ.re) :
    ∃ x ∈ M, IsSelfAdjoint x ∧ hΩ.subspace.P (μ • x Ω) = hΩ.subspace.P (b Ω) := by
  set c := ‖b‖ + 1 with hc
  have hc0 : 0 < c := by positivity
  have hble : -algebraMap ℝ (H →L[ℂ] H) c ≤ b ∧ b ≤ algebraMap ℝ (H →L[ℂ] H) c := by
    have hn : algebraMap ℝ (H →L[ℂ] H) ‖b‖ ≤ algebraMap ℝ _ c := by
      rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one]
      exact smul_le_smul_of_nonneg_right (by linarith) zero_le_one
    exact ⟨(neg_le_neg hn).trans hbs.neg_algebraMap_norm_le_self,
      hbs.le_algebraMap_norm_self.trans hn⟩
  set d := (2 * c : ℝ)⁻¹ • (b + algebraMap ℝ (H →L[ℂ] H) c) with hd
  have hd0 : 0 ≤ d := smul_nonneg (by positivity) (by
    rw [← neg_le_iff_add_nonneg]; exact hble.1)
  have hd1 : d ≤ 1 := by
    refine (smul_le_smul_of_nonneg_left (add_le_add_left hble.2 _) (by positivity)).trans ?_
    rw [← map_add, Algebra.algebraMap_eq_smul_one, smul_smul, ← two_mul,
      inv_mul_cancel₀ (by positivity), one_smul]
  have hdM : d ∈ M.commutant := by
    rw [hd, ← Complex.coe_smul, Algebra.algebraMap_eq_smul_one, ← Complex.coe_smul c]
    exact VonNeumannAlgebra.smul_mem _ _ (add_mem hb (VonNeumannAlgebra.smul_one_mem _ _))
  set ν := μ / (μ.re : ℂ) with hν
  have hν1 : ν.re = 1 := by
    rw [hν, Complex.div_ofReal_re, div_self hμ.ne']
  obtain ⟨x, hx, hxs, hxe⟩ := hΩ.exists_mem_P_smul_eq_of_le_one hdM hd0 hd1 hν1
  obtain ⟨y, hy, hys, hye⟩ := hΩ.exists_mem_P_smul_eq_of_le_one (one_mem M.commutant)
    zero_le_one le_rfl hν1
  refine ⟨((μ.re)⁻¹ * (2 * c) : ℝ) • x - ((μ.re)⁻¹ * c : ℝ) • y, ?_,
    ((IsSelfAdjoint.all _).smul hxs).sub ((IsSelfAdjoint.all _).smul hys), ?_⟩
  · rw [← Complex.coe_smul, ← Complex.coe_smul]
    exact sub_mem (VonNeumannAlgebra.smul_mem M _ hx) (VonNeumannAlgebra.smul_mem M _ hy)
  · have e : ∀ (t : ℝ) (v : H), μ • ((μ.re⁻¹ * t : ℝ) • v) = t • (ν • v) := fun t v => by
      rw [← Complex.coe_smul, ← Complex.coe_smul t, smul_smul, smul_smul, hν]
      congr 1; push_cast; field_simp
    rw [sub_apply, smul_apply, smul_apply, smul_sub, e, e, map_sub,
      hΩ.subspace.P.map_smul, hΩ.subspace.P.map_smul, hxe, hye,
      hd, smul_apply, add_apply, Algebra.algebraMap_eq_smul_one, smul_apply, one_apply_eq_self,
      map_smul, smul_smul, mul_inv_cancel₀ (by positivity), one_smul, map_add, map_smul,
      add_sub_cancel_right]

/-- The pairing of a vector `m* Ω` with the projection of a vector of the commutant. -/
theorem inner_star_apply_P {m u : H →L[ℂ] H} (hm : m ∈ M) (hu : u ∈ M.commutant)
    (hus : IsSelfAdjoint u) :
    ⟪star m Ω, hΩ.subspace.P (u Ω)⟫_ℂ =
      ⟪(2 : ℂ) • u Ω - hΩ.subspace.R (u Ω), m Ω⟫_ℂ := by
  set v := u Ω - hΩ.subspace.P (u Ω) with hv
  have h1 : ⟪star m Ω, u Ω⟫_ℂ = ⟪u Ω, m Ω⟫_ℂ := by
    rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left,
      inner_isSelfAdjoint hus, ← mul_apply_eq_comp, VonNeumannAlgebra.mem_commutant_iff.1 hu m hm,
      mul_apply_eq_comp]
  have h2 : ∀ k ∈ M, IsSelfAdjoint k → ⟪k Ω, v⟫_ℂ = -⟪v, k Ω⟫_ℂ := fun k hk hks => by
    have h := hΩ.subspace.re_inner_sub_P (v := u Ω) (hΩ.apply_mem_subspace hk hks)
    rw [← hv] at h
    rw [← inner_conj_symm (k Ω) v]
    refine Complex.ext ?_ ?_
    · rw [Complex.conj_re, Complex.neg_re, h, neg_zero]
    · rw [Complex.conj_im, Complex.neg_im]
  have h3 : ⟪star m Ω, v⟫_ℂ = -⟪v, m Ω⟫_ℂ := by
    have hs1 := h2 _ (add_mem hm (star_mem hm)) (IsSelfAdjoint.add_star_self m)
    have hs2 := h2 (Complex.I • (star m - m))
      (VonNeumannAlgebra.smul_mem M _ (sub_mem (star_mem hm) hm)) (by
        rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
          neg_smul, ← smul_neg, neg_sub])
    simp only [add_apply, sub_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right, Complex.conj_I] at hs1 hs2
    linear_combination (1 / 2 : ℂ) * hs1 + (1 / 2 : ℂ) * Complex.I * hs2 +
      (1 / 2 : ℂ) * (⟪star m Ω, v⟫_ℂ - ⟪m Ω, v⟫_ℂ + ⟪v, m Ω⟫_ℂ - ⟪v, star m Ω⟫_ℂ) * Complex.I_mul_I
  have hR : hΩ.subspace.R (u Ω) = hΩ.subspace.P (u Ω) := by
    rw [StandardSubspace.R_apply, hΩ.Q_commutant_apply hu hus, add_zero]
  have e : hΩ.subspace.P (u Ω) = u Ω - v := by rw [hv]; abel
  rw [hR]
  conv_lhs => rw [e, inner_sub_right, h1, h3]
  rw [hv, two_smul, add_sub_assoc, inner_add_left]
  ring

/-- **The sandwich identity.** -/
theorem exists_sandwich {b : H →L[ℂ] H} (hb : b ∈ M.commutant) (hbs : IsSelfAdjoint b)
    {l : ℂ} (hl : 0 < l.re) :
    ∃ x ∈ M, IsSelfAdjoint x ∧ ∀ v, hΩ.subspace.T (hΩ.subspace.conjOp b (hΩ.subspace.T v)) =
      l • ((2 : ℂ) • x (hΩ.subspace.R v) - hΩ.subspace.R (x (hΩ.subspace.R v))) +
        star l • hΩ.subspace.R (x ((2 : ℂ) • v - hΩ.subspace.R v)) := by
  set K := hΩ.subspace with hK
  obtain ⟨x, hx, hxs, hxe⟩ := hΩ.exists_mem_P_smul_eq hb hbs (μ := 2 * star l)
    (by simpa using hl)
  refine ⟨x, hx, hxs, ?_⟩
  have hI : ∀ y ∈ M, ⟪b Ω, y Ω⟫_ℂ = l * ⟪x Ω, y Ω⟫_ℂ + star l * ⟪star y Ω, x Ω⟫_ℂ := by
    have hsa : ∀ k ∈ M, IsSelfAdjoint k →
        ⟪b Ω, k Ω⟫_ℂ = l * ⟪x Ω, k Ω⟫_ℂ + star l * ⟪k Ω, x Ω⟫_ℂ := by
      intro k hk hks
      have hre : (⟪k Ω, (2 * star l) • x Ω⟫_ℂ).re = (⟪k Ω, b Ω⟫_ℂ).re := by
        rw [← K.P_eq_self_iff.2 (hΩ.apply_mem_subspace hk hks), K.re_inner_P, hK, hxe,
          StandardSubspace.re_inner_P]
      have him := im_inner_eq_zero Ω hk hks hb hbs
      rw [← inner_conj_symm (x Ω) (k Ω), ← inner_conj_symm (b Ω) (k Ω)]
      rw [inner_smul_right] at hre
      refine Complex.ext ?_ ?_
      · simp [Complex.add_re, Complex.mul_re, -inner_conj_symm] at hre ⊢
        linarith
      · simp [Complex.add_im, Complex.mul_im, him, -inner_conj_symm]
        ring
    intro y hy
    have h1 := hsa _ (add_mem hy (star_mem hy)) (IsSelfAdjoint.add_star_self y)
    have h2 := hsa (Complex.I • (star y - y))
      (VonNeumannAlgebra.smul_mem M _ (sub_mem (star_mem hy) hy)) (by
        rw [IsSelfAdjoint, star_smul, star_sub, star_star, Complex.star_def, Complex.conj_I,
          neg_smul, ← smul_neg, neg_sub])
    simp only [add_apply, sub_apply, smul_apply, inner_add_left, inner_add_right, inner_smul_left,
      inner_smul_right, inner_sub_left, inner_sub_right, Complex.conj_I] at h1 h2
    linear_combination (1 / 2 : ℂ) * h1 + (1 / 2 : ℂ) * Complex.I * h2 -
      (1 / 2 : ℂ) * (⟪b Ω, star y Ω⟫_ℂ - ⟪b Ω, y Ω⟫_ℂ - l * ⟪x Ω, star y Ω⟫_ℂ +
        l * ⟪x Ω, y Ω⟫_ℂ + star l * ⟪star y Ω, x Ω⟫_ℂ - star l * ⟪y Ω, x Ω⟫_ℂ) * Complex.I_mul_I
  have hkey : ∀ p ∈ M.commutant, IsSelfAdjoint p → ∀ q ∈ M.commutant, IsSelfAdjoint q →
      ⟪p Ω, K.T (K.conjOp b (K.T (q Ω)))⟫_ℂ =
        ⟪p Ω, l • ((2 : ℂ) • x (K.R (q Ω)) - K.R (x (K.R (q Ω)))) +
          star l • K.R (x ((2 : ℂ) • q Ω - K.R (q Ω)))⟫_ℂ := by
    intro p hp hps q hq hqs
    obtain ⟨z, hz, hzs, hze⟩ := hΩ.exists_mem_P_smul_eq hp hps (μ := 1) (by simp)
    obtain ⟨a, ha, has, hae⟩ := hΩ.exists_mem_P_smul_eq hq hqs (μ := 1) (by simp)
    rw [one_smul, K.P_eq_self_iff.2 (hΩ.apply_mem_subspace hz hzs)] at hze
    rw [one_smul, K.P_eq_self_iff.2 (hΩ.apply_mem_subspace ha has)] at hae
    have hRp : z Ω = K.R (p Ω) := by
      rw [hze, StandardSubspace.R_apply, hΩ.Q_commutant_apply hp hps, add_zero]
    have hRq : a Ω = K.R (q Ω) := by
      rw [hae, StandardSubspace.R_apply, hΩ.Q_commutant_apply hq hqs, add_zero]
    have hDp : K.T (K.J (p Ω)) = z Ω := by
      rw [K.T_J_eq, StandardSubspace.D_apply, hΩ.Q_commutant_apply hp hps, sub_zero, hze]
    have hDq : K.T (K.J (q Ω)) = a Ω := by
      rw [K.T_J_eq, StandardSubspace.D_apply, hΩ.Q_commutant_apply hq hqs, sub_zero, hae]
    have hlhs : ⟪p Ω, K.T (K.conjOp b (K.T (q Ω)))⟫_ℂ = ⟪a Ω, b (z Ω)⟫_ℂ := by
      rw [← K.inner_T_left, StandardSubspace.conjOp_apply, ← hDp, ← hDq, K.T_J, K.T_J,
        ← inner_isSelfAdjoint hbs]
      conv_rhs => rw [← K.J_J (b (K.J (K.T (q Ω))))]
      rw [K.inner_J_J]
    have hI' : ⟪a Ω, b (z Ω)⟫_ℂ = l * ⟪a (x Ω), z Ω⟫_ℂ + star l * ⟪z (a Ω), x Ω⟫_ℂ := by
      have h := hI (a * z) (mul_mem ha hz)
      rw [star_mul, has.star_eq, hzs.star_eq, mul_apply_eq_comp, mul_apply_eq_comp,
        ← inner_isSelfAdjoint has, ← inner_isSelfAdjoint has] at h
      rw [← h, ← inner_isSelfAdjoint hbs]
      congr 1
      exact (congrArg (fun T : H →L[ℂ] H => T Ω) (VonNeumannAlgebra.mem_commutant_iff.1 hb a ha)).symm
    have t1 : ⟪a (x Ω), z Ω⟫_ℂ = ⟪p Ω, (2 : ℂ) • x (a Ω) - K.R (x (a Ω))⟫_ℂ := by
      have h := hΩ.inner_star_apply_P (mul_mem hx ha) hp hps
      rw [star_mul, has.star_eq, hxs.star_eq, ← hze, mul_apply_eq_comp, mul_apply_eq_comp] at h
      rw [h, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right, K.inner_R_left,
        Complex.conj_ofNat]
    have t2 : ⟪z (a Ω), x Ω⟫_ℂ = ⟪p Ω, K.R (x ((2 : ℂ) • q Ω - K.R (q Ω)))⟫_ℂ := by
      have h := congrArg (starRingEnd ℂ) (hΩ.inner_star_apply_P (mul_mem hx hz) hq hqs)
      rw [inner_conj_symm, inner_conj_symm, star_mul, hzs.star_eq, hxs.star_eq, ← hae,
        mul_apply_eq_comp, mul_apply_eq_comp] at h
      rw [inner_isSelfAdjoint hzs, h, hRp, ← K.inner_R_left, inner_isSelfAdjoint hxs]
    rw [hlhs, hI', t1, t2, hRq, inner_add_right, inner_smul_right, inner_smul_right]
  set L : H →L[ℂ] H := hΩ.subspace.T * K.conjOp b * K.T with hL
  set R' : H →L[ℂ] H := l • ((2 : ℂ) • (x * K.R) - K.R * (x * K.R)) +
    star l • (K.R * (x * ((2 : ℂ) • 1 - K.R))) with hR'
  have hd := hΩ.commutant.dense_span_selfAdjointOrbit
  suffices heq : L = R' by
    intro v
    have := congrArg (fun T : H →L[ℂ] H => T v) heq
    simpa [hL, hR', hK] using this
  refine ContinuousLinearMap.ext_on hd ?_
  rintro _ ⟨q, hq, hqs, rfl⟩
  refine hd.eq_of_inner_right (𝕜 := ℂ) fun w hw => ?_
  refine Submodule.span_induction (p := fun w _ => ⟪w, L (q Ω)⟫_ℂ = ⟪w, R' (q Ω)⟫_ℂ) ?_
    (by simp) (fun w w' _ _ h h' => by simp [inner_add_left, h, h'])
    (fun c w _ h => by simp [inner_smul_left, h]) hw
  rintro _ ⟨p, hp, hps, rfl⟩
  simpa [hL, hR', hK] using hkey p hp hps q hq hqs

end IsCyclicSeparating

end TomitaTakesaki
