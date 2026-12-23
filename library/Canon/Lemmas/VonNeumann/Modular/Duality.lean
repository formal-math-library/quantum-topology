import Canon.Lemmas.VonNeumann.Bicommutant
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Approximating a symmetric vector by the commutant

Let `Ω` be cyclic and separating for a von Neumann algebra `M` and let `η` be a vector such that
`⟪a Ω, a η⟫` is real (respectively nonnegative) for all `a` in `M`. Then `η` is a limit of vectors
`b Ω` with `b` self-adjoint (respectively positive) in the commutant. The proof takes the
projection on the closure of `{(a Ω, ε a η) | a ∈ M}` in `H ⊕ H`; its matrix entries lie in the
commutant and give the operators `b`.

## Main results

* `TomitaTakesaki.IsCyclicSeparating`: vectors cyclic for an algebra and for its commutant.
* `TomitaTakesaki.mem_closure_selfAdjoint`, `TomitaTakesaki.mem_closure_nonneg`: the duality;
  `TomitaTakesaki.mem_closure_selfAdjoint_of_dense` needs only a cyclic vector.
-/

open Filter Topology
open scoped InnerProductSpace ComplexOrder

namespace TomitaTakesaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- A vector that is cyclic for `M` and for the commutant of `M`. -/
structure IsCyclicSeparating (M : VonNeumannAlgebra H) (Ω : H) : Prop where
  dense : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H)))
  dense_commutant : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M.commutant : Set (H →L[ℂ] H)))

namespace IsCyclicSeparating

variable {M : VonNeumannAlgebra H} {Ω : H}

/-- The hypothesis passes to the commutant. -/
theorem commutant (h : IsCyclicSeparating M Ω) : IsCyclicSeparating M.commutant Ω :=
  ⟨h.dense_commutant, by rw [VonNeumannAlgebra.commutant_commutant]; exact h.dense⟩

/-- An element of the algebra that kills the vector is zero. -/
theorem eq_zero (h : IsCyclicSeparating M Ω) {x : H →L[ℂ] H} (hx : x ∈ M) (hxΩ : x Ω = 0) :
    x = 0 := by
  ext v
  refine congrFun (Continuous.ext_on h.dense_commutant x.continuous (continuous_const
    (y := (0 : H))) ?_) v
  rintro _ ⟨b, hb, rfl⟩
  have hc := congrArg (fun T : H →L[ℂ] H => T Ω)
    (VonNeumannAlgebra.mem_commutant_iff.1 hb x hx)
  simp only [mul_apply_eq_comp] at hc
  simp only [hc, hxΩ, map_zero]

/-- Elements of the algebra that agree on the vector are equal. -/
theorem ext (h : IsCyclicSeparating M Ω) {x y : H →L[ℂ] H} (hx : x ∈ M) (hy : y ∈ M)
    (hxy : x Ω = y Ω) : x = y :=
  sub_eq_zero.1 (h.eq_zero (sub_mem hx hy) (by simp [hxy]))

/-- A cyclic separating vector is cyclic for the commutant. -/
theorem of_separating (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H))))
    (hs : ∀ x ∈ M, x Ω = 0 → x = 0) : IsCyclicSeparating M Ω := by
  refine ⟨hd, ?_⟩
  set S := M.commutant.toStarSubalgebra
  set p := (Bicommutant.orbitClosure S Ω).starProjection with hp
  have hpM : p ∈ M := by
    rw [← VonNeumannAlgebra.commutant_commutant M, VonNeumannAlgebra.mem_commutant_iff]
    intro g hg
    exact Bicommutant.starProjection_orbitClosure_mem_centralizer S Ω g hg
  have h1 : (1 : H →L[ℂ] H) - p = 0 := by
    refine hs _ (sub_mem (one_mem M) hpM) ?_
    rw [sub_apply, one_apply_eq_self, hp,
      Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure S Ω), sub_self]
  intro v
  have hv : p v = v := by
    have e : v - p v = 0 := congrArg (fun T : H →L[ℂ] H => T v) h1
    exact (sub_eq_zero.1 e).symm
  have hmem : v ∈ closure (Bicommutant.orbit S Ω : Set H) :=
    Submodule.starProjection_eq_self_iff.1 hv
  exact hmem

/-- A bounded sequence in the commutant that converges at the vector converges strongly. -/
theorem tendsto_apply (h : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H))))
    {x : ℕ → H →L[ℂ] H} {C : ℝ} {c : ℂ}
    (hx : ∀ n, x n ∈ M.commutant) (hb : ∀ n, ‖x n‖ ≤ C)
    (hΩ : Tendsto (fun n => x n Ω) atTop (𝓝 (c • Ω))) (v : H) :
    Tendsto (fun n => x n v) atTop (𝓝 (c • v)) := by
  have hC : 0 ≤ C := (norm_nonneg _).trans (hb 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K := C + ‖c‖ + 1 with hK
  have hK0 : 0 < K := by positivity
  obtain ⟨_, ⟨a, ha, rfl⟩, hw⟩ := Metric.dense_iff.1 h v (ε / (2 * K)) (by positivity) |>
    fun ⟨w, h1, h2⟩ => (⟨w, h2, h1⟩ : ∃ w, w ∈ (fun x : H →L[ℂ] H => x Ω) '' (M : Set _) ∧
      w ∈ Metric.ball v (ε / (2 * K)))
  have hlim : Tendsto (fun n => x n (a Ω)) atTop (𝓝 (c • a Ω)) := by
    have he : ∀ n, x n (a Ω) = a (x n Ω) := fun n => by
      have := congrArg (fun T : H →L[ℂ] H => T Ω)
        (VonNeumannAlgebra.mem_commutant_iff.1 (hx n) a ha)
      simpa using this.symm
    simp only [he]
    rw [← map_smul]
    exact (a.continuous.tendsto _).comp hΩ
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by positivity)
  refine ⟨N, fun n hn => ?_⟩
  have hd : ‖v - a Ω‖ < ε / (2 * K) := by
    rw [← dist_eq_norm, dist_comm]; exact hw
  have h2 := hN n hn
  rw [dist_eq_norm] at h2 ⊢
  calc ‖x n v - c • v‖
      = ‖x n (v - a Ω) + (x n (a Ω) - c • a Ω) - c • (v - a Ω)‖ := by
        rw [map_sub, smul_sub]; abel_nf
    _ ≤ ‖x n (v - a Ω)‖ + ‖x n (a Ω) - c • a Ω‖ + ‖c • (v - a Ω)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ C * ‖v - a Ω‖ + ‖x n (a Ω) - c • a Ω‖ + ‖c‖ * ‖v - a Ω‖ := by
        gcongr
        · exact (x n).le_of_opNorm_le (hb n) _
        · exact (norm_smul c _).le
    _ < ε := by
        have h3 : (C + ‖c‖) * ‖v - a Ω‖ ≤ ε / 2 := by
          calc (C + ‖c‖) * ‖v - a Ω‖ ≤ K * (ε / (2 * K)) := by
                gcongr; linarith
            _ = ε / 2 := by field_simp
        linarith

end IsCyclicSeparating

variable {M : VonNeumannAlgebra H} {Ω : H}

/-- Reality of `⟪a Ω, a η⟫` on the algebra makes `η` symmetric against the algebra. -/
theorem inner_apply_eq_of_im_eq_zero {η : H} (h : ∀ a ∈ M, (⟪a Ω, a η⟫_ℂ).im = 0) {a : H →L[ℂ] H}
    (ha : a ∈ M) : ⟪a η, Ω⟫_ℂ = ⟪a Ω, η⟫_ℂ := by
  have h0 := h 1 (one_mem M)
  have h1 := h (1 + a) (add_mem (one_mem M) ha)
  have h2 := h (Complex.I • (1 : H →L[ℂ] H) + a)
    (add_mem (M.toStarSubalgebra.smul_mem (one_mem M) Complex.I) ha)
  have h3 := h a ha
  simp only [add_apply, smul_apply, one_apply_eq_self] at h0 h1 h2
  simp [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right] at h0 h1 h2
  rw [← inner_conj_symm (a η) Ω]
  refine Complex.ext ?_ ?_
  · rw [Complex.conj_re]; linarith
  · rw [Complex.conj_im]; linarith

/-- The core of the duality: the approximants from the commutant, with their expectation values
in any closed set stable under nonnegative multiples that holds all `⟪a Ω, a η⟫`. -/
theorem exists_commutant_tendsto
    (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H)))) {η : H} {S : Set ℂ}
    (hS : IsClosed S) (hSs : ∀ t : ℝ, 0 ≤ t → ∀ z ∈ S, (t : ℂ) * z ∈ S)
    (hsym : ∀ a ∈ M, ⟪a η, Ω⟫_ℂ = ⟪a Ω, η⟫_ℂ) (hη : ∀ a ∈ M, ⟪a Ω, a η⟫_ℂ ∈ S) :
    ∃ b : ℕ → H →L[ℂ] H, (∀ n, b n ∈ M.commutant) ∧ (∀ n u, ⟪u, b n u⟫_ℂ ∈ S) ∧
      Tendsto (fun n => b n Ω) atTop (𝓝 η) := by
  classical
  let A := M.toStarSubalgebra.map (Bicommutant.ampHom (Fin 2))
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  let w : ℕ → PiLp 2 (fun _ : Fin 2 => H) := fun n => WithLp.toLp 2 ![Ω, (ε n : ℂ) • η]
  let z : ℕ → PiLp 2 (fun _ : Fin 2 => H) := fun n => WithLp.toLp 2 ![-((ε n : ℂ) • η), Ω]
  let p := fun n => (Bicommutant.orbitClosure A (w n)).starProjection
  let e := fun n => Bicommutant.entry (Fin 2) (p n)
  have hcomm : ∀ n i j, e n i j ∈ M.commutant := by
    intro n i j
    rw [VonNeumannAlgebra.mem_commutant_iff]
    exact Bicommutant.entry_mem_centralizer (Fin 2) M.toStarSubalgebra
      (Bicommutant.starProjection_orbitClosure_mem_centralizer A (w n)) i j
  have hrow : ∀ n i (u : PiLp 2 (fun _ : Fin 2 => H)),
      p n u i = e n i 0 (u 0) + e n i 1 (u 1) := by
    intro n i u
    conv_lhs => rw [← Bicommutant.sum_inj (Fin 2) u]
    rw [map_sum, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
    rfl
  have hnorm : ∀ n i j, ‖e n i j‖ ≤ 1 := by
    intro n i j
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
    rw [one_mul]
    refine ((PiLp.norm_apply_le _ i).trans
      ((Bicommutant.orbitClosure A (w n)).norm_starProjection_apply_le _)).trans (le_of_eq ?_)
    exact PiLp.norm_single 2 (fun _ : Fin 2 => H) j v
  have hwz : ∀ n, p n (w n) = w n ∧ p n (z n) = 0 := by
    intro n
    refine ⟨Submodule.starProjection_eq_self_iff.2 (Bicommutant.self_mem_orbitClosure A (w n)),
      (Submodule.starProjection_apply_eq_zero_iff _).2 ?_⟩
    rw [Bicommutant.orbitClosure, Submodule.orthogonal_closure, Submodule.mem_orthogonal]
    rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    show ⟪Bicommutant.amp (Fin 2) a (w n), z n⟫_ℂ = 0
    rw [PiLp.inner_apply, Fin.sum_univ_two, Bicommutant.amp_apply, Bicommutant.amp_apply]
    simp [w, z, inner_smul_left, inner_smul_right, hsym a ha, -Complex.coe_smul]
  have r1 : ∀ n, e n 0 0 Ω + (ε n : ℂ) • e n 0 1 η = Ω := fun n => by
    have h := congrArg (fun x : PiLp 2 (fun _ : Fin 2 => H) => x 0) (hwz n).1
    simpa [hrow, w] using h
  have r2 : ∀ n, e n 1 0 Ω + (ε n : ℂ) • e n 1 1 η = (ε n : ℂ) • η := fun n => by
    have h := congrArg (fun x : PiLp 2 (fun _ : Fin 2 => H) => x 1) (hwz n).1
    simpa [hrow, w] using h
  have r4 : ∀ n, e n 1 1 Ω = (ε n : ℂ) • e n 1 0 η := fun n => by
    have h := congrArg (fun x : PiLp 2 (fun _ : Fin 2 => H) => x 1) (hwz n).2
    simp [hrow, z] at h
    linear_combination (norm := module) h
  have hε : Tendsto (fun n => (ε n : ℂ)) atTop (𝓝 0) := by
    simpa [ε, Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hsmall : ∀ i j, Tendsto (fun n => (ε n : ℂ) • e n i j η) atTop (𝓝 0) := by
    intro i j
    refine squeeze_zero_norm (fun n => ?_) (a := fun n => ε n * ‖η‖) ?_
    · rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
      gcongr
      simpa using (e n i j).le_of_opNorm_le (hnorm n i j) η
    · simpa [ε] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const ‖η‖
  have h00 : ∀ v, Tendsto (fun n => e n 0 0 v) atTop (𝓝 v) := fun v => by
    have h : Tendsto (fun n => e n 0 0 Ω) atTop (𝓝 ((1 : ℂ) • Ω)) := by
      have := (tendsto_const_nhds (x := Ω)).sub (hsmall 0 1)
      rw [sub_zero] at this
      rw [one_smul]
      exact this.congr fun n => (eq_sub_iff_add_eq.2 (r1 n)).symm
    simpa using IsCyclicSeparating.tendsto_apply hd (fun n => hcomm n 0 0) (fun n => hnorm n 0 0) h v
  have h11 : ∀ v, Tendsto (fun n => e n 1 1 v) atTop (𝓝 0) := fun v => by
    have h : Tendsto (fun n => e n 1 1 Ω) atTop (𝓝 ((0 : ℂ) • Ω)) := by
      rw [zero_smul]; exact (hsmall 1 0).congr fun n => (r4 n).symm
    simpa using IsCyclicSeparating.tendsto_apply hd (fun n => hcomm n 1 1) (fun n => hnorm n 1 1) h v
  refine ⟨fun n : ℕ => ((((n : ℕ) : ℝ) + 1 : ℝ) : ℂ) • (e n 0 0 * e n 1 0), fun n => ?_, fun n u => ?_, ?_⟩
  · exact M.commutant.toStarSubalgebra.smul_mem (mul_mem (hcomm n 0 0) (hcomm n 1 0)) _
  · simp only [smul_apply, mul_apply_eq_comp, inner_smul_right]
    refine hSs _ (by positivity) _ ?_
    have hsa : ∀ x y : H, ⟪x, e n 0 0 y⟫_ℂ = ⟪e n 0 0 x, y⟫_ℂ := by
      intro x y
      have h := (Bicommutant.orbitClosure A (w n)).inner_starProjection_left_eq_right
        (Bicommutant.inj (Fin 2) 0 x) (Bicommutant.inj (Fin 2) 0 y)
      simp only [PiLp.inner_apply, Fin.sum_univ_two, Bicommutant.inj_apply, if_pos, one_ne_zero,
        if_false, inner_zero_left, inner_zero_right, add_zero] at h
      exact h.symm
    rw [hsa]
    set q := p n (Bicommutant.inj (Fin 2) 0 u)
    show ⟪q 0, q 1⟫_ℂ ∈ S
    have hq' : q ∈ Bicommutant.orbitClosure A (w n) := Submodule.starProjection_apply_mem _ _
    have hq : q ∈ closure (Bicommutant.orbit A (w n) : Set _) := hq'
    have hmaps : Set.MapsTo (fun x : PiLp 2 (fun _ : Fin 2 => H) => ⟪x 0, x 1⟫_ℂ)
        (Bicommutant.orbit A (w n) : Set _) S := by
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      show ⟪Bicommutant.amp (Fin 2) a (w n) 0, Bicommutant.amp (Fin 2) a (w n) 1⟫_ℂ ∈ S
      rw [Bicommutant.amp_apply, Bicommutant.amp_apply]
      simpa [w, inner_smul_right, -Complex.coe_smul] using hSs (ε n) (by positivity) _ (hη a ha)
    have hcont : Continuous fun x : PiLp 2 (fun _ : Fin 2 => H) => ⟪x 0, x 1⟫_ℂ :=
      (PiLp.continuous_apply 2 _ 0).inner (PiLp.continuous_apply 2 _ 1)
    rw [← hS.closure_eq]
    exact map_mem_closure (f := fun x : PiLp 2 (fun _ : Fin 2 => H) => ⟪x 0, x 1⟫_ℂ) hcont hq hmaps
  · have hb : ∀ n : ℕ, ((((n : ℝ) + 1 : ℝ) : ℂ) • (e n 0 0 * e n 1 0)) Ω =
        e n 0 0 η - e n 0 0 (e n 1 1 η) := by
      intro n
      rw [smul_apply, mul_apply_eq_comp, ← map_smul, eq_sub_iff_add_eq.2 (r2 n), smul_sub,
        smul_smul, smul_smul, ← map_sub]
      have : (((n : ℝ) + 1 : ℝ) : ℂ) * (ε n : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, mul_one_div_cancel (by positivity), Complex.ofReal_one]
      rw [this, one_smul, one_smul]
    simp only [hb]
    have h2 : Tendsto (fun n => e n 0 0 (e n 1 1 η)) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n => by
        simpa using (e n 0 0).le_of_opNorm_le (hnorm n 0 0) (e n 1 1 η))
        (by simpa using (h11 η).norm)
    simpa using (h00 η).sub h2

/-- If `Ω` is cyclic for `M`, a vector with `⟪a Ω, a η⟫` real for every `a` in `M` is a limit
of `b Ω` with `b` self-adjoint in the commutant. -/
theorem mem_closure_selfAdjoint_of_dense
    (hd : Dense ((fun x : H →L[ℂ] H => x Ω) '' (M : Set (H →L[ℂ] H)))) {η : H}
    (h : ∀ a ∈ M, (⟪a Ω, a η⟫_ℂ).im = 0) :
    η ∈ closure {v : H | ∃ b ∈ M.commutant, IsSelfAdjoint b ∧ b Ω = v} := by
  obtain ⟨b, hb, hS, hlim⟩ := exists_commutant_tendsto hd (S := {z : ℂ | z.im = 0})
    (isClosed_eq Complex.continuous_im continuous_const)
    (fun t _ z hz => by simp_all) (fun a ha => inner_apply_eq_of_im_eq_zero h ha) h
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨b n, hb n, ?_, rfl⟩)
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric,
    LinearMap.isSymmetric_iff_inner_map_self_real]
  intro u
  have : (⟪u, b n u⟫_ℂ).im = 0 := hS n u
  show (starRingEnd ℂ) ⟪b n u, u⟫_ℂ = ⟪b n u, u⟫_ℂ
  rw [inner_conj_symm, ← inner_conj_symm (b n u) u, Complex.conj_eq_iff_im.2 this]

/-- A vector with `⟪a Ω, a η⟫` real for every `a` in `M` is a limit of `b Ω` with `b` self-adjoint
in the commutant. -/
theorem mem_closure_selfAdjoint (hΩ : IsCyclicSeparating M Ω) {η : H}
    (h : ∀ a ∈ M, (⟪a Ω, a η⟫_ℂ).im = 0) :
    η ∈ closure {v : H | ∃ b ∈ M.commutant, IsSelfAdjoint b ∧ b Ω = v} :=
  mem_closure_selfAdjoint_of_dense hΩ.dense h

/-- A vector with `⟪a Ω, a η⟫` nonnegative for every `a` in `M` is a limit of `b Ω` with `b`
positive in the commutant. -/
theorem mem_closure_nonneg (hΩ : IsCyclicSeparating M Ω) {η : H}
    (h : ∀ a ∈ M, 0 ≤ ⟪a Ω, a η⟫_ℂ) :
    η ∈ closure {v : H | ∃ b ∈ M.commutant, 0 ≤ b ∧ b Ω = v} := by
  have him : ∀ a ∈ M, (⟪a Ω, a η⟫_ℂ).im = 0 := fun a ha => (Complex.nonneg_iff.1 (h a ha)).2.symm
  obtain ⟨b, hb, hS, hlim⟩ := exists_commutant_tendsto hΩ.dense (S := {z : ℂ | 0 ≤ z})
    isClosed_Ici (fun t ht z hz => mul_nonneg (Complex.zero_le_real.2 ht) hz)
    (fun a ha => inner_apply_eq_of_im_eq_zero him ha) h
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n => ⟨b n, hb n, ?_, rfl⟩)
  rw [ContinuousLinearMap.nonneg_iff_isPositive, ContinuousLinearMap.isPositive_iff_complex]
  intro u
  obtain ⟨hre, him⟩ := Complex.nonneg_iff.1 (show 0 ≤ ⟪u, b n u⟫_ℂ from hS n u)
  have e : ⟪b n u, u⟫_ℂ = ⟪u, b n u⟫_ℂ := by
    rw [← inner_conj_symm (b n u) u, Complex.conj_eq_iff_im.2 him.symm]
  rw [e, RCLike.re_to_complex]
  exact ⟨Complex.ext (by simp) (by simp [← him]), hre⟩

end TomitaTakesaki
