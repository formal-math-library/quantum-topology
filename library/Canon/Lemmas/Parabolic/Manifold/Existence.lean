/-
Solutions of linear parabolic equations on a compact manifold.
-/
import Canon.Lemmas.Parabolic.Manifold.Reduction
import Canon.Lemmas.Riemannian.MaximumPrinciple

/-!
# Linear parabolic equations on a compact manifold

For an elliptic family the solutions of `∂u/∂t = L u` are unique, stay positive, and exist on the
whole interval once the induced systems on tori are locally solvable with a time of existence
that depends on a bound of the data only: by linearity that time is uniform, and uniqueness glues
the local solutions.
-/

open scoped Manifold ContDiff Topology
open Set Filter

noncomputable section

namespace Parabolic

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Model n) M]

/-- A solution of `∂u/∂t = L u` on `[a, b]`, smooth in time and point in every chart. -/
structure IsSolutionOnManifold (n : ℕ) [ChartedSpace (Model n) M] (L : ℝ → (M → ℝ) → M → ℝ)
    (a b : ℝ) (u : ℝ → M → ℝ) : Prop where
  contDiffOn : ∀ e ∈ atlas (Model n) M,
    ContDiffOn ℝ ∞ (fun p : ℝ × Model n => u p.1 (e.symm p.2)) (Icc a b ×ˢ e.target)
  equation : ∀ t ∈ Icc a b, ∀ x, HasDerivWithinAt (fun s => u s x) (L t (u t) x) (Icc a b) t

variable {L : ℝ → (M → ℝ) → M → ℝ} {a b : ℝ} {u : ℝ → M → ℝ}

/-- Restriction to a smaller interval. -/
theorem IsSolutionOnManifold.mono (hu : IsSolutionOnManifold n L a b u) {a' b' : ℝ}
    (ha : a ≤ a') (hb : b' ≤ b) : IsSolutionOnManifold n L a' b' u :=
  ⟨fun e he => (hu.contDiffOn e he).mono (prod_mono (Icc_subset_Icc ha hb) Subset.rfl),
    fun t ht x => (hu.equation t (Icc_subset_Icc ha hb ht) x).mono (Icc_subset_Icc ha hb)⟩

/-- A solution is jointly continuous. -/
theorem IsSolutionOnManifold.continuousOn (hu : IsSolutionOnManifold n L a b u) :
    ContinuousOn (Function.uncurry u) (Icc a b ×ˢ univ) := by
  intro p hp
  set e := chartAt (Model n) p.2 with he
  have hev : ∀ᶠ q in 𝓝[Icc a b ×ˢ univ] p, q.2 ∈ e.source :=
    mem_nhdsWithin_of_mem_nhds (continuous_snd.continuousAt.preimage_mem_nhds
      (e.open_source.mem_nhds (mem_chart_source _ _)))
  have h : ContinuousWithinAt (fun q : ℝ × M => u q.1 (e.symm (e q.2)))
      ((Icc a b ×ˢ univ) ∩ {q | q.2 ∈ e.source}) p := by
    refine ContinuousWithinAt.comp (g := fun q : ℝ × Model n => u q.1 (e.symm q.2))
      (f := fun q : ℝ × M => (q.1, e q.2))
      (t := Icc a b ×ˢ e.target) ((hu.contDiffOn e (chart_mem_atlas _ _)).continuousOn _
        ⟨hp.1, e.map_source (mem_chart_source _ _)⟩) ?_ ?_
    · exact continuousWithinAt_fst.prodMk ((e.continuousAt (mem_chart_source _ _)).comp
        continuousAt_snd).continuousWithinAt
    · exact fun q hq => ⟨hq.1.1, e.map_source hq.2⟩
  refine (h.congr (fun q hq => ?_) ?_).mono_of_mem_nhdsWithin
    (inter_mem self_mem_nhdsWithin hev)
  · simp [Function.uncurry, e.left_inv hq.2]
  · simp [Function.uncurry, he]

variable [IsManifold (𝓡 n) ∞ M]

/-- The slices of a solution are smooth. -/
theorem IsSolutionOnManifold.contMDiff (hu : IsSolutionOnManifold n L a b u) {t : ℝ}
    (ht : t ∈ Icc a b) : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (u t) := by
  intro x
  set e := chartAt (Model n) x with he
  have h : ContDiffOn ℝ ∞ (fun y => u t (e.symm y)) e.target :=
    (hu.contDiffOn e (chart_mem_atlas _ x)).comp (contDiff_const.prodMk contDiff_id).contDiffOn
      fun y hy => ⟨ht, hy⟩
  refine ((h.contDiffAt (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))).contMDiffAt
    |>.comp x ((contMDiffOn_chart (I := 𝓡 n)).contMDiffAt
      (e.open_source.mem_nhds (mem_chart_source _ x)))).congr_of_eventuallyEq ?_
  filter_upwards [e.open_source.mem_nhds (mem_chart_source _ x)] with y hy
  simp [Function.comp_apply, e.left_inv hy]

variable [CompactSpace M] {τ : ℝ}

/-- The zeroth order coefficient of an elliptic family is bounded. -/
theorem IsEllipticFamily.exists_abs_one_le (hL : IsEllipticFamily n τ L) :
    ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc 0 τ, ∀ x, |L t (fun _ => (1 : ℝ)) x| ≤ C := by
  have hsol : ∀ x : M, ∃ C, ∀ᶠ y in 𝓝 x, ∀ t ∈ Icc 0 τ, |L t (fun _ => (1 : ℝ)) y| ≤ C := by
    intro x
    set e := chartAt (Model n) x
    obtain ⟨r, hr, hball⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      (e.open_target.mem_nhds (e.map_source (mem_chart_source _ x)))
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := τ)).prod
      (isCompact_closedBall (e x) r)).exists_bound_of_continuousOn
      ((hL.contDiffOn_apply (contMDiff_const (c := (1 : ℝ))) x).continuousOn.mono (prod_mono Subset.rfl hball))
    refine ⟨C, ?_⟩
    filter_upwards [(e.continuousAt (mem_chart_source _ x)).preimage_mem_nhds
      (Metric.closedBall_mem_nhds _ hr), e.open_source.mem_nhds (mem_chart_source _ x)]
      with y hy hys t ht
    have hb := hC (t, e y) ⟨ht, hy⟩
    rw [Real.norm_eq_abs] at hb
    simpa [e, e.left_inv hys] using hb
  choose C hC using hsol
  obtain ⟨S, -, hS⟩ := isCompact_univ.elim_nhds_subcover (fun x : M => _) fun x _ => hC x
  refine ⟨∑ x ∈ S, |C x|, Finset.sum_nonneg fun x _ => abs_nonneg _, fun t ht y => ?_⟩
  obtain ⟨x, hxS, hx⟩ := mem_iUnion₂.1 (hS (mem_univ y))
  exact (hx t ht).trans ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun x => |C x|) (fun x _ => abs_nonneg _) hxS))

omit [CompactSpace M] in
/-- At a spatial minimum the operator is at least the zeroth order term. -/
theorem IsEllipticFamily.one_mul_le_of_isMin (hL : IsEllipticFamily n τ L) {t : ℝ}
    (ht : t ∈ Icc 0 τ) {v : M → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) {x : M}
    (hx : ∀ y, v x ≤ v y) : L t (fun _ => 1) x * v x ≤ L t v x := by
  obtain ⟨a, b, c, -, -, -, h⟩ := hL.exists_coeff x
  set e := chartAt (Model n) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  obtain ⟨hsym, hpos, hop⟩ := h t ht (e x) (e.map_source hxs)
  rw [e.left_inv hxs] at hop
  have hsm : ContDiffAt ℝ 2 (v ∘ e.symm) (e x) :=
    ((contDiffOn_comp_chart_symm hv (chart_mem_atlas _ x)).contDiffAt
      (e.open_target.mem_nhds (e.map_source hxs))).of_le (WithTop.coe_le_coe.2 le_top)
  have hmin : IsLocalMin (v ∘ e.symm) (e x) := by
    refine Filter.Eventually.of_forall fun y => ?_
    simpa [e.left_inv hxs] using hx (e.symm y)
  have hA : (Matrix.of fun i j => a i j (t, e x)).PosSemidef := by
    refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
      (Matrix.IsHermitian.ext fun i j => by simpa using hsym j i) fun ξ => ?_
    have hq : star ξ ⬝ᵥ (Matrix.of fun i j => a i j (t, e x)).mulVec ξ =
        ∑ i, ∑ j, a i j (t, e x) * ξ i * ξ j := by
      simp only [dotProduct, Matrix.mulVec, star_trivial, Matrix.of_apply, Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    rcases eq_or_ne ξ 0 with rfl | hξ
    · simp
    · exact (hpos ξ hξ).le
  have h2 := IsLocalMin.sum_mul_fderiv_fderiv_nonneg hsm hmin hA
    fun i => EuclideanSpace.single i (1 : ℝ)
  rw [hop _ contMDiff_const, hop _ hv]
  simp only [Matrix.of_apply] at h2
  rw [show ((fun _ => (1 : ℝ)) ∘ e.symm : Model n → ℝ) = fun _ => 1 from rfl, coordOp_const]
  simp only [coordOp, hmin.fderiv_eq_zero, zero_apply, mul_zero, mul_one,
    Finset.sum_const_zero, add_zero, Function.comp_apply, e.left_inv hxs]
  linarith

/-- Solutions that start above an exponential which grows slowly enough stay above it. -/
theorem IsSolutionOnManifold.exp_lt (hL : IsEllipticFamily n τ L)
    (hu : IsSolutionOnManifold n L a b u) (ha : 0 ≤ a) (hb : b ≤ τ) {m k : ℝ}
    (hk : ∀ t ∈ Icc 0 τ, ∀ x, k * m < L t (fun _ => 1) x * m) (h0 : ∀ x, m < u a x) {t : ℝ}
    (ht : t ∈ Icc a b) (x : M) : m * Real.exp (k * (t - a)) < u t x := by
  refine MaximumPrinciple.lt_of_touching (u' := fun t x => L t (u t) x)
    (φ := fun s => m * Real.exp (k * (s - a))) (φ' := fun s => m * (Real.exp (k * (s - a)) * k))
    hu.continuousOn (Continuous.continuousOn (by fun_prop))
    (fun s hs y => (hu.equation s ⟨hs.1.le, hs.2⟩ y).mono (Icc_subset_Icc le_rfl hs.2))
    (fun s _ => ?_) (fun y => by simpa using h0 y) (fun s hs y heq hmin => ?_) ht x
  · have := ((((hasDerivAt_id s).sub_const a).const_mul k).exp.const_mul m)
    simpa using this.hasDerivWithinAt
  · have hs' : s ∈ Icc a b := ⟨hs.1.le, hs.2⟩
    have hs0 : s ∈ Icc 0 τ := ⟨ha.trans hs'.1, hs'.2.trans hb⟩
    have h1 := hL.one_mul_le_of_isMin hs0 (hu.contMDiff hs') hmin
    rw [heq] at h1
    have h2 := mul_lt_mul_of_pos_right (hk s hs0 y) (Real.exp_pos (k * (s - a)))
    linarith

/-- A solution that starts positive stays positive. -/
theorem IsSolutionOnManifold.pos (hL : IsEllipticFamily n τ L)
    (hu : IsSolutionOnManifold n L a b u) (ha : 0 ≤ a) (hb : b ≤ τ) (h0 : ∀ x, 0 < u a x)
    {t : ℝ} (ht : t ∈ Icc a b) (x : M) : 0 < u t x := by
  obtain ⟨C, hC0, hC⟩ := hL.exists_abs_one_le
  obtain ⟨x₀, -, hx₀⟩ := isCompact_univ.exists_isMinOn ⟨x, mem_univ x⟩
    ((hu.contMDiff (left_mem_Icc.2 (ht.1.trans ht.2))).continuous.continuousOn)
  have hm : 0 < u a x₀ / 2 := half_pos (h0 x₀)
  refine lt_trans (mul_pos hm (Real.exp_pos _)) (hu.exp_lt hL ha hb (k := -(C + 1))
    (fun s hs y => ?_) (fun y => ?_) ht x)
  · exact mul_lt_mul_of_pos_right (by linarith [(abs_le.1 (hC s hs y)).1]) hm
  · have : u a x₀ ≤ u a y := hx₀ (mem_univ y)
    linarith [h0 x₀]

omit [CompactSpace M] in
/-- An elliptic family is linear on smooth functions. -/
theorem IsEllipticFamily.map_sub (hL : IsEllipticFamily n τ L) {t : ℝ} (ht : t ∈ Icc 0 τ)
    {v w : M → ℝ} (hv : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v) (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) (x : M) :
    L t (v - w) x = L t v x - L t w x := by
  obtain ⟨a, b, c, -, -, -, h⟩ := hL.exists_coeff x
  set e := chartAt (Model n) x
  have hxs : x ∈ e.source := mem_chart_source _ x
  obtain ⟨-, -, hop⟩ := h t ht (e x) (e.map_source hxs)
  rw [e.left_inv hxs] at hop
  have hnb := e.open_target.mem_nhds (e.map_source hxs)
  have hv' := contDiffOn_comp_chart_symm hv (chart_mem_atlas _ x)
  have hw' := contDiffOn_comp_chart_symm hw (chart_mem_atlas _ x)
  have hev : fderiv ℝ ((v - w) ∘ e.symm) =ᶠ[𝓝 (e x)]
      fderiv ℝ (v ∘ e.symm) - fderiv ℝ (w ∘ e.symm) := by
    filter_upwards [hnb] with y hy
    exact fderiv_sub ((hv'.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
      ((hw'.contDiffAt (e.open_target.mem_nhds hy)).differentiableAt (by simp))
  have h2 : fderiv ℝ (fderiv ℝ ((v - w) ∘ e.symm)) (e x) =
      fderiv ℝ (fderiv ℝ (v ∘ e.symm)) (e x) - fderiv ℝ (fderiv ℝ (w ∘ e.symm)) (e x) := by
    rw [hev.fderiv_eq]
    exact fderiv_sub
      (((hv'.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).contDiffAt hnb).differentiableAt
        (by simp))
      (((hw'.fderiv_of_isOpen e.open_target (m := ∞) (by simp)).contDiffAt hnb).differentiableAt
        (by simp))
  rw [hop (v - w) (hv.sub hw), hop _ hv, hop _ hw]
  simp only [coordOp, h2, hev.eq_of_nhds, Pi.sub_apply, sub_apply, mul_sub,
    Finset.sum_sub_distrib, Function.comp_apply]
  ring

omit [CompactSpace M] in
/-- The difference of two solutions is a solution. -/
theorem IsSolutionOnManifold.sub (hL : IsEllipticFamily n τ L) (ha : 0 ≤ a) (hb : b ≤ τ)
    (hu : IsSolutionOnManifold n L a b u) {v : ℝ → M → ℝ} (hv : IsSolutionOnManifold n L a b v) :
    IsSolutionOnManifold n L a b (u - v) := by
  refine ⟨fun e he => (hu.contDiffOn e he).sub (hv.contDiffOn e he), fun t ht x => ?_⟩
  have h := (hu.equation t ht x).sub (hv.equation t ht x)
  rw [← hL.map_sub ⟨ha.trans ht.1, ht.2.trans hb⟩ (hu.contMDiff ht) (hv.contMDiff ht)] at h
  exact h

/-- Solutions are determined by their initial values. -/
theorem IsSolutionOnManifold.eq (hL : IsEllipticFamily n τ L)
    (hu : IsSolutionOnManifold n L a b u) {v : ℝ → M → ℝ} (hv : IsSolutionOnManifold n L a b v)
    (ha : 0 ≤ a) (hb : b ≤ τ) (h0 : u a = v a) {t : ℝ} (ht : t ∈ Icc a b) : u t = v t := by
  obtain ⟨C, hC0, hC⟩ := hL.exists_abs_one_le
  funext x
  have key : ∀ {u v : ℝ → M → ℝ}, IsSolutionOnManifold n L a b u →
      IsSolutionOnManifold n L a b v → u a = v a → v t x ≤ u t x := by
    intro u v hu hv h0
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    have hE : 0 < Real.exp ((C + 1) * (t - a)) := Real.exp_pos _
    have h := (hu.sub hL ha hb hv).exp_lt hL ha hb
      (m := -(ε / Real.exp ((C + 1) * (t - a)))) (k := C + 1) (fun s hs y => ?_) (fun y => ?_) ht x
    · rw [neg_mul, div_mul_cancel₀ _ hE.ne'] at h
      simp only [Pi.sub_apply] at h
      linarith
    · exact mul_lt_mul_of_neg_right (by linarith [(abs_le.1 (hC s hs y)).2])
        (neg_lt_zero.2 (div_pos hε hE))
    · simp [h0, div_pos hε hE]
  exact le_antisymm (key hv hu h0.symm) (key hu hv h0)

variable [T2Space M]

/-- **Existence of solutions**, given local solvability of admissible systems on tori with a time
of existence depending on a bound of a Sobolev sum of the data only. -/
theorem IsEllipticFamily.exists_solution_of_local (hτ : 0 < τ) (hL : IsEllipticFamily n τ L)
    (hsol : ∀ (N : ℕ) (S : QuasilinearSystem N 1 N), S.IsAdmissible → ∀ R τ' : ℝ, ∃ T > 0,
      ∀ t₀ ∈ Icc 0 τ', ∀ U₀ : Fin 1 → (Fin N → ℝ) → ℝ,
        (∀ i, IsPeriodic (U₀ i) ∧ ContDiff ℝ ∞ (U₀ i)) → sobTuple (2 * N + 10) U₀ ≤ R →
        ∃ U, S.IsSolutionOn t₀ (t₀ + T) U ∧ U t₀ = U₀)
    {u₀ : M → ℝ} (hu₀ : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u₀) :
    ∃ u, IsSolutionOnManifold n L 0 τ u ∧ u 0 = u₀ := by
  rcases isEmpty_or_nonempty M with hM | hM
  · refine ⟨fun _ => u₀, ⟨fun e _ => ?_, fun t _ x => isEmptyElim x⟩, rfl⟩
    exact fun p hp => isEmptyElim (e.symm p.2)
  obtain ⟨N, ι, S, hι, hS, hlin, hid, hext⟩ := hL.exists_system hτ
  obtain ⟨T, hT, hloc⟩ := hsol N S hS 1 τ
  -- solutions on intervals of the uniform length `T`
  have hstep : ∀ s ∈ Icc 0 τ, ∀ v : M → ℝ, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ v →
      ∃ w, IsSolutionOnManifold n L s (min τ (s + T)) w ∧ w s = v := by
    intro s hs v hv
    obtain ⟨φ, hφp, hφs, hφv⟩ := hext v hv
    have hsob : ∀ (k : ℕ) (c : ℝ) (f : (Fin N → ℝ) → ℝ), ContDiff ℝ ∞ f →
        sob k (c • f) = c ^ 2 * sob k f := by
      intro k
      induction k with
      | zero => intro c f _; simp [sob, mul_pow, MeasureTheory.integral_const_mul]
      | succ k ih =>
        intro c f hf
        simp only [sob, pd_smul hf, fun i => ih c _ (contDiff_pd hf i), Pi.smul_apply,
          smul_eq_mul, mul_pow, MeasureTheory.integral_const_mul, mul_add, Finset.mul_sum]
    set c : ℝ := (Real.sqrt (sob (2 * N + 10) φ + 1))⁻¹
    have hpos : 0 < sob (2 * N + 10) φ + 1 := by linarith [sob_nonneg (2 * N + 10) φ]
    have hc : 0 < c := inv_pos.2 (Real.sqrt_pos.2 hpos)
    obtain ⟨U, hU, hU0⟩ := hloc s hs (fun _ => c • φ)
      (fun _ => ⟨hφp.smul c, hφs.const_smul c⟩) (by
        simp only [sobTuple, Fin.sum_univ_one, hsob _ _ _ hφs, c]
        rw [inv_pow, Real.sq_sqrt hpos.le, inv_mul_le_iff₀ hpos]
        linarith)
    have hsub : Icc s (min τ (s + T)) ⊆ Icc s (s + T) := Icc_subset_Icc le_rfl (min_le_right _ _)
    refine ⟨fun t x => c⁻¹ * U t 0 (ι x), ⟨fun e he => ?_, fun t ht x => ?_⟩, funext fun x => ?_⟩
    · refine contDiffOn_const.mul (((hU.contDiffOn 0).mono
        (prod_mono hsub Subset.rfl)).comp (contDiffOn_fst.prodMk ?_) fun p hp => ⟨hp.1, mem_univ _⟩)
      exact ((hι.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas
        (IsManifold.subset_maximalAtlas he))).contDiffOn).comp contDiffOn_snd fun p hp => hp.2
    · have ht0 : t ∈ Icc 0 τ := ⟨hs.1.trans ht.1, ht.2.trans (min_le_left _ _)⟩
      have hs' : ∀ i, ContDiff ℝ ∞ (U t i) := fun i =>
        contDiffOn_univ.1 ((hU.contDiffOn i).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          fun y _ => ⟨hsub ht, mem_univ _⟩)
      have h := ((hU.equation t (hsub ht) 0 (ι x)).mono hsub).const_mul c⁻¹
      rw [← hlin t c⁻¹ (U t) hs', hid t ht0 _ ((hs' 0).const_smul c⁻¹)] at h
      exact h
    · simp [hU0, hφv, hc.ne']
  -- continuation
  suffices h : ∀ k : ℕ, ∃ u, IsSolutionOnManifold n L 0 (min τ ((k + 1) * (T / 2))) u ∧
      u 0 = u₀ by
    obtain ⟨k, hk⟩ := exists_nat_ge (τ / (T / 2))
    obtain ⟨u, hu, h0⟩ := h k
    rw [div_le_iff₀ (by positivity)] at hk
    rw [min_eq_left (by nlinarith)] at hu
    exact ⟨u, hu, h0⟩
  intro k
  induction k with
  | zero =>
    obtain ⟨w, hw, h0⟩ := hstep 0 (left_mem_Icc.2 hτ.le) u₀ hu₀
    exact ⟨w, hw.mono le_rfl (min_le_min le_rfl (by push_cast; linarith)), h0⟩
  | succ k ih =>
    obtain ⟨u, hu, h0⟩ := ih
    push_cast
    rcases le_or_gt τ ((k + 1) * (T / 2)) with hcase | hcase
    · refine ⟨u, ?_, h0⟩
      rw [min_eq_left hcase] at hu
      rw [min_eq_left (by linarith)]
      exact hu
    rw [min_eq_right hcase.le] at hu
    set b : ℝ := (k + 1) * (T / 2) with hb
    set s : ℝ := k * (T / 2) with hs
    set b' : ℝ := min τ ((k + 1 + 1) * (T / 2)) with hb'
    have hs0 : 0 ≤ s := by positivity
    have hsb : s < b := by simp only [hb, hs]; linarith
    have hbb' : b ≤ b' := le_min hcase.le (by simp only [hb]; linarith)
    obtain ⟨w, hw, hws⟩ := hstep s ⟨hs0, (hsb.trans hcase).le⟩ (u s) (hu.contMDiff ⟨hs0, hsb.le⟩)
    have hb'eq : min τ (s + T) = b' := by
      simp only [hb', hs]
      congr 1
      ring
    rw [hb'eq] at hw
    have hag : ∀ t ∈ Icc s b, u t = w t := fun t ht =>
      (hu.mono hs0 le_rfl).eq hL (hw.mono le_rfl hbb') hs0 hcase.le hws.symm ht
    set g : ℝ → M → ℝ := fun t => if t ≤ b then u t else w t with hg
    have hgu : ∀ t, t ≤ b → g t = u t := fun t ht => if_pos ht
    have hgw : ∀ t, s ≤ t → g t = w t := fun t ht => by
      by_cases h : t ≤ b
      · rw [hgu t h, hag t ⟨ht, h⟩]
      · exact if_neg h
    refine ⟨g, ⟨fun e he p hp => ?_, fun t ht x => ?_⟩, by
      rw [hgu 0 (hs0.trans hsb.le), h0]⟩
    · by_cases hpb : p.1 < b
      · refine ContDiffWithinAt.mono_of_mem_nhdsWithin
          (((hu.contDiffOn e he) p ⟨⟨hp.1.1, hpb.le⟩, hp.2⟩).congr
            (fun q hq => by rw [hgu q.1 hq.1.2]) (by rw [hgu _ hpb.le])) ?_
        exact mem_nhdsWithin.2 ⟨Iio b ×ˢ univ, isOpen_Iio.prod isOpen_univ, ⟨hpb, mem_univ _⟩,
          fun q hq => ⟨⟨hq.2.1.1, (show q.1 < b from hq.1.1).le⟩, hq.2.2⟩⟩
      · have hps : s < p.1 := hsb.trans_le (not_lt.1 hpb)
        refine ContDiffWithinAt.mono_of_mem_nhdsWithin
          (((hw.contDiffOn e he) p ⟨⟨hps.le, hp.1.2⟩, hp.2⟩).congr
            (fun q hq => by rw [hgw q.1 hq.1.1]) (by rw [hgw _ hps.le])) ?_
        exact mem_nhdsWithin.2 ⟨Ioi s ×ˢ univ, isOpen_Ioi.prod isOpen_univ, ⟨hps, mem_univ _⟩,
          fun q hq => ⟨⟨(show s < q.1 from hq.1.1).le, hq.2.1.2⟩, hq.2.2⟩⟩
    · by_cases htb : t < b
      · rw [show g t = u t from hgu t htb.le]
        refine ((hu.equation t ⟨ht.1, htb.le⟩ x).congr (fun q hq => by rw [hgu q hq.2])
          (by rw [hgu t htb.le])).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Iio b, isOpen_Iio, htb,
          fun q hq => ⟨hq.2.1, (show q < b from hq.1).le⟩⟩
      · have hts : s < t := hsb.trans_le (not_lt.1 htb)
        rw [show g t = w t from hgw t hts.le]
        refine ((hw.equation t ⟨hts.le, ht.2⟩ x).congr (fun q hq => by rw [hgw q hq.1])
          (by rw [hgw t hts.le])).mono_of_mem_nhdsWithin ?_
        exact mem_nhdsWithin.2 ⟨Ioi s, isOpen_Ioi, hts,
          fun q hq => ⟨(show s < q from hq.1).le, hq.2.2⟩⟩

end Parabolic
