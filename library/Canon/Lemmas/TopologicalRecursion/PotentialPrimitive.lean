import Canon.Analysis.Complex.TopologicalRecursion.Potential
import Canon.Lemmas.StableMappingClass.Moduli.Analysis.Analytic
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The potential as an indefinite integral

On a polydisc around the origin the potential of a holomorphic function `f (s₁, …, s_h)` is the
indefinite integral `∫ f ds₁ ⋯ ds_h` based at the origin: the one holomorphic function with the
mixed derivative `f` that vanishes where a coordinate is `0`.

## Main results

* `TopologicalRecursion.potential_snoc`: the last variable can be integrated last.
* `TopologicalRecursion.iteratedFDeriv_snoc`: the mixed derivative in the last variable first.
* `TopologicalRecursion.eqOn_potential_iff`: the characterisation.
-/

noncomputable section

namespace TopologicalRecursion

open MeasureTheory Metric Set Filter

variable {n : ℕ} {r : ℝ}

/-- An integral over the real cube of a function that is analytic at the points of the cube is
complex differentiable in the parameter. -/
theorem differentiableOn_setIntegral_cube {P : Type} [NormedAddCommGroup P] [NormedSpace ℂ P]
    [FiniteDimensional ℂ P] {ψ : P × (Fin n → ℂ) → ℂ} {U : Set P} (hU : IsOpen U)
    (hψ : ∀ p ∈ U, ∀ t ∈ Icc (0 : Fin n → ℝ) 1, AnalyticAt ℂ ψ (p, fun i => (t i : ℂ))) :
    DifferentiableOn ℂ (fun p => ∫ t in Icc (0 : Fin n → ℝ) 1, ψ (p, fun i => (t i : ℂ))) U := by
  intro p₀ hp₀
  have := FiniteDimensional.proper ℂ P
  obtain ⟨r, hr, hrU⟩ := nhds_basis_closedBall.mem_iff.1 (hU.mem_nhds hp₀)
  let c : (Fin n → ℝ) → Fin n → ℂ := fun t i => (t i : ℂ)
  have hc : Continuous c := by fun_prop
  let F' : P → (Fin n → ℝ) → P →L[ℂ] ℂ := fun p t =>
    (fderiv ℂ ψ (p, c t)).comp (ContinuousLinearMap.inl ℂ P (Fin n → ℂ))
  have hF' : ∀ p ∈ U, ∀ t ∈ Icc (0 : Fin n → ℝ) 1,
      ContinuousAt (fun q : P × (Fin n → ℝ) => F' q.1 q.2) (p, t) := fun p hp t ht => by
    have h1 : ContinuousAt (fderiv ℂ ψ) (p, c t) := (hψ p hp t ht).fderiv.continuousAt
    exact ((h1.comp_of_eq (f := fun q : P × (Fin n → ℝ) => (q.1, c q.2)) (by fun_prop) rfl).clm_comp
      continuousAt_const)
  have hcont : ∀ p ∈ U, ∀ t ∈ Icc (0 : Fin n → ℝ) 1, ContinuousAt (fun s => ψ (p, c s)) t :=
    fun p hp t ht => (hψ p hp t ht).continuousAt.comp_of_eq (by fun_prop) rfl
  obtain ⟨C, hC⟩ := ((isCompact_closedBall p₀ r).prod (isCompact_Icc (a := (0 : Fin n → ℝ))
    (b := 1))).exists_bound_of_continuousOn (f := fun q : P × (Fin n → ℝ) => F' q.1 q.2)
      fun q hq => (hF' q.1 (hrU hq.1) q.2 hq.2).continuousWithinAt
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (𝕜 := ℂ)
    (μ := volume.restrict (Icc (0 : Fin n → ℝ) 1)) (F := fun p t => ψ (p, c t)) (F' := F')
    (bound := fun _ => C) (ball_mem_nhds p₀ hr) ?_ ?_ ?_ ?_ ?_
    ?_).differentiableAt.differentiableWithinAt
  · filter_upwards [hU.mem_nhds hp₀] with p hp
    exact (continuousOn_of_forall_continuousAt (hcont p hp)).aestronglyMeasurable measurableSet_Icc
  · exact (continuousOn_of_forall_continuousAt (hcont p₀ hp₀)).integrableOn_compact isCompact_Icc
  · exact (continuousOn_of_forall_continuousAt fun t ht => (hF' p₀ hp₀ t ht).comp_of_eq
      (f := fun s : Fin n → ℝ => (p₀, s)) (by fun_prop) rfl).aestronglyMeasurable measurableSet_Icc
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht p hp =>
      hC (p, t) ⟨ball_subset_closedBall hp, ht⟩
  · exact integrableOn_const isCompact_Icc.measure_lt_top.ne
  · exact ae_restrict_of_forall_mem measurableSet_Icc fun t ht p hp =>
      (hψ p (hrU (ball_subset_closedBall hp)) t ht).differentiableAt.hasFDerivAt.comp p
        (hasFDerivAt_prodMk_left p (c t))

/-- The cube times a point of the polydisc stays in the polydisc. -/
theorem mul_mem_ball {s : Fin n → ℂ} (hs : s ∈ ball 0 r) {t : Fin n → ℝ} (ht : t ∈ Icc 0 1) :
    (fun i => (t i : ℂ) * s i) ∈ ball (0 : Fin n → ℂ) r := by
  rw [mem_ball_zero_iff] at hs ⊢
  refine ((pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 fun i => ?_).trans_lt hs
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (ht.1 i)]
  exact (mul_le_of_le_one_left (norm_nonneg _) (ht.2 i)).trans (norm_le_pi_norm s i)

/-- The potential of a holomorphic function is holomorphic. -/
theorem differentiableOn_potential {f : (Fin n → ℂ) → ℂ} (hf : DifferentiableOn ℂ f (ball 0 r)) :
    DifferentiableOn ℂ (potential f) (ball 0 r) := by
  have hfa := StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn isOpen_ball hf
  refine DifferentiableOn.mul (by fun_prop) (differentiableOn_setIntegral_cube
    (ψ := fun p : (Fin n → ℂ) × (Fin n → ℂ) => f fun i => p.2 i * p.1 i) isOpen_ball
      fun s hs t ht => ?_)
  let l : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj
  exact AnalyticAt.fun_comp (hfa _ (mul_mem_ball hs ht)) (analyticAt_pi_iff.2 fun i =>
    (((l i).comp (.snd ℂ (Fin n → ℂ) (Fin n → ℂ))).analyticAt _).mul
      (((l i).comp (.fst ℂ (Fin n → ℂ) (Fin n → ℂ))).analyticAt _))

/-- A point of the polydisc is a point of the smaller polydisc and a last coordinate in the disc. -/
theorem snoc_mem_ball {s : Fin n → ℂ} {z : ℂ} :
    (Fin.snoc s z : Fin (n + 1) → ℂ) ∈ ball (0 : Fin (n + 1) → ℂ) r ↔
      s ∈ ball (0 : Fin n → ℂ) r ∧ z ∈ ball (0 : ℂ) r := by
  simp only [mem_ball_zero_iff]
  refine ⟨fun h => ?_, fun ⟨h, h'⟩ => ?_⟩
  · have hr := (norm_nonneg _).trans_lt h
    rw [pi_norm_lt_iff hr] at h ⊢
    exact ⟨fun i => by simpa using h i.castSucc, by simpa using h (Fin.last n)⟩
  · have hr := (norm_nonneg _).trans_lt h
    rw [pi_norm_lt_iff hr] at h ⊢
    exact Fin.lastCases (by simpa using h') fun i => by simpa using h i

/-- **Fubini's theorem for potentials**: the last variable is integrated last. -/
theorem potential_snoc {f : (Fin (n + 1) → ℂ) → ℂ} (hf : ContinuousOn f (ball 0 r))
    {s : Fin n → ℂ} {z : ℂ} (hs : s ∈ ball (0 : Fin n → ℂ) r) (hz : z ∈ ball (0 : ℂ) r) :
    potential f (Fin.snoc s z) =
      z * ∫ t in (0 : ℝ)..1, potential (fun x => f (Fin.snoc x ((t : ℂ) * z))) s := by
  set e : ℝ × (Fin n → ℝ) ≃ᵐ (Fin (n + 1) → ℝ) :=
    (MeasurableEquiv.piFinSuccAbove (fun _ => ℝ) (Fin.last n)).symm
  have hem : MeasurePreserving e :=
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) (Fin.last n)).symm _
  have heπ : e ⁻¹' Icc 0 1 = Icc 0 1 ×ˢ Icc 0 1 :=
    ((Fin.insertNthOrderIso (fun _ => ℝ) (Fin.last n)).preimage_Icc _ _).trans (Icc_prod_eq _ _)
  have he : ∀ (a : ℝ) (u : Fin n → ℝ), (fun i => (e (a, u) i : ℂ) *
      (Fin.snoc s z : Fin (n + 1) → ℂ) i) = Fin.snoc (fun i => (u i : ℂ) * s i) ((a : ℂ) * z) :=
    fun a u => by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [e]
      · simp [e]
  have hint : IntegrableOn (fun p => f fun i => (e p i : ℂ) * (Fin.snoc s z : Fin (n + 1) → ℂ) i)
      (Icc (0 : ℝ) 1 ×ˢ Icc (0 : Fin n → ℝ) 1) := by
    rw [← heπ]
    refine (hem.integrableOn_comp_preimage e.measurableEmbedding (f := fun t => f fun i =>
      (t i : ℂ) * (Fin.snoc s z : Fin (n + 1) → ℂ) i)).2 ?_
    exact (hf.comp (by fun_prop) fun t ht =>
      mul_mem_ball (snoc_mem_ball.2 ⟨hs, hz⟩) ht).integrableOn_compact isCompact_Icc
  rw [potential, ← hem.setIntegral_preimage_emb e.measurableEmbedding, heπ,
    Measure.volume_eq_prod, setIntegral_prod _ hint, intervalIntegral.integral_of_le zero_le_one,
    ← integral_Icc_eq_integral_Ioc, Fin.prod_univ_castSucc]
  simp only [he, potential, Fin.snoc_castSucc, Fin.snoc_last, integral_const_mul]
  ring

/-- In one variable the integral over the segment from `0` is the primitive that vanishes at
`0`. -/
theorem forall_eq_mul_integral_iff {φ ψ : ℂ → ℂ} (hr : 0 < r)
    (hφ : DifferentiableOn ℂ φ (ball 0 r)) :
    (∀ z ∈ ball (0 : ℂ) r, ψ z = z * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * z)) ↔
      (∀ z ∈ ball (0 : ℂ) r, HasDerivAt ψ (φ z) z) ∧ ψ 0 = 0 := by
  have key : ∀ g : ℂ → ℂ, (∀ z ∈ ball (0 : ℂ) r, HasDerivAt g (φ z) z) →
      ∀ z ∈ ball (0 : ℂ) r, z * ∫ t in (0 : ℝ)..1, φ ((t : ℂ) * z) = g z - g 0 := by
    intro g hg z hz
    have hmem : ∀ t ∈ Set.uIcc (0 : ℝ) 1, (t : ℂ) * z ∈ ball (0 : ℂ) r := fun t ht => by
      rw [Set.uIcc_of_le zero_le_one] at ht
      rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht.1]
      exact (mul_le_of_le_one_left (norm_nonneg z) ht.2).trans_lt (mem_ball_zero_iff.1 hz)
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => g ((t : ℂ) * z)) (φ ((t : ℂ) * z) * z) t := fun t ht =>
      ((hg _ (hmem t ht)).comp (t : ℂ) (h := fun w => w * z)
        (by simpa using (hasDerivAt_id (t : ℂ)).mul_const z)).comp_ofReal
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (((hφ.continuousOn.comp (by fun_prop) hmem).mul continuousOn_const).intervalIntegrable)
    rw [intervalIntegral.integral_mul_const] at this
    simpa [mul_comm] using this
  refine ⟨fun h => ⟨fun z hz => ?_, by simpa using h 0 (mem_ball_self hr)⟩, fun h z hz => ?_⟩
  · obtain ⟨g, hg⟩ := hφ.isExactOn_ball
    exact ((hg z hz).sub_const (g 0)).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw => (h w hw).trans (key g hg w hw))
  · rw [key ψ h.1 z hz, h.2, sub_zero]

/-- The mixed derivative is that of the derivative in the last variable. -/
theorem iteratedFDeriv_snoc {G : (Fin (n + 1) → ℂ) → ℂ} (hG : DifferentiableOn ℂ G (ball 0 r))
    {s : Fin n → ℂ} {z : ℂ} (hs : s ∈ ball (0 : Fin n → ℂ) r) (hz : z ∈ ball (0 : ℂ) r) :
    iteratedFDeriv ℂ (n + 1) G (Fin.snoc s z) (fun i => Pi.single i 1) =
      iteratedFDeriv ℂ n (fun x => fderiv ℂ G (Fin.snoc x z) (Pi.single (Fin.last n) 1)) s
        fun i => Pi.single i 1 := by
  have hGa := StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn isOpen_ball hG
  let L : (Fin n → ℂ) →L[ℂ] (Fin (n + 1) → ℂ) :=
    ContinuousLinearMap.pi fun j => Fin.lastCases 0 (fun i => ContinuousLinearMap.proj i) j
  let c : Fin (n + 1) → ℂ := Fin.snoc 0 z
  have hL : ∀ x, L x + c = Fin.snoc x z := fun x => by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp [L, c]
    · simp [L, c]
  have hL1 : ∀ i, L (Pi.single i 1) = Pi.single i.castSucc 1 := fun i => by
    funext j
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [L, Fin.castSucc_ne_last]
    · simp [L, Pi.single_apply]
  let A : ((Fin (n + 1) → ℂ) →L[ℂ] ℂ) →L[ℂ] ℂ :=
    ContinuousLinearMap.apply ℂ ℂ (Pi.single (Fin.last n) 1)
  have hV : IsOpen {y : Fin (n + 1) → ℂ | y + c ∈ ball 0 r} := isOpen_ball.preimage (by fun_prop)
  have hx : L s + c ∈ ball 0 r := by rw [hL]; exact snoc_mem_ball.2 ⟨hs, hz⟩
  have hD : ContDiffOn ℂ n (fun y => A (fderiv ℂ G (y + c)))
      {y : Fin (n + 1) → ℂ | y + c ∈ ball 0 r} :=
    A.contDiff.comp_contDiffOn ((hGa.fderiv.contDiffOn isOpen_ball.uniqueDiffOn).comp
      (by fun_prop) fun y hy => hy)
  have h1 := L.iteratedFDerivWithin_comp_right hD hV.uniqueDiffOn
    (hV.preimage L.continuous).uniqueDiffOn hx le_rfl
  rw [iteratedFDerivWithin_of_isOpen n (hV.preimage L.continuous) hx,
    iteratedFDerivWithin_of_isOpen n hV hx,
    iteratedFDeriv_comp_add_right (f := fun y => A (fderiv ℂ G y)) n c (L s), hL] at h1
  have h2 : iteratedFDeriv ℂ n (fun y => A (fderiv ℂ G y)) (Fin.snoc s z) = _ :=
    A.iteratedFDeriv_comp_left (n := n) (i := n) ((hGa.fderiv.contDiffOn
      isOpen_ball.uniqueDiffOn).contDiffAt (isOpen_ball.mem_nhds (hL s ▸ hx))) le_rfl
  have h3 : (fun x => fderiv ℂ G (Fin.snoc x z) (Pi.single (Fin.last n) 1)) =
      (fun y => A (fderiv ℂ G (y + c))) ∘ L := funext fun x => by
    simp only [Function.comp_apply, hL, A, ContinuousLinearMap.apply_apply]
  rw [iteratedFDeriv_succ_apply_right, h3, h1, h2]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, hL1,
    ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply]
  rfl

/-- The derivative along the last variable. -/
theorem hasDerivAt_snoc {G : (Fin (n + 1) → ℂ) → ℂ} {s : Fin n → ℂ} {z : ℂ}
    (hG : DifferentiableAt ℂ G (Fin.snoc s z)) :
    HasDerivAt (fun w => G (Fin.snoc s w))
      (fderiv ℂ G (Fin.snoc s z) (Pi.single (Fin.last n) 1)) z := by
  refine HasFDerivAt.comp_hasDerivAt (f := fun w : ℂ => (Fin.snoc s w : Fin (n + 1) → ℂ)) z
    hG.hasFDerivAt (hasDerivAt_pi.2 (Fin.lastCases ?_ fun i => ?_))
  · simpa using hasDerivAt_id' z
  · simpa [Fin.castSucc_ne_last] using hasDerivAt_const z (s i)

/-- Among the holomorphic functions the potential is the one with the mixed derivative `f` that
vanishes where a coordinate is `0`. -/
theorem forall_eq_potential_iff (hr : 0 < r) : ∀ {n : ℕ} {f G : (Fin n → ℂ) → ℂ},
    DifferentiableOn ℂ f (ball 0 r) → DifferentiableOn ℂ G (ball 0 r) →
      ((∀ s ∈ ball (0 : Fin n → ℂ) r, G s = potential f s) ↔
        (∀ s ∈ ball (0 : Fin n → ℂ) r,
          iteratedFDeriv ℂ n G s (fun i => Pi.single i 1) = f s) ∧
        ∀ s ∈ ball (0 : Fin n → ℂ) r, (∃ i, s i = 0) → G s = 0)
  | 0, f, G, hf, hG => by
    have : ∀ s, potential f s = f s := fun s => by
      have e : ∀ t : Fin 0 → ℝ, (fun i => (t i : ℂ) * s i) = s := fun t => Subsingleton.elim _ _
      simp [potential, e, Measure.real, Real.volume_Icc_pi]
    simp [this]
  | n + 1, f, G, hf, hG => by
    have hGa := StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn isOpen_ball hG
    have hfa := StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn isOpen_ball hf
    let e : Fin (n + 1) → ℂ := Pi.single (Fin.last n) 1
    have hball : ∀ {p : (Fin (n + 1) → ℂ) → Prop}, (∀ y ∈ ball (0 : Fin (n + 1) → ℂ) r, p y) ↔
        ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ ball (0 : Fin n → ℂ) r, p (Fin.snoc s z) := fun {p} =>
      ⟨fun h z hz s hs => h _ (snoc_mem_ball.2 ⟨hs, hz⟩), fun h y hy => by
        rw [← Fin.snoc_init_self y] at hy ⊢
        exact h _ (snoc_mem_ball.1 hy).2 _ (snoc_mem_ball.1 hy).1⟩
    have hsnoc : ∀ z : ℂ, Differentiable ℂ fun x : Fin n → ℂ => (Fin.snoc x z : Fin (n + 1) → ℂ) :=
      fun z => differentiable_pi.2 (Fin.lastCases (by simp) fun i => by simp; fun_prop)
    have hfz : ∀ z ∈ ball (0 : ℂ) r,
        DifferentiableOn ℂ (fun x => f (Fin.snoc x z)) (ball (0 : Fin n → ℂ) r) := fun z hz =>
      hf.comp (hsnoc z).differentiableOn fun x hx => snoc_mem_ball.2 ⟨hx, hz⟩
    have hDz : ∀ z ∈ ball (0 : ℂ) r,
        DifferentiableOn ℂ (fun x => fderiv ℂ G (Fin.snoc x z) e) (ball (0 : Fin n → ℂ) r) :=
      fun z hz => (hGa.fderiv.differentiableOn.comp (hsnoc z).differentiableOn
        fun x hx => snoc_mem_ball.2 ⟨hx, hz⟩).clm_apply (differentiableOn_const e)
    have hpz : ∀ s ∈ ball (0 : Fin n → ℂ) r,
        DifferentiableOn ℂ (fun z => potential (fun x => f (Fin.snoc x z)) s) (ball 0 r) :=
      fun s hs => by
        let l : Fin n → (Fin n → ℂ) →L[ℂ] ℂ := ContinuousLinearMap.proj
        refine (differentiableOn_setIntegral_cube (ψ := fun p : ℂ × (Fin n → ℂ) =>
          f (Fin.snoc (fun i => p.2 i * s i) p.1)) isOpen_ball fun z hz t ht => ?_).const_mul
            (∏ i, s i)
        refine AnalyticAt.fun_comp (hfa _ (snoc_mem_ball.2 ⟨mul_mem_ball hs ht, hz⟩))
          (analyticAt_pi_iff.2 (Fin.lastCases ?_ fun i => ?_))
        · simpa using (ContinuousLinearMap.fst ℂ ℂ (Fin n → ℂ)).analyticAt _
        · simp only [Fin.snoc_castSucc]
          exact (((l i).comp (.snd ℂ ℂ (Fin n → ℂ))).analyticAt _).mul analyticAt_const
    have hd : ∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ ball (0 : Fin n → ℂ) r,
        HasDerivAt (fun w => G (Fin.snoc s w)) (fderiv ℂ G (Fin.snoc s z) e) z := fun z hz s hs =>
      hasDerivAt_snoc (hG.differentiableAt (isOpen_ball.mem_nhds (snoc_mem_ball.2 ⟨hs, hz⟩)))
    have key : (∀ y ∈ ball (0 : Fin (n + 1) → ℂ) r, G y = potential f y) ↔
        (∀ z ∈ ball (0 : ℂ) r, ∀ s ∈ ball (0 : Fin n → ℂ) r,
          fderiv ℂ G (Fin.snoc s z) e = potential (fun x => f (Fin.snoc x z)) s) ∧
        ∀ s ∈ ball (0 : Fin n → ℂ) r, G (Fin.snoc s 0) = 0 := by
      have h1 : ∀ s ∈ ball (0 : Fin n → ℂ) r,
          (∀ z ∈ ball (0 : ℂ) r, G (Fin.snoc s z) = potential f (Fin.snoc s z)) ↔
            (∀ z ∈ ball (0 : ℂ) r, HasDerivAt (fun w => G (Fin.snoc s w))
              (potential (fun x => f (Fin.snoc x z)) s) z) ∧ G (Fin.snoc s 0) = 0 := fun s hs => by
        rw [← forall_eq_mul_integral_iff hr (hpz s hs)]
        exact forall₂_congr fun z hz => by rw [potential_snoc hf.continuousOn hs hz]
      rw [hball]
      refine ⟨fun h => ?_, fun h z hz s hs =>
        (h1 s hs).2 ⟨fun w hw => h.1 w hw s hs ▸ hd w hw s hs, h.2 s hs⟩ z hz⟩
      have h' := fun s hs => (h1 s hs).1 fun z hz => h z hz s hs
      exact ⟨fun z hz s hs => (hd z hz s hs).unique ((h' s hs).1 z hz), fun s hs => (h' s hs).2⟩
    have ih := fun z hz => forall_eq_potential_iff hr (hfz z hz) (hDz z hz)
    rw [key]
    refine ⟨fun ⟨h1, h2⟩ => ⟨hball.2 fun z hz s hs => ?_, hball.2 fun z hz s hs ⟨j, hj⟩ => ?_⟩,
      fun ⟨h1, h2⟩ => ⟨fun z hz => (ih z hz).2 ⟨fun s hs => ?_, fun s hs ⟨i, hi⟩ => ?_⟩,
        fun s hs => h2 _ (snoc_mem_ball.2 ⟨hs, mem_ball_self hr⟩) ⟨Fin.last n, by simp⟩⟩⟩
    · rw [iteratedFDeriv_snoc hG hs hz]
      exact ((ih z hz).1 (h1 z hz)).1 s hs
    · induction j using Fin.lastCases with
      | last =>
        rw [Fin.snoc_last] at hj
        rw [hj]
        exact h2 s hs
      | cast i =>
        rw [Fin.snoc_castSucc] at hj
        have := (forall_eq_mul_integral_iff (φ := fun _ => 0) (ψ := fun w => G (Fin.snoc s w)) hr
          (differentiableOn_const 0)).2 ⟨fun w hw => ((ih w hw).1 (h1 w hw)).2 s hs ⟨i, hj⟩ ▸
            hd w hw s hs, h2 s hs⟩ z hz
        simpa using this
    · rw [← iteratedFDeriv_snoc hG hs hz]
      exact h1 _ (snoc_mem_ball.2 ⟨hs, hz⟩)
    · exact (hd z hz s hs).unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq
        (eventually_of_mem (isOpen_ball.mem_nhds hz) fun w hw =>
          h2 _ (snoc_mem_ball.2 ⟨hs, hw⟩) ⟨i.castSucc, by simpa using hi⟩))

/-- **The potential is the indefinite integral `∫ f ds₁ ⋯ ds_h`, based at the origin.**  For `f`
holomorphic on a polydisc around `0`, a function `G` agrees there with the potential of `f` exactly
when `G` is holomorphic, `∂^h G / ∂s₁ ⋯ ∂s_h = f`, and `G` vanishes where a coordinate is `0`. -/
theorem eqOn_potential_iff (hr : 0 < r) {f G : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) :
    EqOn G (potential f) (ball 0 r) ↔ DifferentiableOn ℂ G (ball 0 r) ∧
      (∀ s ∈ ball (0 : Fin n → ℂ) r, iteratedFDeriv ℂ n G s (fun i => Pi.single i 1) = f s) ∧
      ∀ s ∈ ball (0 : Fin n → ℂ) r, (∃ i, s i = 0) → G s = 0 :=
  ⟨fun h =>
    have hG := (differentiableOn_potential hf).congr h
    ⟨hG, (forall_eq_potential_iff hr hf hG).1 h⟩,
   fun h => (forall_eq_potential_iff hr hf h.1).2 h.2⟩

end TopologicalRecursion
