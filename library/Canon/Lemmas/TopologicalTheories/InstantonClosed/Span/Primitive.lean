/-
Primitives of 1-forms from their periods along based loops.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.CurveTransport

/-!
# Primitives from periods

If along every flat loop at `x₀` the variation `I` of the transport `T` of `A` along `b` is
`ξ₀ - T* ξ₀ T`, then `-b` is `d_A ξ` for a smooth imaginary function `ξ` with the value `ξ₀` at
`x₀`: its value at the end of a path is `T (ξ₀ - I) T*`.

## Main results

* `FarTopology.InstantonClosed.exists_isFlatPath`: flat paths join the points of a connected
  manifold.
* `FarTopology.InstantonClosed.exists_covDeriv_eq_neg`: the primitive.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- A smooth family of flat paths from `x₁` to the points near it. -/
theorem exists_radialPaths (x₁ : M) :
    ∃ Φ : ℝ × EuclideanSpace ℝ (Fin 3) → M,
      ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Φ ∧
        ∃ O ∈ 𝓝 x₁, ∀ x ∈ O, (IsFlatPath x₁ x fun τ => Φ (τ, extChartAt (𝓡 3) x₁ x)) ∧
          ∀ τ, Φ (τ, extChartAt (𝓡 3) x₁ x) = (extChartAt (𝓡 3) x₁).symm (extChartAt (𝓡 3) x₁ x₁ +
            flatTime τ • (extChartAt (𝓡 3) x₁ x - extChartAt (𝓡 3) x₁ x₁)) := by
  set φ := extChartAt (𝓡 3) x₁
  set p₁ := φ x₁
  obtain ⟨R, hR, hball⟩ := Metric.mem_nhds_iff.1
    ((isOpen_extChartAt_target x₁).mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₁))
  let bump : ContDiffBump (0 : EuclideanSpace ℝ (Fin 3)) :=
    ⟨R / 4, R / 2, by linarith, by linarith⟩
  set χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) := fun u => bump u • u with hχ
  have hχb : ∀ u, ‖χ u‖ ≤ R / 2 := fun u => by
    by_cases hu : ‖u‖ ≤ R / 2
    · simpa [hχ, norm_smul, abs_of_nonneg bump.nonneg] using
        (mul_le_mul bump.le_one hu (norm_nonneg _) zero_le_one)
    · simp [hχ, bump.zero_of_le_dist (x := u) (by simpa using (not_le.1 hu).le),
        (half_pos hR).le]
  set S : ℝ × EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun p => p₁ + flatTime p.1 • χ (p.2 - p₁)
  have hS : ContDiff ℝ ∞ S := contDiff_const.add ((contDiff_flatTime.comp contDiff_fst).smul
    ((bump.contDiff.smul contDiff_id).comp (contDiff_snd.sub contDiff_const)))
  have hST : ∀ p, S p ∈ φ.target := fun p => hball (by
    have h01 : |flatTime p.1| ≤ 1 := abs_le.2
      ⟨le_trans (by norm_num) (Real.smoothTransition.nonneg _), Real.smoothTransition.le_one _⟩
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have := mul_le_mul h01 (hχb (p.2 - p₁)) (norm_nonneg _) zero_le_one
    linarith)
  set Φ : ℝ × EuclideanSpace ℝ (Fin 3) → M := fun p => φ.symm (S p)
  have hΦ : ContMDiff 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 3)) (𝓡 3) ∞ Φ := fun p =>
    ((contMDiffOn_extChartAt_symm x₁).contMDiffAt
      ((isOpen_extChartAt_target x₁).mem_nhds (hST p))).comp p hS.contMDiff.contMDiffAt
  refine ⟨Φ, hΦ, φ.source ∩ φ ⁻¹' Metric.closedBall p₁ (R / 4), Filter.inter_mem
    ((isOpen_extChartAt_source x₁).mem_nhds (mem_extChartAt_source x₁))
    ((continuousAt_extChartAt x₁).preimage_mem_nhds (Metric.closedBall_mem_nhds _ (by linarith))),
    fun x hx => ⟨⟨hΦ.comp (contDiff_id.prodMk contDiff_const).contMDiff, fun τ hτ => ?_,
      fun τ hτ => ?_⟩, fun τ => ?_⟩⟩
  · simp only [Φ, S, flatTime_early hτ, zero_smul, add_zero]
    exact φ.left_inv (mem_extChartAt_source x₁)
  · have hb1 : bump (φ x - p₁) = 1 := bump.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact mem_closedBall_iff_norm.1 hx.2)
    simp only [Φ, S, flatTime_late hτ, one_smul, hχ, hb1, add_sub_cancel]
    exact φ.left_inv hx.1
  · have hb1 : bump (φ x - p₁) = 1 := bump.one_of_mem_closedBall (by
      rw [mem_closedBall_zero_iff]
      exact mem_closedBall_iff_norm.1 hx.2)
    simp only [Φ, S, hχ, hb1, one_smul]

/-- **Flat paths join the points of a connected manifold.** -/
theorem exists_isFlatPath (e : OrientedFrame o) [PreconnectedSpace M] (x₀ x : M) :
    ∃ c, IsFlatPath x₀ x c := by
  set S : Set M := {y | ∃ c, IsFlatPath x₀ y c}
  have key : ∀ z, ∃ O ∈ 𝓝 z, ∀ w ∈ O, (z ∈ S ↔ w ∈ S) := fun z => by
    obtain ⟨Φ, -, O, hO, hpath⟩ := exists_radialPaths z
    refine ⟨O, hO, fun w hw => ⟨?_, ?_⟩⟩
    · rintro ⟨c, hc⟩
      obtain ⟨c', hc', -⟩ := IsFlatPath.exists_trans e hc (hpath w hw).1
      exact ⟨c', hc'⟩
    · rintro ⟨c, hc⟩
      obtain ⟨c', hc', -⟩ := IsFlatPath.exists_trans e hc (hpath w hw).1.symm
      exact ⟨c', hc'⟩
  have hopen : IsOpen S := isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨O, hO, h⟩ := key z
    exact Filter.mem_of_superset hO fun w hw => (h w hw).1 hz
  have hclosed : IsOpen Sᶜ := isOpen_iff_mem_nhds.2 fun z hz => by
    obtain ⟨O, hO, h⟩ := key z
    exact Filter.mem_of_superset hO fun w hw hwS => hz ((h w hw).2 hwS)
  have hne : S.Nonempty := ⟨x₀, fun _ => x₀, isFlatPath_const x₀⟩
  exact (IsClopen.eq_univ ⟨isOpen_compl_iff.1 hclosed, hopen⟩ hne ▸ mem_univ x :)

variable {A b : Form M}

/-- **A 1-form with the periods of a constant is covariantly exact.** -/
theorem exists_covDeriv_eq_neg [PreconnectedSpace M] (hA : IsConnection A) (hb : IsConnection b)
    (x₀ : M) {ξ₀ : ℍ[ℝ]} (hξ₀ : ξ₀.re = 0)
    (hloop : ∀ c, IsFlatPath x₀ x₀ c → curveVariation e A b c 1 =
      ξ₀ - star (curveTransport e A c 1) * ξ₀ * curveTransport e A c 1) :
    ∃ ξ : M → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ ξ ∧ (∀ x, (ξ x).re = 0) ∧ ξ x₀ = ξ₀ ∧
      covDeriv e A ξ = -b := by
  set V : (ℝ → M) → ℍ[ℝ] → ℍ[ℝ] := fun c η =>
    curveTransport e A c 1 * (η - curveVariation e A b c 1) * star (curveTransport e A c 1) with hV
  have hwd : ∀ {x : M} {c c' : ℝ → M}, IsFlatPath x₀ x c → IsFlatPath x₀ x c' →
      V c ξ₀ = V c' ξ₀ := fun {x c c'} hc hc' => by
    obtain ⟨w, hw, hwTI⟩ := IsFlatPath.exists_trans e hc hc'.symm
    obtain ⟨hT, hI⟩ := hwTI A b hA hb
    obtain ⟨hT', hI'⟩ := IsFlatPath.symm_transport e hc' hA hb
    have h := hloop w hw
    rw [hT, hI, hT', hI'] at h
    obtain ⟨h1, h2⟩ := star_mul_curveTransport e hc.1 hA 1
    obtain ⟨-, h4⟩ := star_mul_curveTransport e hc'.1 hA 1
    set T := curveTransport e A c 1
    set T' := curveTransport e A c' 1
    set I := curveVariation e A b c 1
    set I' := curveVariation e A b c' 1
    have h5 : ξ₀ - I = star T * (T' * (ξ₀ - I') * star T') * T := by
      rw [StarMul.star_mul, star_star] at h
      simp only [mul_sub, sub_mul, mul_neg, neg_mul, ← mul_assoc] at h ⊢
      linear_combination (norm := abel) -h
    show T * (ξ₀ - I) * star T = T' * (ξ₀ - I') * star T'
    rw [h5, ← mul_assoc T, ← mul_assoc T (star T), h2, one_mul, mul_assoc, h2, mul_one]
  choose path hpath using exists_isFlatPath e x₀
  -- the values on the radial paths at a point
  have hloc : ∀ x₁, ∃ F : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ], ContDiff ℝ ∞ F ∧
      (∀ᶠ x in 𝓝 x₁, V (path x) ξ₀ = F (extChartAt (𝓡 3) x₁ x)) ∧
      ∀ a, fderiv ℝ F (extChartAt (𝓡 3) x₁ x₁)
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₁) x₁ (e.toFun a x₁)) =
        -(b a x₁) - ⁅A a x₁, V (path x₁) ξ₀⁆ := by
    intro x₁
    obtain ⟨Φ, hΦ, O, hO, hP⟩ := exists_radialPaths x₁
    set φ := extChartAt (𝓡 3) x₁
    set η := V (path x₁) ξ₀
    set c : EuclideanSpace ℝ (Fin 3) → ℝ → M := fun p τ => Φ (τ, p) with hcdef
    have hcp : ∀ p, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c p) := fun p =>
      hΦ.comp (contDiff_id.prodMk contDiff_const).contMDiff
    have hTs : ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
        curveTransport e A (c z.2) z.1 := by
      have hF := contDiff_alongCurve_family e hΦ hA
      have hre : ∀ z : ℝ × EuclideanSpace ℝ (Fin 3), (alongCurve e A (c z.2) z.1).re = 0 :=
        fun z => re_alongCurve e hA _ _
      refine (show (fun z : ℝ × EuclideanSpace ℝ (Fin 3) => curveTransport e A (c z.2) z.1) =
        LinearTransport.transport 0 fun z => alongCurve e A (c z.2) z.1 from funext fun z => ?_) ▸
        LinearTransport.contDiff_transport 0 hF
      have h := eq_curveTransport_mul e (hcp z.2) hA convex_univ (mem_univ 0)
        (u := fun r => LinearTransport.transport 0
          (fun z => alongCurve e A (c z.2) z.1) (r, z.2))
        (fun r _ => (LinearTransport.hasDerivAt_transport 0 hF r z.2).hasDerivWithinAt)
        (mem_univ z.1)
      rw [show LinearTransport.transport 0 (fun z => alongCurve e A (c z.2) z.1) (0, z.2) = 1 from
        LinearTransport.transport_zero 0 hF hre z.2, mul_one] at h
      exact h.symm
    have hIs : ContDiff ℝ ∞ fun p => curveVariation e A b (c p) 1 := by
      refine contDiff_intervalIntegral_of_contDiff (ψ := fun p σ =>
        star (curveTransport e A (c p) σ) * alongCurve e b (c p) σ *
          curveTransport e A (c p) σ) ?_
      have h1 := hTs.comp (f := fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (q.2, q.1)) (by fun_prop)
      exact ((LinearTransport.contDiff_quaternion_star.comp h1).mul
        ((contDiff_alongCurve_family e hΦ hb).comp
          (f := fun q : EuclideanSpace ℝ (Fin 3) × ℝ => (q.2, q.1)) (by fun_prop))).mul h1
    have hT1 : ContDiff ℝ ∞ fun p => curveTransport e A (c p) 1 :=
      hTs.comp (f := fun p => ((1 : ℝ), p)) (by fun_prop)
    set F : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun p => V (c p) η
    have hF : ContDiff ℝ ∞ F := (hT1.mul (contDiff_const.sub hIs)).mul
      (LinearTransport.contDiff_quaternion_star.comp hT1)
    have hev : ∀ x ∈ O, V (path x) ξ₀ = F (φ x) := fun x hx => by
      obtain ⟨w, hw, hwTI⟩ := IsFlatPath.exists_trans e (hpath x₁) (hP x hx).1
      obtain ⟨hT, hI⟩ := hwTI A b hA hb
      obtain ⟨-, h2⟩ := star_mul_curveTransport e (hpath x₁).1 hA 1
      have alg : ∀ T₂ T₁ s s₂ I₁ I₂ : ℍ[ℝ], T₁ * s = 1 →
          T₂ * T₁ * (ξ₀ - (I₁ + s * I₂ * T₁)) * (s * s₂) =
            T₂ * (T₁ * (ξ₀ - I₁) * s - I₂) * s₂ := fun T₂ T₁ s s₂ I₁ I₂ h => by
        calc T₂ * T₁ * (ξ₀ - (I₁ + s * I₂ * T₁)) * (s * s₂)
            = T₂ * (T₁ * (ξ₀ - I₁) * s - (T₁ * s) * I₂ * (T₁ * s)) * s₂ := by noncomm_ring
          _ = _ := by rw [h, one_mul, mul_one]
      rw [hwd (hpath x) hw]
      simp only [hV, hT, hI, StarMul.star_mul, F, η]
      exact alg _ _ _ _ _ _ h2
    refine ⟨F, hF, Filter.mem_of_superset hO hev, fun a => ?_⟩
    set p₁ := φ x₁
    set w : EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡 3) (𝓡 3) φ x₁ (e.toFun a x₁)
    set γ : ℝ → M := fun r => Φ (1, p₁ + r • w)
    have hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ := hΦ.comp
      (contDiff_const.prodMk (contDiff_const.add (contDiff_id.smul contDiff_const))).contMDiff
    have hsmall : ∀ᶠ r in 𝓝 (0 : ℝ), φ.symm (p₁ + r • w) ∈ O ∧ p₁ + r • w ∈ φ.target := by
      have hl : Filter.Tendsto (fun r : ℝ => p₁ + r • w) (𝓝 0) (𝓝 p₁) := by
        have hcont : Continuous fun r : ℝ => p₁ + r • w :=
          continuous_const.add (continuous_id.smul continuous_const)
        simpa using hcont.tendsto (0 : ℝ)
      have h2 : Filter.Tendsto (fun r : ℝ => φ.symm (p₁ + r • w)) (𝓝 0) (𝓝 x₁) := by
        have h := (continuousAt_extChartAt_symm (I := 𝓡 3) x₁).tendsto.comp hl
        rwa [φ.left_inv (mem_extChartAt_source x₁)] at h
      exact (h2.eventually hO).and (hl.eventually
        ((isOpen_extChartAt_target x₁).mem_nhds (mem_extChartAt_target (I := 𝓡 3) x₁)))
    have hγe : γ =ᶠ[𝓝 0] fun r => φ.symm (p₁ + r • w) := by
      filter_upwards [hsmall] with r hr
      show Φ (1, p₁ + r • w) = _
      conv_lhs => rw [← φ.right_inv hr.2]
      exact (hP _ hr.1).1.2.2 1 (by norm_num)
    have hγspeed : alongCurve e A γ 0 = A a x₁ ∧ alongCurve e b γ 0 = b a x₁ ∧ γ 0 = x₁ := by
      have h0 : γ 0 = x₁ := by
        rw [hγe.self_of_nhds]
        simp [p₁, φ]
      have hd : mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) = e.toFun a x₁ := by
        have hline : HasDerivAt (fun r : ℝ => p₁ + r • w) w 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p₁
        have hs : MDifferentiableAt (𝓡 3) (𝓡 3) φ.symm (p₁ + (0 : ℝ) • w) := by
          rw [zero_smul, add_zero]
          exact ((contMDiffOn_extChartAt_symm (n := ∞) x₁).contMDiffAt
            ((isOpen_extChartAt_target x₁).mem_nhds
              (mem_extChartAt_target (I := 𝓡 3) x₁))).mdifferentiableAt (by simp)
        have h1 := mfderiv_comp (0 : ℝ) (g := φ.symm) (f := fun r : ℝ => p₁ + r • w) hs
          hline.differentiableAt.mdifferentiableAt
        rw [hγe.mfderiv_eq, show (fun r => φ.symm (p₁ + r • w)) = φ.symm ∘ fun r => p₁ + r • w
          from rfl, h1, mfderiv_eq_fderiv, hline.hasFDerivAt.fderiv, zero_smul, add_zero]
        refine (congrArg (mfderiv (𝓡 3) (𝓡 3) φ.symm p₁) (one_smul ℝ w)).trans ?_
        have hcomp := mfderivWithin_extChartAt_symm_comp_mfderiv_extChartAt' (I := 𝓡 3)
          (x := x₁) (y := x₁) (mem_extChartAt_source x₁)
        rw [(𝓡 3).range_eq_univ, mfderivWithin_univ] at hcomp
        exact congrArg (fun L : TangentSpace (𝓡 3) x₁ →L[ℝ] TangentSpace (𝓡 3) x₁ =>
          L (e.toFun a x₁)) hcomp
      have hspeed : ∀ k, frameSpeed e γ 0 1 k = if k = a then 1 else 0 := fun k => by
        have hcongr : ∀ {p q : M} (_ : p = q) (v : EuclideanSpace ℝ (Fin 3)),
            e.isFrame.coeff k p v = e.isFrame.coeff k q v := by
          intro p q h v
          subst h
          rfl
        refine ((hcongr h0 _).trans (congrArg (e.isFrame.coeff k x₁) hd)).trans ?_
        have h := coeff_sum_frame e x₁ (fun i => if i = a then 1 else 0) k
        simpa using h
      refine ⟨?_, ?_, h0⟩ <;> rw [alongCurve_eq_frameSpeed] <;> simp [hspeed, h0]
    -- the radial paths to the line are reparametrised pieces of it
    have hradial : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ τ,
        c (p₁ + r • w) τ = φ.symm (p₁ + flatTime τ • (r • w)) := by
      filter_upwards [hsmall] with r hr τ
      have h := (hP _ hr.1).2 τ
      rwa [φ.right_inv hr.2, add_sub_cancel_left] at h
    -- the value on the line
    have hline : (fun r : ℝ => F (p₁ + r • w)) =ᶠ[𝓝 0] fun r =>
        curveTransport e A γ r * (η - curveVariation e A b γ r) *
          star (curveTransport e A γ r) := by
      have hball : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ θ ∈ Icc (0 : ℝ) 1,
          γ (θ * r) = φ.symm (p₁ + (θ * r) • w) := by
        obtain ⟨ε, hε, hεs⟩ := Metric.mem_nhds_iff.1 hγe
        filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hε] with r hr θ hθ
        refine hεs ?_
        rw [Metric.mem_ball, dist_zero_right, norm_mul] at *
        exact (mul_le_of_le_one_left (norm_nonneg r)
          (by rw [Real.norm_eq_abs, abs_of_nonneg hθ.1]; exact hθ.2)).trans_lt hr
      filter_upwards [hball, hradial] with r hr hrad
      have hψ : ContDiff ℝ ∞ fun τ => flatTime τ * r := contDiff_flatTime.mul contDiff_const
      have hcr : c (p₁ + r • w) = γ ∘ fun τ => flatTime τ * r := funext fun τ => by
        rw [Function.comp_apply, hr (flatTime τ) ⟨Real.smoothTransition.nonneg _,
          Real.smoothTransition.le_one _⟩, mul_smul]
        exact hrad τ
      simp only [F, hV, hcr, curveTransport_comp e hγ hA hψ, curveVariation_comp e hγ hA hb hψ,
        flatTime_early (τ := 0) (by norm_num), flatTime_late (τ := 1) (by norm_num), zero_mul,
        one_mul, curveTransport_zero e hγ hA, curveVariation_zero, sub_zero, star_one, mul_one]
    have hT := hasDerivAt_curveTransport e hγ hA 0
    have hI := hasDerivAt_curveVariation e hγ hA hb 0
    simp only [curveTransport_zero e hγ hA, hγspeed.1, hγspeed.2.1, mul_one, star_one,
      one_mul] at hT hI
    obtain ⟨S, hS⟩ : ∃ S : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, S q = star q :=
      ⟨LinearMap.toContinuousLinearMap
        { toFun := star, map_add' := star_add, map_smul' := fun c q => by simp }, fun _ => rfl⟩
    have hd := (hT.fun_mul (hI.const_sub η)).fun_mul (S.hasFDerivAt.comp_hasDerivAt 0 hT)
    simp only [Function.comp_def, hS, curveTransport_zero e hγ hA, curveVariation_zero, sub_zero,
      star_one, mul_one, one_mul, star_neg] at hd
    have hFd : HasDerivAt (fun r : ℝ => F (p₁ + r • w)) (fderiv ℝ F p₁ w) 0 := by
      have hl : HasDerivAt (fun r : ℝ => p₁ + r • w) w 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p₁
      exact (hF.differentiable (by simp) p₁).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
    rw [hFd.unique (hd.congr_of_eventuallyEq hline), Quaternion.star_eq_neg.2 ((hA a).2 x₁),
      neg_neg, Ring.lie_def, neg_mul]
    abel
  refine ⟨fun x => V (path x) ξ₀, ?_, fun x => ?_, ?_, ?_⟩
  rotate_left
  · -- imaginary values
    have hI : (curveVariation e A b (path x) 1).re = 0 := by
      have hcl := (continuous_variationIntegrand e (hpath x).1 hA hb).intervalIntegrable
        (μ := MeasureTheory.volume) 0 1
      let re : ℍ[ℝ] →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
        { toFun := fun q => q.re, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      show re (curveVariation e A b (path x) 1) = 0
      rw [curveVariation, ← re.intervalIntegral_comp_comm hcl]
      refine (intervalIntegral.integral_congr (g := fun _ => (0 : ℝ)) fun σ _ => ?_).trans
        intervalIntegral.integral_zero
      show (_ * alongCurve e b (path x) σ * _ : ℍ[ℝ]).re = 0
      simp [Quaternion.re_mul, re_alongCurve e hb]
      ring
    simp [hV, Quaternion.re_mul, hξ₀, hI]
    ring
  · -- the value at the base point
    refine (hwd (hpath x₀) (isFlatPath_const x₀)).trans ?_
    have hz : ∀ C : Form M, ∀ τ : ℝ, alongCurve e C (fun _ => x₀) τ = 0 := fun C τ => by
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [mfderiv_const]
      exact (congrArg (· • C a x₀) (map_zero (e.isFrame.coeff a x₀))).trans
        (zero_smul ℝ (C a x₀))
    have hT : ∀ τ : ℝ, curveTransport e A (fun _ => x₀) τ = 1 := fun τ => by
      have h := eq_curveTransport_mul e (c := fun _ : ℝ => x₀) contMDiff_const hA convex_univ
        (mem_univ 0) (u := fun _ => 1) (fun r _ => by
          simpa [hz] using (hasDerivWithinAt_const r univ (1 : ℍ[ℝ]))) (mem_univ τ)
      simpa using h.symm
    simp [hV, hT, curveVariation, hz]
  · -- the equation
    funext a x₁
    obtain ⟨F, hF, hFe, hFd⟩ := hloc x₁
    have hchart : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₁) x₁ :=
      (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
    have hd : e.deriv a (fun x => V (path x) ξ₀) x₁ = -(b a x₁) - ⁅A a x₁, V (path x₁) ξ₀⁆ := by
      rw [← hFd a]
      show mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x => V (path x) ξ₀) x₁ (e.toFun a x₁) = _
      rw [Filter.EventuallyEq.mfderiv_eq (f := F ∘ extChartAt (𝓡 3) x₁) hFe,
        mfderiv_comp x₁ (hF.differentiable (by simp) _).mdifferentiableAt hchart, mfderiv_eq_fderiv]
      rfl
    simp only [covDeriv, Pi.neg_apply, hd]
    abel
  · -- smoothness
    intro x₁
    obtain ⟨F, hF, hFe, -⟩ := hloc x₁
    exact (hF.contMDiff.contMDiffAt.comp x₁ (contMDiffAt_extChartAt (n := ∞))).congr_of_eventuallyEq
      hFe

end FarTopology.InstantonClosed
