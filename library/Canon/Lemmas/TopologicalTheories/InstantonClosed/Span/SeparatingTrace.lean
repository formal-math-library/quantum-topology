/-
Connections with the same real parts of all transports round loops.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Span.Slice
import Canon.Lemmas.Gauge.SeifertRigid.Pairs

/-!
# Loops separate gauge classes

Two connections whose transports round all flat loops at a point are conjugate by one unit
quaternion differ by a gauge transformation.  When one of them is irreducible it suffices that
the real parts of the transports agree, as two quaternions which do not commute and their product
span, together with one, all quaternions.

## Main results

* `FarTopology.InstantonClosed.exists_gauge_of_conj_transport`: conjugate transports.
* `FarTopology.InstantonClosed.exists_gauge_of_re_transport_eq`: equal real parts.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

/-- A quaternion is given by the real parts of its products with one, two quaternions which do
not commute and their product. -/
theorem eq_of_re_mul_eq {a b q q' : ℍ[ℝ]} (hab : ¬Commute a b) (h0 : q.re = q'.re)
    (ha : (q * a).re = (q' * a).re) (hb : (q * b).re = (q' * b).re)
    (hc : (q * (a * b)).re = (q' * (a * b)).re) : q = q' := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    at ha hb hc
  set n₁ := a.imJ * b.imK - a.imK * b.imJ
  set n₂ := a.imK * b.imI - a.imI * b.imK
  set n₃ := a.imI * b.imJ - a.imJ * b.imI
  set d₁ := q.imI - q'.imI
  set d₂ := q.imJ - q'.imJ
  set d₃ := q.imK - q'.imK
  have hA : d₁ * a.imI + d₂ * a.imJ + d₃ * a.imK = 0 := by
    linear_combination -ha + a.re * h0
  have hB : d₁ * b.imI + d₂ * b.imJ + d₃ * b.imK = 0 := by
    linear_combination -hb + b.re * h0
  have hN : d₁ * n₁ + d₂ * n₂ + d₃ * n₃ = 0 := by
    linear_combination -hc + (a.re * b.re - a.imI * b.imI - a.imJ * b.imJ - a.imK * b.imK) * h0 -
      b.re * hA - a.re * hB
  have hpos : n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2 ≠ 0 := fun h => hab <| by
    have h₁ : n₁ = 0 := by nlinarith
    have h₂ : n₂ = 0 := by nlinarith
    have h₃ : n₃ = 0 := by nlinarith
    apply Quaternion.ext <;>
      simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul]
    · ring
    · linear_combination 2 * h₁
    · linear_combination 2 * h₂
    · linear_combination 2 * h₃
  apply Quaternion.ext
  · exact h0
  all_goals
    refine sub_eq_zero.1 ((mul_eq_zero.1 (?_ : (n₁ ^ 2 + n₂ ^ 2 + n₃ ^ 2) * _ = 0)).resolve_left
      hpos)
  · linear_combination n₁ * hN + (b.imJ * n₃ - b.imK * n₂) * hA -
      (a.imJ * n₃ - a.imK * n₂) * hB
  · linear_combination n₂ * hN + (b.imK * n₁ - b.imI * n₃) * hA -
      (a.imK * n₁ - a.imI * n₃) * hB
  · linear_combination n₃ * hN + (b.imI * n₂ - b.imJ * n₁) * hA -
      (a.imI * n₂ - a.imJ * n₁) * hB

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- Transports along the radial paths at a point: smooth in the end point, with the connection as
derivative. -/
theorem exists_radialTransport (x₁ : M) :
    ∃ F : Form M → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ],
      (∀ᶠ x in 𝓝 x₁, ∃ c, IsFlatPath x₁ x c ∧ ∀ A, IsConnection A →
        curveTransport e A c 1 = F A (extChartAt (𝓡 3) x₁ x)) ∧
      ∀ A, IsConnection A → ContDiff ℝ ∞ (F A) ∧ F A (extChartAt (𝓡 3) x₁ x₁) = 1 ∧
        ∀ a, fderiv ℝ (F A) (extChartAt (𝓡 3) x₁ x₁)
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₁) x₁ (e.toFun a x₁)) = -(A a x₁) := by
  obtain ⟨Φ, hΦ, O, hO, hP⟩ := exists_radialPaths x₁
  set φ := extChartAt (𝓡 3) x₁
  set c : EuclideanSpace ℝ (Fin 3) → ℝ → M := fun p τ => Φ (τ, p) with hcdef
  have hcp : ∀ p, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c p) := fun p =>
    hΦ.comp (contDiff_id.prodMk contDiff_const).contMDiff
  have hTs : ∀ A : Form M, IsConnection A → ContDiff ℝ ∞ fun z : ℝ × EuclideanSpace ℝ (Fin 3) =>
      curveTransport e A (c z.2) z.1 := fun A hA => by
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
  refine ⟨fun A p => curveTransport e A (c p) 1, Filter.mem_of_superset hO fun x hx =>
    ⟨_, (hP x hx).1, fun A _ => rfl⟩, fun A hA => ?_⟩
  set F : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun p => curveTransport e A (c p) 1
  have hF : ContDiff ℝ ∞ F := (hTs A hA).comp (f := fun p => ((1 : ℝ), p)) (by fun_prop)
  suffices key : ∀ a, F (φ x₁) = 1 ∧ fderiv ℝ F (φ x₁)
      (mfderiv (𝓡 3) (𝓡 3) φ x₁ (e.toFun a x₁)) = -(A a x₁) from
    ⟨hF, (key 0).1, fun a => (key a).2⟩
  intro a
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
  have hγspeed : alongCurve e A γ 0 = A a x₁ ∧ γ 0 = x₁ := by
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
    refine ⟨?_, h0⟩
    rw [alongCurve_eq_frameSpeed]
    simp [hspeed, h0]
  -- the radial paths to the line are reparametrised pieces of it
  have hradial : ∀ᶠ r in 𝓝 (0 : ℝ), ∀ τ,
      c (p₁ + r • w) τ = φ.symm (p₁ + flatTime τ • (r • w)) := by
    filter_upwards [hsmall] with r hr τ
    have h := (hP _ hr.1).2 τ
    rwa [φ.right_inv hr.2, add_sub_cancel_left] at h
  -- the transport on the line
  have hline : (fun r : ℝ => F (p₁ + r • w)) =ᶠ[𝓝 0] curveTransport e A γ := by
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
    simp only [F, hcr, curveTransport_comp e hγ hA hψ, flatTime_early (τ := 0) (by norm_num),
      flatTime_late (τ := 1) (by norm_num), zero_mul, one_mul, curveTransport_zero e hγ hA,
      star_one, mul_one]
  have hd := hasDerivAt_curveTransport e hγ hA 0
  rw [curveTransport_zero e hγ hA, hγspeed.1, mul_one] at hd
  have hFd : HasDerivAt (fun r : ℝ => F (p₁ + r • w)) (fderiv ℝ F p₁ w) 0 := by
    have hl : HasDerivAt (fun r : ℝ => p₁ + r • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add p₁
    exact (hF.differentiable (by simp) p₁).hasFDerivAt.comp_hasDerivAt_of_eq 0 hl (by simp)
  refine ⟨?_, hFd.unique (hd.congr_of_eventuallyEq hline)⟩
  simpa [curveTransport_zero e hγ hA] using hline.self_of_nhds

/-- **Conjugate transports give gauge equivalent connections.** -/
theorem exists_gauge_of_conj_transport [PreconnectedSpace M] {A B : Form M} (hA : IsConnection A)
    (hB : IsConnection B) (x₀ : M) {k : ℍ[ℝ]} (hk : ‖k‖ = 1)
    (h : ∀ c, IsFlatPath x₀ x₀ c →
      curveTransport e B c 1 = star k * curveTransport e A c 1 * k) :
    ∃ g ∈ gaugeGroup M, gaugeTransform e g A = B := by
  set W : (ℝ → M) → ℍ[ℝ] := fun c =>
    curveTransport e A c 1 * k * star (curveTransport e B c 1) with hW
  have hwd : ∀ {x : M} {c c' : ℝ → M}, IsFlatPath x₀ x c → IsFlatPath x₀ x c' →
      W c = W c' := fun {x c c'} hc hc' => by
    obtain ⟨w, hw, hwT⟩ := IsFlatPath.exists_trans e hc hc'.symm
    have h₁ := h w hw
    rw [(hwT A A hA hA).1, (hwT B B hB hB).1, (IsFlatPath.symm_transport e hc' hA hA).1,
      (IsFlatPath.symm_transport e hc' hB hB).1] at h₁
    obtain ⟨-, hA'⟩ := star_mul_curveTransport e hc'.1 hA 1
    obtain ⟨-, hB₁⟩ := star_mul_curveTransport e hc.1 hB 1
    have hkk : k * star k = 1 := by
      rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hk, one_mul,
        Quaternion.coe_one]
    simp only [hW]
    set a := curveTransport e A c 1
    set a' := curveTransport e A c' 1
    set b := curveTransport e B c 1
    set b' := curveTransport e B c' 1
    calc a * k * star b
        = a' * (k * star k) * (star a' * a) * k * star b := by
          rw [hkk, mul_one, ← mul_assoc, hA', one_mul]
      _ = a' * k * (star k * (star a' * a) * k) * star b := by noncomm_ring
      _ = a' * k * star b' * (b * star b) := by rw [← h₁]; noncomm_ring
      _ = a' * k * star b' := by rw [hB₁, mul_one]
  choose path hpath using exists_isFlatPath e x₀
  set g : M → ℍ[ℝ] := fun x => W (path x)
  -- the values on the radial paths at a point
  have hloc : ∀ x₁, ∃ F : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ], ContDiff ℝ ∞ F ∧
      (∀ᶠ x in 𝓝 x₁, g x = F (extChartAt (𝓡 3) x₁ x)) ∧
      ∀ a, fderiv ℝ F (extChartAt (𝓡 3) x₁ x₁)
          (mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₁) x₁ (e.toFun a x₁)) =
        -(A a x₁) * g x₁ + g x₁ * B a x₁ := by
    intro x₁
    obtain ⟨G, hev, hG⟩ := exists_radialTransport e x₁
    obtain ⟨hGA, hA1, hdA⟩ := hG A hA
    obtain ⟨hGB, hB1, hdB⟩ := hG B hB
    set η := g x₁
    obtain ⟨S, hS⟩ : ∃ S : ℍ[ℝ] →L[ℝ] ℍ[ℝ], ∀ q, S q = star q :=
      ⟨LinearMap.toContinuousLinearMap
        { toFun := star, map_add' := star_add, map_smul' := fun c q => by simp }, fun _ => rfl⟩
    set F : EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun p => G A p * η * star (G B p)
    have hF : ContDiff ℝ ∞ F :=
      (hGA.mul contDiff_const).mul (LinearTransport.contDiff_quaternion_star.comp hGB)
    refine ⟨F, hF, ?_, fun a => ?_⟩
    · filter_upwards [hev] with x hx
      obtain ⟨c, hc, hcT⟩ := hx
      obtain ⟨w, hw, hwT⟩ := IsFlatPath.exists_trans e (hpath x₁) hc
      show W (path x) = _
      rw [hwd (hpath x) hw]
      simp only [hW, F, η, g, (hwT A A hA hA).1, (hwT B B hB hB).1, hcT A hA, hcT B hB,
        StarMul.star_mul, mul_assoc]
    · set p₁ := extChartAt (𝓡 3) x₁ x₁
      have h₁ := (hGA.differentiable (by simp) p₁).hasFDerivAt
      have h₂ := S.hasFDerivAt.comp p₁ (hGB.differentiable (by simp) p₁).hasFDerivAt
      have hd := ((h₁.mul_const' η).mul' h₂).fderiv
      have key : ∀ v, fderiv ℝ F p₁ v =
          η * star (fderiv ℝ (G B) p₁ v) + fderiv ℝ (G A) p₁ v * η := fun v => by
        rw [show F = (fun p => G A p * η) * (S ∘ G B) from funext fun p => by simp [F, hS], hd]
        simp [hS, hA1, hB1]
      refine (key _).trans ?_
      rw [hdA, hdB, star_neg, Quaternion.star_eq_neg.2 ((hB a).2 x₁)]
      abel_nf
  refine ⟨g, ⟨fun x₁ => ?_, fun x => ?_⟩, funext fun a => funext fun x₁ => ?_⟩
  · obtain ⟨F, hF, hFe, -⟩ := hloc x₁
    exact (hF.contMDiff.contMDiffAt.comp x₁ (contMDiffAt_extChartAt (n := ∞))).congr_of_eventuallyEq
      hFe
  · simp [g, hW, hk, norm_curveTransport e (hpath x).1 hA, norm_curveTransport e (hpath x).1 hB]
  · obtain ⟨F, hF, hFe, hFd⟩ := hloc x₁
    have hchart : MDifferentiableAt (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₁) x₁ :=
      (contMDiffAt_extChartAt (n := ∞)).mdifferentiableAt (by simp)
    have hd : e.deriv a g x₁ = -(A a x₁) * g x₁ + g x₁ * B a x₁ := by
      rw [← hFd a]
      show mfderiv (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) g x₁ (e.toFun a x₁) = _
      rw [Filter.EventuallyEq.mfderiv_eq (f := F ∘ extChartAt (𝓡 3) x₁) hFe,
        mfderiv_comp x₁ (hF.differentiable (by simp) _).mdifferentiableAt hchart, mfderiv_eq_fderiv]
      rfl
    have hne : g x₁ ≠ 0 := by
      rw [← norm_ne_zero_iff]
      simp [g, hW, hk, norm_curveTransport e (hpath x₁).1 hA, norm_curveTransport e (hpath x₁).1 hB]
    simp only [gaugeTransform, hd]
    rw [mul_assoc, ← mul_add, neg_mul, ← add_assoc, add_neg_cancel, zero_add, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]

/-- **The real parts of the transports round loops separate gauge classes** at an irreducible
connection. -/
theorem exists_gauge_of_re_transport_eq [PreconnectedSpace M] {A B : Form M}
    (hA : IsConnection A) (hirr : IsIrreducible e A) (hB : IsConnection B) (x₀ : M)
    (h : ∀ c, IsFlatPath x₀ x₀ c → (curveTransport e B c 1).re = (curveTransport e A c 1).re) :
    ∃ g ∈ gaugeGroup M, gaugeTransform e g A = B := by
  have hn : ∀ {C : Form M} {c : ℝ → M}, IsConnection C → IsFlatPath x₀ x₀ c →
      Quaternion.normSq (curveTransport e C c 1) = 1 := fun hC hc => by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_curveTransport e hc.1 hC, one_mul]
  have hre : ∀ {c c' : ℝ → M}, IsFlatPath x₀ x₀ c → IsFlatPath x₀ x₀ c' →
      (curveTransport e B c' 1 * curveTransport e B c 1).re =
        (curveTransport e A c' 1 * curveTransport e A c 1).re := fun hc hc' => by
    obtain ⟨w, hw, hwT⟩ := IsFlatPath.exists_trans e hc hc'
    rw [← (hwT A A hA hA).1, ← (hwT B B hB hB).1]
    exact h w hw
  obtain ⟨c, c', hc, hc', hne⟩ := exists_not_commute e hA hirr x₀
  obtain ⟨k, hk, hkX, hkY⟩ := Quaternion.exists_conj_pair (hn hA hc) (hn hA hc') (hn hB hc)
    (hn hB hc') (fun hcom => hne hcom.eq) (h c hc) (h c' hc') (hre hc' hc)
  have hk1 : ‖k‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg k) zero_le_one, one_pow, sq, ← Quaternion.normSq_eq_norm_mul_self,
      hk]
  have hkk : star k * k = 1 := by rw [Quaternion.star_mul_self, hk, Quaternion.coe_one]
  have hkk' : k * star k = 1 := by rw [Quaternion.self_mul_star, hk, Quaternion.coe_one]
  have hrek : ∀ z : ℍ[ℝ], (k * z * star k).re = z.re := fun z => by
    rw [Quaternion.normSq_def'] at hk
    simp [Quaternion.re_mul]
    linear_combination z.re * hk
  refine exists_gauge_of_conj_transport e hA hB x₀ (k := star k) (by rw [norm_star, hk1])
    fun c'' hc'' => ?_
  rw [star_star]
  refine eq_of_re_mul_eq (a := curveTransport e B c 1) (b := curveTransport e B c' 1) ?_
    (by rw [hrek, h c'' hc'']) ?_ ?_ ?_
  · intro hcom
    refine hne ?_
    have h1 := congrArg (fun z => star k * z * k) hcom.eq
    rw [← hkX, ← hkY] at h1
    simpa [mul_assoc, ← mul_assoc (star k) k, hkk] using h1
  · rw [hre hc hc'', ← hkX, show ∀ p q : ℍ[ℝ], k * p * star k * (k * q * star k) =
      k * (p * q) * star k from fun p q => by
        simp [mul_assoc, ← mul_assoc (star k) k, hkk], hrek]
  · rw [hre hc' hc'', ← hkY, show ∀ p q : ℍ[ℝ], k * p * star k * (k * q * star k) =
      k * (p * q) * star k from fun p q => by
        simp [mul_assoc, ← mul_assoc (star k) k, hkk], hrek]
  · obtain ⟨w, hw, hwT⟩ := IsFlatPath.exists_trans e hc' hc
    rw [← (hwT B B hB hB).1, hre hw hc'', (hwT A A hA hA).1, (hwT B B hB hB).1, ← hkX, ← hkY]
    simp only [mul_assoc, ← mul_assoc (star k) k, hkk, one_mul]
    rw [← hrek]
    simp only [mul_assoc]

end FarTopology.InstantonClosed
