/-
The normalised bidifferential of a curve exists and is unique.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Bidifferential.SymmetricKernel
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Connection.Forms
import Canon.Lemmas.FurtherTheory.RiemannRelations.PolarKernel

/-!
# Existence of the normalised bidifferential

The forms with a double pole whose periods are those of conjugates of holomorphic forms are a
symmetric kernel.  The conjugation of the holomorphic forms along a Lagrangian subgroup is symmetric
for the Hermitian product, so it corrects the periods and keeps the kernel symmetric.

## Main results

* `FarTopology.ConformalBlocks.exists_isNormalisedBidifferential`: existence.
* `FarTopology.ConformalBlocks.IsNormalisedBidifferential.eq_of_ne`: uniqueness off the diagonal.
-/

open Set Filter Metric AlgebraicTopology BordismB StableMappingClass.Moduli
open scoped Manifold ContDiff Topology ComplexConjugate

noncomputable section

namespace FarTopology.ConformalBlocks

section Reflection

open scoped InnerProductSpace

/-- An antilinear isometric involution is symmetric. -/
theorem inner_apply_comm_of_antilinear {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {N : V →ₗ[ℝ] V} (hN : ∀ a, ‖N a‖ = ‖a‖) (hI : ∀ a, N (Complex.I • a) = -(Complex.I • N a))
    (hNN : ∀ a, N (N a) = a) (a b : V) : ⟪a, N b⟫_ℂ = ⟪b, N a⟫_ℂ := by
  have hre : ∀ a b, (⟪N a, N b⟫_ℂ).re = (⟪a, b⟫_ℂ).re := fun a b => by
    have h1 := norm_add_sq (𝕜 := ℂ) (N a) (N b)
    have h2 := norm_add_sq (𝕜 := ℂ) a b
    rw [← map_add, hN, hN, hN] at h1
    simp only [RCLike.re_to_complex] at h1 h2
    linarith
  have key : ∀ a b, ⟪N a, N b⟫_ℂ = ⟪b, a⟫_ℂ := fun a b => by
    rw [← inner_conj_symm b a]
    refine Complex.ext ((hre a b).trans (Complex.conj_re _).symm) ?_
    have h1 := hre (Complex.I • a) b
    rw [hI, inner_neg_left, inner_smul_left, inner_smul_left] at h1
    rw [Complex.conj_im, neg_eq_iff_eq_neg.2 (by simpa using h1.symm)]
  rw [← key, hNN]

end Reflection

variable {S : BordismB.ClosedOrientedManifold 2}
  {L : Submodule ℤ (singularCohomologyB ℤ S.carrier ℤ 1)}

/-- The integral of a conjugate form is the conjugate of the integral. -/
theorem pathIntegral_conj {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] (η : CovectorField X) (γ : ℝ → X) :
    pathIntegral (fun y => Complex.conjCLE.toContinuousLinearMap.comp (η y)) γ =
      conj (pathIntegral η γ) := by
  rw [pathIntegral, pathIntegral, intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le zero_le_one, ← integral_conj]
  rfl

variable [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier]

/-- **The conjugation along a subgroup is symmetric**, for the Hermitian product. -/
theorem formPairing_conj_comm_of_hasZeroPeriods
    {N : RiemannSurface.holomorphicOneForms S.carrier →ₗ[ℝ]
      RiemannSurface.holomorphicOneForms S.carrier}
    (hN : ∀ k, formEnergy (N k).1 = formEnergy k.1)
    (hiff : ∀ h k, h = N k ↔ HasZeroPeriods S
      (covectorOfForm h.1 - covectorOfConjForm fun e z => conj (k.1 e z)) univ L)
    (a b : RiemannSurface.holomorphicOneForms S.carrier) :
    formPairing (fun e z => conj (a.1 e z)) (N b).1 =
      formPairing (fun e z => conj (b.1 e z)) (N a).1 := by
  let V := RiemannSurface.holomorphicOneForms S.carrier
  let cd : InnerProductSpace.Core ℂ V := holomorphicCore
  let : NormedAddCommGroup V := cd.toNormedAddCommGroup
  let : InnerProductSpace ℂ V := InnerProductSpace.ofCore cd.toCore
  refine inner_apply_comm_of_antilinear (V := V) (fun k => ?_) (fun k => ?_) (fun k => ?_) a b
  · have h1 := hN k
    rw [← re_formPairing_conj_self, ← re_formPairing_conj_self] at h1
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), @norm_sq_eq_re_inner ℂ, @norm_sq_eq_re_inner ℂ]
    exact h1
  · refine ((hiff _ _).2 fun a ha γ hγ hγU => ?_).symm
    have h0 := (hiff (N k) k).1 rfl a ha γ hγ hγU
    have e : (covectorOfForm (-(Complex.I • N k)).1 -
        covectorOfConjForm fun e z => conj ((Complex.I • k).1 e z)) = (-Complex.I) •
          (covectorOfForm (N k).1 - covectorOfConjForm fun e z => conj (k.1 e z)) := by
      have h1 : (fun e z => conj ((Complex.I • k).1 e z)) =
          (-Complex.I) • fun (e : atlas ℂ S.carrier) z => conj (k.1 e z) := by
        funext e z
        show conj (Complex.I * k.1 e z) = -Complex.I * conj (k.1 e z)
        rw [map_mul, Complex.conj_I]
      have h2 : (-(Complex.I • N k)).1 = (-Complex.I) • (N k).1 := by
        rw [Submodule.coe_neg, Submodule.coe_smul, neg_smul]
      rw [h1, h2, map_smul, map_smul, smul_sub]
    rw [e]
    exact (intervalIntegral.integral_const_mul (-Complex.I) _).trans (mul_eq_zero_of_right _ h0)
  · refine ((hiff _ _).2 fun a ha γ hγ hγU => ?_).symm
    have h0 := (hiff (N k) k).1 rfl a ha γ hγ hγU
    have e : (covectorOfForm k.1 - covectorOfConjForm fun e z => conj ((N k).1 e z)) = (-1 : ℂ) •
        fun y => Complex.conjCLE.toContinuousLinearMap.comp
          ((covectorOfForm (N k).1 - covectorOfConjForm fun e z => conj (k.1 e z)) y) := by
      rw [covectorOfConjForm_conj, covectorOfConjForm_conj]
      refine funext fun y => ContinuousLinearMap.ext fun v => ?_
      show covectorOfForm k.1 y v - conj (covectorOfForm (N k).1 y v) =
        -1 * conj (covectorOfForm (N k).1 y v - conj (covectorOfForm k.1 y v))
      rw [map_sub, Complex.conj_conj]
      ring
    rw [e]
    refine (intervalIntegral.integral_const_mul (-1 : ℂ) _).trans (mul_eq_zero_of_right _ ?_)
    exact (pathIntegral_conj _ γ).trans ((congrArg conj h0).trans (map_zero _))

omit [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier] in
/-- **The normalised bidifferential exists** for every complex structure and every Lagrangian
subgroup. -/
theorem exists_isNormalisedBidifferential (C : ComplexStructure S) (hL : S.IsCupLagrangian L) :
    ∃ B, @IsNormalisedBidifferential S C.chartedSpace L B := by
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hC := C.hasRegularCharts
  obtain ⟨N, hN, hiff⟩ := exists_reflection_hasZeroPeriods C hL
  choose r u F σ ψ hu _ using fun q : S.carrier =>
    FurtherTheory.RiemannRelations.exists_isPolarFunction_of_mem_nhds (chartMem q)
      (mem_chart_target ℂ q) 1 univ_mem
  have hs : ∀ q : S.carrier, (chartMem q).1.symm (chartAt ℂ q q) = q := fun q =>
    (chartAt ℂ q).left_inv (mem_chart_source ℂ q)
  let P (q : S.carrier) : RiemannSurface.holomorphicOneForms S.carrier :=
    ⟨ψ q, (hu q).mem_holomorphicOneForms⟩
  let k (q : S.carrier) : RiemannSurface.holomorphicOneForms S.carrier := -P q
  have hF : ∀ q, ∀ e : atlas ℂ S.carrier, ∀ z ∈ e.1.target, e.1.symm z ∈ ({q}ᶜ : Set S.carrier) →
      DifferentiableAt ℝ ((u q + F q) ∘ e.1.symm) z ∧
        wirtingerBar ((u q + F q) ∘ e.1.symm) z = conj ((k q).1 e z) := fun q e z hz hzq => by
    obtain ⟨h1, h2⟩ := (hu q).wirtingerBar_add e hz (by rwa [hs])
    exact ⟨h1, h2.trans (map_neg conj _).symm⟩
  refine ⟨_, isNormalisedBidifferential_of_symm
    (β := fun q => covectorOfForm (del (u q + F q) + (N (k q)).1)) hC (fun q => ?_) (fun q => ?_)
      (fun p q hpq v w => ?_) fun q => ?_⟩
  · exact isHolomorphicFormOn_covectorOfForm_del_add hC isOpen_compl_singleton (N (k q)).2 (k q).2
      (hF q)
  · have hr : 0 < r q := pos_of_mem_ball (hu q).mem_ball
    have hc := mem_chart_source ℂ q
    have hball := ball_mem_nhds (chartAt ℂ q q) (by linarith : 0 < 2 * r q)
    refine ⟨fun z => del (F q) (chartMem q) z + (N (k q)).1 (chartMem q) z,
      ((hu q).analyticAt_del_smooth (chartMem q) (mem_chart_target ℂ q) ?_).fun_add
        (((N (k q)).2 (chartMem q) (chartMem q)).1.analyticAt
          ((chartAt ℂ q).open_target.mem_nhds (mem_chart_target ℂ q))), ?_⟩
    · filter_upwards [hball] with z hz using (hu q).form_eq_zero_of_mem z hz
    · filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((chartAt ℂ q).open_source.mem_nhds hc),
        nhdsWithin_le_nhds ((chartAt ℂ q).continuousAt hc hball)] with y (hyq : y ≠ q) hy hyb v
      rw [covectorOfForm_apply hC (fun e e' z hz hzy => del_add_transition (N (k q)).2 e e' hz
        (hF q e _ (e.1.map_source hz.2) ?_).1) (chartMem q) hy v]
      · show (del (u q + F q) (chartMem q) (chartAt ℂ q y) + _) * _ = _
        rw [(hu q).del_eq hyb fun h => hyq ((chartAt ℂ q).injOn hy hc h), add_assoc]
      · exact ((symm_transition e e' hz).trans hzy).trans_ne hyq
  · have h1 := (hu q).del_comm (hu p) (by rw [hs, hs]; exact hpq.symm)
    have h2 : (N (k q)).1 (chartMem p) (chartAt ℂ p p) =
        (N (k p)).1 (chartMem q) (chartAt ℂ q q) := by
      have h3 := formPairing_conj_comm_of_hasZeroPeriods hN hiff (P p) (P q)
      rw [(hu p).formPairing_conj_eq (N (P q)).2, (hu q).formPairing_conj_eq (N (P p)).2, neg_inj,
        mul_one] at h3
      have h4 := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 Real.pi_ne_zero) h3
      simp only [k, map_neg]
      exact congrArg Neg.neg h4
    rw [one_mul, one_mul] at h1
    show _ * ((del (u q + F q) (chartMem p) (chartAt ℂ p p) + _) *
      coordinateDifferential (chartAt ℂ p) p v) = _ * ((del (u p + F p) (chartMem q)
        (chartAt ℂ q q) + _) * coordinateDifferential (chartAt ℂ q) q w)
    rw [h1, h2]
    ring
  · intro a ha γ hγ hγq
    rw [pathIntegral_covectorOfForm_del_add hC C.contMDiffOn_chart isOpen_compl_singleton
      (N (k q)).2 (k q).2 (hF q) hγ.1 hγ.2.1 hγq]
    exact (hiff _ _).1 rfl a ha γ hγ (subset_univ _)

namespace IsNormalisedBidifferential

variable {B B' : (q : S.carrier) → TangentSpace (𝓡 2) q → CovectorField S.carrier}

omit [RiemannSurface S.carrier] in
/-- The one-forms of the bidifferential are holomorphic off their pole. -/
theorem isHolomorphicFormOn [IsManifold 𝓘(ℂ) ω S.carrier] (hB : IsNormalisedBidifferential S L B)
    (q : S.carrier) (w : TangentSpace (𝓡 2) q) : IsHolomorphicFormOn (B q w) {q}ᶜ := fun e he => by
  obtain ⟨f, hf⟩ := hB.holomorphic e he _ (IsManifold.chart_mem_maximalAtlas q)
  refine ⟨fun z => f (z, chartAt ℂ q q) * coordinateDifferential (chartAt ℂ q) q w, ?_,
    fun y hy v => ?_⟩
  · rintro _ ⟨y, hy, rfl⟩
    exact (((hf y hy.1 q (mem_chart_source ℂ q) hy.2).1.differentiableAt.comp (e y)
      (differentiableAt_id.prodMk (differentiableAt_const _))).mul_const _).differentiableWithinAt
  · rw [(hf y hy.1 q (mem_chart_source ℂ q) hy.2).2]
    ring

omit [ChartedSpace ℂ S.carrier] [RiemannSurface S.carrier] in
/-- **The normalised bidifferential is unique** off the diagonal. -/
theorem eq_of_ne (C : ComplexStructure S) (hL : S.IsCupLagrangian L)
    (hB : @IsNormalisedBidifferential S C.chartedSpace L B)
    (hB' : @IsNormalisedBidifferential S C.chartedSpace L B') {p q : S.carrier} (hpq : p ≠ q)
    (w : TangentSpace (𝓡 2) q) : B q w p = B' q w p := by
  classical
  let := C.chartedSpace
  have := C.isRiemannSurface
  have hC := C.hasRegularCharts
  have hq := mem_chart_source ℂ q
  have hc := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) q
  obtain ⟨H, hH, hBH⟩ := hB.pole _ hc
  obtain ⟨H', hH', hBH'⟩ := hB'.pole _ hc
  have h1 := hB.isHolomorphicFormOn q w
  have h2 := (hB'.isHolomorphicFormOn q w).const_smul (-1)
  let c := coordinateDifferential (chartAt ℂ q) q w
  let g (z : ℂ) : ℂ := (H (z, chartAt ℂ q q) - H' (z, chartAt ℂ q q)) * c
  let θ : CovectorField S.carrier := Function.update (B q w + (-1 : ℂ) • B' q w) q
    (g (chartAt ℂ q q) • coordinateDifferential (chartAt ℂ q) q)
  have hne : ∀ y ≠ q, θ y = (B q w + (-1 : ℂ) • B' q w) y := fun y hy =>
    Function.update_of_ne hy _ _
  have hself : θ q = g (chartAt ℂ q q) • coordinateDifferential (chartAt ℂ q) q :=
    Function.update_self ..
  have hθ : IsHolomorphicFormOn θ univ := isHolomorphicFormOn_of_locally hC fun x _ => by
    obtain rfl | hx := eq_or_ne x q
    · have hm : (chartAt ℂ x x, chartAt ℂ x x) ∈ (chartAt ℂ x).target ×ˢ (chartAt ℂ x).target :=
        ⟨mem_chart_target ℂ x, mem_chart_target ℂ x⟩
      have ha := analyticAt_id.prod (analyticAt_const (𝕜 := ℂ) (v := chartAt ℂ x x)
        (x := chartAt ℂ x x))
      refine ⟨_, hc, hq, g, (((hH _ hm).comp_of_eq ha rfl).fun_sub
        ((hH' _ hm).comp_of_eq ha rfl)).fun_mul analyticAt_const, ?_⟩
      filter_upwards [(chartAt ℂ x).open_source.mem_nhds hq] with y hy v
      obtain rfl | hyx := eq_or_ne y x
      · rw [hself]
        rfl
      · rw [hne y hyx]
        show B x w y v + (-1 : ℂ) * B' x w y v = _
        rw [hBH y hy x hq hyx, hBH' y hy x hq hyx]
        ring
    · have hx' := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ω) x
      obtain ⟨f, hf, hev⟩ := (h1.add h2).exists_analyticAt isOpen_compl_singleton hx'
        ⟨mem_chart_source ℂ x, hx⟩
      refine ⟨_, hx', mem_chart_source ℂ x, f, hf, ?_⟩
      filter_upwards [hev, isOpen_ne.mem_nhds hx] with y hy hyq v
      rw [hne y hyq, hy v]
  have h0 : θ = 0 := eq_zero_of_hasZeroPeriods_compl C hL (finite_singleton q) hθ
    fun a ha γ hγ hγq => by
      have h3 : pathIntegral ((-1 : ℂ) • B' q w) γ = 0 :=
        (intervalIntegral.integral_const_mul (-1 : ℂ) _).trans
          (mul_eq_zero_of_right _ (hB'.periods q w a ha γ hγ hγq))
      have h4 : pathIntegral θ γ = pathIntegral (B q w + (-1 : ℂ) • B' q w) γ :=
        intervalIntegral.integral_congr fun t _ => by rw [hne _ (hγq (mem_range_self t))]
      rw [h4, pathIntegral_add (h1.continuous_velocity hC C.contMDiffOn_chart isOpen_compl_singleton
        hγ.1 hγq) (h2.continuous_velocity hC C.contMDiffOn_chart isOpen_compl_singleton hγ.1 hγq),
        hB.periods q w a ha γ hγ hγq, h3, add_zero]
  refine ContinuousLinearMap.ext fun v => ?_
  have h5 : (0 : ℂ) = B q w p v + (-1 : ℂ) * B' q w p v :=
    congrArg (fun A : TangentSpace (𝓡 2) p →L[ℝ] ℂ => A v)
      ((congrFun h0 p).symm.trans (hne p hpq))
  linear_combination -h5

end IsNormalisedBidifferential

end FarTopology.ConformalBlocks
