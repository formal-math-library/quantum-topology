/-
Heat curves in the adapted coordinates about every centre of a compact set.
-/
import Canon.Lemmas.Analysis.HeatParametrix.CentreColumns
import Canon.Lemmas.Clifford.DimensionFour.OperatorSupertrace
import Canon.Lemmas.Riemannian.Weitzenbock.CentreCurvature
import Canon.Lemmas.Riemannian.Weitzenbock.CentreKernel
import Canon.Lemmas.Riemannian.Weitzenbock.SquareSymbols

/-!
# Heat curves about every centre

The cut off parametrix of the square of the Dirac operator in adapted coordinates gives, for every
centre in a compact set, operators whose columns are heat curves.  Their size and residual are
bounded uniformly in the centre, and the supertrace pairing of an operator with itself is bounded
uniformly and tends to the density made from the twisting curvature and the curvature.
-/

open Finset Set MeasureTheory Filter CliffordFour HeatParametrix
open scoped Topology ContDiff InnerProductSpace

noncomputable section

namespace Riemannian

namespace Weitzenbock

/-- The twisting curvature is skew-adjoint when Clifford multiplication is. -/
theorem IsDiracFrame.star_twist {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
    {F : DiracFrame ι E W} (hF : IsDiracFrame F) {y : E} (hy : y ∈ F.domain)
    (hs : ∀ a, star (F.cliff a y) = -F.cliff a y) (a b : ι) :
    star (F.twist a b y) = -F.twist a b y := by
  have hc : ∀ a, ∀ z ∈ F.domain, star (F.conn a z) = -F.conn a z := fun a z hz => by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp [hF.conn_skew a z hz u v]
  have hd : ∀ a b, star (F.dv a (F.conn b) y) = -F.dv a (F.conn b) y := fun a b => by
    have hev : (fun z => star (F.conn b z)) =ᶠ[𝓝 y] fun z => -F.conn b z :=
      Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz => hc b z hz
    have e := congrArg (fun L : E →L[ℝ] W →L[ℝ] W => L (F.vec a y)) hev.fderiv_eq
    rw [((hF.differentiableAt one_ne_zero (hF.contDiffOn_conn b) hy).hasFDerivAt.star).fderiv,
      fderiv_fun_neg] at e
    exact e
  have hK : star (F.spinCurvature a b y) = -F.spinCurvature a b y := by
    simp only [DiracFrame.spinCurvature, star_sub, star_add, star_mul, star_sum, star_smul,
      star_trivial, hd, hc _ y hy, neg_mul_neg, smul_neg, Finset.sum_neg_distrib]
    abel
  have hR : star (∑ c, ∑ d, F.riemann a b c d y • (F.cliff c y * F.cliff d y))
      = -∑ c, ∑ d, F.riemann a b c d y • (F.cliff c y * F.cliff d y) := by
    simp only [star_sum, star_smul, star_trivial, star_mul, hs, neg_mul_neg]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun d _ => by rw [hF.riemann_swap_right hy a b d c, neg_smul]
  simp only [DiracFrame.twist, star_sub, star_smul, star_trivial, hK, hR, smul_neg]
  abel

variable {E : Type*} {W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W]
  [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- The index density of the data at the point `y`, for the grading `ε`. -/
def frameDensity (ε : W →L[ℝ] W) (γ : Fin 4 → W →L[ℝ] W) (F : DiracFrame (Fin 4) E W) (y : E) :
    ℝ :=
  (16 * Real.pi ^ 2)⁻¹ *
    (2⁻¹ * opSupertrace ε (volume γ * wedge (fun a b => F.twist a b y) fun a b => F.twist a b y)
      + 48⁻¹ * curvatureWedge (fun a b c d => F.riemann a b c d y) * opSupertrace ε (volume γ))

variable {F : DiracFrame (Fin 4) E W} {γ : Fin 4 → W →L[ℝ] W}
  {F' : E → DiracFrame (Fin 4) (Fin 4 → ℝ) W} {R : E × (Fin 4 → ℝ) → Fin 4 → Fin 4 → ℝ}
  {G Ginv : E × (Fin 4 → ℝ) → W →L[ℝ] W}

omit [FiniteDimensional ℝ W] in
/-- A column of a kernel of the square is a heat curve. -/
theorem isHeatCurve_apply (h : IsCentredModel F γ F' R G Ginv)
    (hfam : IsAdaptedFamily γ F' (centreSet F)) {K : Set E} [CompactSpace K] {r : ℝ}
    (hsub : K ×ˢ Metric.closedBall (0 : Fin 4 → ℝ) r ⊆ centreSet F)
    {P Q : K → ℝ → (Fin 4 → ℝ) → W →L[ℝ] W} {C : ℝ} {k : ℕ}
    (hPQ : IsKernelFamily r
      (fun z i j => familyAt r (fun (x : K) z => secondCoeff (W →L[ℝ] W) (F' x).vec z i j) z)
      (fun z i => familyAt r
        (fun (x : K) z => firstCoeff (F' x).vec (F' x).coeff (F' x).conn z i) z)
      (familyAt r fun (x : K) =>
        zerothCoeff (F' x).vec (F' x).coeff (F' x).conn (potential γ (F' x))) P Q C k)
    (x : K) (v : W) :
    IsHeatCurve (F' x) (Metric.closedBall 0 r) v (fun t z => P x t z v) (fun t z => Q x t z v) 1
      fun t => C * ‖v‖ * Real.sqrt t ^ k := by
  set L : (W →L[ℝ] W) →L[ℝ] W →L[ℝ] ℝ :=
    (innerSL ℝ).comp (ContinuousLinearMap.apply ℝ W v) with hLdef
  have hL : ∀ (a : W →L[ℝ] W) (w : W), L a w = ⟪w, a v⟫_ℝ := fun a w => by
    rw [hLdef, real_inner_comm]
    rfl
  have hC : 0 ≤ C := hPQ.nonneg
  refine
    { contDiff := fun t => (hPQ.contDiff x t).clm_apply contDiff_const
      contDiff_deriv := fun t => (hPQ.contDiff_deriv x t).clm_apply contDiff_const
      subset := fun t => closure_minimal (fun z hz => by
        by_contra hzn
        exact hz (by simp [(hPQ.eq_zero x t z hzn).1])) Metric.isClosed_closedBall
      subset_deriv := fun t => closure_minimal (fun z hz => by
        by_contra hzn
        exact hz (by simp [(hPQ.eq_zero x t z hzn).2])) Metric.isClosed_closedBall
      hasDerivAt := fun g hg t ht => ?_
      norm_le := fun t ht z => ?_
      monotone := fun a ha b hb hab => mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hab) k) (by positivity)
      tendsto := fun g hg => ?_ }
  · simpa only [hL] using hPQ.hasDerivAt L g hg.continuousOn x t ht.1
  · by_cases hz : z ∈ Metric.closedBall (0 : Fin 4 → ℝ) r
    · have hzd : z ∈ (F' x).domain := by
        rw [h.family.domain_eq]
        exact hsub (Set.mk_mem_prod x.2 hz)
      have hγ : ∀ a, ∀ y ∈ (F' x).domain, (F' x).cliff a y = γ a := fun a y hy => by
        rw [h.family.domain_eq] at hy
        exact h.family.cliff_eq (_, y) hy a
      rw [← (h.family.isDiracFrame x).opApply_square hγ hzd (hPQ.contDiff x t) v]
      have e := hPQ.norm_residual_le x t ht z
      simp only [fun i j => (isSmoothFamily_of_contDiffOn hfam.isOpen
          (hfam.contDiffOn_secondCoeff i j) hsub).familyAt_apply x hz,
        fun i => (isSmoothFamily_of_contDiffOn hfam.isOpen
          (hfam.contDiffOn_firstCoeff i) hsub).familyAt_apply x hz,
        (isSmoothFamily_of_contDiffOn hfam.isOpen hfam.contDiffOn_zerothCoeff hsub).familyAt_apply
          x hz] at e
      rw [← add_apply, mul_right_comm]
      exact (ContinuousLinearMap.le_opNorm _ v).trans
        (mul_le_mul_of_nonneg_right e (norm_nonneg v))
    · have hev : (fun y => P x t y v) =ᶠ[𝓝 z] fun _ => 0 :=
        Filter.eventually_of_mem (Metric.isClosed_closedBall.isOpen_compl.mem_nhds hz)
          fun y hy => by simp [(hPQ.eq_zero x t y hy).1]
      have hD : (F' x).dirac ((F' x).dirac fun y => P x t y v) z = 0 :=
        (F' x).dirac_eq_zero (hev.eventuallyEq_nhds.mono fun y hy => (F' x).dirac_eq_zero hy)
      rw [hD, (hPQ.eq_zero x t z hz).2, zero_apply, add_zero, norm_zero]
      positivity
  · simpa only [hL, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply] using
      hPQ.tendsto L g hg.continuousOn x

/-- **Heat curves about every centre of a compact set.** -/
theorem exists_heatCurves [Nontrivial W] (h : IsCentredModel F γ F' R G Ginv)
    (hF : IsDiracFrame F) (hγ : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a)
    (hinv : ∀ x ∈ F.domain, (frameMap F x).IsInvertible) (hcl : IsClifford γ)
    (hskew : ∀ a u v, ⟪γ a u, v⟫_ℝ = -⟪u, γ a v⟫_ℝ)
    (hadapt : ∀ x ∈ F.domain, (∀ a, (F' x).vec a 0 = Pi.single a 1) ∧
      (∀ a b c, (F' x).coeff a b c 0 = 0) ∧ (∀ a, (F' x).conn a 0 = 0) ∧
      ∀ k j b c, fderiv ℝ ((F' x).coeff j b c) 0 (Pi.single k 1) =
        -fderiv ℝ ((F' x).coeff k b c) 0 (Pi.single j 1))
    {ε : W →L[ℝ] W} (hε : ∀ a, ε * γ a = -(γ a * ε))
    {K : Set E} (hK : IsCompact K) (hKsub : K ⊆ F.domain) :
    ∃ r : ℝ, 0 < r ∧ (∀ x ∈ K, Metric.closedBall (0 : Fin 4 → ℝ) r ⊆ {z | (x, z) ∈ centreSet F}) ∧
      ∃ (P Q : E → ℝ → (Fin 4 → ℝ) → W →L[ℝ] W) (C : ℝ), 0 ≤ C ∧
        (∀ x ∈ K, ∀ v : W, IsHeatCurve (F' x) (Metric.closedBall 0 r) v (fun t z => P x t z v)
          (fun t z => Q x t z v) 1 fun t => C * ‖v‖ * Real.sqrt t ^ 3) ∧
        (∀ x ∈ K, ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, ‖P x t z‖ ≤ C * (Real.sqrt t ^ 4)⁻¹) ∧
        (∀ M' : ℝ, ∃ B, ∀ x ∈ K, ∀ ρ : (Fin 4 → ℝ) → ℝ, StronglyMeasurable ρ →
          (∀ z, |ρ z| ≤ M') → ∀ t ∈ Ioc (0 : ℝ) 1,
            |∫ z, ρ z * opPairing ε (P x t z) (P x t z)| ≤ B) ∧
        ∀ x ∈ K, ∀ ρ : (Fin 4 → ℝ) → ℝ, StronglyMeasurable ρ → ∀ M', (∀ z, |ρ z| ≤ M') →
          ContinuousAt ρ 0 → ρ 0 = 1 →
          Tendsto (fun t => ∫ z, ρ z * opPairing ε (P x t z) (P x t z)) (𝓝[>] 0)
            (𝓝 (frameDensity ε γ F x)) := by
  classical
  -- a ball inside the coordinate sets of all centres
  obtain ⟨U, V, -, hV, hKU, h0V, hUV⟩ := generalized_tube_lemma hK
    (isCompact_singleton (x := (0 : Fin 4 → ℝ))) h.family.isOpen
    fun q hq => by
      obtain ⟨x, z⟩ := q
      obtain rfl : z = 0 := hq.2
      exact zero_mem_centreSet (hKsub hq.1)
  obtain ⟨r₀, hr₀, hball⟩ := Metric.isOpen_iff.1 hV 0 (h0V rfl)
  set r := r₀ / 2
  have hr : 0 < r := half_pos hr₀
  have hsub : K ×ˢ Metric.closedBall (0 : Fin 4 → ℝ) r ⊆ centreSet F := fun q hq =>
    hUV ⟨hKU hq.1, hball (Metric.closedBall_subset_ball (half_lt_self hr₀) hq.2)⟩
  refine ⟨r, hr, fun x hx z hz => hsub (Set.mk_mem_prod hx hz), ?_⟩
  -- the jet
  have hfam : IsAdaptedFamily γ F' (centreSet F) :=
    { h.family with
      clifford := hcl
      vec_zero := fun x hx => (hadapt x hx.1).1
      coeff_zero := fun x hx => (hadapt x hx.1).2.1
      radial := fun x hx => (hadapt x hx.1).2.2.2 }
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  obtain ⟨J, Es, Bs, Qs, hJ, hS, hE, hQ⟩ := hfam.exists_jet hr hsub (by norm_num : 4 ≤ 8)
  have hs : ∀ a, star (γ a) = -γ a := fun a => by
    rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
    intro u v
    simp [hskew a u v]
  obtain ⟨P, Q, C, hPQ, hbound, hlim⟩ := exists_isKernelFamily hr (by norm_num : 4 + 1 ≤ 8)
    (by norm_num) hJ hS (opPairing ε)
    fun i j hij u hu w hw => opPairing_eq_zero hε hcl.isCliffordFamily hs hij hu hw
  set P' : E → ℝ → (Fin 4 → ℝ) → W →L[ℝ] W := fun x t z =>
    if hx : x ∈ K then P ⟨x, hx⟩ t z else 0
  set Q' : E → ℝ → (Fin 4 → ℝ) → W →L[ℝ] W := fun x t z =>
    if hx : x ∈ K then Q ⟨x, hx⟩ t z else 0
  have hP : ∀ x (hx : x ∈ K) t, P' x t = P ⟨x, hx⟩ t := fun x hx t => by
    funext z
    simp [P', hx]
  have hQ' : ∀ x (hx : x ∈ K) t, Q' x t = Q ⟨x, hx⟩ t := fun x hx t => by
    funext z
    simp [Q', hx]
  refine ⟨P', Q', C, hPQ.nonneg, fun x hx v => ?_, fun x hx t ht z => ?_, fun M' => ?_,
    fun x hx ρ hρ M' hρM hρ0 hρ1 => ?_⟩
  · simp only [hP x hx, hQ' x hx]
    exact isHeatCurve_apply h hfam hsub hPQ ⟨x, hx⟩ v
  · rw [hP x hx]
    exact hPQ.norm_le _ t ht z
  · obtain ⟨B, hB⟩ := hbound M'
    refine ⟨B, fun x hx ρ hρ hρM t ht => ?_⟩
    have e := hB ⟨x, hx⟩ ρ hρ hρM t ht
    simp only [Nat.cast_ofNat, sub_self, zpow_zero, one_mul] at e
    simpa only [hP x hx] using e
  · have hmem : (0 : Fin 4 → ℝ) ∈ (F' x).domain := by
      rw [h.family.domain_eq]
      exact zero_mem_centreSet (hKsub hx)
    have hγ0 : ∀ a, (F' x).cliff a 0 = γ a := fun a =>
      h.family.cliff_eq (x, 0) (zero_mem_centreSet (hKsub hx)) a
    have e := hlim ⟨x, hx⟩ ρ hρ M' hρM hρ0 hρ1
    rw [opPairing_symbols hε hcl.isCliffordFamily hs
      (hfam.isAdapted (zero_mem_centreSet (hKsub hx))).twist_mem
      (fun a b => (h.family.isDiracFrame x).star_twist hmem (fun c => by rw [hγ0 c]; exact hs c) a b)
      (curvatureAt (F' x).coeff) (hE ⟨x, hx⟩) (by simp only [hQ ⟨x, hx⟩]),
      ← mul_assoc, inv_sqrt_eight_pi_pow_mul_four] at e
    simp only [Nat.cast_ofNat, sub_self, zpow_zero, one_mul] at e
    have hx' := hKsub hx
    simp only [h.twist_eq hF hx' (fun a => hγ a x hx') (hinv x hx'),
      show curvatureAt (F' x).coeff = fun a b c d => F.riemann a b c d x from
        funext fun a => funext fun b => funext fun c => funext fun d => by
          rw [← hfam.riemann_centre (zero_mem_centreSet hx') a b c d,
            h.riemann_eq hF hx' (fun a => hγ a x hx') (hinv x hx')]] at e
    simpa only [hP x hx, frameDensity] using e

end Weitzenbock

end Riemannian
