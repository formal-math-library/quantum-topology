/-
Windows of the conjugated linearisation round boundary points off the link.
-/
import Canon.Gauge.NahmPole.Knot.Condition
import Canon.Lemmas.Analysis.NahmPole.CollarEstimate
import Canon.Lemmas.Gauge.NahmPole.LocalModel.Pole
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Global.Window.Test

/-!
# Windows round boundary points off the link

Off the link the condition is that of a Nahm pole, and the derivatives of the logarithmic weight
are bounded.  So in a low box of such a chart the conjugated system and its formal adjoint differ
from the model at the pole by a term that is small against `y⁻¹`, and the collar inequality gives
both bounds of a window for the weights in `(-1/2, 3/2)`.

## Main results

* `KapustinWitten.exists_window_boundary`: windows exist round these points.
-/

open Set MeasureTheory Filter Topology NahmPole
open scoped Manifold ContDiff Bundle Matrix Matrix.Norms.Frobenius RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

universe w

namespace KapustinWitten

/-- The normal coordinate, linear in the coordinates. -/
private abbrev height : Coord →L[ℝ] ℝ :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) 3

/-- The square of a power weight. -/
theorem integral_sq_weight_eq {X : Type*} [NormedAddCommGroup X] {h : Coord → X}
    (h0 : ∀ z, ¬0 < z 3 → h z = 0) {p q : ℝ} (hpq : p * 2 = q) :
    ∫ z, (z 3 ^ p * ‖h z‖) ^ 2 = ∫ z, z 3 ^ q * ‖h z‖ ^ 2 := by
  refine integral_congr_ae (Eventually.of_forall fun z => ?_)
  by_cases hz : 0 < z 3
  · simp only [mul_pow, ← hpq, Real.rpow_mul hz.le, Real.rpow_two]
  · simp [h0 z hz]

section Collar

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [FiniteDimensional ℝ X]

/-- An adjoint is bounded as the operator is. -/
theorem norm_adjointMap_apply_le (M : X →L[ℝ] X) (p : X) :
    ‖DiracSystem.adjointMap X M p‖ ≤ ‖M‖ * ‖p‖ := by
  have := FiniteDimensional.complete ℝ X
  refine ((DiracSystem.adjointMap X M).le_opNorm p).trans_eq ?_
  simp [DiracSystem.adjointMap]

/-- **The two bounds in a collar of a pole.**  For `ν` with `|ν - 1/2| < m`, below some height a
system that agrees with pole data up to a zero order term small against `y⁻¹` has both bounds. -/
theorem exists_hasBounds_collar {A₀ : X →L[ℝ] X} {a' : Fin 3 → Coord → X →L[ℝ] X}
    {Γ : Fin 3 → Fin 3 → Coord → ℝ} {m : ℝ}
    (hd : PoleData height (Pi.single 3 1) (fun i : Fin 3 => Pi.single i.castSucc 1) A₀ a' Γ m)
    (ha' : ∀ j, ContDiff ℝ ∞ (a' j)) {B : Set Coord} (hB : IsCompact B) {c₀ : ℝ} (hc₀ : 0 < c₀)
    (hpos : ∀ z ∈ B, ∀ p : Fin 3 → X,
      c₀ * ∑ i, ‖p i‖ ^ 2 ≤ ∑ i, ∑ j, Γ i j z * ⟪p i, p j⟫)
    {ν : ℝ} (hν : |ν - 1 / 2| < m) :
    ∃ δ > (0 : ℝ), ∃ η > (0 : ℝ), ∀ (O : Set Coord) (a : Fin 4 → Coord → X →L[ℝ] X)
      (β : Coord → X →L[ℝ] X), IsOpen O → O ⊆ B → (∀ z ∈ O, z 3 ≤ δ) →
      (∀ μ, ContDiffOn ℝ ∞ (a μ) (O ∩ {z | 0 < z 3})) →
      ContinuousOn β (O ∩ {z | 0 < z 3}) →
      (∀ z ∈ O, 0 < z 3 → a 3 z = ContinuousLinearMap.id ℝ X ∧
        (∀ j : Fin 3, a j.castSucc z = a' j z) ∧
        ‖β z - (z 3)⁻¹ • A₀‖ + ∑ j : Fin 3, ‖fderiv ℝ (a' j) z (Pi.single j.castSucc 1)‖ ≤
          η * (z 3)⁻¹) →
      HasForwardBound O a β ν ∧ HasAdjointBound O a β ν := by
  have hν' : |1 / 2 - ν| < m := by rwa [abs_sub_comm]
  obtain ⟨δ₁, hδ₁, η₁, hη₁, C₁, hC₁, h₁⟩ :=
    hd.exists_collar_estimate (μ := (volume : Measure Coord)) hB hc₀ hpos (lam := ν - 1 / 2) hν
  obtain ⟨δ₂, hδ₂, η₂, hη₂, C₂, hC₂, h₂⟩ :=
    hd.neg.exists_collar_estimate (μ := (volume : Measure Coord)) hB hc₀ hpos (lam := 1 / 2 - ν) hν'
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, min η₁ η₂, lt_min hη₁ hη₂,
    fun O a β hO hOB hOδ ha hβ hat => ?_⟩
  have hU : IsOpen (O ∩ {z : Coord | 0 < z 3}) :=
    hO.inter (isOpen_lt continuous_const (continuous_apply 3))
  have hsum : ∀ z, 0 ≤ ∑ j : Fin 3, ‖fderiv ℝ (a' j) z (Pi.single j.castSucc 1)‖ := fun z =>
    Finset.sum_nonneg fun j _ => norm_nonneg _
  have hadj : ∀ (M : X →L[ℝ] X) (p q : X),
      ⟪p, DiracSystem.adjointMap X M q⟫ = ⟪M p, q⟫ := fun M p q => by
    have := FiniteDimensional.complete ℝ X
    simp [DiracSystem.adjointMap, ContinuousLinearMap.adjoint_inner_right]
  constructor
  · refine ⟨C₁, fun ψ hψ hψs hψO => ?_⟩
    have h0 : ∀ z, ¬0 < z 3 → z ∉ tsupport ψ := fun z hz h => hz (hψO h).2
    obtain ⟨hΦ, hΦ0⟩ := firstOrder_continuous hU (fun μ => (ha μ).continuousOn) hβ hψ hψO
    have key := h₁ ψ (hψ.of_le (WithTop.coe_le_coe.2 le_top))
      (fun z hz => hOB (hψO hz).1) (fun z hz => (hψO hz).2)
      (fun z hz => (hOδ z (hψO hz).1).trans (min_le_left _ _)) (firstOrder a β ψ)
      (fun z _ => hΦ.continuousAt) hΦ0 fun z hz => ?_
    · rw [integral_sq_weight_eq (fun z hz => image_eq_zero_of_notMem_tsupport (h0 z hz))
          (q := -2 * (ν - 1 / 2) - 1) (by ring),
        integral_sq_weight_eq (h := firstOrder a β ψ) (fun z hz => hΦ0 z (h0 z hz))
          (q := -2 * (ν - 1 / 2) + 1) (by ring), Fin.sum_univ_castSucc,
        show (Fin.last 3 : Fin 4) = 3 from rfl]
      have hd0 : ∀ (μ : Fin 4) z, ¬0 < z 3 → fderiv ℝ ψ z (Pi.single μ 1) = 0 := fun μ z hz => by
        simp [fderiv_of_notMem_tsupport ℝ (h0 z hz)]
      simp only [fun μ => integral_sq_weight_eq (hd0 μ) (q := -2 * (ν - 1 / 2) + 1)
        (p := 1 - ν) (by ring)]
      simp only [ContinuousLinearMap.proj_apply] at key
      refine le_trans (le_of_eq ?_) (key.trans (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right (integral_nonneg fun z => sq_nonneg _)) hC₁))
      ring
    · obtain ⟨h3, hj, hb⟩ := hat z (hψO hz).1 (hψO hz).2
      have e : firstOrder a β ψ z - poleSystem height (Pi.single 3 1)
          (fun i : Fin 3 => Pi.single i.castSucc 1) A₀ a' ψ z =
            (β z - (z 3)⁻¹ • A₀) (ψ z) := by
        simp only [firstOrder, poleSystem, Fin.sum_univ_castSucc,
          show (Fin.last 3 : Fin 4) = 3 from rfl, h3, hj, ContinuousLinearMap.id_apply,
          ContinuousLinearMap.proj_apply, sub_apply, smul_apply]
        abel
      rw [e]
      refine ((β z - (z 3)⁻¹ • A₀).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
      exact ((le_add_of_nonneg_right (hsum z)).trans hb).trans
        (mul_le_mul_of_nonneg_right (min_le_left _ _) (inv_nonneg.2 (hψO hz).2.le))
  · refine ⟨C₂, fun ψ hψ hψs hψO => ?_⟩
    have h0 : ∀ z, ¬0 < z 3 → z ∉ tsupport ψ := fun z hz h => hz (hψO h).2
    obtain ⟨hΦ, hΦ0⟩ := firstOrderAdj_continuous hU ha hβ hψ hψO
    have key := h₂ ψ (hψ.of_le (WithTop.coe_le_coe.2 le_top))
      (fun z hz => hOB (hψO hz).1) (fun z hz => (hψO hz).2)
      (fun z hz => (hOδ z (hψO hz).1).trans (min_le_right _ _)) (fun z => -firstOrderAdj a β ψ z)
      (fun z _ => hΦ.neg.continuousAt) (fun z hz => by simp [hΦ0 z hz]) fun z hz => ?_
    · rw [integral_sq_weight_eq (fun z hz => image_eq_zero_of_notMem_tsupport (h0 z hz))
          (q := -2 * (1 / 2 - ν) - 1) (by ring),
        integral_sq_weight_eq (h := firstOrderAdj a β ψ) (fun z hz => hΦ0 z (h0 z hz))
          (q := -2 * (1 / 2 - ν) + 1) (by ring)]
      simp only [ContinuousLinearMap.proj_apply, norm_neg] at key
      have hnn : ∀ (w : Coord) (z : Coord),
          0 ≤ z 3 ^ (-2 * (1 / 2 - ν) + 1) * ‖fderiv ℝ ψ z w‖ ^ 2 := fun w z => by
        by_cases hz : 0 < z 3
        · exact mul_nonneg (Real.rpow_nonneg hz.le _) (sq_nonneg _)
        · simp [fderiv_of_notMem_tsupport ℝ (h0 z hz)]
      have hJ : 0 ≤ C₂ * ∫ z, (z 3 ^ ν * ‖ψ z‖) ^ 2 :=
        mul_nonneg hC₂ (integral_nonneg fun z => sq_nonneg _)
      have hn3 : 0 ≤ ∫ z, z 3 ^ (-2 * (1 / 2 - ν) + 1) * ‖fderiv ℝ ψ z (Pi.single 3 1)‖ ^ 2 :=
        integral_nonneg fun z => hnn _ z
      have hnS : 0 ≤ ∑ j : Fin 3, ∫ z,
          z 3 ^ (-2 * (1 / 2 - ν) + 1) * ‖fderiv ℝ ψ z (Pi.single j.castSucc 1)‖ ^ 2 :=
        Finset.sum_nonneg fun j _ => integral_nonneg fun z => hnn _ z
      linarith
    · obtain ⟨h3, hj, hb⟩ := hat z (hψO hz).1 (hψO hz).2
      have hn := hU.mem_nhds (hψO hz)
      have hid : DiracSystem.adjointMap X (ContinuousLinearMap.id ℝ X) =
          ContinuousLinearMap.id ℝ X := by
        refine ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => ?_
        simp [hadj]
      have hsk : ∀ (j : Fin 3) x, DiracSystem.adjointMap X (a' j x) = -a' j x := fun j x => by
        refine ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => ?_
        simp [hadj, hd.skew]
      have hA : DiracSystem.adjointMap X A₀ = A₀ := by
        refine ContinuousLinearMap.ext fun q => ext_inner_left ℝ fun p => ?_
        simp [hadj, hd.symm]
      have d3 : fderiv ℝ (fun x => DiracSystem.adjointMap X (a 3 x) (ψ x)) z = fderiv ℝ ψ z := by
        refine Filter.EventuallyEq.fderiv_eq (eventually_of_mem hn fun x hx => ?_)
        simp [(hat x hx.1 hx.2).1, hid]
      have dj : ∀ j : Fin 3, fderiv ℝ (fun x => DiracSystem.adjointMap X (a j.castSucc x) (ψ x)) z
          (Pi.single j.castSucc 1) = -(a' j z (fderiv ℝ ψ z (Pi.single j.castSucc 1)) +
            fderiv ℝ (a' j) z (Pi.single j.castSucc 1) (ψ z)) := fun j => by
        have he : (fun x => DiracSystem.adjointMap X (a j.castSucc x) (ψ x)) =ᶠ[𝓝 z]
            fun x => -a' j x (ψ x) := eventually_of_mem hn fun x hx => by
          simp [(hat x hx.1 hx.2).2.1 j, hsk]
        have h : HasFDerivAt (fun x => -a' j x (ψ x)) _ z :=
          (((ha' j).differentiable (by simp) z).hasFDerivAt.clm_apply
            (hψ.differentiable (by simp) z).hasFDerivAt).neg
        rw [he.fderiv_eq, h.fderiv]
        simp
      have e : -firstOrderAdj a β ψ z - poleSystem height (Pi.single 3 1)
          (fun i : Fin 3 => Pi.single i.castSucc 1) (-A₀) (fun i x => -a' i x) ψ z =
            -(DiracSystem.adjointMap X (β z - (z 3)⁻¹ • A₀) (ψ z)) -
              ∑ j : Fin 3, fderiv ℝ (a' j) z (Pi.single j.castSucc 1) (ψ z) := by
        simp only [firstOrderAdj, poleSystem, Fin.sum_univ_castSucc,
          show (Fin.last 3 : Fin 4) = 3 from rfl, d3, dj, neg_apply, map_sub, map_smul, hA,
          ContinuousLinearMap.proj_apply, sub_apply, smul_apply, Finset.sum_neg_distrib,
          Finset.sum_add_distrib, smul_neg]
        abel
      rw [e]
      refine (norm_sub_le _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right
        (hb.trans (mul_le_mul_of_nonneg_right (min_le_right _ _)
          (inv_nonneg.2 (hψO hz).2.le))) (norm_nonneg _)))
      rw [norm_neg, add_mul, Finset.sum_mul]
      exact add_le_add (norm_adjointMap_apply_le _ _) ((norm_sum_le _ _).trans
        (Finset.sum_le_sum fun j _ => ContinuousLinearMap.le_opNorm _ _))

end Collar

variable {W : Type*} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 4) W]
  [IsManifold (𝓡∂ 4) ∞ W] {n : Type*} [Fintype n] [DecidableEq n]
  {G : Submonoid (Matrix n n ℂ)} {P : Gauge.MatrixBundle.{w} (𝓡∂ 4) W G}
  {g : Bundle.ContMDiffRiemannianMetric (𝓡∂ 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : W => TangentSpace (𝓡∂ 4) x)}
  {o : Manifold.Orientation (𝓡∂ 4) W} {F : Fields P} {t : Fin 3 → Matrix n n ℂ}
  {k : ℕ} {K : Fin k → Set W} {H : Fin k → Matrix n n ℂ}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {inc : V →ₗ[ℝ] Matrix n n ℂ} {proj : Matrix n n ℂ →ₗ[ℝ] V} {cl : Fin 3 → V →ₗ[ℝ] V}
  {ρ f : W → ℝ} {κ ν : ℝ}

/-- Off the link the knot condition gives the data of a pole chart. -/
theorem IsKnotPole.exists_isPoleChart_off {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x}
    (hpole : IsKnotPole g o t K d H F) :
    ∃ ε > (0 : ℝ), ∀ x ∈ (𝓡∂ 4).boundary W, x ∉ ⋃ j, K j →
      ∃ φ i, x ∈ φ.source ∧ IsPoleChart g o t F ε φ i := by
  obtain ⟨-, ε, hε, hoff, -⟩ := hpole
  refine ⟨ε, hε, fun x hx hxK => ?_⟩
  obtain ⟨φ, i, e, hxφ, h1, h2, u, v, C, h3, hb⟩ := hoff x hx hxK
  refine ⟨φ, i, hxφ, u, v, e, C, h1, h3, h2, fun z hz hz3 μ => ?_⟩
  obtain ⟨hA, hΦ⟩ := hb z hz hz3 μ
  refine ⟨by simp only [sub_zero] at hA; exact hA, ?_⟩
  convert hΦ using 4
  induction μ using Fin.lastCases with
  | last => simp [show (Fin.last 3 : Fin 4) = 3 from rfl, Fin.snoc]
  | cast b => simp [Finset.smul_sum, smul_comm (z 3)⁻¹]

/-- **Windows round boundary points off the link.** -/
theorem exists_window_boundary {d : Fin k → (x : W) → TangentSpace (𝓡∂ 4) x}
    (hpole : IsKnotPole g o t K d H F) (hρ : IsKnotDistance K ρ)
    (hf : IsLogWeight ρ κ f) (hν : ν ∈ Ioo (-(1 / 2) : ℝ) (3 / 2))
    (hproj : ∀ X, proj (inc X) = X)
    (hcl : ∀ a X, inc (cl a X) = t a * inc X - inc X * t a)
    (hskew : ∀ a p q, ⟪cl a p, q⟫ = -⟪p, cl a q⟫) (htr : IsTriple cl)
    (hC : ∀ p, 2 * ⟪p, p⟫ ≤ ⟪p, casimir cl p⟫) {x : W}
    (hx : x ∈ (𝓡∂ 4).boundary W) (hxK : x ∉ ⋃ j, K j) :
    ∃ φ i O, IsWindow g o F f inc proj ν φ i O ∧ x ∈ φ.source ∧ coords φ x ∈ O := by
  obtain ⟨ε, hε, hoff⟩ := hpole.exists_isPoleChart_off
  obtain ⟨φ, i, hxφ, hP⟩ := hoff x hx hxK
  have hφ := hP.isOrientedChart
  obtain ⟨B₀, hB₀, hxB₀, hB₀d, hB₀i⟩ := exists_box hxφ
  set z₀ := coords φ x with hz₀
  have hz₀d : z₀ ∈ domain φ := coords_mem_domain hxφ
  have hρ₀ : ρ (param φ z₀) ≠ 0 := by
    rw [hz₀, param_coords hxφ]
    exact fun h => hxK ((hρ.2.2.1 x).1 h)
  obtain ⟨r, hr, hrρ⟩ := Metric.mem_nhdsWithin_iff.1
    (((hρ.1.comp_continuousOn (continuousOn_param φ)) z₀ hz₀d).eventually_ne hρ₀)
  set B := B₀ ∩ Metric.closedBall z₀ (r / 2)
  have hB : IsCompact B := hB₀.inter_right Metric.isClosed_closedBall
  have hxB : z₀ ∈ interior B := by
    rw [interior_inter]
    exact ⟨hxB₀, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self (half_pos hr))⟩
  have hBd : B ∩ {z | 0 ≤ z 3} ⊆ domain φ :=
    fun z hz => hB₀d ⟨hz.1.1, hz.2⟩
  have hBρ : ∀ z ∈ B, 0 ≤ z 3 → ρ (param φ z) ≠ 0 := fun z hz hz3 =>
    hrρ ⟨lt_of_le_of_lt (Metric.mem_closedBall.1 hz.2) (half_lt_self hr), hBd ⟨hz, hz3⟩⟩
  obtain ⟨e, u, v, he, a', Γ, c₀, C, hd, ha', -, hc₀, hpos, hsys⟩ :=
    hP.exists_poleSystem hB hBd ((image_mono inter_subset_left).trans hB₀i) hproj hcl hskew htr hC
  have hν' : |ν - 1 / 2| < 1 := abs_lt.2 ⟨by linarith [hν.1], by linarith [hν.2]⟩
  obtain ⟨δ₁, hδ₁, η, hη, hbounds⟩ := exists_hasBounds_collar hd ha' hB hc₀ hpos hν'
  obtain ⟨Bθ, hBθ⟩ := hf.exists_bound_off φ hφ.1 B hB hBd hBρ
  obtain ⟨Ba, hBa⟩ := (hB.inter_right (isClosed_le continuous_const
    (continuous_apply (A := fun _ : Fin 4 => ℝ) 3))).exists_bound_of_continuousOn
    (f := fun z μ => frameSymbol (V := V) e μ z)
    ((continuousOn_pi.2 fun μ => (he.contDiffOn_frameSymbol (V := V) μ).continuousOn).mono hBd)
  obtain ⟨Da, hDa⟩ := hB.exists_bound_of_continuousOn
    (f := fun z => ∑ j : Fin 3, ‖fderiv ℝ (a' j) z (Pi.single j.castSucc 1)‖)
    (continuous_finsetSum _ fun j _ =>
      (((ha' j).continuous_fderiv (by simp)).clm_apply continuous_const).norm).continuousOn
  obtain ⟨δ₂, hδ₂, hrem⟩ := exists_remainder_le_div hε (|C| + 4 * (|Bθ| * |Ba|) + |Da|) hη
  set O := interior B ∩ {z : Coord | z 3 < min δ₁ δ₂}
  have hO : IsOpen O := isOpen_interior.inter (isOpen_lt (continuous_apply 3) continuous_const)
  have hOB : O ⊆ B := inter_subset_left.trans interior_subset
  have hOd : O ∩ {z | 0 < z 3} ⊆ domain φ ∩ {z | 0 < z 3} := fun z hz =>
    ⟨hBd ⟨hOB hz.1, show (0 : ℝ) ≤ z 3 from (show (0 : ℝ) < z 3 from hz.2).le⟩, hz.2⟩
  set β := shiftedZero g F f φ i e u v inc proj
  have hsmall : ∀ z ∈ O, 0 < z 3 →
      ‖β z - (z 3)⁻¹ • poleMap cl‖ + ∑ j : Fin 3, ‖fderiv ℝ (a' j) z (Pi.single j.castSucc 1)‖ ≤
        η * (z 3)⁻¹ := by
    intro z hz hz3
    have hzB := hOB hz
    have hy : 0 ≤ z 3 ^ (ε - 1) := Real.rpow_nonneg hz3.le _
    refine le_trans ?_ (hrem (z 3) hz3
      ((show z 3 < min δ₁ δ₂ from hz.2).trans_le (min_le_right _ _)))
    have h1 : ‖frameZero g F φ i e u v inc proj z - (z 3)⁻¹ • poleMap cl‖ ≤
        |C| * (1 + z 3 ^ (ε - 1)) :=
      (hsys z hzB hz3).2.2.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    have h2 : ‖∑ μ, chartGrad φ f z μ • frameSymbol (V := V) e μ z‖ ≤ 4 * (|Bθ| * |Ba|) := by
      refine (norm_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ (|Bθ| * |Ba|)
        fun μ _ => ?_).trans_eq (by simp))
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul ((hBθ z hzB hz3 μ).trans (le_abs_self _))
        (((norm_le_pi_norm (fun μ => frameSymbol (V := V) e μ z) μ).trans
          (hBa z ⟨hzB, hz3.le⟩)).trans (le_abs_self _)) (norm_nonneg _) (abs_nonneg _)
    have h3 : ∑ j : Fin 3, ‖fderiv ℝ (a' j) z (Pi.single j.castSucc 1)‖ ≤ |Da| :=
      ((le_abs_self _).trans ((Real.norm_eq_abs _).symm.le.trans (hDa z hzB))).trans
        (le_abs_self _)
    have h4 : ‖β z - (z 3)⁻¹ • poleMap cl‖ ≤ |C| * (1 + z 3 ^ (ε - 1)) + 4 * (|Bθ| * |Ba|) := by
      simp only [β, shiftedZero, add_sub_right_comm]
      exact (norm_add_le _ _).trans (add_le_add h1 h2)
    nlinarith [abs_nonneg Da, mul_nonneg (abs_nonneg Bθ) (abs_nonneg Ba),
      mul_nonneg (mul_nonneg (abs_nonneg Bθ) (abs_nonneg Ba)) hy, mul_nonneg (abs_nonneg Da) hy]
  obtain ⟨hfwd, hadj⟩ := hbounds O (frameSymbol (V := V) e) β hO hOB
    (fun z hz => ((show z 3 < min δ₁ δ₂ from hz.2).le.trans (min_le_left _ _)))
    (fun μ => (he.contDiffOn_frameSymbol (V := V) μ).mono (hOd.trans inter_subset_left))
    ((contDiffOn_shiftedZero (inc := inc) (proj := proj) hf.isInteriorSmooth hφ hP.source_subset
      he).continuousOn.mono hOd)
    fun z hz hz3 => ⟨(hsys z (hOB hz) hz3).1, (hsys z (hOB hz) hz3).2.1, hsmall z hz hz3⟩
  refine ⟨φ, i, O, ⟨⟨hφ, hP.source_subset, hO⟩, B, hB, hOB, hBd, e, u, v, he,
    ⟨‖poleMap cl‖ + η, fun z hz hz3 => ?_⟩, hfwd, hadj⟩, hxφ, hxB, ?_⟩
  · have h : ‖β z‖ ≤ (z 3)⁻¹ * (‖poleMap cl‖ + η) := by
      refine (norm_le_norm_add_norm_sub' (β z) ((z 3)⁻¹ • poleMap cl)).trans ?_
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hz3), mul_add, mul_comm _ η]
      exact add_le_add le_rfl ((le_add_of_nonneg_right
        (Finset.sum_nonneg fun j _ => norm_nonneg _)).trans (hsmall z hz hz3))
    refine (mul_le_mul_of_nonneg_left h hz3.le).trans_eq ?_
    rw [← mul_assoc, mul_inv_cancel₀ hz3.ne', one_mul]
  · refine lt_of_le_of_lt (not_lt.1 fun h => ?_) (lt_min hδ₁ hδ₂)
    have hint := (param_mem_interior_iff hφ.1 hz₀d).2 h
    rw [hz₀, param_coords hxφ, ← ModelWithCorners.compl_boundary] at hint
    exact hint hx

end KapustinWitten

end
