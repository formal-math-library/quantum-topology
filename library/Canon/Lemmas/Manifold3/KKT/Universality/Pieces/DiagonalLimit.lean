/-
The values of a propagator at pairs of points tending to one point.
-/
import Canon.Lemmas.Manifold3.KKT.Transport.Propagator

/-!
# A propagator near the diagonal

Evaluated on a vector at the first point and a vector at the second, a propagator is bounded, in a
chart, by a multiple of the product of their lengths over the squared distance of the points.  At
pairs whose rescaled difference converges it tends, rescaled, to the solid angle of the limit.

## Main results

* `Manifold.IsPropagator.exists_pairValue_le`: the bound.
* `Manifold.IsPropagator.tendsto_pairValue`: the limit.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- The value of a two-form on pairs, at the points with coordinates `z` and `z'` in the chart at
`x₀`, on the vector with coordinates `a` at the first and `b` at the second. -/
def pairValue (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ) (x₀ : M)
    (z z' a b : E₃) : ℝ :=
  η ((extChartAt (𝓡 3) x₀).symm z, (extChartAt (𝓡 3) x₀).symm z')
    ![(mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm z a, 0),
      (0, mfderiv (𝓡 3) (𝓡 3) (extChartAt (𝓡 3) x₀).symm z' b)]

/-- The domain of the polar map in the chart at `x₀`, without the point at infinity. -/
def finitePolarDomain (e : E₃ → M) (x₀ : M) : Set (E₃ × ℝ × E₃) :=
  polarDomain x₀ ∩ {q | (extChartAt (𝓡 3) x₀).symm (polarMap q).1 ≠ e 0 ∧
    (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0}

/-- The linear form of the frame at a point. -/
def frameCoordinates (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x₀ : M) : E₃ →L[ℝ] E₃ :=
  LinearMap.toContinuousLinearMap (show E₃ →ₗ[ℝ] E₃ from (τ x₀).symm.toLinearMap)

/-- The direction in the frame at the centre of the chart. -/
theorem framedDirection_self (τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p) (x₀ : M) (v : E₃) :
    framedDirection x₀ τ (extChartAt (𝓡 3) x₀ x₀, v) = frameCoordinates τ x₀ v := by
  show (τ ((extChartAt (𝓡 3) x₀).symm (extChartAt (𝓡 3) x₀ x₀))).symm
    (tangentCoordChange (𝓡 3) x₀ ((extChartAt (𝓡 3) x₀).symm (extChartAt (𝓡 3) x₀ x₀))
      ((extChartAt (𝓡 3) x₀).symm (extChartAt (𝓡 3) x₀ x₀)) v) = _
  rw [extChartAt_to_inv, tangentCoordChange_self (mem_extChartAt_source x₀)]
  rfl

namespace IsPropagator

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {x₀ : M}

/-- The extension of the propagator over the polar coordinates, with its values on vectors
horizontal in each point and its boundary value at the centre of the chart. -/
theorem exists_polarExtension [T2Space M] (hη : IsPropagator o e r τ η) (hx₀ : x₀ ≠ e 0) :
    ∃ F : E₃ × ℝ × E₃ → (E₃ × ℝ × E₃) [⋀^Fin 2]→L[ℝ] ℝ,
      ContinuousOn F (finitePolarDomain e x₀) ∧
      (∀ z z' a b : E₃, ∀ t : ℝ, 0 < t → (z, t, t⁻¹ • (z' - z)) ∈ finitePolarDomain e x₀ →
        pairValue η x₀ z z' a b =
          F (z, t, t⁻¹ • (z' - z)) ![(a, 0, -(t⁻¹ • a)), (0, 0, t⁻¹ • b)]) ∧
      ∀ v a b : E₃, v ≠ 0 →
        F (extChartAt (𝓡 3) x₀ x₀, 0, v) ![(0, 0, a), (0, 0, b)] =
          solidAngleForm (frameCoordinates τ x₀ v)
            ![frameCoordinates τ x₀ a, frameCoordinates τ x₀ b] := by
  obtain ⟨F, hF, hint, hface⟩ := (hη.2.2.2.2.1 x₀).1
  refine ⟨F, hF.continuousOn, fun z z' a b t ht hq => ?_, fun v a b hv => ?_⟩
  · set ψ := (extChartAt (𝓡 3) x₀).symm with hψ
    set q : E₃ × ℝ × E₃ := (z, t, t⁻¹ • (z' - z)) with hqdef
    have hz' : z + t • t⁻¹ • (z' - z) = z' := by
      rw [smul_smul, mul_inv_cancel₀ ht.ne', one_smul, add_sub_cancel]
    have hd1 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (polarMap q).1 :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq.1.1)).mdifferentiableAt (by simp)
    have hd2 : MDifferentiableAt (𝓡 3) (𝓡 3) ψ (polarMap q).2 :=
      ((contMDiffOn_extChartAt_symm (n := ∞) x₀).contMDiffAt
        ((isOpen_extChartAt_target x₀).mem_nhds hq.1.2.1)).mdifferentiableAt (by simp)
    have hp1 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => (polarMap q).1)
        (ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃)) q := hasFDerivAt_fst
    have hp2 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => (polarMap q).2)
        (ContinuousLinearMap.fst ℝ E₃ (ℝ × E₃) +
          (q.2.1 • ((ContinuousLinearMap.snd ℝ ℝ E₃).comp (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) +
            ((ContinuousLinearMap.fst ℝ ℝ E₃).comp
              (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))).smulRight q.2.2)) q :=
      have h1 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => q.2.1) ((ContinuousLinearMap.fst ℝ ℝ E₃).comp
          (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) q :=
        HasFDerivAt.comp (g := Prod.fst) q hasFDerivAt_fst hasFDerivAt_snd
      have h2 : HasFDerivAt (fun q : E₃ × ℝ × E₃ => q.2.2) ((ContinuousLinearMap.snd ℝ ℝ E₃).comp
          (ContinuousLinearMap.snd ℝ E₃ (ℝ × E₃))) q :=
        HasFDerivAt.comp (g := Prod.snd) q hasFDerivAt_snd hasFDerivAt_snd
      hasFDerivAt_fst.add (h1.smul h2)
    have hQ := (hd1.hasMFDerivAt.comp q hp1.hasMFDerivAt).prodMk
      (hd2.hasMFDerivAt.comp q hp2.hasMFDerivAt)
    rw [hint q hq fun _ => ht]
    show η (ψ z, ψ z') _ = η (ψ z, ψ (z + t • t⁻¹ • (z' - z))) fun i => mfderiv 𝓘(ℝ, E₃ × ℝ × E₃)
      ((𝓡 3).prod (𝓡 3)) (fun q => (ψ (polarMap q).1, ψ (polarMap q).2)) q
        ((![(a, 0, -(t⁻¹ • a)), (0, 0, t⁻¹ • b)] : Fin 2 → E₃ × ℝ × E₃) i)
    erw [hQ.mfderiv]
    have hq2 : (polarMap q).2 = z' := hz'
    rw [hz']
    congr 1
    funext i
    fin_cases i
    · refine Prod.ext rfl ?_
      show (0 : E₃) = mfderiv (𝓡 3) (𝓡 3) ψ (polarMap q).2
        (a + (t • -(t⁻¹ • a) + (0 : ℝ) • q.2.2))
      rw [zero_smul, add_zero, smul_neg, smul_smul, mul_inv_cancel₀ ht.ne', one_smul,
        add_neg_cancel]
      exact (map_zero (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) ψ (polarMap q).2)).symm
    · refine Prod.ext ?_ ?_
      · exact (map_zero (show E₃ →L[ℝ] E₃ from mfderiv (𝓡 3) (𝓡 3) ψ (polarMap q).1)).symm
      · show mfderiv (𝓡 3) (𝓡 3) ψ z' b = mfderiv (𝓡 3) (𝓡 3) ψ (polarMap q).2
          ((0 : E₃) + (t • t⁻¹ • b + (0 : ℝ) • q.2.2))
        rw [zero_smul, add_zero, zero_add, smul_smul, mul_inv_cancel₀ ht.ne', one_smul, hq2]
  · set z₀ := extChartAt (𝓡 3) x₀ x₀ with hz₀
    set q : E₃ × ℝ × E₃ := (z₀, 0, v) with hq
    have hpol : (polarMap q).2 = z₀ := by simp [polarMap, q]
    have hψ : (extChartAt (𝓡 3) x₀).symm z₀ = x₀ := extChartAt_to_inv x₀
    have hqm : q ∈ finitePolarDomain e x₀ :=
      ⟨⟨mem_extChartAt_target x₀, by rw [hpol]; exact mem_extChartAt_target x₀, le_refl (0 : ℝ),
        hv⟩, by show (extChartAt (𝓡 3) x₀).symm z₀ ≠ e 0; rw [hψ]; exact hx₀,
        by show (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0; rw [hpol, hψ]; exact hx₀⟩
    rw [hface 0 q hqm rfl (0, 0, a) (0, 0, b) rfl rfl]
    set G : E₃ × ℝ × E₃ → E₃ := fun q => framedDirection x₀ τ (q.1, q.2.2) with hG
    have hG' : DifferentiableAt ℝ G q :=
      ((contDiffAt_framedDirection isOpen_compl_singleton hη.1.2.2.2.1 x₀
        (w := (z₀, v)) (mem_extChartAt_target x₀)
        (by show (extChartAt (𝓡 3) x₀).symm z₀ ≠ e 0; rw [hψ]; exact hx₀)).comp q
          (f := fun q : E₃ × ℝ × E₃ => (q.1, q.2.2))
          (contDiffAt_fst.prodMk (contDiffAt_snd.snd))).differentiableAt (by simp)
    have hlin : ∀ c : E₃, fderiv ℝ G q (0, 0, c) = frameCoordinates τ x₀ c := fun c => by
      have h1 : HasDerivAt (fun s : ℝ => q + s • ((0, 0, c) : E₃ × ℝ × E₃)) (0, 0, c) 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((0, 0, c) : E₃ × ℝ × E₃)).const_add q
      have h2 : HasDerivAt (fun s : ℝ => G (q + s • ((0, 0, c) : E₃ × ℝ × E₃)))
          (fderiv ℝ G q (0, 0, c)) 0 :=
        (hG'.hasFDerivAt.comp_hasDerivAt_of_eq 0 h1 (by simp))
      have h3 : (fun s : ℝ => G (q + s • ((0, 0, c) : E₃ × ℝ × E₃))) =
          fun s => frameCoordinates τ x₀ v + s • frameCoordinates τ x₀ c := by
        funext s
        rw [← map_smul, ← map_add, ← framedDirection_self]
        simp [G, q, z₀]
      rw [h3] at h2
      have h4 := ((hasDerivAt_id (0 : ℝ)).smul_const (frameCoordinates τ x₀ c)).const_add
        (frameCoordinates τ x₀ v)
      simp only [id, one_smul] at h4
      exact h2.unique h4
    rw [hlin, hlin]
    show solidAngleForm (framedDirection x₀ τ (z₀, v)) _ = _
    rw [framedDirection_self]

variable [T2Space M] (hη : IsPropagator o e r τ η) (hx₀ : x₀ ≠ e 0)
include hη hx₀

/-- **The bound near the diagonal.** -/
theorem exists_pairValue_le :
    ∃ ρ C : ℝ, 0 < ρ ∧ ∀ z ∈ closedBall (extChartAt (𝓡 3) x₀ x₀) ρ,
      ∀ z' ∈ closedBall (extChartAt (𝓡 3) x₀ x₀) ρ, z ≠ z' → ∀ a b : E₃,
        |pairValue η x₀ z z' a b| ≤ C * (‖a‖ * ‖b‖) / ‖z' - z‖ ^ 2 := by
  obtain ⟨F, hF, hval, -⟩ := hη.exists_polarExtension hx₀
  set z₀ := extChartAt (𝓡 3) x₀ x₀ with hz₀
  obtain ⟨ρ₀, hρ₀, hρ⟩ : ∃ ρ > 0, ∀ z ∈ closedBall z₀ ρ, z ∈ (extChartAt (𝓡 3) x₀).target ∧
      (extChartAt (𝓡 3) x₀).symm z ≠ e 0 := by
    have h1 : ∀ᶠ z in 𝓝 z₀, z ∈ (extChartAt (𝓡 3) x₀).target ∧
        (extChartAt (𝓡 3) x₀).symm z ≠ e 0 :=
      ((isOpen_extChartAt_target x₀).eventually_mem (mem_extChartAt_target x₀)).and
        ((continuousAt_extChartAt_symm x₀).eventually_ne (by rw [extChartAt_to_inv]; exact hx₀))
    exact (nhds_basis_closedBall.eventually_iff).1 h1
  set ρ : ℝ := min ρ₀ (1 / 2)
  have hρb : closedBall z₀ ρ ⊆ closedBall z₀ ρ₀ := closedBall_subset_closedBall (min_le_left _ _)
  set K : Set (E₃ × ℝ × E₃) := closedBall z₀ ρ ×ˢ Icc (0 : ℝ) 1 ×ˢ sphere (0 : E₃) 1 ∩
    {q | (polarMap q).2 ∈ closedBall z₀ ρ} with hK
  have hKc : IsCompact K := by
    refine ((isCompact_closedBall _ _).prod (isCompact_Icc.prod (isCompact_sphere _ _))).inter_right ?_
    exact isClosed_closedBall.preimage (continuous_fst.add ((continuous_snd.fst).smul continuous_snd.snd))
  have hKd : K ⊆ finitePolarDomain e x₀ := by
    rintro q ⟨⟨hq1, hq2, hq3⟩, hq4⟩
    exact ⟨⟨(hρ _ (hρb hq1)).1, (hρ _ (hρb hq4)).1, hq2.1, ne_of_mem_sphere hq3 one_ne_zero⟩,
      (hρ _ (hρb hq1)).2, (hρ _ (hρb hq4)).2⟩
  obtain ⟨B, hB⟩ := hKc.exists_bound_of_continuousOn (hF.mono hKd)
  refine ⟨ρ, max B 0, lt_min hρ₀ (by norm_num), fun z hz z' hz' hne a b => ?_⟩
  set t := ‖z' - z‖ with ht
  have ht0 : 0 < t := norm_pos_iff.2 (sub_ne_zero.2 hne.symm)
  have ht1 : t ≤ 1 := by
    have h := dist_triangle_right z' z z₀
    rw [dist_eq_norm] at h
    linarith [mem_closedBall.1 hz, mem_closedBall.1 hz', min_le_right ρ₀ (1 / 2 : ℝ)]
  have hq : (z, t, t⁻¹ • (z' - z)) ∈ K := by
    refine ⟨⟨hz, ⟨ht0.le, ht1⟩, ?_⟩, ?_⟩
    · rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg ht0.le, ← ht,
        inv_mul_cancel₀ ht0.ne']
    · show z + t • t⁻¹ • (z' - z) ∈ closedBall z₀ ρ
      rwa [smul_smul, mul_inv_cancel₀ ht0.ne', one_smul, add_sub_cancel]
  rw [hval z z' a b t ht0 (hKd hq), ← Real.norm_eq_abs]
  refine (ContinuousAlternatingMap.le_opNorm _ _).trans ?_
  rw [Fin.prod_univ_two]
  have ha : ‖((a, 0, -(t⁻¹ • a)) : E₃ × ℝ × E₃)‖ ≤ t⁻¹ * ‖a‖ := by
    simp only [Prod.norm_def, norm_zero, norm_neg, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    refine max_le ?_ (max_le (by positivity) le_rfl)
    exact le_mul_of_one_le_left (norm_nonneg a) (one_le_inv_iff₀.2 ⟨ht0, ht1⟩)
  have hb : ‖((0, 0, t⁻¹ • b) : E₃ × ℝ × E₃)‖ ≤ t⁻¹ * ‖b‖ := by
    simp only [Prod.norm_def, norm_zero, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 ht0.le)]
    exact max_le (by positivity) (max_le (by positivity) le_rfl)
  calc ‖F (z, t, t⁻¹ • (z' - z))‖ * (‖((a, 0, -(t⁻¹ • a)) : E₃ × ℝ × E₃)‖ *
        ‖((0, 0, t⁻¹ • b) : E₃ × ℝ × E₃)‖)
      ≤ max B 0 * ((t⁻¹ * ‖a‖) * (t⁻¹ * ‖b‖)) := by
        refine mul_le_mul ((hB _ hq).trans (le_max_left _ _)) ?_ (by positivity) (le_max_right _ _)
        exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
    _ = max B 0 * (‖a‖ * ‖b‖) / t ^ 2 := by rw [div_eq_mul_inv, ← inv_pow]; ring

/-- **The limit at pairs with converging rescaled difference.** -/
theorem tendsto_pairValue {ι : Type*} {l : Filter ι} {t : ι → ℝ} {z z' a b : ι → E₃}
    {v A B : E₃} (ht : Tendsto t l (𝓝[>] 0))
    (hz : Tendsto z l (𝓝 (extChartAt (𝓡 3) x₀ x₀)))
    (hv : Tendsto (fun n => (t n)⁻¹ • (z' n - z n)) l (𝓝 v)) (hv0 : v ≠ 0)
    (ha : Tendsto a l (𝓝 A)) (hb : Tendsto (fun n => (t n)⁻¹ • b n) l (𝓝 B)) :
    Tendsto (fun n => t n * pairValue η x₀ (z n) (z' n) (a n) (b n)) l
      (𝓝 (solidAngleForm (frameCoordinates τ x₀ v)
        ![frameCoordinates τ x₀ (-A), frameCoordinates τ x₀ B])) := by
  obtain ⟨F, hF, hval, hbd⟩ := hη.exists_polarExtension hx₀
  set z₀ := extChartAt (𝓡 3) x₀ x₀ with hz₀
  rw [← hbd v (-A) B hv0]
  set Q : ι → E₃ × ℝ × E₃ := fun n => (z n, t n, (t n)⁻¹ • (z' n - z n)) with hQ
  have ht0 : Tendsto t l (𝓝 0) := ht.mono_right nhdsWithin_le_nhds
  have hQt : Tendsto Q l (𝓝 (z₀, 0, v)) := hz.prodMk_nhds (ht0.prodMk_nhds hv)
  have hψ : (extChartAt (𝓡 3) x₀).symm z₀ = x₀ := extChartAt_to_inv x₀
  have hev : ∀ᶠ q in 𝓝 ((z₀, 0, v) : E₃ × ℝ × E₃), q.1 ∈ (extChartAt (𝓡 3) x₀).target ∧
      (polarMap q).2 ∈ (extChartAt (𝓡 3) x₀).target ∧ q.2.2 ≠ 0 ∧
      (extChartAt (𝓡 3) x₀).symm q.1 ≠ e 0 ∧
      (extChartAt (𝓡 3) x₀).symm (polarMap q).2 ≠ e 0 := by
    have hc : Continuous fun q : E₃ × ℝ × E₃ => (polarMap q).2 :=
      continuous_fst.add ((continuous_snd.fst).smul continuous_snd.snd)
    have h0 : (polarMap ((z₀, 0, v) : E₃ × ℝ × E₃)).2 = z₀ := by simp [polarMap]
    have h1 : ContinuousAt (extChartAt (𝓡 3) x₀).symm z₀ := continuousAt_extChartAt_symm x₀
    have h2 : ContinuousAt (fun q : E₃ × ℝ × E₃ => (extChartAt (𝓡 3) x₀).symm q.1) (z₀, 0, v) :=
      ContinuousAt.comp (g := (extChartAt (𝓡 3) x₀).symm) (f := Prod.fst)
        (show ContinuousAt (extChartAt (𝓡 3) x₀).symm ((z₀, 0, v) : E₃ × ℝ × E₃).1 from h1)
        continuousAt_fst
    have h3 : ContinuousAt (fun q : E₃ × ℝ × E₃ => (extChartAt (𝓡 3) x₀).symm (polarMap q).2)
        (z₀, 0, v) :=
      ContinuousAt.comp (g := (extChartAt (𝓡 3) x₀).symm) (by rw [h0]; exact h1) hc.continuousAt
    refine (continuousAt_fst.eventually_mem ((isOpen_extChartAt_target x₀).mem_nhds
      (mem_extChartAt_target x₀))).and ((hc.continuousAt.eventually_mem
        ((isOpen_extChartAt_target x₀).mem_nhds (by rw [h0]; exact mem_extChartAt_target x₀))).and
      ((continuous_snd.snd.continuousAt.eventually_ne hv0).and
      ((h2.eventually_ne ?_).and (h3.eventually_ne ?_))))
    · show (extChartAt (𝓡 3) x₀).symm z₀ ≠ e 0
      rw [hψ]; exact hx₀
    · show (extChartAt (𝓡 3) x₀).symm (polarMap ((z₀, 0, v) : E₃ × ℝ × E₃)).2 ≠ e 0
      rw [h0, hψ]; exact hx₀
  have hdom : ∀ᶠ n in l, 0 < t n ∧ Q n ∈ finitePolarDomain e x₀ := by
    filter_upwards [hQt.eventually hev, ht self_mem_nhdsWithin] with n hn hn0
    exact ⟨hn0, ⟨hn.1, hn.2.1, le_of_lt (mem_Ioi.1 hn0), hn.2.2.1⟩, hn.2.2.2.1, hn.2.2.2.2⟩
  have hmem : ((z₀, 0, v) : E₃ × ℝ × E₃) ∈ finitePolarDomain e x₀ := by
    obtain ⟨h1, h2, h3, h4, h5⟩ := hev.self_of_nhds
    exact ⟨⟨h1, h2, le_refl (0 : ℝ), h3⟩, h4, h5⟩
  have hFt : Tendsto (fun n => F (Q n)) l (𝓝 (F (z₀, 0, v))) :=
    (hF _ hmem).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hQt, hdom.mono fun n hn => hn.2⟩)
  have hvec : Tendsto (fun n => (![(t n • a n, 0, -(a n)), (0, 0, (t n)⁻¹ • b n)] :
      Fin 2 → E₃ × ℝ × E₃)) l (𝓝 ![(0, 0, -A), (0, 0, B)]) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    fin_cases i
    · have h1 : Tendsto (fun n => t n • a n) l (𝓝 0) := by simpa using ht0.smul ha
      exact h1.prodMk_nhds (tendsto_const_nhds.prodMk_nhds ha.neg)
    · exact tendsto_const_nhds.prodMk_nhds (tendsto_const_nhds.prodMk_nhds hb)
  refine ((continuous_eval.tendsto _).comp (hFt.prodMk_nhds hvec)).congr' ?_
  filter_upwards [hdom] with n ⟨hn0, hn⟩
  rw [hval (z n) (z' n) (a n) (b n) (t n) hn0 hn]
  show F (Q n) _ = t n * F (Q n) _
  have h := (F (Q n)).toAlternatingMap.map_vecCons_smul ![((0 : E₃), (0 : ℝ), (t n)⁻¹ • b n)] (t n)
    ((a n, 0, -((t n)⁻¹ • a n)) : E₃ × ℝ × E₃)
  refine Eq.trans (congrArg (F (Q n)) ?_) (h.trans (smul_eq_mul ..))
  funext i
  fin_cases i
  · simp [smul_smul, mul_inv_cancel₀ hn0.ne']
  · rfl

end IsPropagator

end Manifold

end
