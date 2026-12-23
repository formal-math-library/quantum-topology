/-
The adjoint of the linearised equation along graphs over nondegenerate orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.NearApproximate
import Canon.Lemmas.SeibergWitten.VortexSurface.ChartProducts
import Canon.Lemmas.SeibergWitten.VortexSurface.DualCylinder
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeAnnulus

/-!
# The adjoint equation along a graph over a nondegenerate orbit

Let a part of the zeros of a normal section be a graph over the core of a nondegenerate tube. The
adjoint of the linearised equation can be solved there up to a small error, in a part of the graph
that is longer by a fixed length.

## Main result

* `SeibergWitten.VortexSurface.exists_isNearlyDualSolvable_of_graph`: **the solution**.
-/

open Complex Filter Manifold MeasureTheory Set
open FurtherProofs.MonopoleKnot SeibergWitten.LargeField SeibergWitten.VortexLine
open scoped ComplexConjugate ContDiff Manifold Matrix Quaternion Topology

noncomputable section

namespace SeibergWitten.VortexSurface

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ} {v : ℝ → Y → Fin 3 → ℝ}

/-- Parts of a graph over the core of a tube are charts. -/
private theorem isSurfaceChart_graph {T : LinearTube e} {a : ℂ → ℂ} {J : Set ℝ} (hJ : IsOpen J)
    (ha : ContDiffOn ℝ ∞ a (re ⁻¹' J)) (haT : ∀ z, z.re ∈ J → ‖a z‖ < T.radius ∧
      ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0]) {C : ℝ} (hC : 0 ≤ C)
    (haC : ∀ z, z.re ∈ J → ∀ γ, ‖graphTilt T a z γ‖ ≤ C * ‖γ‖) (c : ℝ) :
    IsSurfaceChart he v (1⁻¹ + (1 + C) * (1 + 1)) {z | z.re ∈ J ∧ z.im ∈ Ioo c (c + T.period)}
      (fun z => (z.re, T (z.im, a z))) (fun _ => pairQuaternion.comp (.inr ℝ ℂ ℂ))
      (fun _ => I • .id ℝ ℂ) (fun _ => -.id ℝ ℂ)
      (fun z => (I / T.period) • coreLoop T (z.im / T.period)) := by
  have hp := T.period_pos
  have hU : IsOpen {z : ℂ | z.re ∈ J ∧ z.im ∈ Ioo c (c + T.period)} :=
    (hJ.preimage continuous_re).inter (isOpen_Ioo.preimage continuous_im)
  have had (z : ℂ) (hz : z.re ∈ J) : DifferentiableAt ℝ a z :=
    (ha.contDiffAt ((hJ.preimage continuous_re).mem_nhds hz)).differentiableAt (by simp)
  refine ⟨hU, fun z hz w hw h => ?_, fun z hz => ?_, fun z hz α β h hα => ?_⟩
  · obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨-, n, h3⟩ := (T.eq_iff (z.im, a z) (w.im, a w) (haT z hz.1).1 (haT w hw.1).1).1 h2
    have h4 : (-1 : ℝ) < n ∧ (n : ℝ) < 1 := by
      constructor <;> nlinarith [hz.2.1, hz.2.2, hw.2.1, hw.2.2]
    have h4 : n = 0 := Int.abs_lt_one_iff.1 (abs_lt.2 (by exact_mod_cast h4))
    exact Complex.ext h1 (by simpa [h4] using h3.symm)
  · obtain ⟨N, hN, hN1, hN2⟩ := exists_isComplexChart_graph (he := he) (B := id) hJ ha haT hU
      differentiableOn_id fun z hz => hz.1
    refine ⟨N, graphCoordinates T a id, graphStructure T a id, hN, hN1 z hz, fun x hx => ?_⟩
    have hxU := hN2 _ hx
    have h3 := curveTerm_graphStructure (T := T) (a := a) (B := id) (z := x)
      ((hN.contDiffOn.contDiffAt (hN.isOpen.mem_nhds hx)).differentiableAt (by simp))
    have h2 : graphCoordinates T a id (x, 0) = (x.re, T (x.im, a x)) := by
      simp [graphCoordinates]
    refine ⟨hxU, h2, fun b => ?_, h3.1.symm, h3.2.1.symm, ?_⟩
    · have h4 := mfderiv_graphCoordinates T a id (x := (x, 0)) differentiableAt_id
        (had x hxU.1) (by simpa using (haT x hxU.1).1) (0, b)
      rw [← h2, h4]
      simp
    · refine ContinuousLinearMap.ext fun b => ?_
      have hp' : (T.period : ℂ) ≠ 0 := ofReal_ne_zero.2 hp.ne'
      rw [h3.2.2, smul_apply, coreLoop_apply, mul_div_cancel₀ _ hp.ne', smul_eq_mul, deriv_id,
        map_one, mul_one]
      field_simp
      rw [I_sq, neg_one_mul, neg_neg]
      rfl
  · have h1 := mfderiv_tube_graph T (had z hz.1) (haT z hz.1).1 α
    have h2 : h = pairQuaternion (α, graphTilt T a z α) :=
      injective_tangentVector he (hα.symm.trans h1)
    rw [h2, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply, ← map_add,
      Prod.mk_add_mk, add_zero]
    have h3 := norm_graph_le (κ := 1) (m := 1) (M := 1) (α := α) (b := β) hC one_pos (by simp)
      (by simp) (w := graphTilt T a z α) (by simpa using haC z hz.1 α)
    simpa using h3

end

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y]
  [BorelSpace Y]

/-- **The adjoint equation along a graph** over the core of a nondegenerate tube can be solved. The
constants depend only on the flow along the core, not on the frame. -/
theorem exists_isNearlyDualSolvable_of_graph {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X] {e₀ : Fin 3 → (x : X) → TangentSpace (𝓡 3) x}
    {T₀ : LinearTube e₀} (hT₀ : T₀.IsNondegenerate) : ∃ N : ℝ, 0 ≤ N ∧ ∀ δ > 0, ∃ L > 0,
      ∀ {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
        {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {Ω Z₀ Z Z' : Set (ℝ × Y)}
        {σ P B : ℝ → Y → ℍ[ℝ]} {d : ℝ} {foot : ℝ × Y → ℝ × Y} {R : ℝ → Y → ℍ[ℝ] →L[ℝ] ℍ[ℝ]}
        {T : LinearTube e} {J J' : Set ℝ} {a : ℂ → ℂ},
        IsCurveSetting he u v Ω σ P B d foot R → T.period = T₀.period → T.radius = T₀.radius →
        T.rotation = T₀.rotation → T.shear = T₀.shear →
        IsOpen J → J'.OrdConnected → J' ⊆ J → ContDiffOn ℝ ∞ a (re ⁻¹' J) →
        (∀ z, a (z + T.period * I) = a z) →
        (∀ z : ℂ, z.re ∈ J → ‖a z‖ < T.radius ∧ ‖fderiv ℝ a z‖ ≤ 1 ∧
          (z.re, T (z.im, a z)) ∈ interior Ω ∧ σ z.re (T (z.im, a z)) = 0 ∧
          ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, a z)), v p.1 p.2 = ![1, 0, 0]) →
        IsClosed Z₀ ∧ Z₀ ⊆ Ω →
        (∀ p ∈ Z, σ p.1 p.2 = 0 → Icc (p.1 - L) (p.1 + L) ⊆ J' ∧ ∃ s, p.2 = T (s, a ⟨p.1, s⟩)) →
        (∀ z : ℂ, z.re ∈ J' → (z.re, T (z.im, a z)) ∈ Z') →
          IsNearlyDualSolvable he u v σ P B d foot (curveRegion σ d foot Z₀)
            (curveRegion σ d foot Z) (curveRegion σ d foot Z') N δ
            {s | IsTestField univ s ∧ ∀ t y, σ t y = 0 → s t y = 0} := by
  obtain ⟨M, hM⟩ := T₀.exists_norm_flow_le
  obtain ⟨C, hC⟩ : ∃ C, C = 1 + |M| * T₀.radius := ⟨_, rfl⟩
  have hC0 : 0 ≤ C := by
    have h1 := T₀.radius_pos
    rw [hC]
    positivity
  have hK : 1 ≤ 1⁻¹ + (1 + C) * (1 + 1) := by
    rw [inv_one]
    nlinarith
  obtain ⟨N, hN, h⟩ := exists_isNearlyDualSolvable_of_cylinder (Y := Y)
    (isSymmetricLoop_coreLoop T₀) (isNondegenerate_coreLoop T₀ hT₀) T₀.period_pos
    (one_le_pow₀ (n := 6) hK)
  refine ⟨N, hN, fun δ hδ => ?_⟩
  obtain ⟨L, hL, h⟩ := h δ hδ
  refine ⟨L, hL, fun {e he u v Ω Z₀ Z Z' σ P B d foot R T J J' a} hS hTp hTr hTn hTs hJ hJ' hJJ ha
    hap hJa hZ₀ hZ hZ' => ?_⟩
  have hloop : coreLoop T₀ = coreLoop T := by
    funext t
    rw [coreLoop, coreLoop, hTp, hTn, hTs]
  rw [hloop, ← hTp] at h
  -- the graph for all times
  obtain ⟨b, hb⟩ : ∃ b, b = (re ⁻¹' J).indicator a := ⟨_, rfl⟩
  have hba (z : ℂ) (hz : z.re ∈ J) : b z = a z := by
    rw [hb, indicator_of_mem (show z ∈ re ⁻¹' J from hz)]
  have hb0 (z : ℂ) (hz : z.re ∉ J) : b z = 0 := by
    rw [hb, indicator_of_notMem (show z ∉ re ⁻¹' J from hz)]
  have hbr (z : ℂ) : ‖b z‖ < T.radius := by
    by_cases hz : z.re ∈ J
    · exact hba z hz ▸ (hJa z hz).1
    · exact hb0 z hz ▸ norm_zero (E := ℂ) ▸ T.radius_pos
  have hFp : Function.Periodic (fun z => (z.re, T (z.im, b z))) (T.period * I) := fun z => by
    have h1 : (z + T.period * I).re = z.re ∧ (z + T.period * I).im = z.im + T.period := by simp
    refine Prod.ext h1.1 ((T.eq_iff _ _ (hbr _) (hbr _)).2 ⟨?_, -1, by simp [h1.2]⟩)
    by_cases hz : z.re ∈ J
    · exact (hba _ (h1.1.symm ▸ hz)).trans ((hap z).trans (hba z hz).symm)
    · exact (hb0 _ (h1.1.symm ▸ hz)).trans (hb0 z hz).symm
  have hbs : ContDiffOn ℝ ∞ b (re ⁻¹' J) := ha.congr hba
  have hbT (z : ℂ) (hz : z.re ∈ J) : ‖b z‖ < T.radius ∧
      ∀ᶠ p : ℝ × Y in 𝓝 (z.re, T (z.im, b z)), v p.1 p.2 = ![1, 0, 0] :=
    ⟨hbr z, hba z hz ▸ (hJa z hz).2.2.2.2⟩
  have hbC (z : ℂ) (hz : z.re ∈ J) (γ : ℂ) : ‖graphTilt T b z γ‖ ≤ C * ‖γ‖ := by
    have h1 : ‖fderiv ℝ b z γ‖ ≤ 1 * ‖γ‖ := by
      rw [EventuallyEq.fderiv_eq (eventually_of_mem ((hJ.preimage continuous_re).mem_nhds hz) hba)]
      exact (fderiv ℝ a z).le_of_opNorm_le (hJa z hz).2.1 γ
    have h2 : ‖flow (T.rotation z.im) (T.shear z.im) (b z)‖ ≤ |M| * T₀.radius := by
      rw [hTn, hTs]
      exact (hM z.im (b z)).2.trans (mul_le_mul (le_abs_self M) (hTr ▸ (hbr z).le)
        (norm_nonneg _) (abs_nonneg M))
    have h3 : ‖(γ.im : ℂ)‖ ≤ ‖γ‖ := by
      rw [norm_real]
      exact abs_im_le_norm γ
    refine (norm_sub_le _ _).trans ?_
    rw [norm_mul, hC, add_mul, mul_comm (|M| * _)]
    exact add_le_add h1 (mul_le_mul h3 h2 (norm_nonneg _) (norm_nonneg _))
  -- its charts
  have hF (c : ℝ) := isSurfaceChart_graph (he := he) hJ hbs hbT hC0 hbC c
  have h0 (c : ℝ) (z : ℂ) (hz : z.re ∈ J ∧ z.im ∈ Ioo c (c + T.period)) :
      (z.re, T (z.im, b z)) ∈ interior Ω ∧ σ z.re (T (z.im, b z)) = 0 :=
    hba z hz.1 ▸ ⟨(hJa z hz.1).2.2.1, (hJa z hz.1).2.2.2.1⟩
  choose k' hk hk' using fun c => (hF c).exists_isCurveChart hS.contMDiff_field hS.field_ne_zero
    hS.contMDiff hS.dotProduct_self hS.isNormalSection hS.isRetraction hS.exists_norm_le hK (h0 c)
  choose α hα using fun c => (hF c).exists_isDualChart hS.contMDiff_field hS.field_ne_zero
    hS.contMDiff hS.exists_norm_pathDerivs_le hS.dotProduct_self hS.isNormalSection hS.isRetraction
    hS.exists_norm_le hK (h0 c) (hk' c)
  refine h hS hJ hJ' hJJ (fun z x => ?_) hk hα hFp (fun z => ?_) (fun z hz => ?_)
    (fun z hz => ?_) hZ₀ (fun p hp hp0 => ?_) fun z hz => ?_
  · have hp := ofReal_ne_zero.2 T.period_pos.ne'
    refine ⟨rfl, rfl, ?_⟩
    rw [smul_apply, smul_eq_mul]
    field_simp
  · simp only [hFp z]
  · exact continuous_re.continuousWithinAt.prodMk (T.contMDiffOn.continuousOn.comp
      (continuous_im.continuousOn.prodMk hbs.continuousOn) (fun z _ => hbr z) z hz)
  · exact ⟨rfl, interior_subset (hba z hz ▸ (hJa z hz).2.2.1)⟩
  · obtain ⟨h1, s, hs⟩ := hZ p hp hp0
    refine ⟨h1, ⟨p.1, s⟩, rfl, Prod.ext rfl ?_⟩
    simp only [hba ⟨p.1, s⟩ (hJJ (h1 ⟨by linarith, by linarith⟩)), hs]
  · simp only [hba z (hJJ hz), hZ' z hz]

end SeibergWitten.VortexSurface
