/-
Radial gauges in the charts of a framed three-manifold, bounded by the curvature.
-/
import Canon.InstantonFloer.Closed.Connection
import Canon.Lemmas.Gauge.RadialGauge.Conjugation
import Canon.Lemmas.Gauge.RadialGauge.Transport
import Canon.Lemmas.Manifold.FrameRadialGauge
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Radial gauges bounded by the curvature

Near every point of a framed three-manifold there are gauges in which the components of a
connection are bounded by a constant that depends on a bound on its curvature alone: in a radial
gauge of a chart a connection is the radial integral of its curvature.

* `FarTopology.InstantonClosed.lieBracket_chartVectorField`: the brackets of the frame in a chart.
* `FarTopology.InstantonClosed.exists_radialGauge_le`: the gauges.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Metric Filter Module InstantonFloer.Closed

noncomputable section

namespace FarTopology.InstantonClosed

section Bracket

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M] {ι : Type*} [Fintype ι] {e : ι → (x : M) → TangentSpace I x}

/-- The structure functions are the coefficients of the brackets of the fields read in a chart. -/
theorem lieBracket_chartVectorField (he : IsLocalFrameOn I E ∞ e univ) (p : M) {y : E}
    (hy : y ∈ (extChartAt I p).target) (i j : ι) :
    VectorField.lieBracket ℝ (Manifold.chartVectorField (e i) p)
        (Manifold.chartVectorField (e j) p) y =
      ∑ k, Manifold.structureFunction he i j k ((extChartAt I p).symm y) •
        Manifold.chartVectorField (E := E) (e k) p y := by
  have hΦ : ContMDiffAt 𝓘(ℝ, E) I ∞ (extChartAt I p).symm y :=
    (contMDiffOn_extChartAt_symm (I := I) (n := ∞) p).contMDiffAt
      ((Manifold.isOpen_extChartAt_target_of_boundaryless p).mem_nhds hy)
  have h2 : minSmoothness ℝ 2 ≤ (∞ : WithTop ℕ∞) := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact ENat.LEInfty.out
  have : IsManifold I (minSmoothness ℝ 2) M := IsManifold.of_le h2
  have hX : ∀ k, MDifferentiableAt I I.tangent
      (fun x => (⟨x, e k x⟩ : TangentBundle I M)) ((extChartAt I p).symm y) := fun k =>
    (he.contMDiffAt isOpen_univ (mem_univ _) k).mdifferentiableAt (by simp)
  have hpull := VectorField.mpullback_mlieBracket (I := 𝓘(ℝ, E)) (I' := I)
    (f := (extChartAt I p).symm) (V := e i) (W := e j) (x₀ := y) (n := ∞) (hX i) (hX j) hΦ h2
  have hE : ∀ Z W : (z : E) → TangentSpace 𝓘(ℝ, E) z,
      VectorField.mlieBracket 𝓘(ℝ, E) Z W = VectorField.lieBracket ℝ Z W := fun Z W => by
    rw [← VectorField.mlieBracketWithin_univ, VectorField.mlieBracketWithin_eq_lieBracketWithin]
    exact VectorField.lieBracketWithin_univ
  refine ((congrFun (hE _ _) y).symm.trans hpull.symm).trans ?_
  simp only [Manifold.chartVectorField, VectorField.mpullback_apply, Manifold.structureFunction]
  conv_lhs => rw [he.coeff_sum_eq (VectorField.mlieBracket I (e i) (e j)) (mem_univ _)]
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => map_smul _ _ _

end Bracket

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o}

/-- A connection form read in the chart at `p`. -/
def chartForm (e : OrientedFrame o) (p : M) (A : Form M) (y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] :=
  (∑ j, (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ).smulRight
    (A j ((extChartAt (𝓡 3) p).symm y))).comp
      (Manifold.frameCoordinateFrame p (ContinuousLinearEquiv.refl ℝ _) e.toFun y).inverse

/-- A smooth form read in a chart is smooth. -/
theorem contDiffOn_chartForm (p : M) {A : Form M}
    (hA : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) :
    ContDiffOn ℝ ∞ (chartForm e p A) (extChartAt (𝓡 3) p).target := by
  refine (ContDiffOn.sum fun j _ => ?_).clm_comp
    (Manifold.contDiffOn_inverse_frameCoordinateFrame e.isFrame fun y hy => hy)
  exact (ContinuousLinearMap.smulRightL ℝ (Fin 3 → ℝ) ℍ[ℝ]
    (ContinuousLinearMap.proj j : (Fin 3 → ℝ) →L[ℝ] ℝ)).contDiff.comp_contDiffOn
      (contMDiffOn_iff_contDiffOn.1 ((hA j).comp_contMDiffOn (contMDiffOn_extChartAt_symm p)))

/-- The form in the chart takes the components as values on the fields. -/
theorem chartForm_apply_field (p : M) (A : Form M) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) p).target) (j : Fin 3) :
    chartForm e p A y (Manifold.chartVectorField (e.toFun j) p y) =
      A j ((extChartAt (𝓡 3) p).symm y) := by
  have h : Manifold.frameCoordinateFrame p (ContinuousLinearEquiv.refl ℝ _) e.toFun y
      (Pi.single j 1) = Manifold.chartVectorField (e.toFun j) p y := by
    rw [Manifold.frameCoordinateFrame_apply]
    simp [Pi.single_apply, Manifold.frameCoordinateField]
  rw [chartForm, ContinuousLinearMap.comp_apply, ← h, (Manifold.isInvertible_frameCoordinateFrame
    (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame hy).inverse_apply_self]
  simp [Pi.single_apply]

/-- **The curvature in a chart**, on the fields of the frame. -/
theorem chartForm_curvature (p : M) {A : Form M}
    (hA : ∀ a, ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (A a)) {y : EuclideanSpace ℝ (Fin 3)}
    (hy : y ∈ (extChartAt (𝓡 3) p).target) (i j : Fin 3) :
    fderiv ℝ (chartForm e p A) y (Manifold.chartVectorField (e.toFun i) p y)
        (Manifold.chartVectorField (e.toFun j) p y) -
      fderiv ℝ (chartForm e p A) y (Manifold.chartVectorField (e.toFun j) p y)
        (Manifold.chartVectorField (e.toFun i) p y) +
      (A i ((extChartAt (𝓡 3) p).symm y) * A j ((extChartAt (𝓡 3) p).symm y) -
        A j ((extChartAt (𝓡 3) p).symm y) * A i ((extChartAt (𝓡 3) p).symm y)) =
    e.deriv i (A j) ((extChartAt (𝓡 3) p).symm y) - e.deriv j (A i) ((extChartAt (𝓡 3) p).symm y) -
      (∑ k, Manifold.structureFunction e.isFrame i j k ((extChartAt (𝓡 3) p).symm y) •
        A k ((extChartAt (𝓡 3) p).symm y)) +
      ⁅A i ((extChartAt (𝓡 3) p).symm y), A j ((extChartAt (𝓡 3) p).symm y)⁆ := by
  set G := chartForm e p A
  set X : Fin 3 → EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) :=
    fun k => Manifold.chartVectorField (e.toFun k) p
  have hT : (extChartAt (𝓡 3) p).target ∈ 𝓝 y :=
    (Manifold.isOpen_extChartAt_target_of_boundaryless p).mem_nhds hy
  have hG : DifferentiableAt ℝ G y :=
    ((contDiffOn_chartForm p hA).contDiffAt hT).differentiableAt (by simp)
  have hX : ∀ k, DifferentiableAt ℝ (X k) y := fun k =>
    ((Manifold.contDiffOn_chartVectorField
      (Manifold.contMDiff_totalSpace_of_isLocalFrameOn e.isFrame k) p).contDiffAt hT).differentiableAt
      (by simp)
  have hd : ∀ k l, fderiv ℝ G y (X k y) (X l y) + G y (fderiv ℝ (X l) y (X k y)) =
      e.deriv k (A l) ((extChartAt (𝓡 3) p).symm y) := by
    intro k l
    have h1 := congrArg (fun T => T (X k y))
      (hG.hasFDerivAt.clm_apply (hX l).hasFDerivAt).fderiv
    have h2 : (fun z => G z (X l z)) =ᶠ[𝓝 y] A l ∘ (extChartAt (𝓡 3) p).symm :=
      eventually_of_mem hT fun z hz => chartForm_apply_field p A hz l
    simp only [h2.fderiv_eq, add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.flip_apply] at h1
    rw [Manifold.fderiv_comp_extChartAt_symm_chartVectorField (e.toFun k) p hy
      ((hA l _).mdifferentiableAt (by simp))] at h1
    exact (add_comm _ _).trans h1.symm
  have hbr : fderiv ℝ (X j) y (X i y) - fderiv ℝ (X i) y (X j y) =
      ∑ k, Manifold.structureFunction e.isFrame i j k ((extChartAt (𝓡 3) p).symm y) • X k y :=
    lieBracket_chartVectorField e.isFrame p hy i j
  have hsum : G y (fderiv ℝ (X j) y (X i y)) - G y (fderiv ℝ (X i) y (X j y)) =
      ∑ k, Manifold.structureFunction e.isFrame i j k ((extChartAt (𝓡 3) p).symm y) •
        A k ((extChartAt (𝓡 3) p).symm y) := by
    rw [← map_sub, hbr, map_sum]
    exact Finset.sum_congr rfl fun k _ => by rw [map_smul, chartForm_apply_field p A hy k]
  rw [← hsum, ← hd i j, ← hd j i, Ring.lie_def]
  abel

/-- A bound on the Hodge dual of the curvature bounds all its values on the frame. -/
theorem norm_curvature_le {A : Form M} {C : ℝ} {x : M} (hC : ∀ a, ‖starCurvature e A a x‖ ≤ C)
    (i j : Fin 3) :
    ‖e.deriv i (A j) x - e.deriv j (A i) x -
      (∑ k, Manifold.structureFunction e.isFrame i j k x • A k x) + ⁅A i x, A j x⁆‖ ≤ C := by
  set F : Fin 3 → Fin 3 → ℍ[ℝ] := fun i j => e.deriv i (A j) x - e.deriv j (A i) x -
    (∑ k, Manifold.structureFunction e.isFrame i j k x • A k x) + ⁅A i x, A j x⁆
  have hs : ∀ i j, F j i = -F i j := fun i j => by
    simp only [F, Manifold.structureFunction_swap e.isFrame j i, neg_smul, Finset.sum_neg_distrib,
      Ring.lie_def]
    abel
  have h : ∀ a : Fin 3, ‖F (a + 1) (a + 2)‖ ≤ C := hC
  have h' : ∀ a : Fin 3, ‖F (a + 2) (a + 1)‖ ≤ C := fun a => by rw [hs, norm_neg]; exact h a
  have h0 : ∀ a, ‖F a a‖ ≤ C := fun a => by
    have h2 : (2 : ℝ) • F a a = 0 := by rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 (hs a a)
    rw [(smul_eq_zero.1 h2).resolve_left two_ne_zero, norm_zero]
    exact (norm_nonneg _).trans (hC 0)
  show ‖F i j‖ ≤ C
  fin_cases i <;> fin_cases j
  exacts [h0 0, h 2, h' 1, h' 2, h0 1, h 0, h 1, h' 0, h0 2]

/-- **Radial gauges.**  Every point has a neighbourhood on which all connections whose curvature
is bounded by `C` have gauges with components bounded by one constant. -/
theorem exists_radialGauge_le (e : OrientedFrame o) (p : M) (C : ℝ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ ∃ K : ℝ, ∀ A : Form M, IsConnection A →
      (∀ a x, ‖starCurvature e A a x‖ ≤ C) → ∃ u : M → ℍ[ℝ],
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ u U ∧ (∀ x ∈ U, ‖u x‖ = 1) ∧
        ∀ a, ∀ x ∈ U, ‖gaugeTransform e u A a x‖ ≤ K := by
  set χ := extChartAt (𝓡 3) p
  set x₀ := χ p
  set b := (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis
  have hT : IsOpen χ.target := Manifold.isOpen_extChartAt_target_of_boundaryless p
  obtain ⟨r, hr, hrT⟩ := nhds_basis_closedBall.mem_iff.1 (hT.mem_nhds (mem_extChartAt_target p))
  have hcpt : IsCompact (closedBall x₀ r) := isCompact_closedBall x₀ r
  -- bounds on the frame read in the chart
  set Ti : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] (Fin 3 → ℝ) := fun y =>
    (Manifold.frameCoordinateFrame p (ContinuousLinearEquiv.refl ℝ _) e.toFun y).inverse
  obtain ⟨D, hD⟩ := hcpt.exists_bound_of_continuousOn
    ((Manifold.contDiffOn_inverse_frameCoordinateFrame (p := p)
      (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame fun y hy => hrT hy).continuousOn)
  choose X hX using fun j => hcpt.exists_bound_of_continuousOn
    ((Manifold.contDiffOn_chartVectorField (Manifold.contMDiff_totalSpace_of_isLocalFrameOn
      e.isFrame j) p).continuousOn.mono hrT)
  set B : ℝ := ∑ i : Fin 3, ∑ j : Fin 3, |D| ^ 2 * |C| with hBdef
  set K : ℝ := (∑ q, ‖Gauge.RadialGauge.coordL b q‖) * (∑ j, |X j|) *
    ((∑ q, ‖Gauge.RadialGauge.coordL b q‖) * r * B) with hKdef
  refine ⟨(chartAt _ p).source ∩ χ ⁻¹' ball x₀ r, isOpen_extChartAt_preimage p isOpen_ball,
    ⟨mem_chart_source _ p, mem_ball_self hr⟩, K, fun A hA hC => ?_⟩
  set G := chartForm e p A
  have hGs := contDiffOn_chartForm (e := e) p fun a => (hA a).1
  have hmem : ∀ {x}, x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r →
      x + x₀ ∈ closedBall x₀ r := fun hx => by
    simpa [mem_closedBall, dist_eq_norm] using (mem_ball_zero_iff.1 hx).le
  -- the connection in coordinates centred at the point
  set A' : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ] := fun x => G (x + x₀)
  have hA's : ContDiffOn ℝ ∞ A' (ball 0 r) :=
    hGs.comp (contDiff_id.add contDiff_const).contDiffOn fun x hx => hrT (hmem hx)
  have hskew : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, ∀ v, star (A' x v) = -A' x v := by
    intro x _ v
    simp only [A', G, chartForm, ContinuousLinearMap.comp_apply, sum_apply,
      ContinuousLinearMap.smulRight_apply, star_sum, Quaternion.star_smul,
      Quaternion.star_eq_neg.2 ((hA _).2 _), smul_neg, Finset.sum_neg_distrib]
  have : StarModule ℝ ℍ[ℝ] := ⟨fun s a => by rw [star_trivial s]; exact Quaternion.star_smul s a⟩
  obtain ⟨u, hu, huu, hrad⟩ := Gauge.RadialGauge.exists_unitary_radial hA's hskew
  set Ab : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun q x => A' x (b q)
  set a : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] :=
    fun q => Gauge.RadialGauge.transformed u (Ab q) (b q)
  have hAb : ∀ q, ContDiffOn ℝ ∞ (Ab q) (ball 0 r) := fun q => hA's.clm_apply contDiffOn_const
  have hus : ContDiffOn ℝ ∞ (fun y => star (u y)) (ball 0 r) :=
    (starL' ℝ : ℍ[ℝ] ≃L[ℝ] ℍ[ℝ]).contDiff.comp_contDiffOn hu
  have ha : ∀ q, ContDiffOn ℝ ∞ (a q) (ball 0 r) := fun q => ((hus.mul (hAb q)).mul hu).add
    (hus.mul ((hu.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const))
  set F : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] := fun s q x =>
    fderiv ℝ (Ab q) x (b s) - fderiv ℝ (Ab s) x (b q) + (Ab s x * Ab q x - Ab q x * Ab s x)
  -- the curvature is bounded
  have hF : ∀ s q, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, ‖F s q x‖ ≤ B := by
    intro s q x hx
    have hy := hrT (hmem hx)
    have hGd : DifferentiableAt ℝ G (x + x₀) :=
      (hGs.contDiffAt (hT.mem_nhds hy)).differentiableAt (by simp)
    have hder : ∀ v w, fderiv ℝ (fun z => A' z v) x w = fderiv ℝ G (x + x₀) w v := fun v w => by
      rw [fderiv_clm_apply (show DifferentiableAt ℝ A' x from
          (differentiableAt_comp_add_right (𝕜 := ℝ) (f := G) x₀).2 hGd) (differentiableAt_const v),
        show fderiv ℝ A' x = fderiv ℝ G (x + x₀) from
          fderiv_comp_add_right (𝕜 := ℝ) (f := G) x₀]
      simp
    have hexp : ∀ v, ∑ i, Ti (x + x₀) v i • Manifold.chartVectorField (e.toFun i) p (x + x₀) = v :=
      fun v => by
        conv_rhs => rw [← (Manifold.isInvertible_frameCoordinateFrame
          (L := ContinuousLinearEquiv.refl ℝ _) e.isFrame hy).self_apply_inverse v,
          Manifold.frameCoordinateFrame_apply]
        simp [Ti, Manifold.frameCoordinateField]
    have hbil : ∀ (T : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) →L[ℝ] ℍ[ℝ]) v w,
        T v w = ∑ i, ∑ j, (Ti (x + x₀) v i * Ti (x + x₀) w j) •
          T (Manifold.chartVectorField (e.toFun i) p (x + x₀))
            (Manifold.chartVectorField (e.toFun j) p (x + x₀)) := fun T v w => by
      conv_lhs => rw [← hexp v, ← hexp w]
      simp only [map_sum, map_smul, sum_apply, smul_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => by
        simp [Finset.smul_sum, smul_smul, mul_comm]
    have hFeq : F s q x = ∑ i, ∑ j, (Ti (x + x₀) (b s) i * Ti (x + x₀) (b q) j) •
        (e.deriv i (A j) (χ.symm (x + x₀)) - e.deriv j (A i) (χ.symm (x + x₀)) -
          (∑ k, Manifold.structureFunction e.isFrame i j k (χ.symm (x + x₀)) •
            A k (χ.symm (x + x₀))) + ⁅A i (χ.symm (x + x₀)), A j (χ.symm (x + x₀))⁆) := by
      set P := (ContinuousLinearMap.mul ℝ ℍ[ℝ]).bilinearComp (G (x + x₀)) (G (x + x₀))
      have h := hbil ((fderiv ℝ G (x + x₀) - (fderiv ℝ G (x + x₀)).flip) + (P - P.flip)) (b s) (b q)
      simp only [P, add_apply, sub_apply, ContinuousLinearMap.flip_apply,
        ContinuousLinearMap.bilinearComp_apply, ContinuousLinearMap.mul_apply'] at h
      simp only [F, Ab, hder, A']
      refine h.trans (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
      rw [chartForm_apply_field p A hy i, chartForm_apply_field p A hy j,
        chartForm_curvature p (fun a => (hA a).1) hy i j]
    rw [hFeq, hBdef]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
    rw [norm_smul, norm_mul, sq]
    refine mul_le_mul (mul_le_mul ?_ ?_ (norm_nonneg _) (abs_nonneg _))
      ((norm_curvature_le (fun a => hC a _) i j).trans (le_abs_self C)) (norm_nonneg _)
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) <;>
    · refine (norm_le_pi_norm _ _).trans (((Ti (x + x₀)).le_opNorm _).trans ?_)
      rw [show ‖b _‖ = 1 by simp [b], mul_one]
      exact (hD _ (hmem hx)).trans (le_abs_self D)
  set F' : Fin 3 → Fin 3 → EuclideanSpace ℝ (Fin 3) → ℍ[ℝ] :=
    fun s q => Gauge.RadialGauge.conj u (F s q)
  have hd : ∀ q, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, DifferentiableAt ℝ (Ab q) x :=
    fun q x hx => ((hAb q).differentiableOn (by simp) x hx).differentiableAt
      (isOpen_ball.mem_nhds hx)
  set γ : ℍ[ℝ] →L[ℝ] ℍ[ℝ] →L[ℝ] ℍ[ℝ] :=
    ContinuousLinearMap.mul ℝ ℍ[ℝ] - (ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip
  have hF' : ∀ s q, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r,
      F' s q x = fderiv ℝ (a q) x (b s) - fderiv ℝ (a s) x (b q) + γ (a s x) (a q x) := by
    intro s q x hx
    have h := Gauge.RadialGauge.curvature_transformed (A := Ab s) (B := Ab q) isOpen_ball
      (hu.of_le (WithTop.coe_le_coe.2 le_top)) (hd s x hx) (hd q x hx) huu hx (b s) (b q)
    simp [F', F, a, γ, h]
  have hF'c : ∀ s q, ContinuousOn (F' s q) (ball 0 r) := fun s q =>
    ((((ha q).continuousOn_fderiv_of_isOpen isOpen_ball (by simp)).clm_apply
        continuousOn_const).sub (((ha s).continuousOn_fderiv_of_isOpen isOpen_ball
        (by simp)).clm_apply continuousOn_const)).add
      ((γ.continuous.comp_continuousOn (ha s).continuousOn).clm_apply (ha q).continuousOn) |>.congr
      (hF' s q)
  have hF'le : ∀ s q, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, ‖F' s q x‖ ≤ B := by
    intro s q x hx
    refine le_of_eq_of_le ?_ (hF s q x hx)
    simp only [F', Gauge.RadialGauge.conj, CStarRing.norm_mul_mem_unitary _ (huu x hx),
      CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem (huu x hx))]
  have hsum : ∀ x v : EuclideanSpace ℝ (Fin 3), A' x v =
      ∑ q, Gauge.RadialGauge.coordL b q v • Ab q x := fun x v => by
    conv_lhs => rw [← b.sum_repr v, map_sum]
    simp [Ab, Gauge.RadialGauge.coordL]
  have hlin : ∀ x v, star (u x) * A' x v * u x + star (u x) * fderiv ℝ u x v =
      ∑ q, Gauge.RadialGauge.coordL b q v • a q x := fun x v => by
    rw [hsum x v, show fderiv ℝ u x v =
      ∑ q, Gauge.RadialGauge.coordL b q v • fderiv ℝ u x (b q) by
        conv_lhs => rw [← b.sum_repr v, map_sum]
        simp [Gauge.RadialGauge.coordL]]
    simp [a, Gauge.RadialGauge.transformed, Finset.mul_sum, Finset.sum_mul, smul_add,
      Finset.sum_add_distrib]
  set S := ∑ q, ‖Gauge.RadialGauge.coordL b q‖
  have hS : ∀ v, ∑ q, |Gauge.RadialGauge.coordL b q v| ≤ S * ‖v‖ := fun v => by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun q _ => (Gauge.RadialGauge.coordL b q).le_opNorm v
  have hB0 : 0 ≤ B := by positivity
  have hale : ∀ q, ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r, ‖a q x‖ ≤ S * r * B := by
    intro q x hx
    rw [Gauge.RadialGauge.eq_radialIntegral_of_radial b γ ha
      (fun z hz => (hlin z z).symm.trans (hrad z hz).2) hF'c hF' q hx,
      Gauge.RadialGauge.radialIntegral]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := S * r * B) fun t ht => ?_).trans
      (by simp)
    rw [uIoc_of_le zero_le_one] at ht
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht.1]
    refine (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans ((norm_sum_le _ _).trans ?_)
    refine (Finset.sum_le_sum (g := fun s => |Gauge.RadialGauge.coordL b s x| * B) fun s _ => ?_).trans
      ?_
    · rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hF'le s q _ (Gauge.RadialGauge.smul_mem_ball hx
        (Ioc_subset_Icc_self ht))) (abs_nonneg _)
    · rw [← Finset.sum_mul]
      refine mul_le_mul_of_nonneg_right ((hS x).trans ?_) hB0
      exact mul_le_mul_of_nonneg_left (mem_ball_zero_iff.1 hx).le (by positivity)
  -- back to the manifold
  have hball : ∀ z ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) p).source ∩ χ ⁻¹' ball x₀ r,
      χ z - x₀ ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) r := fun z hz => by
    simpa [mem_ball_zero_iff, dist_eq_norm] using hz.2
  refine ⟨fun z => u (χ z - x₀), ?_, fun z hz => CStarRing.norm_of_mem_unitary (huu _ (hball z hz)),
    fun j z hz => ?_⟩
  · refine (contMDiffOn_iff_contDiffOn.2
      (hu.comp (contDiff_id.sub contDiff_const).contDiffOn fun y hy => ?_) :
        ContMDiffOn _ _ ∞ (fun y => u (y - x₀)) (ball x₀ r)).comp
      ((contMDiffOn_extChartAt (x := p)).mono fun z hz => hz.1) fun z hz => hz.2
    simpa [mem_ball_zero_iff, dist_eq_norm] using hy
  set x := χ z - x₀ with hxdef
  have hx := hball z hz
  have hxz : x + x₀ = χ z := sub_add_cancel _ _
  have hzs : z ∈ χ.source := by rw [extChartAt_source]; exact hz.1
  have hy : χ z ∈ χ.target := χ.map_source hzs
  have hzy : χ.symm (χ z) = z := χ.left_inv hzs
  have hux : DifferentiableAt ℝ u x :=
    (hu.differentiableOn (by simp) x hx).differentiableAt (isOpen_ball.mem_nhds hx)
  have humz : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun z => u (χ z - x₀)) z :=
    (hux.comp (χ z) (differentiableAt_id.sub_const x₀) |>.mdifferentiableAt).comp z
      ((contMDiffAt_extChartAt' (x := p) (n := ∞) hz.1).mdifferentiableAt (by simp))
  have hder : e.deriv j (fun z => u (χ z - x₀)) z =
      fderiv ℝ u x (Manifold.chartVectorField (e.toFun j) p (χ z)) := by
    have h := Manifold.fderiv_comp_extChartAt_symm_chartVectorField (e.toFun j) p hy
      (h := fun z => u (χ z - x₀)) (by rw [hzy]; exact humz)
    rw [hzy] at h
    have hev : ((fun z => u (χ z - x₀)) ∘ χ.symm) =ᶠ[𝓝 (χ z)] fun y => u (y - x₀) :=
      eventually_of_mem (hT.mem_nhds hy) fun y hy => by simp [χ.right_inv hy]
    rw [hev.fderiv_eq, fderiv_comp_sub] at h
    exact h.symm
  have hAz : A j z = A' x (Manifold.chartVectorField (e.toFun j) p (χ z)) := by
    simp only [A', G, hxz, chartForm_apply_field p A hy j, χ, hzy]
  have hinv : (u x)⁻¹ = star (u x) :=
    (eq_inv_of_mul_eq_one_left (Unitary.mem_iff.1 (huu x hx)).1).symm
  have hg : gaugeTransform e (fun z => u (χ z - x₀)) A j z =
      ∑ q, Gauge.RadialGauge.coordL b q (Manifold.chartVectorField (e.toFun j) p (χ z)) •
        a q x := by
    simp only [gaugeTransform, hder, ← hxdef, hinv, hAz, hlin]
  rw [hg]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun q =>
    |Gauge.RadialGauge.coordL b q (Manifold.chartVectorField (e.toFun j) p (χ z))| * (S * r * B))
    fun q _ => ?_).trans ?_)
  · rw [norm_smul]
    exact mul_le_mul_of_nonneg_left (hale q x hx) (abs_nonneg _)
  · rw [← Finset.sum_mul, hKdef]
    refine mul_le_mul_of_nonneg_right ((hS _).trans (mul_le_mul_of_nonneg_left ?_ (by positivity)))
      (by positivity)
    exact ((hX j _ (ball_subset_closedBall hz.2)).trans (le_abs_self _)).trans
      (Finset.single_le_sum (f := fun j => |X j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j))

end FarTopology.InstantonClosed

end
