/-
The joined representatives of a gluing at the seam.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedData
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamSpan
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SideLeg

/-!
# The joined representatives at the seam

When the propagators of the pieces have unit flux through the seam, every representative joined
from those of the pieces is two-sided at each seam point: it tends from both sides, on tangential
vectors, to the representative on the seam of the piece it comes from.  Given there that value, it
is regular along the seam with every combination of them as differential.

## Main definitions

* `QuantisationTheory.BVBFV.HasUnitFlux`: the fluxes through the seam are one.
* `QuantisationTheory.BVBFV.joinedFaceA`, `joinedFaceB`: the values on the seam.
* `QuantisationTheory.BVBFV.IsSeamValued`: the joined forms have these values.

## Main results

* `QuantisationTheory.BVBFV.exists_seamCharts_joined`: the joined forms are two-sided.

This file contains lemmas and auxiliary definitions only.
-/

open MeasureTheory Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV
open FieldTheoryResults.BVBFV (transposeForm)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n q : ℕ} {P₁ P₂ P : PolarisedManifold n} (G : BoundaryGluing P₁ P₂ P)
  {gf₁ : GaugeFixing P₁} {gf₂ : GaugeFixing P₂} (c₁ : ResidualBases gf₁) (c₂ : ResidualBases gf₂)

/-- **Unit flux through the seam**: in collar coordinates the second propagator, and the first with
its points exchanged, integrate to one over the half spheres at seam points. -/
structure HasUnitFlux (B : G.S × ℝ → P.M) (g₁ : GaugeFixing P₁) (g₂ : GaugeFixing P₂) : Prop where
  fst : ∀ {s₀ : G.S} {Φ O W T A}, IsSideLeg (G.fold ∘ Sum.inl) B s₀ 1 (seamPointFst G)
      (transposeForm g₁.propagator) Φ O W T A → ∀ a ∈ W,
    seamParameterSign G.seamOrientation s₀ id a *
      (∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = 1
  snd : ∀ {s₀ : G.S} {Φ O W T A}, IsSideLeg (G.fold ∘ Sum.inr) B s₀ (-1) (seamPointSnd G)
      g₂.propagator Φ O W T A → ∀ a ∈ W,
    seamParameterSign G.seamOrientation s₀ id a * ((-1) ^ n *
      ∫ b : EuclideanSpace ℝ (Fin n), (‖polarPoint 1 b‖ ^ n)⁻¹ *
        A (a, 0, ‖polarPoint 1 b‖⁻¹ • polarPoint 1 b)
          fun i => ((0 : PointVector n), EuclideanSpace.single i (1 : ℝ))) = 1

/-- The value on the seam of a joined `A`-representative. -/
def joinedFaceA : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (s : G.S) →
    TangentSpace (𝓡 n) s [⋀^Fin (joinedDegree c₁ c₂ R)]→L[ℝ] ℝ
  | .inl r => Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chi r)
  | .inr _ => fun _ => 0

/-- The value on the seam of a joined `B`-representative. -/
def joinedFaceB : (R : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (s : G.S) →
    TangentSpace (𝓡 n) s [⋀^Fin (n + 1 - joinedDegree c₁ c₂ R)]→L[ℝ] ℝ
  | .inl _ => fun _ => 0
  | .inr r => Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chiDual r)

/-- **The values on the seam.** -/
structure IsSeamValued (p : P.M → G.S)
    (chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ)
    (chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
      TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ) : Prop where
  chi_seam : ∀ R s, chi R (G.seam s) =
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡 n) p (joinedFaceA G c₁ c₂ R) (G.seam s)
  chiDual_seam : ∀ R s, chiDual R (G.seam s) =
    Manifold.pullback (𝓡∂ (n + 1)) (𝓡 n) p (joinedFaceB G c₁ c₂ R) (G.seam s)

omit c₁ c₂ in
/-- An `A`-form of the second piece vanishes on the seam. -/
theorem pullback_seamPointSnd_eq_zero
    {χ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ y ∈ P₂.aPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P₂.incl χ y = 0) :
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) χ = 0 := by
  funext s
  refine (Manifold.BoundaryKernel.pullback_comp_apply (P₂.smooth_incl.mdifferentiableAt (by simp))
    ((G.seam₂_spec.1 s).mdifferentiableAt (by simp)) χ).trans ?_
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [h _ (G.seam₂_spec.2.2.2.2 (mem_range_self s))]
  rfl

omit c₁ c₂ in
/-- A `B`-form of the first piece vanishes on the seam. -/
theorem pullback_seamPointFst_eq_zero
    {χ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin q]→L[ℝ] ℝ}
    (h : ∀ y ∈ P₁.bPart, Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) P₁.incl χ y = 0) :
    Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) χ = 0 := by
  funext s
  refine (Manifold.BoundaryKernel.pullback_comp_apply (P₁.smooth_incl.mdifferentiableAt (by simp))
    ((G.seam₁_spec.1 s).mdifferentiableAt (by simp)) χ).trans ?_
  refine ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans ?_
  rw [h _ (G.seam₁_spec.2.2.2.2 (mem_range_self s))]
  rfl

omit c₁ c₂ in
/-- A form on the seam is the pull-back by a chart of its reading. -/
theorem pullback_chart_formInChartB {V : Set P.M} {p : P.M → G.S} {y : P.M} {s₀ : G.S}
    (hV : IsOpen V) (hp : ContMDiffOn (𝓡∂ (n + 1)) (𝓡 n) ∞ p V) (hy : y ∈ V)
    (hs : p y ∈ (extChartAt (𝓡 n) s₀).source)
    (β : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin q]→L[ℝ] ℝ) :
    Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n) (fun y => extChartAt (𝓡 n) s₀ (p y))
        (Manifold.formInChartB (𝓡 n) s₀ β) y =
      Manifold.pullback (𝓡∂ (n + 1)) (𝓡 n) p β y := by
  set e₀ := extChartAt (𝓡 n) s₀
  refine (Manifold.BoundaryKernel.pullback_comp_apply (I := 𝓡∂ (n + 1))
    (g := e₀) (f := p) (mdifferentiableAt_extChartAt (by simpa [e₀] using hs))
    ((hp.contMDiffAt (hV.mem_nhds hy)).mdifferentiableAt (by simp)) _).trans
    (Manifold.BoundaryKernel.pullback_congr_apply (ContinuousAlternatingMap.ext fun v => ?_))
  refine (Manifold.pullback_apply _ _ _ _).trans ?_
  simp only [Manifold.formInChartB]
  have hchart : p y ∈ (chartAt (SeamVector n) s₀).source := by simpa [e₀] using hs
  rw [show e₀.symm (e₀ (p y)) = p y from e₀.left_inv hs]
  refine congrArg (β (p y)) (funext fun i => ?_)
  refine (congrArg (tangentCoordChange (𝓡 n) s₀ (p y) (p y))
    (DFunLike.congr_fun (Manifold.mfderiv_extChartAt_eq_tangentCoordChange hchart) (v i))).trans ?_
  exact (tangentCoordChange_comp
    ⟨⟨mem_extChartAt_source (p y), hs⟩, mem_extChartAt_source (p y)⟩).trans
      (tangentCoordChange_self (mem_extChartAt_source (p y)))

variable {V : Set P.M} {B : G.S × ℝ → P.M} {p : P.M → G.S} {t : P.M → ℝ} {δ δo : ℝ}
  {chi : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {chiDual : (r : c₁.gaugeData.Res ⊕ c₂.gaugeData.Res) → (x : P.M) →
    TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin (n + 1 - joinedDegree c₁ c₂ r)]→L[ℝ] ℝ}
  {eta : (p : P.M × P.M) →
    TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) p [⋀^Fin n]→L[ℝ] ℝ}

/-- **The joined representatives are two-sided.** -/
theorem exists_seamCharts_joined (hC : IsSeamCollar (k := n) G.seam V B p t δ)
    (hpos : ∀ s, 0 < mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inl)) (P₁.incl (G.seam₁ s))
      (EuclideanSpace.single 0 1))
    (hneg : ∀ s, mvfderiv (𝓡∂ (n + 1)) (t ∘ (G.fold ∘ Sum.inr)) (P₂.incl (G.seam₂ s))
      (EuclideanSpace.single 0 1) < 0)
    (hflux : HasUnitFlux G B gf₁ gf₂) (hJ : IsJoinedForms G c₁ c₂ chi chiDual eta)
    (hval : IsSeamValued G c₁ c₂ p chi chiDual) (hδo : 0 < δo) (s₀ : G.S) :
    ∃ D : SeamCharts (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inr) B s₀,
      (∀ R, D.IsTwoSided V p t δo (chi R)) ∧ ∀ R, D.IsTwoSided V p t δo (chiDual R) := by
  obtain ⟨-, -, -, -, -, ⟨hπ, -, -, -⟩, ⟨hjp, hjm, -, -⟩, -⟩ := G.isCutAlong
  have hd₁ : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inl) x) :=
    fun x => (bijective_foldTangentFst G x).1
  have hd₂ : ∀ x, Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) (G.fold ∘ Sum.inr) x) :=
    fun x => (bijective_foldTangentSnd G x).1
  obtain ⟨Φ₁, O₁, W₁, T₁, A₁, hS₁⟩ := exists_sideLeg hC (f := G.fold ∘ Sum.inl)
    (k := G.seam₁) (hπ.comp ContMDiff.inl) hd₁ G.seam₁_spec.1 G.seam₁_spec.2.1.injective
    G.seam₁_spec.2.2.2.1.2 (fun s => congrFun hjp s) (c := 1) (Or.inl rfl) (s₀ := s₀)
    (by simpa using hpos s₀)
    (FieldTheoryResults.BVBFV.isSmoothOnTwoPoints_transposeForm gf₁.isPropagator.1)
    fun s s' h => pullback_transpose_seam_eq_zero G gf₁ h
  obtain ⟨Φ₂, O₂, W₂, T₂, A₂, hS₂⟩ := exists_sideLeg hC (f := G.fold ∘ Sum.inr)
    (k := G.seam₂) (hπ.comp ContMDiff.inr) hd₂ G.seam₂_spec.1 G.seam₂_spec.2.1.injective
    G.seam₂_spec.2.2.2.1.2 (fun s => congrFun hjm s) (c := -1) (Or.inr rfl) (s₀ := s₀)
    (by simpa using hneg s₀) gf₂.isPropagator.1
    fun s s' h => pullback_seam_eq_zero G gf₂ h
  obtain ⟨κ, U, δ₁, hκ, hκc, hκT, hU, hU0, hUW, hδ₁, hκ1, hnear⟩ := exists_seamBump
    hS₁.isPolarLeg.isOpen_points hS₂.isPolarLeg.isOpen_points hS₁.isPolarLeg.isOpen_parameters
    hS₂.isPolarLeg.isOpen_parameters hS₁.centre_mem hS₂.centre_mem
    (hS₁.isPolarLeg.incl_mem _ hS₁.centre_mem) (hS₂.isPolarLeg.incl_mem _ hS₂.centre_mem)
  have hT₁ : tsupport κ ⊆ T₁ := hκT.trans inter_subset_left
  have hT₂ : tsupport κ ⊆ T₂ := hκT.trans inter_subset_right
  have hUt : U ⊆ (extChartAt (𝓡 n) s₀).target := fun a ha =>
    hS₁.isPolarLeg.param_mapsTo (hUW ha).1
  let D : SeamCharts (G.fold ∘ Sum.inl) (G.fold ∘ Sum.inr) B s₀ :=
    ⟨U, δ₁, κ, _, _, Φ₁, Φ₂, T₁, T₂, hU, hUt, hU0, hδ₁, hS₁.isSideChart, hS₂.isSideChart, hnear⟩
  have hnot₁ : ∀ u ∈ T₁, 0 < u 0 →
      (extChartAt (𝓡∂ (n + 1)) (seamPointFst G s₀)).symm (Φ₁ u) ∉ range (seamPointFst G) :=
    fun u hu h0 => (hS₁.notMem_range (range_comp_subset_range _ _) u hu h0).2
  have hnot₂ : ∀ u ∈ T₂, 0 < u 0 →
      (extChartAt (𝓡∂ (n + 1)) (seamPointSnd G s₀)).symm (Φ₂ u) ∉ range (seamPointSnd G) :=
    fun u hu h0 => (hS₂.notMem_range (range_comp_subset_range _ _) u hu h0).2
  -- the forms of the pieces, at positive height
  have hread₁ : ∀ {k : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin k]→L[ℝ] ℝ}
      {χ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ},
      (∀ x, x ∉ range (seamPointFst G) → (show PointVector n [⋀^Fin k]→L[ℝ] ℝ from
        K (G.fold (Sum.inl x))).compContinuousLinearMap (foldTangentFst G x) =
          (show PointVector n [⋀^Fin k]→L[ℝ] ℝ from χ x)) →
      EqOn (collarForm κ (seamPointFst G s₀) Φ₁ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
          (G.fold ∘ Sum.inl) K)) (collarForm κ (seamPointFst G s₀) Φ₁ χ)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun hK z hz => collarForm_congr fun hκz => by
    refine Eq.trans ?_ (hK _ (hnot₁ _ (hT₁ (subset_tsupport _ hκz))
      (by simpa using hz.2 () (mem_univ _))))
    exact ContinuousAlternatingMap.ext fun v => Manifold.pullback_apply _ _ _ _
  have hread₂ : ∀ {k : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin k]→L[ℝ] ℝ}
      {χ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ},
      (∀ x, x ∉ range (seamPointSnd G) → (show PointVector n [⋀^Fin k]→L[ℝ] ℝ from
        K (G.fold (Sum.inr x))).compContinuousLinearMap (foldTangentSnd G x) =
          (show PointVector n [⋀^Fin k]→L[ℝ] ℝ from χ x)) →
      EqOn (collarForm κ (seamPointSnd G s₀) Φ₂ (Manifold.pullback (𝓡∂ (n + 1)) (𝓡∂ (n + 1))
          (G.fold ∘ Sum.inr) K)) (collarForm κ (seamPointSnd G s₀) Φ₂ χ)
        (U ×ˢ univ.pi fun _ => Ioi 0) := fun hK z hz => collarForm_congr fun hκz => by
    refine Eq.trans ?_ (hK _ (hnot₂ _ (hT₂ (subset_tsupport _ hκz))
      (by simpa using hz.2 () (mem_univ _))))
    exact ContinuousAlternatingMap.ext fun v => Manifold.pullback_apply _ _ _ _
  have hsm₁ : ∀ {k : ℕ} {χ : (x : P₁.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ → HasSideLimit (finBasis ℝ (SeamVector n)) U δo
        (collarForm κ (seamPointFst G s₀) Φ₁ χ) (Manifold.formInChartB (𝓡 n) s₀
          (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) χ)) := fun hχ =>
    hasSideLimit_collarForm_smooth hδo hχ (contMDiff_seamPointFst G)
      hS₁.isPolarLeg.isOpen_points (hS₁.contDiffOn.mono hS₁.subset) hS₁.mem_target hS₁.mem_seam
      hκ hT₁ hκ1
  have hsm₂ : ∀ {k : ℕ} {χ : (x : P₂.M) → TangentSpace (𝓡∂ (n + 1)) x [⋀^Fin k]→L[ℝ] ℝ},
      Manifold.IsSmoothForm (𝓡∂ (n + 1)) χ → HasSideLimit (finBasis ℝ (SeamVector n)) U δo
        (collarForm κ (seamPointSnd G s₀) Φ₂ χ) (Manifold.formInChartB (𝓡 n) s₀
          (Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) χ)) := fun hχ =>
    hasSideLimit_collarForm_smooth hδo hχ (contMDiff_seamPointSnd G)
      hS₂.isPolarLeg.isOpen_points (hS₂.contDiffOn.mono hS₂.subset) hS₂.mem_target hS₂.mem_seam
      hκ hT₂ hκ1
  have hzero : ∀ {Q : PolarisedManifold n} {k : ℕ} (x₀ : Q.M) (Φ : PointVector n → PointVector n),
      HasSideLimit (finBasis ℝ (SeamVector n)) U δo
        (collarForm κ x₀ Φ fun _ => (0 : PointVector n [⋀^Fin k]→L[ℝ] ℝ)) fun _ => 0 :=
    fun x₀ Φ => (hasSideLimit_zero hδo.le).congr hU fun z _ =>
      ContinuousAlternatingMap.ext fun v => mul_zero _
  have hseam : ∀ {k : ℕ} {K : (y : P.M) → TangentSpace (𝓡∂ (n + 1)) y [⋀^Fin k]→L[ℝ] ℝ}
      {β : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin k]→L[ℝ] ℝ},
      (∀ s, K (G.seam s) = Manifold.pullback (𝓡∂ (n + 1)) (𝓡 n) p β (G.seam s)) →
      ∀ y ∈ V, t y = 0 → p y ∈ (extChartAt (𝓡 n) s₀).source →
        K y = Manifold.pullback (𝓡∂ (n + 1)) 𝓘(ℝ, SeamVector n)
          (fun y => extChartAt (𝓡 n) s₀ (p y)) (Manifold.formInChartB (𝓡 n) s₀ β) y :=
    fun hK y hy ht hs => by
      obtain ⟨a, rfl⟩ : ∃ a, G.seam a = y := ⟨p y, by
        rw [← hC.param_zero, ← ht]; exact (hC.param_inverse y hy).2⟩
      rw [pullback_chart_formInChartB G hC.isOpen hC.contMDiffOn_retraction hy hs]
      exact hK a
  have hz0 : ∀ {k : ℕ}, Manifold.formInChartB (𝓡 n) s₀
      (fun s : G.S => (0 : TangentSpace (𝓡 n) s [⋀^Fin k]→L[ℝ] ℝ)) = fun _ => 0 := fun {k} =>
    funext fun a => ContinuousAlternatingMap.ext fun v => rfl
  refine ⟨D, fun R => ?_, fun R => ?_⟩
  · rcases R with r | r
    · have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₁.gaugeData.chi r) :=
        (gf₁.repA _ (c₁.basisA r.1 r.2)).1.2.1
      refine ⟨_, ((hχ.pullback (contMDiff_seamPointFst G)) s₀).mono hUt,
        (hsm₁ hχ).congr hU (hread₁ (hJ.chi_fst r)), ?_, hseam (hval.chi_seam (.inl r))⟩
      exact (hasSideLimit_crossLeafA G c₁ c₂ hδo hU r hS₂.isPolarLeg
        (hS₂.notMem_range (range_comp_subset_range _ _)) hκ hκc hT₂ hκ1
        fun a ha => hflux.snd hS₂ a (hUW ha).2).congr hU (hread₂ (hJ.chi_cross r))
    · have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₂.gaugeData.chi r) :=
        (gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.1
      have hface : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointSnd G) (c₂.gaugeData.chi r) =
          0 := pullback_seamPointSnd_eq_zero G (gf₂.repA _ (c₂.basisA r.1 r.2)).1.2.2
      have h2 := hsm₂ hχ
      rw [hface, show (0 : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin _]→L[ℝ] ℝ) = fun _ => 0 from rfl,
        hz0] at h2
      refine ⟨fun _ => 0, contDiffOn_const, ?_, h2.congr hU (hread₂ (hJ.chi_snd r)), ?_⟩
      · exact (hzero _ _).congr hU (hread₁ fun x hx => by
          rw [hJ.chi_opposite r x hx]; rfl)
      · exact hz0 ▸ hseam (hval.chi_seam (.inr r))
  · rcases R with r | r
    · have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₁.gaugeData.chiDual r) :=
        (gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.1
      have hface : Manifold.pullback (𝓡 n) (𝓡∂ (n + 1)) (seamPointFst G) (c₁.gaugeData.chiDual r) =
          0 := pullback_seamPointFst_eq_zero G (gf₁.repB _ (c₁.basisB r.1 r.2)).1.2.2
      have h1 := hsm₁ hχ
      rw [hface, show (0 : (s : G.S) → TangentSpace (𝓡 n) s [⋀^Fin _]→L[ℝ] ℝ) = fun _ => 0 from rfl,
        hz0] at h1
      refine ⟨fun _ => 0, contDiffOn_const, h1.congr hU (hread₁ (hJ.chiDual_fst r)), ?_, ?_⟩
      · exact (hzero _ _).congr hU (hread₂ fun x hx => by
          rw [hJ.chiDual_opposite r x hx]; rfl)
      · exact hz0 ▸ hseam (hval.chiDual_seam (.inl r))
    · have hχ : Manifold.IsSmoothForm (𝓡∂ (n + 1)) (c₂.gaugeData.chiDual r) :=
        (gf₂.repB _ (c₂.basisB r.1 r.2)).1.2.1
      refine ⟨_, ((hχ.pullback (contMDiff_seamPointSnd G)) s₀).mono hUt, ?_,
        (hsm₂ hχ).congr hU (hread₂ (hJ.chiDual_snd r)), hseam (hval.chiDual_seam (.inr r))⟩
      exact (hasSideLimit_crossLeafB G c₁ c₂ hδo r hS₁.isPolarLeg
        (hS₁.notMem_range (range_comp_subset_range _ _)) hκ hκc hT₁ hκ1
        fun a ha => hflux.fst hS₁ a (hUW ha).1).congr hU (hread₁ (hJ.chiDual_cross r))

end QuantisationTheory.BVBFV

end
