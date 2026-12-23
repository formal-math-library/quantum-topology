/-
Coordinates of a point near the seam and one off it, and charts with cut-offs off the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.SeamPairCoordinates
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-!
# A point near the seam and a point off it

A point off the seam has a chart of its piece with a cut-off which is one near it and is supported
over a given neighbourhood; with the seam coordinates and the height of a point near the seam it
gives coordinates of pairs in which pulled back forms are read on the vectors of the pieces.

## Main definitions

* `QuantisationTheory.BVBFV.ChartData`: the chart with the cut-off.
* `QuantisationTheory.BVBFV.facePairMap`: the two points at a height with a factor.

## Main results

* `QuantisationTheory.BVBFV.exists_chartData`: such charts exist.
* `QuantisationTheory.BVBFV.pullback_clm_apply`, `pullback_clm_eq_piece`: the reading.

This file contains lemmas and auxiliary definitions only.
-/

open Module Set Filter Function
open QuantisationTheory.BVBFV.CrossPropagator QuantisationTheory.BVBFV.SeamRegularisation
open scoped Manifold ContDiff Topology
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {Q P : PolarisedManifold n}

/-- A chart of a piece at a point, read on the glued manifold over `N`, with a cut-off. -/
structure ChartData (f : Q.M → P.M) (R : Set Q.M) (y' : Q.M) (N : Set P.M) where
  /-- The coordinates. -/
  ψ : P.M → PointVector n
  /-- The domain. -/
  domain : Set P.M
  /-- Their values. -/
  T : Set (PointVector n)
  /-- The cut-off. -/
  cut : PointVector n → ℝ
  isOpen_domain : IsOpen domain
  mem_domain : f y' ∈ domain
  contMDiffOn : ContMDiffOn (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) ∞ ψ domain
  isOpen_T : IsOpen T
  contDiff_cut : ContDiff ℝ ∞ cut
  tsupport_cut : tsupport cut ⊆ T
  mem_target : ∀ w ∈ T, 0 ≤ w 0 → w ∈ (extChartAt (𝓡∂ (n + 1)) y').target
  notMem : ∀ w ∈ T, 0 ≤ w 0 → (extChartAt (𝓡∂ (n + 1)) y').symm w ∉ R
  map_mem : ∀ w ∈ T, 0 ≤ w 0 → f ((extChartAt (𝓡∂ (n + 1)) y').symm w) ∈ N
  domain_spec : ∀ z ∈ domain, z ∈ N ∧ 0 ≤ ψ z 0 ∧
    (∀ᶠ w in 𝓝[{w : PointVector n | 0 ≤ w 0}] ψ z, cut w = 1) ∧ cut (ψ z) = 1 ∧
    ψ z ∈ T ∧ f ((extChartAt (𝓡∂ (n + 1)) y').symm (ψ z)) = z ∧
    ∀ v, collarTangent y' id (ψ z) (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) ψ z
      (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f ((extChartAt (𝓡∂ (n + 1)) y').symm (ψ z)) v)) = v

/-- **Such charts exist.** -/
theorem exists_chartData {f : Q.M → P.M} {S : Type} {j : S → Q.M} (hf : Continuous f)
    (hjc : IsClosed (range j)) {y' : Q.M} (hy' : y' ∉ range j)
    (hloc : IsLocalDiffeomorphAt (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f y') {N : Set P.M} (hN : IsOpen N)
    (hyN : f y' ∈ N) : Nonempty (ChartData f (range j) y' N) := by
  obtain ⟨N₀, ψ, T₀, hN₀, hy₀, hψ, hT₀, hw₀, hψy, hT₀s, hN₀s⟩ :=
    exists_chartPoint (P := P) hjc hy' hloc
  set χ := extChartAt (𝓡∂ (n + 1)) y'
  obtain ⟨T₁, hT₁, he₁⟩ := continuousOn_iff'.1
    (hf.comp_continuousOn (continuousOn_extChartAt_symm (I := 𝓡∂ (n + 1)) y')) N hN
  have hmem₁ : ∀ w ∈ χ.target, (f (χ.symm w) ∈ N ↔ w ∈ T₁) := fun w hw =>
    ⟨fun h => ((Set.ext_iff.1 he₁ w).1 ⟨h, hw⟩).1, fun h => ((Set.ext_iff.1 he₁ w).2 ⟨h, hw⟩).1⟩
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (hT₀.inter hT₁) (χ y')
    ⟨hw₀, (hmem₁ _ (mem_extChartAt_target y')).1 (by
      rwa [χ.left_inv (mem_extChartAt_source y')])⟩
  let b : ContDiffBump (χ y') := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hsupp : tsupport (b : PointVector n → ℝ) ⊆ T₀ ∩ T₁ := by
    rw [b.tsupport_eq]
    exact (Metric.closedBall_subset_ball (by show r / 2 < r; linarith)).trans hball
  have hyb : f y' ∈ N₀ ∩ ψ ⁻¹' Metric.ball (χ y') (r / 4) :=
    ⟨hy₀, mem_preimage.2 (hψy.symm ▸ Metric.mem_ball_self (show (0 : ℝ) < r / 4 by positivity))⟩
  refine ⟨⟨ψ, (N₀ ∩ N) ∩ (N₀ ∩ ψ ⁻¹' Metric.ball (χ y') (r / 4)), T₀ ∩ T₁, b,
    (hN₀.inter hN).inter (hψ.continuousOn.isOpen_inter_preimage hN₀ Metric.isOpen_ball),
    ⟨⟨hy₀, hyN⟩, hyb⟩,
    hψ.mono fun z hz => hz.1.1, hT₀.inter hT₁, b.contDiff, hsupp,
    fun w hw h0 => (hT₀s w hw.1 h0).1, fun w hw h0 => (hT₀s w hw.1 h0).2.1,
    fun w hw h0 => (hmem₁ w (hT₀s w hw.1 h0).1).2 hw.2, fun z hz => ?_⟩⟩
  obtain ⟨⟨hz₀, hzN⟩, -, hzb⟩ := hz
  obtain ⟨-, h0, hfz, hv⟩ := hN₀s z hz₀
  have h1 : b (ψ z) = 1 := b.one_of_mem_closedBall (Metric.ball_subset_closedBall hzb)
  refine ⟨hzN, h0, eventually_nhdsWithin_of_eventually_nhds
    (eventually_of_mem (Metric.isOpen_ball.mem_nhds hzb) fun w hw =>
      b.one_of_mem_closedBall (Metric.ball_subset_closedBall hw)), h1,
    hsupp (subset_tsupport _ (by rw [mem_support, h1]; norm_num)), hfz, hv⟩

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The point at the height times `σ` over seam coordinates, and the other point. -/
def facePairMap (e : X ≃L[ℝ] SeamVector n × PointVector n) (σ : ℝ) :
    X × (Unit → ℝ) →L[ℝ] PointVector n × PointVector n :=
  (legPointMap e).comp
    ((ContinuousLinearMap.id ℝ X).prodMap (σ • ContinuousLinearMap.id ℝ (Unit → ℝ)))

/-- Its values. -/
@[simp] theorem facePairMap_apply (e : X ≃L[ℝ] SeamVector n × PointVector n) (σ : ℝ)
    (z : X × (Unit → ℝ)) :
    facePairMap e σ z = (polarPoint (σ * z.2 ()) (e z.1).1, (e z.1).2) :=
  rfl

/-- Seam coordinates with a height and another point as one coordinate with a height. -/
def faceHeightMap (e : X ≃L[ℝ] SeamVector n × PointVector n) :
    (SeamVector n × ℝ) × PointVector n →L[ℝ] X × (Unit → ℝ) :=
  ((e.symm : SeamVector n × PointVector n →L[ℝ] X).comp
      (((ContinuousLinearMap.fst ℝ (SeamVector n) ℝ).comp
          (ContinuousLinearMap.fst ℝ (SeamVector n × ℝ) (PointVector n))).prod
        (ContinuousLinearMap.snd ℝ (SeamVector n × ℝ) (PointVector n)))).prod
    (ContinuousLinearMap.pi fun _ : Unit => (ContinuousLinearMap.snd ℝ (SeamVector n) ℝ).comp
      (ContinuousLinearMap.fst ℝ (SeamVector n × ℝ) (PointVector n)))

/-- Its values. -/
@[simp] theorem faceHeightMap_apply (e : X ≃L[ℝ] SeamVector n × PointVector n)
    (z : (SeamVector n × ℝ) × PointVector n) :
    faceHeightMap e z = (e.symm (z.1.1, z.2), fun _ => z.1.2) :=
  rfl

/-- The two points of coordinates. -/
theorem facePairMap_faceHeightMap (e : X ≃L[ℝ] SeamVector n × PointVector n) (σ : ℝ)
    (a : SeamVector n) (r : ℝ) (w : PointVector n) :
    facePairMap e σ (faceHeightMap e ((a, r), w)) = (polarPoint (σ * r) a, w) := by
  simp

/-- The vectors of a chart with a cut-off are those of the piece. -/
theorem ChartData.collarTangent_eq {f : Q.M → P.M} {R : Set Q.M} {y' : Q.M} {N : Set P.M}
    (C : ChartData f R y' N) {z : P.M} (hz : z ∈ C.domain)
    {D : PointVector n →L[ℝ] PointVector n} (hb : Bijective D)
    (hD : ∀ v : PointVector n, mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f
      ((extChartAt (𝓡∂ (n + 1)) y').symm (C.ψ z)) v = D v) (v : PointVector n) :
    collarTangent y' id (C.ψ z) (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, PointVector n) C.ψ z v) =
      D.inverse v := by
  obtain ⟨r, rfl⟩ := hb.2 v
  rw [inverse_apply_of_bijective hb, ← hD r]
  exact (C.domain_spec z hz).2.2.2.2.2.2 r

/-- **A form pulled back by linear coordinates of pairs**, at the points and on their vectors. -/
theorem pullback_clm_apply {k : ℕ}
    {K : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ}
    {Y F F' : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (M : F × F' →L[ℝ] Y)
    (π : Y →L[ℝ] PointVector n × PointVector n) {f : P.M → F} {g : P.M → F'} {x x' : P.M}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, F) f x)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, F') g x') {A : Y → Y [⋀^Fin k]→L[ℝ] ℝ}
    (hA : A (M (f x, g x')) = linearPullback π K (M (f x, g x'))) {u w : PointVector n}
    (hu : π (M (f x, g x')) = (u, w)) {du dw : PointVector n → PointVector n}
    (hd : ∀ v v' : PointVector n, π (M (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, F) f x v,
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, F') g x' v')) = (du v, dw v'))
    (v : Fin k → PointVector n × PointVector n) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, Y)
        (fun y : P.M × P.M => M (f y.1, g y.2)) A (x, x') v =
      K (u, w) fun i => (du (v i).1, dw (v i).2) := by
  refine (Manifold.pullback_apply _ _ _ _).trans
    ((congrArg (fun T : Y [⋀^Fin k]→L[ℝ] ℝ => T fun i =>
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, Y)
        (fun y : P.M × P.M => M (f y.1, g y.2)) (x, x') (v i)) hA).trans ?_)
  show K (π (M (f x, g x'))) _ = _
  rw [hu]
  exact congrArg _ (funext fun i =>
    (congrArg π (mfderiv_clm_comp_prodMap M (x := (x, x')) hf hg (v i))).trans
      (hd (v i).1 (v i).2))

/-- **A form pulled back by linear coordinates of pairs**, read on the vectors of the pieces. -/
theorem pullback_clm_eq_piece {k : ℕ} {Q₁ Q₂ : PolarisedManifold n}
    (η : (z : Q₁.M × Q₂.M) →
      TangentSpace ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) z [⋀^Fin k]→L[ℝ] ℝ)
    {x₀ : Q₁.M} {Φ : PointVector n → PointVector n} {y₀ : Q₂.M}
    {Ψ : PointVector n → PointVector n}
    {K : PointVector n × PointVector n → (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ}
    {Y F F' : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [NormedAddCommGroup F'] [NormedSpace ℝ F'] (M : F × F' →L[ℝ] Y)
    (π : Y →L[ℝ] PointVector n × PointVector n) {f : P.M → F} {g : P.M → F'} {x x' : P.M}
    (hf : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, F) f x)
    (hg : MDifferentiableAt (𝓡∂ (n + 1)) 𝓘(ℝ, F') g x') {A : Y → Y [⋀^Fin k]→L[ℝ] ℝ}
    (hA : A (M (f x, g x')) = linearPullback π K (M (f x, g x'))) {u w : PointVector n}
    (hu : π (M (f x, g x')) = (u, w)) {du dw : PointVector n → PointVector n}
    (hd : ∀ v v' : PointVector n, π (M (mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, F) f x v,
      mfderiv (𝓡∂ (n + 1)) 𝓘(ℝ, F') g x' v')) = (du v, dw v'))
    (hK : K (u, w) = piecePairForm η x₀ Φ y₀ Ψ (u, w)) {z : Q₁.M} {z' : Q₂.M}
    (hz : (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u) = z)
    (hz' : (extChartAt (𝓡∂ (n + 1)) y₀).symm (Ψ w) = z')
    (L L' : PointVector n →L[ℝ] PointVector n) (hL : ∀ v, collarTangent x₀ Φ u (du v) = L v)
    (hL' : ∀ v, collarTangent y₀ Ψ w (dw v) = L' v) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, Y)
        (fun y : P.M × P.M => M (f y.1, g y.2)) A (x, x') =
      (show (PointVector n × PointVector n) [⋀^Fin k]→L[ℝ] ℝ from η (z, z')
        ).compContinuousLinearMap (L.prodMap L') := by
  refine ContinuousAlternatingMap.ext fun v => (pullback_clm_apply M π hf hg hA hu hd v).trans ?_
  rw [hK]
  exact piecePairForm_apply_eq η hz hz' L L' v hL hL'

/-- A form which is zero at the coordinates pulls back to zero there. -/
theorem pullback_eq_zero_of_apply_eq_zero {k : ℕ} {Y : Type} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {Θ : P.M × P.M → Y} {A : Y → Y [⋀^Fin k]→L[ℝ] ℝ} {y : P.M × P.M}
    (hA : A (Θ y) = 0) :
    Manifold.pullback ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, Y) Θ A y = 0 :=
  ContinuousAlternatingMap.ext fun v => (Manifold.pullback_apply _ _ _ _).trans
    (congrArg (fun T : Y [⋀^Fin k]→L[ℝ] ℝ => T fun i =>
      mfderiv ((𝓡∂ (n + 1)).prod (𝓡∂ (n + 1))) 𝓘(ℝ, Y) Θ y (v i)) hA)

end QuantisationTheory.BVBFV

end
