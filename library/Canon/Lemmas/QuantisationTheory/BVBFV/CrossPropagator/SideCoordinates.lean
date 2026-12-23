/-
Coordinates of a piece over coordinates which are straight at the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.ChartPairs
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.GermKernel
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.CollarCoordinates

/-!
# Coordinates of a piece over straight coordinates at the seam

Let coordinates of the glued manifold be given in which the collar is straight: height first, a
chart of the seam after it.  A piece has at every seam point of them coordinates in which its map is
the linear map keeping the height or mirroring it, and in which seam points and seam vectors are
those of the chart.

## Main definitions

* `QuantisationTheory.BVBFV.CrossPropagator.IsSideCoordinates`: the coordinates.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.exists_sideCoordinates`
* `QuantisationTheory.BVBFV.CrossPropagator.IsSideCoordinates.collarTangent_seamInclusion`

This file contains lemmas and auxiliary definitions only.
-/

open Metric Set Filter Function Module
open scoped Manifold ContDiff Topology
open BVBFV
open QuantisationTheory.BVBFV.SeamRegularisation (IsSeamCollar)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n : ℕ} {Q P : PolarisedManifold n} {S : Type*} [TopologicalSpace S]
  [ChartedSpace (SeamVector n) S]

/-- **Coordinates of a side** near the seam point with the parameter `a₀` in the chart at `s₀`:
in them `f` is `L` over the coordinates `ψ`, and seam points are those of the chart. -/
structure IsSideCoordinates (f : Q.M → P.M) (j : S → Q.M) (s₀ : S) (y₀ : P.M)
    (ψ : PointVector n → PointVector n) (L : PointVector n →L[ℝ] PointVector n) (x₀ : Q.M)
    (Φ : PointVector n → PointVector n) (a₀ : SeamVector n) (ρ : ℝ) : Prop where
  pos : 0 < ρ
  contDiffOn : ContDiffOn ℝ ∞ Φ (ball (seamInclusion a₀) ρ)
  param_mem : ∀ a ∈ ball a₀ ρ, a ∈ (extChartAt (𝓡 n) s₀).target
  isLinearReading : ∀ u ∈ ball (seamInclusion a₀) ρ ∩ {z : PointVector n | 0 ≤ z 0},
    IsLinearReading f x₀ Φ y₀ ψ L (ball (seamInclusion a₀) ρ ∩ {z : PointVector n | 0 ≤ z 0}) u
  interior : ∀ u ∈ ball (seamInclusion a₀) ρ, 0 < u 0 → Φ u ∈ interiorTarget x₀
  seam : ∀ u ∈ ball (seamInclusion a₀) ρ, u 0 = 0 →
    (extChartAt (𝓡∂ (n + 1)) x₀).symm (Φ u) = j ((extChartAt (𝓡 n) s₀).symm (horizontal u))

/-- A seam parameter near the centre is a point near it on the seam. -/
theorem seamInclusion_mem_ball {a₀ a : SeamVector n} {ρ : ℝ} (ha : a ∈ ball a₀ ρ) :
    seamInclusion a ∈ ball (seamInclusion a₀) ρ := by
  rwa [mem_ball, dist_eq_norm, ← map_sub, norm_seamInclusion, ← dist_eq_norm]

/-- The closed half of a ball about a seam point has unique derivatives. -/
theorem uniqueDiffWithinAt_halfBall {w u : PointVector n} {ρ : ℝ}
    (hu : u ∈ ball w ρ ∩ {z : PointVector n | 0 ≤ z 0}) :
    UniqueDiffWithinAt ℝ (ball w ρ ∩ {z : PointVector n | 0 ≤ z 0}) u := by
  have hcv : Convex ℝ {z : PointVector n | 0 ≤ z 0} :=
    convex_halfSpace_ge (EuclideanSpace.proj (0 : Fin (n + 1))).toLinearMap.isLinear 0
  have hint : (interior {z : PointVector n | 0 ≤ z 0}).Nonempty :=
    ⟨EuclideanSpace.single 0 1, interior_maximal
      (show {z : PointVector n | 0 < z 0} ⊆ {z : PointVector n | 0 ≤ z 0} from
        fun z (hz : 0 < z 0) => le_of_lt hz)
      (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin (n + 1))).continuous) (by simp)⟩
  rw [inter_comm]
  exact (uniqueDiffOn_convex hcv hint u hu.2).inter (isOpen_ball.mem_nhds hu.1)

variable [IsManifold (𝓡 n) ∞ S]

/-- **Seam vectors** in them are those of the chart of the seam. -/
theorem IsSideCoordinates.collarTangent_seamInclusion {f : Q.M → P.M} {j : S → Q.M} {s₀ : S}
    {y₀ : P.M} {ψ : PointVector n → PointVector n} {L : PointVector n →L[ℝ] PointVector n}
    {x₀ : Q.M} {Φ : PointVector n → PointVector n} {a₀ : SeamVector n} {ρ : ℝ}
    (h : IsSideCoordinates f j s₀ y₀ ψ L x₀ Φ a₀ ρ) (hj : ContMDiff (𝓡 n) (𝓡∂ (n + 1)) ∞ j)
    {a : SeamVector n} (ha : a ∈ ball a₀ ρ) (w : SeamVector n) :
    collarTangent x₀ Φ (seamInclusion a) (seamInclusion w) =
      mfderiv (𝓡 n) (𝓡∂ (n + 1)) j ((extChartAt (𝓡 n) s₀).symm a)
        (tangentCoordChange (𝓡 n) s₀ ((extChartAt (𝓡 n) s₀).symm a)
          ((extChartAt (𝓡 n) s₀).symm a) w) := by
  set I := 𝓡∂ (n + 1)
  set e := extChartAt I x₀
  set e₀ := extChartAt (𝓡 n) s₀
  have hmem : ∀ b ∈ ball a₀ ρ,
      seamInclusion b ∈ ball (seamInclusion a₀) ρ ∩ {z : PointVector n | 0 ≤ z 0} := fun b hb =>
    ⟨seamInclusion_mem_ball hb, (seamInclusion_zero b).ge⟩
  have hΦt : ∀ b ∈ ball a₀ ρ, Φ (seamInclusion b) ∈ e.target := fun b hb =>
    ((h.isLinearReading _ (hmem b hb)).eq_on _ (hmem b hb)).1
  have hd : HasFDerivAt (Φ ∘ seamInclusion) ((fderiv ℝ Φ (seamInclusion a)).comp seamInclusion) a :=
    (((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hmem a ha).1)).differentiableAt
      (by simp)).hasFDerivAt).comp a seamInclusion.hasFDerivAt
  have h1 := hasMFDerivWithinAt_collarPoint (x₀ := x₀) (Φ := Φ)
    (S := ball (seamInclusion a₀) ρ ∩ {z : PointVector n | 0 ≤ z 0}) (hΦt a ha)
    ((h.contDiffOn.contDiffAt (isOpen_ball.mem_nhds (hmem a ha).1)).differentiableAt (by simp))
    fun z hz => extChartAt_target_subset_range x₀ ((h.isLinearReading z hz).eq_on z hz).1
  have h2 : HasMFDerivAt (𝓡 n) I ((e.symm ∘ Φ) ∘ seamInclusion) a
      ((collarTangent x₀ Φ (seamInclusion a)).comp seamInclusion) :=
    (h1.comp a seamInclusion.hasFDerivAt.hasMFDerivAt.hasMFDerivWithinAt hmem).hasMFDerivAt
      (isOpen_ball.mem_nhds ha)
  have h3 : MDifferentiableAt (𝓡 n) (𝓡 n) e₀.symm a :=
    ((contMDiffOn_extChartAt_symm s₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 n) s₀).mem_nhds (h.param_mem a ha))).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have h4 := (hj.mdifferentiableAt (by simp) (x := e₀.symm a)).hasMFDerivAt.comp a h3.hasMFDerivAt
  have heq : (e.symm ∘ Φ) ∘ seamInclusion =ᶠ[𝓝 a] j ∘ e₀.symm := by
    filter_upwards [isOpen_ball.mem_nhds ha] with b hb
    have h' := h.seam _ (hmem b hb).1 (seamInclusion_zero b)
    rw [horizontal_seamInclusion] at h'
    exact h'
  have h5 := (h2.congr_of_eventuallyEq heq.symm).mfderiv.symm.trans h4.mfderiv
  have hT : mfderiv (𝓡 n) (𝓡 n) e₀.symm a =
      tangentCoordChange (𝓡 n) s₀ (e₀.symm a) (e₀.symm a) := by
    rw [← mfderivWithin_univ]
    have h' := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) (x₀ := s₀)
      (x := e₀.symm a) (by rw [← extChartAt_source (I := 𝓡 n)]
                           exact e₀.map_target (h.param_mem a ha))
    rw [e₀.right_inv (h.param_mem a ha)] at h'
    rw [show range (𝓡 n) = univ from ModelWithCorners.Boundaryless.range_eq_univ] at h'
    exact h'
  refine (DFunLike.congr_fun h5 w).trans ?_
  rw [hT]
  rfl

variable {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S} {t : P.M → ℝ} {δ : ℝ}

/-- **Such coordinates exist** at every seam point of straight coordinates. -/
theorem exists_sideCoordinates (hC : IsSeamCollar (k := n) seam V B p t δ) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) ∞ f) {j : S → Q.M} (hj : ∀ s, f (j s) = seam s)
    {s₀ : S} {a₀ : SeamVector n} (ha₀ : a₀ ∈ (extChartAt (𝓡 n) s₀).target)
    (hb : (𝓡∂ (n + 1)).IsBoundaryPoint (j ((extChartAt (𝓡 n) s₀).symm a₀)))
    (hnear : ∀ᶠ y in 𝓝 (j ((extChartAt (𝓡 n) s₀).symm a₀)),
      (𝓡∂ (n + 1)).IsBoundaryPoint y → y ∈ range j)
    (hfd : Injective (mfderiv (𝓡∂ (n + 1)) (𝓡∂ (n + 1)) f (j ((extChartAt (𝓡 n) s₀).symm a₀))))
    {c : ℝ} (hc : c = 1 ∨ c = -1)
    (hpos : 0 < c * mvfderiv (𝓡∂ (n + 1)) (t ∘ f) (j ((extChartAt (𝓡 n) s₀).symm a₀))
      (EuclideanSpace.single 0 1))
    {y₀ : P.M} {ψ : PointVector n → PointVector n} {U : Set (PointVector n)} (hU : IsOpen U)
    (hUa : seamInclusion a₀ ∈ U) (hψ : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    (hψt : MapsTo ψ U (extChartAt (𝓡∂ (n + 1)) y₀).target)
    (hψB : ∀ u ∈ U, (extChartAt (𝓡∂ (n + 1)) y₀).symm (ψ u) =
      B ((extChartAt (𝓡 n) s₀).symm (horizontal u), u 0))
    {L : PointVector n →L[ℝ] PointVector n} (hL0 : ∀ z, L z 0 = c * z 0)
    (hLh : ∀ z, horizontal (L z) = horizontal z) :
    ∃ x₀ Φ ρ, IsSideCoordinates f j s₀ y₀ ψ L x₀ Φ a₀ ρ := by
  set I := 𝓡∂ (n + 1)
  set e₀ := extChartAt (𝓡 n) s₀
  set s₁ := e₀.symm a₀
  set e₁ := extChartAt (𝓡 n) s₁
  obtain ⟨O, Φ₁, hO, h₀, hΦ₁, -, -, hmem⟩ :=
    exists_collarCoordinates hC hf hj hb hnear hfd hc hpos
  -- the change of chart of the seam
  set τ : SeamVector n → SeamVector n := fun a => e₁ (e₀.symm a)
  set D₀ : Set (SeamVector n) := e₀.target ∩ e₀.symm ⁻¹' e₁.source
  have hD₀ : IsOpen D₀ := (continuousOn_extChartAt_symm (I := 𝓡 n) s₀).isOpen_inter_preimage
    (isOpen_extChartAt_target s₀) (isOpen_extChartAt_source s₁)
  have haD : a₀ ∈ D₀ := ⟨ha₀, mem_extChartAt_source s₁⟩
  have hτ : ContDiffOn ℝ ∞ τ D₀ := by
    refine contMDiffOn_iff_contDiffOn.1 ?_
    exact (contMDiffOn_extChartAt (I := 𝓡 n) (x := s₁)).comp
      ((contMDiffOn_extChartAt_symm s₀).mono inter_subset_left)
      fun a ha => by
        have h := ha.2
        rwa [mem_preimage, extChartAt_source] at h
  set κ : PointVector n → PointVector n := fun z =>
    z 0 • normalVector + seamInclusion (τ (horizontal z))
  have hκ0 : ∀ z, κ z 0 = z 0 := fun z => by simp [κ, normalVector]
  have hκh : ∀ z, horizontal (κ z) = τ (horizontal z) := fun z => by
    simp [κ, horizontal_normalVector, horizontal_seamInclusion]
  have hκ : ContDiffOn ℝ ∞ κ (horizontal ⁻¹' D₀) :=
    ((EuclideanSpace.proj (0 : Fin (n + 1)) : PointVector n →L[ℝ] ℝ).contDiff.contDiffOn.smul
      contDiffOn_const).add (seamInclusion.contDiff.comp_contDiffOn
        (hτ.comp horizontal.contDiff.contDiffOn (mapsTo_preimage _ _)))
  have hκa : κ (seamInclusion a₀) = seamInclusion (e₁ s₁) := by
    simp [κ, τ, s₁, horizontal_seamInclusion]
  have hLa : L (seamInclusion a₀) = seamInclusion a₀ := by
    conv_lhs => rw [eq_height_add_horizontal (L (seamInclusion a₀)), hL0, hLh,
      horizontal_seamInclusion]
    simp
  have hO' : IsOpen (horizontal ⁻¹' D₀ ∩ κ ⁻¹' O) :=
    hκ.continuousOn.isOpen_inter_preimage (hD₀.preimage horizontal.continuous) hO
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1 (inter_mem
    (hO'.mem_nhds ⟨by rw [mem_preimage, horizontal_seamInclusion]; exact haD,
      by rw [mem_preimage, hκa]; exact h₀⟩)
    ((hU.preimage L.continuous).mem_nhds (by rw [mem_preimage, hLa]; exact hUa)))
  have hsub : ∀ z ∈ ball (seamInclusion a₀) ρ,
      (horizontal z ∈ D₀ ∧ κ z ∈ O) ∧ L z ∈ U := fun z hz => hball hz
  have hback : ∀ z ∈ ball (seamInclusion a₀) ρ,
      e₁.symm (horizontal (κ z)) = e₀.symm (horizontal z) := fun z hz => by
    rw [hκh]
    exact e₁.left_inv (hsub z hz).1.1.2
  have heq : ∀ z ∈ ball (seamInclusion a₀) ρ ∩ {z : PointVector n | 0 ≤ z 0},
      Φ₁ (κ z) ∈ (extChartAt I (j s₁)).target ∧ ψ (L z) ∈ (extChartAt I y₀).target ∧
        f ((extChartAt I (j s₁)).symm (Φ₁ (κ z))) = (extChartAt I y₀).symm (ψ (L z)) :=
    fun z ⟨hz, hz0⟩ => by
      obtain ⟨⟨-, hzO⟩, hzU⟩ := hsub z hz
      obtain ⟨h1, -, -, -, -, h2, -⟩ := hmem _ hzO (by rw [hκ0]; exact hz0)
      refine ⟨h1, hψt hzU, ?_⟩
      rw [h2, hκ0, hback z hz, hψB _ hzU, hL0, hLh]
  have hΦ : ContDiffOn ℝ ∞ (Φ₁ ∘ κ) (ball (seamInclusion a₀) ρ) :=
    hΦ₁.comp (hκ.mono fun z hz => (hsub z hz).1.1) fun z hz => (hsub z hz).1.2
  refine ⟨j s₁, Φ₁ ∘ κ, ρ,
    { pos := hρ
      contDiffOn := hΦ
      param_mem := fun a ha => ?_
      isLinearReading := fun u hu =>
        { mem := hu
          uniqueDiff := uniqueDiffWithinAt_halfBall hu
          differentiableAt :=
            (hΦ.contDiffAt (isOpen_ball.mem_nhds hu.1)).differentiableAt (by simp)
          differentiableAt_image := hψ _ (hsub u hu.1).2
          eq_on := heq }
      interior := fun u hu hu0 => ?_
      seam := fun u hu hu0 => ?_ }⟩
  · have h := (hsub _ (seamInclusion_mem_ball ha)).1.1.1
    rwa [horizontal_seamInclusion] at h
  · obtain ⟨h1, -, -, h2, h3, -, -⟩ := hmem _ (hsub u hu).1.2 (by rw [hκ0]; exact hu0.le)
    refine ⟨h1, ?_⟩
    rw [interior_range_modelWithCornersEuclideanHalfSpace]
    exact lt_of_le_of_ne h2 fun h => by
      have h4 := h3.1 h.symm
      rw [hκ0] at h4
      exact hu0.ne' h4
  · obtain ⟨-, -, -, -, -, -, h4⟩ := hmem _ (hsub u hu).1.2 (by rw [hκ0, hu0])
    exact (h4 (by rw [hκ0, hu0])).trans (by rw [hback u hu])

end QuantisationTheory.BVBFV.CrossPropagator

end
