/-
Forms on configurations read in the coordinates of a tree chart.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.LogCorners.OnePoint.Piece
import Canon.Lemmas.QuantisationTheory.BVBFV.RegularState.BlowupPull

/-!
# Forms on configurations in tree coordinates

A form on configurations of points of a closed manifold is read in the coordinates of a tree chart
of the compactified configurations.  Differentials become differentials, and a form with
logarithmic corners becomes smooth up to the logarithms of the relative scales.

## Main definitions

* `QuantisationTheory.BVBFV.TreeChart.reading`: a form read in tree coordinates.

## Main results

* `QuantisationTheory.BVBFV.TreeChart.reading_kernelDifferential`: the differential.
* `QuantisationTheory.BVBFV.TreeChart.reading_toCoords`: back to the form.
* `QuantisationTheory.BVBFV.TreeChart.isLogSmoothOn_reading`: logarithmic corners.
* `QuantisationTheory.BVBFV.TreeChart.exists_blowupPull_coords`: smooth forms in the coordinates.

This file contains lemmas and auxiliary definitions only.
-/

open Function Set Filter
open scoped Manifold ContDiff Topology
open FieldTheoryResults.BVBFV _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.TreeChart

variable {n m d D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  {ε : N → EuclideanSpace ℝ (Fin D)} [IsManifold (𝓡 n) ∞ N] (C : TreeChart (n := n) ε m)

/-- The configuration with given tree coordinates. -/
def point (q : PowerVector n m) (i : Fin m) : N :=
  (extChartAt (𝓡 n) (C.centre i)).symm (C.tree.position q i)

/-- The derivative of the configuration with given tree coordinates. -/
def pointDeriv (q : PowerVector n m) : PowerVector n m →L[ℝ] PowerVector n m :=
  (powerTangent C.centre (C.tree.position q)).comp (fderiv ℝ C.tree.position q)

/-- A form on configurations read in tree coordinates. -/
def reading (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) (q : PowerVector n m) :
    PowerVector n m [⋀^Fin d]→L[ℝ] ℝ :=
  (γ (C.point q)).compContinuousLinearMap (C.pointDeriv q)

/-- The range of coordinates of configurations. -/
def inner : Set (PowerVector n m) :=
  C.coords ∩ C.tree.posCoords

omit [IsManifold (𝓡 n) ∞ N] in
theorem isOpen_inner : IsOpen C.inner :=
  C.isOpen_coords.inter C.tree.isOpen_posCoords

variable {C} {q : PowerVector n m}

omit [IsManifold (𝓡 n) ∞ N] in
theorem injective_point (hq : q ∈ C.inner) : Injective (C.point q) := fun _ _ hab =>
  (C.blowup_eq q hq.1 hq.2).1 (congrArg ε hab)

omit [IsManifold (𝓡 n) ∞ N] in
theorem blowup_eq_blowupMap (hq : q ∈ C.inner) : C.blowup q = blowupMap (ε ∘ C.point q) :=
  (C.blowup_eq q hq.1 hq.2).2

omit [IsManifold (𝓡 n) ∞ N] in
theorem position_mem_distinctCoordinates (hq : q ∈ C.inner) :
    C.tree.position q ∈ distinctCoordinates C.centre :=
  ⟨C.position_mem q hq.1, injective_point hq⟩

omit [IsManifold (𝓡 n) ∞ N] in
/-- The coordinates of the configuration with given coordinates. -/
theorem toCoords_blowup (hq : q ∈ C.inner) (hd : C.blowup q ∈ C.domain) :
    C.toCoords (C.blowup q) = q := by
  rw [blowup_eq_blowupMap hq] at hd ⊢
  rw [(C.toCoords_blowupMap _ (injective_point hq) hd).2.1]
  refine Eq.trans (congrArg _ (funext fun i => ?_))
    (C.tree.coordinates_position fun S => (hq.2 S).ne')
  exact (extChartAt (𝓡 n) (C.centre i)).right_inv (C.position_mem q hq.1 i)

/-- **The derivative of the extended blow-up.** -/
theorem fderiv_blowup (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (h₂ : Injective ε)
    (hq : q ∈ C.inner) :
    fderiv ℝ C.blowup q = (blowupTangent ε (C.point q)).comp (C.pointDeriv q) := by
  have hev : C.blowup =ᶠ[𝓝 q] chartBlowup ε C.centre ∘ C.tree.position := by
    filter_upwards [C.isOpen_inner.mem_nhds hq] with q' hq' using blowup_eq_blowupMap hq'
  obtain ⟨h, h'⟩ := contDiffAt_chartBlowup h₁ h₂ (position_mem_distinctCoordinates hq)
  rw [hev.fderiv_eq, fderiv_comp q (h.differentiableAt (by simp))
    (C.tree.contDiff_position.differentiable (by simp) q), h']
  rfl

/-- **The differential in tree coordinates.** -/
theorem reading_kernelDifferential [T2Space N]
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : (formTerm γ).IsSmooth)
    (hq : q ∈ C.inner) : C.reading (kernelDifferential γ) q = extDeriv (C.reading γ) q := by
  have hu := position_mem_distinctCoordinates hq
  have hd : DifferentiableAt ℝ (kernelReading γ C.centre) (C.tree.position q) :=
    ((isSmooth_formTerm_iff.1 hγ C.centre).contDiffAt
      ((isOpen_distinctCoordinates C.centre).mem_nhds hu)).differentiableAt (by simp)
  refine Eq.trans ?_ (extDeriv_pullback (r := 2) hd
    (C.tree.contDiff_position.contDiffAt.of_le (WithTop.coe_le_coe.2 le_top)) (by simp)).symm
  rw [extDeriv_kernelReading hγ hu]
  rfl

/-- **Back from the coordinates to the form.** -/
theorem reading_toCoords (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Injective ε) (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    (γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ) {y : Fin m → N} (hy : Injective y)
    (hz : blowupMap (ε ∘ y) ∈ C.domain) :
    (C.reading γ (C.toCoords (blowupMap (ε ∘ y)))).compContinuousLinearMap
      ((fderiv ℝ C.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent ε y)) = γ y := by
  obtain ⟨hq, -, hsrc, -, -⟩ := C.toCoords_spec hy hz
  have h := C.fderiv_comp_toCoords h₁ h₂ hy hz
  set q := C.toCoords (blowupMap (ε ∘ y))
  have him : HasFDerivAt C.immersed ((embeddingTangent ε (C.point q)).comp (C.pointDeriv q)) q :=
    (hasFDerivAt_chartImmersion_centre h₁ (C.position_mem q hq)).comp q
      (C.tree.contDiff_position.differentiable (by simp) q).hasFDerivAt
  rw [him.fderiv] at h
  have hy' : C.point q = y :=
    funext fun i => by rw [point, (hsrc i).2, (extChartAt (𝓡 n) (C.centre i)).left_inv (hsrc i).1]
  set L := (fderiv ℝ C.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent (n := n) ε y)
  rw [hy'] at h
  refine ContinuousAlternatingMap.ext fun w => ?_
  rw [reading, hy']
  exact congrArg (γ y) (funext fun a => funext fun i =>
    h₃ (y i) (congrFun (congrArg (fun A => A (w a)) h) i))

/-- **Forms with logarithmic corners in the coordinates.** -/
theorem isLogSmoothOn_reading (h₁ : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε)
    (h₂ : Topology.IsEmbedding ε)
    (h₃ : ∀ y, Injective (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε y))
    {γ : (Fin m → N) → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ} (hγ : IsLogForm γ) :
    IsLogSmoothOn C.tree.logScales C.coords C.inner (C.reading γ) := by
  obtain ⟨J, p, Θ, hΘ, he⟩ := hγ.2 D ε h₁ h₂ h₃
  refine (IsLogSmoothOn.finsetSum Finset.univ fun j _ =>
    (ForgetPair.isLogSmoothOn_monomial C (p j)).smul (isLogSmoothOn_of_contDiffOn
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        (((hΘ j).comp_contDiffOn C.contDiffOn_blowup).prodMk
          (C.contDiffOn_blowup.fderiv_of_isOpen C.isOpen_coords (by simp)))))).congr
    fun q hq => ?_
  refine ContinuousAlternatingMap.ext fun w => (he (C.point q) (injective_point hq) _).trans ?_
  simp only [ContinuousAlternatingMap.sum_apply, ContinuousAlternatingMap.smul_apply, comp_apply,
    ContinuousAlternatingMap.compContinuousLinearMap_apply, fderiv_blowup h₁ h₂.injective hq,
    blowup_eq_blowupMap hq, smul_eq_mul]
  rfl

variable (C) in
omit [IsManifold (𝓡 n) ∞ N] in
/-- **Smooth forms in the coordinates, cut off, are smooth on the compactified configurations.** -/
theorem exists_blowupPull_coords {w : PowerVector n m → PowerVector n m [⋀^Fin d]→L[ℝ] ℝ}
    (hw : ContDiffOn ℝ ∞ w C.coords) {χ : BlowupSpace D m → ℝ} (hχ : ContDiff ℝ ∞ χ)
    (hχs : tsupport χ ⊆ C.domain) :
    ∃ Θ : BlowupSpace D m → BlowupSpace D m [⋀^Fin d]→L[ℝ] ℝ, ContDiff ℝ ∞ Θ ∧
      ∀ y : Fin m → N, blowupPull (n := n) ε Θ y =
        χ (blowupMap (ε ∘ y)) • (w (C.toCoords (blowupMap (ε ∘ y)))).compContinuousLinearMap
          ((fderiv ℝ C.toCoords (blowupMap (ε ∘ y))).comp (blowupTangent ε y)) :=
  ⟨fun z => χ z • (w (C.toCoords z)).compContinuousLinearMap (fderiv ℝ C.toCoords z),
    contDiff_of_tsupport_subset C.isOpen_domain (hχ.contDiffOn.smul
      (Manifold.contDiff_alternating_compContinuousLinearMap.comp_contDiffOn
        ((hw.comp C.contDiffOn_toCoords C.mapsTo_toCoords).prodMk
          (C.contDiffOn_toCoords.fderiv_of_isOpen C.isOpen_domain (by simp)))))
      ((tsupport_smul_subset_left _ _).trans hχs), fun _ => rfl⟩

end QuantisationTheory.BVBFV.TreeChart

end
