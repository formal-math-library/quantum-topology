/-
Discs read on the half plane.
-/
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Area
import Canon.Lemmas.Symplectic.GromovCompactness.Bridge.Mobius
import Canon.Lemmas.Symplectic.GromovCompactness.Puncture.Infinity
import Canon.Lemmas.Symplectic.GromovCompactness.Tree.Frames

/-!
# Discs as curves on the half plane

A disc after a Möbius transformation that carries the half plane with `∞` onto the disc is a
curve on the whole half plane.  Its energy on a part is the symplectic area of the disc on the
corresponding part, in particular its total energy is the area of the disc.

## Main results

* `Symplectic.GromovCompactness.isHolomorphicOn_discReading`: the curve.
* `Symplectic.GromovCompactness.energyOn_discReading`: its energy on the parts.
* `Symplectic.GromovCompactness.energyOn_discReading_univ`: the total energy.
-/

open Set Metric Filter JHolomorphic MeasureTheory
open scoped Manifold ContDiff Topology

noncomputable section

namespace Symplectic.GromovCompactness

/-- A holomorphic map read in `ℝ × ℝ` is conformal. -/
theorem isConformalAt_equivRealProd {f : ℂ → ℂ} {z : ℝ × ℝ}
    (hf : DifferentiableAt ℂ f (Complex.equivRealProdCLM.symm z)) :
    IsConformalAt (Complex.equivRealProdCLM ∘ f ∘ Complex.equivRealProdCLM.symm) z := by
  have h := (Complex.equivRealProdCLM).hasFDerivAt.comp z
    (hasFDerivAt_comp_equivRealProd_symm hf)
  refine ⟨h.differentiableAt, ?_⟩
  rw [h.fderiv]
  simp [Complex.equivRealProdCLM_apply, Complex.equivRealProdCLM_symm_apply]

/-- The half plane in the coordinate of `ℂ`. -/
theorem mem_halfPlane_iff_re {z : ℝ × ℝ} :
    z ∈ halfPlane ↔ 0 ≤ (Complex.equivRealProdCLM.symm z).re := by
  simp [halfPlane, Complex.equivRealProdCLM_symm_apply]

/-- The interior of the half plane in the coordinate of `ℂ`. -/
theorem mem_interior_halfPlane_iff_re {z : ℝ × ℝ} :
    z ∈ interior halfPlane ↔ 0 < (Complex.equivRealProdCLM.symm z).re := by
  simp [interior_halfPlane, Complex.equivRealProdCLM_symm_apply]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {M : Type*} [TopologicalSpace M]
  [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M] {σ : SymplecticForm 𝓘(ℝ, E) M}
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] {e : M → W}
  {Ω : M → W →L[ℝ] W →L[ℝ] ℝ}
  {J : ∀ x : M, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x} {L : Set M}
  {u : ℂ → M} {g : GL (Fin 2) ℂ}

omit [IsManifold 𝓘(ℝ, E) ∞ M] in
/-- **The curve.**  A disc read on the half plane is a curve on all of it. -/
theorem isHolomorphicOn_discReading (hu : IsDisc J L u)
    (hJ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), J x (J x ξ) = -ξ) (hg : MapsHalfSphere g) :
    IsHolomorphicOn L J halfPlane univ fun z => reparametrise u g (planePoint z) := by
  set D₀ := Complex.equivRealProdCLM.symm ⁻¹' {w : ℂ | g 1 0 * w + g 1 1 ≠ 0}
  have hin : ∀ z ∈ halfPlane, z ∈ D₀ := fun z hz =>
    hg.denom_ne_zero (mem_halfPlane_iff_re.1 hz)
  have h₀ : IsHolomorphicOn L J halfPlane D₀
      (u ∘ mobiusMap g ∘ Complex.equivRealProdCLM.symm) := by
    refine isHolomorphicOn_comp_conformal hu.1 hJ
      ((isOpen_denom_ne_zero g).preimage Complex.equivRealProdCLM.symm.continuous)
      ((differentiableOn_mobiusMap g).mono fun w hw => ?_) (fun z hz => ?_) (fun z hz => ?_)
      fun z hz hzi => hu.2 ?_
    · simp only [mem_preimage, ContinuousLinearEquiv.symm_apply_apply] at hw
      exact hw
    · exact (hg.mem_closedBall_iff hz.1).2 (mem_halfPlane_iff_re.1 hz.2)
    · rw [interior_closedBall _ one_ne_zero]
      exact (hg.mem_ball_iff hz.1).2 (mem_interior_halfPlane_iff_re.1 hz.2)
    · rw [← closedBall_sdiff_ball]
      exact ⟨(hg.mem_closedBall_iff hz.1).2 (mem_halfPlane_iff_re.1 hz.2), fun hb =>
        hzi (mem_interior_halfPlane_iff_re.2 ((hg.mem_ball_iff hz.1).1 hb))⟩
  exact ⟨isOpen_univ, h₀.contMDiffOn.mono fun z hz => ⟨hin z hz.2, hz.2⟩,
    fun z hz => h₀.equation z ⟨hin z (interior_subset hz.2), hz.2⟩,
    fun z hz => h₀.edge z ⟨hin z hz.2, hz.2⟩⟩

/-- **The energy.**  On the points whose image is in `A` it is the area on the part of the disc
in `A`. -/
theorem energyOn_discReading (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hΩ : Continuous Ω)
    (hself : ∀ x w, Ω x w w = 0)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hσ : σ.IsTamed J) (hu : IsDisc J L u)
    (hJ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), J x (J x ξ) = -ξ) (hg : MapsHalfSphere g)
    {A : Set ℂ} (hA : MeasurableSet A) :
    energyOn Ω e halfPlane (fun z => reparametrise u g (planePoint z))
        (Complex.equivRealProdCLM.symm ⁻¹' (mobiusMap g ⁻¹' A)) =
      ENNReal.ofReal (σ.area u (closedBall 0 1 ∩ A)) ∧ 0 ≤ σ.area u (closedBall 0 1 ∩ A) := by
  set q := Complex.equivRealProdCLM.symm
  have hne : (interior (closedBall (0 : ℂ) 1)).Nonempty := by
    simp [interior_closedBall _ one_ne_zero]
  have hv₁ : IsHolomorphicOn L J (q ⁻¹' closedBall 0 1) univ (u ∘ q) :=
    isHolomorphicOn_equivRealProd hu.1 hJ fun w hw hwi => hu.2 (by
      rw [← closedBall_sdiff_ball]
      exact ⟨hw, by rwa [interior_closedBall _ one_ne_zero] at hwi⟩)
  have hB := energyOn_equivRealProd he hΩσ hσ hu.1 (convex_closedBall _ _)
    (isClosed_closedBall.measurableSet.inter hA) inter_subset_left
    ((integrableOn_area_density he hΩ hΩσ hu.1.1 (convex_closedBall _ _)
      (isCompact_closedBall _ _) hne).mono_set inter_subset_left)
  refine ⟨?_, hB.2⟩
  set A₁ := halfPlane ∩ (q ⁻¹' (mobiusMap g ⁻¹' A))
  set φ : ℝ × ℝ → ℝ × ℝ := Complex.equivRealProdCLM ∘ mobiusMap g ∘ q
  have hside : IsSideSet (q ⁻¹' closedBall (0 : ℂ) 1) :=
    isSideSet_preimage (convex_closedBall _ _) isClosed_closedBall hne
  have hS : IsSideSet halfPlane := IsCurveSide.isSideSet (Or.inr rfl)
  have hden : ∀ z ∈ A₁, g 1 0 * q z + g 1 1 ≠ 0 := fun z hz =>
    hg.denom_ne_zero (mem_halfPlane_iff_re.1 hz.1)
  have hA₁ : MeasurableSet A₁ := hS.isClosed.measurableSet.inter
    (((measurable_mobiusMap g) hA).preimage q.continuous.measurable)
  obtain ⟨p, hp, -⟩ := hg.exists_smul_infty
  have himage : φ '' A₁ = (q ⁻¹' (closedBall 0 1 ∩ A)) \ {Complex.equivRealProdCLM p} := by
    ext w
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨?_, fun hwp => ?_⟩
      · simp only [φ, q, mem_preimage, Function.comp_apply,
          ContinuousLinearEquiv.symm_apply_apply]
        exact ⟨(hg.mem_closedBall_iff (hden z hz)).2 (mem_halfPlane_iff_re.1 hz.1), hz.2⟩
      · have h1 := congrArg ((↑) : ℂ → OnePoint ℂ) (Complex.equivRealProdCLM.injective hwp)
        rw [Function.comp_apply, coe_mobiusMap (hden z hz), ← hp] at h1
        exact OnePoint.coe_ne_infty _ (MulAction.injective g h1)
    · rintro ⟨⟨hwB, hwA⟩, hwp⟩
      obtain ⟨hre, -, heq⟩ := hg.exists_preimage hwB fun h => hwp (by
        rw [hp, OnePoint.coe_eq_coe] at h
        simp [h, q])
      refine ⟨Complex.equivRealProdCLM (mobiusMap g⁻¹ (q w)), ⟨?_, ?_⟩, ?_⟩
      · rw [mem_halfPlane_iff_re, ContinuousLinearEquiv.symm_apply_apply]
        exact hre
      · simp only [q, mem_preimage, ContinuousLinearEquiv.symm_apply_apply, heq]
        exact hwA
      · simp only [φ, q, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply, heq,
          ContinuousLinearEquiv.apply_symm_apply]
  have hfun : (fun z => reparametrise u g (planePoint z)) = (u ∘ q) ∘ φ := by
    funext z
    simp only [φ, q, Function.comp_apply, ContinuousLinearEquiv.symm_apply_apply]
    rfl
  calc energyOn Ω e halfPlane (fun z => reparametrise u g (planePoint z))
        (q ⁻¹' (mobiusMap g ⁻¹' A))
      = energyOn Ω e halfPlane ((u ∘ q) ∘ φ) A₁ := by
        rw [hfun]; simp only [energyOn, A₁, ← inter_assoc, inter_self]
    _ = energyOn Ω e (q ⁻¹' closedBall 0 1) (u ∘ q) (φ '' A₁) := by
        refine energyOn_comp_conformal hv₁ he hself hside hS hA₁ (mapsTo_univ _ _)
          (fun z hz => ?_) (fun z hz z' hz' h => q.injective
            (injOn_mobiusMap g (hden z hz) (hden z' hz') (Complex.equivRealProdCLM.injective h)))
          fun z hz => isConformalAt_equivRealProd ((differentiableOn_mobiusMap g).differentiableAt
            ((isOpen_denom_ne_zero g).mem_nhds (hden z hz.1)))
        rw [interior_preimage_equivRealProd, interior_closedBall _ one_ne_zero,
          mem_interior_halfPlane_iff_re]
        simp only [φ, q, mem_preimage, Function.comp_apply,
          ContinuousLinearEquiv.symm_apply_apply]
        exact hg.mem_ball_iff (hden z hz)
    _ = ENNReal.ofReal (σ.area u (closedBall 0 1 ∩ A)) := by
        rw [himage, energyOn_sdiff_singleton]; exact hB.1

/-- **The total energy** is the area of the disc. -/
theorem energyOn_discReading_univ (he : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, W) ∞ e) (hΩ : Continuous Ω)
    (hself : ∀ x w, Ω x w w = 0)
    (hΩσ : ∀ (x : M) (ξ η : TangentSpace 𝓘(ℝ, E) x),
      Ω x (pushTangent e x ξ) (pushTangent e x η) = σ.toFun x ![ξ, η])
    (hσ : σ.IsTamed J) (hu : IsDisc J L u)
    (hJ : ∀ (x : M) (ξ : TangentSpace 𝓘(ℝ, E) x), J x (J x ξ) = -ξ) (hg : MapsHalfSphere g) :
    energyOn Ω e halfPlane (fun z => reparametrise u g (planePoint z)) univ =
      ENNReal.ofReal (σ.area u (closedBall 0 1)) ∧ 0 ≤ σ.area u (closedBall 0 1) := by
  simpa using energyOn_discReading he hΩ hself hΩσ hσ hu hJ hg MeasurableSet.univ

end Symplectic.GromovCompactness
