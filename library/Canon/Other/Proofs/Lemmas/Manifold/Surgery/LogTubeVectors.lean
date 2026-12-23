import Canon.Other.Proofs.Lemmas.Manifold.Surgery.LogTube
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions

/-!
# Vectors and lifted curves in logarithmic coordinates

Tangent vectors at the collar of a shifted tube are read in its logarithmic coordinates,
continuously, and a continuous lift of a differentiable curve has the read velocity.

## Main definitions

* `Canon.ShiftedTube.coordRead`.

## Main results

* `Canon.ShiftedTube.mfderiv_coordRead`, `Canon.ShiftedTube.continuousOn_coordRead`;
* `Canon.ShiftedTube.hasDerivWithinAt_lift`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

namespace ShiftedTube

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  (S : ShiftedTube M)

/-- The coordinates of a tangent vector at a point of the logarithmic coordinates. -/
def coordRead (p : ℝ × ℝ × ℝ) : (EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ × ℝ × ℝ :=
  (((S.isLocalDiffeomorphAt_logTube p).mfderivToContinuousLinearEquiv (by simp)).symm :
    TangentSpace (𝓡 3) (S.logTube p) →L[ℝ] TangentSpace 𝓘(ℝ, ℝ × ℝ × ℝ) p)

omit [IsManifold (𝓡 3) ∞ M] in
theorem mfderiv_coordRead (p : ℝ × ℝ × ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p (S.coordRead p v) = v :=
  ((S.isLocalDiffeomorphAt_logTube p).mfderivToContinuousLinearEquiv (by simp)).apply_symm_apply v

omit [IsManifold (𝓡 3) ∞ M] in
theorem coordRead_mfderiv (p : ℝ × ℝ × ℝ) (v : ℝ × ℝ × ℝ) :
    S.coordRead p (mfderiv 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡 3) S.logTube p v) = v :=
  ((S.isLocalDiffeomorphAt_logTube p).mfderivToContinuousLinearEquiv (by simp)).symm_apply_apply v

omit [IsManifold (𝓡 3) ∞ M] in
theorem coordRead_injective (p : ℝ × ℝ × ℝ) : Function.Injective (S.coordRead p) :=
  ((S.isLocalDiffeomorphAt_logTube p).mfderivToContinuousLinearEquiv (by simp)).symm.injective

/-- The coordinates of a continuous family of vectors along a continuous family of points are
continuous. -/
theorem continuousOn_coordRead {α : Type*} [TopologicalSpace α] {A : Set α}
    {Γ : α → ℝ × ℝ × ℝ} {X : α → (EuclideanSpace ℝ (Fin 3))} (hΓ : ContinuousOn Γ A)
    (hX : ContinuousOn (fun a => (⟨S.logTube (Γ a), X a⟩ : TangentBundle (𝓡 3) M)) A) :
    ContinuousOn (fun a => S.coordRead (Γ a) (X a)) A := by
  intro a₀ ha₀
  obtain ⟨Φ, hp, he⟩ := S.isLocalDiffeomorphAt_logTube (Γ a₀)
  have ht : ContinuousOn (tangentMapWithin (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ.symm Φ.target)
      (Bundle.TotalSpace.proj ⁻¹' Φ.target) :=
    Φ.symm.contMDiffOn_toFun.continuousOn_tangentMapWithin (by simp) Φ.open_target.uniqueMDiffOn
  have hmem : S.logTube (Γ a₀) ∈ Φ.target := he hp ▸ Φ.map_source hp
  have hc : ContinuousWithinAt (fun a => (tangentBundleModelSpaceHomeomorph 𝓘(ℝ, ℝ × ℝ × ℝ)
      (tangentMapWithin (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ.symm Φ.target ⟨S.logTube (Γ a), X a⟩)).2)
      A a₀ := by
    refine continuous_snd.continuousAt.comp_continuousWithinAt
      ((Homeomorph.continuous _).continuousAt.comp_continuousWithinAt ?_)
    exact ContinuousAt.comp_continuousWithinAt
      (g := tangentMapWithin (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ.symm Φ.target)
      (ht.continuousAt ((Φ.open_target.preimage
        (FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 3)) (TangentSpace (𝓡 3)))).mem_nhds
            hmem)) (hX a₀ ha₀)
  refine hc.congr_of_eventuallyEq_of_mem (EventuallyEq.symm ?_) ha₀
  filter_upwards [(hΓ a₀ ha₀).eventually (Φ.open_source.mem_nhds hp)] with a ha
  have hyt : S.logTube (Γ a) ∈ Φ.target := he ha ▸ Φ.map_source ha
  have hd := Φ.symm.contMDiffOn_toFun.contMDiffAt (Φ.open_target.mem_nhds hyt)
  have hid : Φ.symm ∘ S.logTube =ᶠ[𝓝 (Γ a)] id := by
    filter_upwards [Φ.open_source.mem_nhds ha] with w hw
    show Φ.symm (S.logTube w) = w
    rw [he hw]
    exact Φ.left_inv hw
  have hcomp := ((hd.mdifferentiableAt (by simp)).hasMFDerivAt.comp (Γ a)
    ((S.isLocalDiffeomorphAt_logTube (Γ a)).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt).mfderiv
  rw [hid.mfderiv_eq, mfderiv_id] at hcomp
  show (mfderivWithin (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ.symm Φ.target (S.logTube (Γ a)) (X a) :
    ℝ × ℝ × ℝ) = S.coordRead (Γ a) (X a)
  rw [mfderivWithin_of_isOpen Φ.open_target hyt]
  have := DFunLike.congr_fun hcomp (S.coordRead (Γ a) (X a))
  conv_lhs => rw [← S.mfderiv_coordRead (Γ a) (X a)]
  exact this.symm

omit [IsManifold (𝓡 3) ∞ M] in
/-- A lift, continuous at a time, of a curve in a manifold has the read velocity of the curve. -/
theorem hasDerivWithinAt_lift {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {ext : E → M}
    {s : Set E} {y : ℝ → E} {W : E} {A : Set ℝ} {Γ : ℝ → ℝ × ℝ × ℝ} {t : ℝ} (htA : t ∈ A)
    (hΓ : ContinuousWithinAt Γ A t) (he : ∀ u ∈ A, S.logTube (Γ u) = ext (y u))
    (hy : HasDerivWithinAt y W A t) (hys : MapsTo y A s)
    (hext : MDifferentiableWithinAt 𝓘(ℝ, E) (𝓡 3) ext s (y t)) :
    HasDerivWithinAt Γ (S.coordRead (Γ t) (mfderivWithin 𝓘(ℝ, E) (𝓡 3) ext s (y t) W)) A t := by
  obtain ⟨Φ, hp, hΦ⟩ := S.isLocalDiffeomorphAt_logTube (Γ t)
  have hmem : ext (y t) ∈ Φ.target := he t htA ▸ hΦ hp ▸ Φ.map_source hp
  have hΦd := ((Φ.symm.contMDiffOn_toFun.contMDiffAt
    (Φ.open_target.mem_nhds hmem)).mdifferentiableAt (by simp)).hasMFDerivAt
  have h0 : Φ.symm (ext (y t)) = Γ t := by
    rw [← he t htA, hΦ hp]
    exact Φ.left_inv hp
  have hcomp := (hΦd.comp_hasMFDerivWithinAt (y t) hext.hasMFDerivWithinAt).comp t
    (hasMFDerivWithinAt_iff_hasFDerivWithinAt.2 hy.hasFDerivWithinAt) hys
  have hev : Γ =ᶠ[𝓝[A] t] (Φ.symm ∘ ext) ∘ y := by
    filter_upwards [hΓ.eventually (Φ.open_source.mem_nhds hp), self_mem_nhdsWithin] with u hu huA
    show Γ u = Φ.symm (ext (y u))
    rw [← he u huA, hΦ hu]
    exact (Φ.left_inv hu).symm
  have hF : HasFDerivWithinAt Γ
      (_ : ℝ →L[ℝ] ℝ × ℝ × ℝ) A t := hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
    (hcomp.congr_of_eventuallyEq hev h0.symm)
  have h2 := hF.hasDerivWithinAt
  refine h2.congr_deriv ?_
  show (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) Φ.symm (ext (y t)))
    (mfderivWithin 𝓘(ℝ, E) (𝓡 3) ext s (y t) ((1 : ℝ) • W)) = _
  rw [one_smul]
  refine ((S.isLocalDiffeomorphAt_logTube (Γ t)).mfderivToContinuousLinearEquiv
    (by simp)).injective ?_
  rw [← ContinuousLinearEquiv.coe_coe, IsLocalDiffeomorphAt.mfderivToContinuousLinearEquiv_coe]
  refine Eq.trans ?_ (S.mfderiv_coordRead _ _).symm
  have hid : S.logTube ∘ Φ.symm =ᶠ[𝓝 (ext (y t))] id := by
    filter_upwards [Φ.open_target.mem_nhds hmem] with w hw
    show S.logTube (Φ.symm w) = w
    rw [hΦ (Φ.symm.map_source hw)]
    exact Φ.right_inv hw
  have hc : HasMFDerivAt (𝓡 3) (𝓡 3) (S.logTube ∘ Φ.symm) (ext (y t)) _ :=
    (((S.isLocalDiffeomorphAt_logTube (Φ.symm (ext (y t)))).contMDiffAt.mdifferentiableAt
      (by simp)).hasMFDerivAt).comp (ext (y t)) hΦd
  have key := hc.mfderiv
  rw [hid.mfderiv_eq, mfderiv_id, h0] at key
  exact (DFunLike.congr_fun key _).symm

end ShiftedTube

end Canon

end
