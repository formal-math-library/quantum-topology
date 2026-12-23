import Canon.Other.Proofs.Lemmas.Manifold.Boundary.Inverse
import Canon.Other.Proofs.Lemmas.Manifold.DiffeomorphOrientation
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.FacePiece

/-!
# Maps of the disc given in complex coordinates

A map of the closed unit disc of `ℂ` gives a map of the smooth disc, smooth and orientation
preserving where the complex map is smooth with a derivative of positive determinant. A bijection
of the closed disc of this kind off finitely many points gives a diffeomorphism of the punctured
discs.

## Main results

* `Canon.SmoothDisc.contMDiffAt_discMapOf`
* `Canon.SmoothDisc.exists_punctured_diffeomorph`
-/

noncomputable section

open Set Filter Metric Function Complex
open scoped Topology ContDiff Manifold

namespace Canon.SmoothDisc

/-- The map of the smooth disc with the formula `M` in complex coordinates. -/
def discMapOf (M : ℂ → ℂ) (z : SmoothDisc) : SmoothDisc :=
  clamp (planeToComplex.symm (M (planeToComplex z.val)))

variable {M : ℂ → ℂ}

lemma planeToComplex_val_mem (z : SmoothDisc) : planeToComplex z.val ∈ closedBall (0 : ℂ) 1 := by
  rw [mem_closedBall_zero_iff, norm_planeToComplex]
  exact z.norm_val_le

lemma planeToComplex_val_discMapOf (hM : MapsTo M (closedBall 0 1) (closedBall 0 1))
    (z : SmoothDisc) : planeToComplex (discMapOf M z).val = M (planeToComplex z.val) := by
  rw [discMapOf, val_clamp, ContinuousLinearEquiv.apply_symm_apply]
  rw [← norm_planeToComplex, ContinuousLinearEquiv.apply_symm_apply]
  exact mem_closedBall_zero_iff.1 (hM (planeToComplex_val_mem z))

/-- A nonzero complex derivative has positive determinant over the reals. -/
lemma det_fderiv_pos_of_hasDerivAt {z d : ℂ} (h : HasDerivAt M d z) (hd : d ≠ 0) :
    0 < LinearMap.det (fderiv ℝ M z : ℂ →ₗ[ℝ] ℂ) := by
  have hf : (fderiv ℝ M z : ℂ →ₗ[ℝ] ℂ) = Algebra.lmul ℝ ℂ d := by
    rw [(h.hasFDerivAt.restrictScalars ℝ).fderiv]
    exact LinearMap.ext fun u => by simp [mul_comm]
  rw [hf, ← Algebra.norm_apply, Algebra.norm_complex_apply]
  exact normSq_pos.2 hd

/-- Where the complex map is smooth with a derivative of positive determinant the map of the
smooth disc is smooth and keeps the orientation. -/
theorem contMDiffAt_discMapOf (hM : MapsTo M (closedBall 0 1) (closedBall 0 1)) {z : SmoothDisc}
    (hs : ContDiffAt ℝ ∞ M (planeToComplex z.val))
    (hd : 0 < LinearMap.det (fderiv ℝ M (planeToComplex z.val) : ℂ →ₗ[ℝ] ℂ)) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) ∞ (discMapOf M) z ∧
      PreservesOrientationAt orientation orientation (discMapOf M) z := by
  set φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun v =>
    planeToComplex.symm (M (planeToComplex v))
  have he : ∀ᶠ y in 𝓝 z, (discMapOf M y).val = φ y.val := Eventually.of_forall fun y => by
    rw [← planeToComplex.injective.eq_iff, planeToComplex_val_discMapOf hM]
    simp [φ]
  have hφ : ContDiffAt ℝ ∞ φ z.val :=
    planeToComplex.symm.contDiff.contDiffAt.comp _
      (hs.comp _ planeToComplex.contDiff.contDiffAt)
  refine ⟨(contMDiffAt_of_map he hφ).1,
    (preservesOrientation_of_map he (hφ.of_le (by simp))).2 ?_⟩
  have hF : fderiv ℝ φ z.val =
      (planeToComplex.symm : ℂ →L[ℝ] EuclideanSpace ℝ (Fin 2)).comp
        ((fderiv ℝ M (planeToComplex z.val)).comp
          (planeToComplex : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ)) :=
    (planeToComplex.symm.hasFDerivAt.comp z.val
      ((hs.differentiableAt (by simp)).hasFDerivAt.comp z.val planeToComplex.hasFDerivAt)).fderiv
  rw [hF]
  refine hd.trans_eq ?_
  exact (LinearMap.det_conj (fderiv ℝ M (planeToComplex z.val) : ℂ →ₗ[ℝ] ℂ)
    planeToComplex.toLinearEquiv.symm).symm

/-- A bijection of the closed disc, smooth with derivatives of positive determinant off the
marked points, gives an orientation preserving diffeomorphism of the punctured discs. -/
theorem exists_punctured_diffeomorph {P Q : Finset SmoothDisc}
    (hbij : BijOn M (closedBall 0 1) (closedBall 0 1)) (hc : ContinuousOn M (closedBall 0 1))
    (hmk : ∀ z, discMapOf M z ∈ Q ↔ z ∈ P)
    (hd : ∀ z, z ∉ P → ContDiffAt ℝ ∞ M (planeToComplex z.val) ∧
      0 < LinearMap.det (fderiv ℝ M (planeToComplex z.val) : ℂ →ₗ[ℝ] ℂ)) :
    ∃ (h : SmoothDisc ≃ₜ SmoothDisc)
      (d : Diffeomorph (𝓡∂ 2) (𝓡∂ 2) (discSurface P).punctured (discSurface Q).punctured
        (⊤ : ℕ∞)),
      (∀ z, h z = discMapOf M z) ∧ (∀ z, h z ∈ Q ↔ z ∈ P) ∧ (∀ z, (d z).1 = h z.1) ∧
      IsOrientationPreserving (discSurface P).puncturedOrientation
        (discSurface Q).puncturedOrientation d := by
  set f : (discSurface P).carrier → (discSurface Q).carrier := discMapOf M
  have hmk' : ∀ z, f z ∈ (discSurface Q).marked ↔ z ∈ (discSurface P).marked := hmk
  have hfc : Continuous f := by
    show Continuous (discMapOf M)
    exact continuous_clamp.comp (planeToComplex.symm.continuous.comp
      (hc.comp_continuous (planeToComplex.continuous.comp continuous_val) planeToComplex_val_mem))
  have hsm := fun z hz =>
    contMDiffAt_discMapOf (M := M) hbij.mapsTo (z := z) (hd z hz).1 (hd z hz).2
  have hcd := MarkedSurface.contMDiff_puncturedMap hmk' fun z hz => (hsm z hz).1
  have hpres := MarkedSurface.isOrientationPreserving_puncturedMap hmk' (fun z hz => (hsm z hz).1)
    fun z hz => (hsm z hz).2
  have hinj : Injective (discMapOf M) := fun z w h => val_injective <| planeToComplex.injective <|
    hbij.injOn (planeToComplex_val_mem z) (planeToComplex_val_mem w) <| by
      rw [← planeToComplex_val_discMapOf hbij.mapsTo, h, planeToComplex_val_discMapOf hbij.mapsTo]
  have hsurj : ∀ y : SmoothDisc, ∃ z, discMapOf M z = y := fun y => by
    obtain ⟨w, hw, e⟩ := hbij.surjOn (planeToComplex_val_mem y)
    refine ⟨clamp (planeToComplex.symm w), val_injective (planeToComplex.injective ?_)⟩
    rw [planeToComplex_val_discMapOf hbij.mapsTo, val_clamp,
      ContinuousLinearEquiv.apply_symm_apply, e]
    rw [← norm_planeToComplex, ContinuousLinearEquiv.apply_symm_apply]
    exact mem_closedBall_zero_iff.1 hw
  let h : SmoothDisc ≃ₜ SmoothDisc :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hfc
  have hbij' : Bijective (MarkedSurface.puncturedMap hmk') := by
    refine ⟨fun z w h => Subtype.ext (hinj (congrArg Subtype.val h)), fun y => ?_⟩
    obtain ⟨z, hz : f z = y.1⟩ := hsurj y.1
    exact ⟨⟨z, fun hm => y.2 (hz ▸ (hmk' _).2 hm)⟩, Subtype.ext hz⟩
  let ψ : (discSurface P).punctured ≃ₜ (discSurface Q).punctured :=
    (Equiv.ofBijective _ hbij').toHomeomorphOfContinuousClosed hcd.continuous
      (MarkedSurface.isClosedMap_puncturedMap hmk' hfc)
  exact ⟨h, { toEquiv := ψ.toEquiv
              contMDiff_toFun := hcd
              contMDiff_invFun := contMDiff_symm_of_bijective_mfderiv ψ hcd
                fun x => (hpres x).bijective }, fun _ => rfl, hmk, fun _ => rfl, hpres⟩

end Canon.SmoothDisc

end
