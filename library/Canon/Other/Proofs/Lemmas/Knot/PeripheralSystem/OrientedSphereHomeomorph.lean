import Canon.Other.Proofs.Knot.Sphere.Unknot
import Canon.Other.Proofs.Lemmas.Knot.CompanionTorus.Taming
import Canon.Other.Proofs.Lemmas.Knot.Isotopy.Orientation
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Knot.PeripheralSystem.SphereHomeomorph
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.SphereModel.Field
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.Straightening
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.CoverAtlas

/-!
# Homeomorphisms of the sphere up to isotopy

As zero-handles straighten, a homeomorphism of the three-sphere has, after an isotopy, a smooth
germ with non-zero Jacobian, so it is isotopic to the identity when it preserves orientation at
some point and otherwise it is so after the reflection. In particular a set coarsely equivalent
to the standard circle is an unknot.

## Main results

* `Canon.areIsotopic_refl_of_isOrientationPreservingAt`
* `Canon.areIsotopic_refl_or_trans_sphereFlip`
* `Canon.AreHomeoEquivalent.isUnknotInSphere`
-/

noncomputable section

open Set Metric Topology Filter
open scoped Manifold ContDiff

namespace Canon

open SphereThree Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- After an isotopy a homeomorphism of the sphere is smooth with non-zero Jacobian near a given
point, and the Jacobian is positive if orientation was preserved there. -/
private theorem exists_smooth_germ (H : SphereThree ≃ₜ SphereThree) {a : E3}
    (hN : H (toSphereThree a) ≠ northPole) :
    ∃ Φ : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) Φ ∧
      ∃ U : Set E3, IsOpen U ∧ a ∈ U ∧ (∀ x ∈ U, Φ (H (toSphereThree x)) ≠ northPole) ∧
        ContDiffOn ℝ ∞ (fun x => ofSphereThree (Φ (H (toSphereThree x)))) U ∧
        LinearMap.det (fderiv ℝ (fun x => ofSphereThree (Φ (H (toSphereThree x)))) a
          ).toLinearMap ≠ 0 ∧
        (IsOrientationPreservingAt (fun x => ofSphereThree (H (toSphereThree x))) a →
          0 < LinearMap.det (fderiv ℝ (fun x => ofSphereThree (Φ (H (toSphereThree x)))) a
            ).toLinearMap) := by
  have hHc : Continuous fun x : E3 => H (toSphereThree x) :=
    H.continuous.comp continuous_toSphereThree
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_ne_fun hHc continuous_const) a hN
  let j : E3 → E3 := OpenPartialHomeomorph.univBall a r
  have hj : IsOpenEmbedding j := (OpenPartialHomeomorph.univBall a r).isOpenEmbedding
    (OpenPartialHomeomorph.univBall_source _ _)
  have hj0 : j 0 = a := OpenPartialHomeomorph.univBall_apply_zero a r
  let B : PartialDiffeomorph (𝓡 3) (𝓡 3) E3 E3 ∞ :=
    { toPartialEquiv := (OpenPartialHomeomorph.univBall a r).toPartialEquiv
      open_source := (OpenPartialHomeomorph.univBall a r).open_source
      open_target := (OpenPartialHomeomorph.univBall a r).open_target
      contMDiffOn_toFun := OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffOn
      contMDiffOn_invFun := by
        rw [OpenPartialHomeomorph.univBall_target _ hr]
        exact OpenPartialHomeomorph.contDiffOn_univBall_symm.contMDiffOn }
  have hmem : ∀ x, j x ∈ ball a r := fun x => by
    have h := (OpenPartialHomeomorph.univBall a r).map_source (x := x) (by simp)
    rwa [OpenPartialHomeomorph.univBall_target _ hr] at h
  set f : E3 → SphereThree := fun x => H (toSphereThree (j x)) with hf
  have hfo : IsOpenEmbedding f :=
    H.isOpenEmbedding.comp (isOpenEmbedding_toSphereThree.comp hj)
  have hfN : ∀ x, f x ≠ northPole := fun x => hball (hmem x)
  obtain ⟨Φ, hΦi, ⟨L, -, hL, hΦid⟩, hΦ⟩ := exists_areIsotopic_isLocalDiffeomorphAt
    handleStraightens IsOpenEmbedding.id
    (fun x => (Diffeomorph.refl (𝓡 3) E3 ∞).isLocalDiffeomorph x)
    hfo hfN (isCompact_singleton (x := (0 : E3)))
  have hΦN : Φ northPole = northPole := hΦid _ fun hn => by
    obtain ⟨x, hx⟩ := hL hn
    exact hfN x hx
  obtain ⟨D, hD0, hDf⟩ := hΦ 0 rfl
  set U : Set E3 := ball a r ∩ B.symm ⁻¹' D.source with hU
  have hUo : IsOpen U := by
    rw [hU, ← OpenPartialHomeomorph.univBall_target a hr]
    exact B.contMDiffOn_invFun.continuousOn.isOpen_inter_preimage B.open_target D.open_source
  have hsymm : ∀ x ∈ ball a r, j (B.symm x) = x := fun x hx => B.right_inv (by
    show x ∈ (OpenPartialHomeomorph.univBall a r).target
    rwa [OpenPartialHomeomorph.univBall_target _ hr])
  have hB0 : B.symm a = 0 := by
    rw [← hj0]
    exact B.left_inv (by simp [B])
  have haU : a ∈ U := ⟨mem_ball_self hr, by rw [mem_preimage, hB0]; exact hD0⟩
  set g : E3 → E3 := fun x => ofSphereThree (Φ (H (toSphereThree x))) with hg
  have hne : ∀ x ∈ U, Φ (H (toSphereThree x)) ≠ northPole := fun x hx h =>
    hball hx.1 (Φ.injective (h.trans hΦN.symm))
  have hgD : ∀ x ∈ U, Φ (H (toSphereThree x)) = D (B.symm x) := fun x hx => by
    rw [← hDf hx.2]
    show _ = Φ (f (B.symm x))
    rw [hf]
    simp only [hsymm x hx.1]
  have hgs : ContDiffOn ℝ ∞ g U := by
    have h1 : ContMDiffOn (𝓡 3) (𝓡 3) ∞ (fun x => D (B.symm x)) U :=
      D.contMDiffOn_toFun.comp (B.contMDiffOn_invFun.mono (by
        rw [hU, show B.target = ball a r from OpenPartialHomeomorph.univBall_target a hr]
        exact inter_subset_left)) fun x hx => hx.2
    exact contMDiffOn_iff_contDiffOn.1 ((contMDiffOn_ofSphereThree.comp h1 fun x hx => by
      show D (B.symm x) ≠ northPole
      rw [← hgD x hx]; exact hne x hx).congr fun x hx => congrArg ofSphereThree (hgD x hx))
  have hga : HasFDerivAt g (fderiv ℝ g a) a :=
    ((hgs.contDiffAt (hUo.mem_nhds haU)).differentiableAt (by simp)).hasFDerivAt
  have hinj : Function.Injective (fderiv ℝ g a) := by
    set k : SphereThree → E3 := fun q => j (D.symm q)
    have hav : toSphereThree (g a) = D (B.symm a) := by
      show toSphereThree (ofSphereThree (Φ (H (toSphereThree a)))) = _
      rw [toSphereThree_ofSphereThree (hne a haU), hgD a haU]
    have hk : ContDiffAt ℝ ∞ (fun y => k (toSphereThree y)) (g a) := by
      have hs : ContMDiffAt (𝓡 3) (𝓡 3) ∞ k (toSphereThree (g a)) := ?_
      exact contMDiffAt_iff_contDiffAt.1 (hs.comp (g a) contMDiff_toSphereThree.contMDiffAt)
      rw [hav]
      exact OpenPartialHomeomorph.contDiff_univBall.contMDiff.contMDiffAt.comp _
        (D.contMDiffOn_invFun.contMDiffAt (D.open_target.mem_nhds (D.map_source (by
          rw [hB0]; exact hD0))))
    have hcomp : (fun y => k (toSphereThree y)) ∘ g =ᶠ[𝓝 a] id :=
      eventually_of_mem (hUo.mem_nhds haU) fun x hx => by
        show j (D.symm (toSphereThree (g x))) = x
        show j (D.symm (toSphereThree (ofSphereThree (Φ (H (toSphereThree x)))))) = x
        rw [toSphereThree_ofSphereThree (hne x hx), hgD x hx,
          show D.symm (D (B.symm x)) = B.symm x from D.left_inv hx.2, hsymm x hx.1]
    have hd := hcomp.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp a (hk.differentiableAt (by simp)) hga.differentiableAt, fderiv_id] at hd
    exact fun u v huv => by
      simpa [huv] using (congrArg (fun T => T u) hd).symm.trans
        ((congrArg (fderiv ℝ (fun y => k (toSphereThree y)) (g a)) huv).trans
          (congrArg (fun T => T v) hd))
  have hdne : LinearMap.det (fderiv ℝ g a).toLinearMap ≠ 0 := fun h0 =>
    (LinearMap.det_eq_zero_iff_ker_ne_bot.1 h0) (LinearMap.ker_eq_bot.2 hinj)
  refine ⟨Φ, hΦi, U, hUo, haU, hne, hgs, hdne, fun ho => ?_⟩
  let e := (fderiv ℝ g a).toContinuousLinearEquivOfDetNeZero hdne
  refine (isOrientationPreservingAt_iff_det_pos (L := e) (by simpa [e] using hga)
    (eventually_of_mem (hUo.mem_nhds haU) fun x hx =>
      hgs.continuousOn.continuousAt (hUo.mem_nhds hx))).1 ?_
  -- the isotopy preserves orientation
  set G : E3 → E3 := fun y => ofSphereThree (Φ (toSphereThree y))
  set g₀ : E3 → E3 := fun x => ofSphereThree (H (toSphereThree x))
  have hΦne : ∀ y, Φ (toSphereThree y) ≠ northPole := fun y h =>
    toSphereThree_ne_northPole y (Φ.injective (h.trans hΦN.symm))
  have hGc : Continuous G := continuousOn_ofSphereThree.comp_continuous
    (Φ.continuous.comp continuous_toSphereThree) hΦne
  have hGi : Function.Injective G := fun x y h => by
    have := congrArg toSphereThree h
    simp only [G, toSphereThree_ofSphereThree (hΦne x), toSphereThree_ofSphereThree (hΦne y)]
      at this
    exact toSphereThree_injective (Φ.injective this)
  have hGo : IsOrientationPreservingAt G (g₀ a) := by
    have h := hΦi.isOrientationPreservingEmbedding.2.2 (g₀ a) (mem_univ _) (hΦne _)
    have e' : chartExpression (fun q : (univ : Set SphereThree) => Φ q) = G :=
      funext fun y => by simp [chartExpression, G]
    rwa [e'] at h
  have hev : G ∘ g₀ =ᶠ[𝓝 a] g := eventually_of_mem (hUo.mem_nhds haU) fun x hx => by
    show ofSphereThree (Φ (toSphereThree (ofSphereThree (H (toSphereThree x))))) = g x
    rw [toSphereThree_ofSphereThree (hball hx.1)]
  refine IsOrientationPreservingAt.congr_of_eventuallyEq
    (hGo.comp ho ?_ (.of_forall fun y => hGc.continuousAt) ?_) hev
  · exact (continuousOn_ofSphereThree.comp hHc.continuousOn fun x hx => hx).continuousAt
      ((isOpen_ne_fun hHc continuous_const).mem_nhds hN)
  · exact eventually_nhdsWithin_of_forall fun y hy h => hy (hGi h)

/-- A homeomorphism of the sphere which preserves orientation at one point is isotopic to the
identity. -/
theorem areIsotopic_refl_of_isOrientationPreservingAt (H : SphereThree ≃ₜ SphereThree) {a : E3}
    (hN : H (toSphereThree a) ≠ northPole)
    (ho : IsOrientationPreservingAt (fun x => ofSphereThree (H (toSphereThree x))) a) :
    AreIsotopic (Homeomorph.refl SphereThree) H := by
  obtain ⟨Φ, hΦ, U, hU, ha, hne, hs, -, hpos⟩ := exists_smooth_germ H hN
  have h := AreIsotopic.trans_congr
    (areIsotopic_refl_of_germ (H.trans Φ) hU ha hne hs (hpos ho)) hΦ.symm_congr
  rwa [show (H.trans Φ).trans Φ.symm = H from Homeomorph.ext fun x => by simp] at h

/-- A homeomorphism of the sphere is isotopic to the identity or becomes so when followed by the
reflection. -/
theorem areIsotopic_refl_or_trans_sphereFlip (H : SphereThree ≃ₜ SphereThree) :
    AreIsotopic (Homeomorph.refl SphereThree) H ∨
      AreIsotopic (Homeomorph.refl SphereThree) (H.trans sphereFlip) := by
  obtain ⟨a, hN⟩ : ∃ a : E3, H (toSphereThree a) ≠ northPole := by
    obtain ⟨v, hv⟩ := exists_ne (0 : E3)
    by_cases h : H (toSphereThree 0) = northPole
    · exact ⟨v, fun h' => hv (toSphereThree_injective (H.injective (h'.trans h.symm)))⟩
    · exact ⟨0, h⟩
  obtain ⟨Φ, hΦ, U, hU, ha, hne, hs, hdne, -⟩ := exists_smooth_germ H hN
  have hback : ∀ K : SphereThree ≃ₜ SphereThree, AreIsotopic (Homeomorph.refl SphereThree) K →
      ∀ K', K = (H.trans Φ).trans K' →
        AreIsotopic (Homeomorph.refl SphereThree) (H.trans K') := fun K hK K' e => by
    have h := AreIsotopic.trans_congr hΦ (AreIsotopic.refl K')
    have h' : AreIsotopic (H.trans K') ((H.trans Φ).trans K') := by
      have := AreIsotopic.trans_congr (AreIsotopic.refl H) h
      rwa [show H.trans ((Homeomorph.refl SphereThree).trans K') = H.trans K' from rfl,
        show H.trans (Φ.trans K') = (H.trans Φ).trans K' from rfl] at this
    exact (e ▸ hK).trans h'.symm
  rcases hdne.lt_or_gt with hd | hd
  · right
    refine hback _ (areIsotopic_refl_of_germ ((H.trans Φ).trans sphereFlip) hU ha
      (fun x hx h => hne x hx ((sphereFlip_eq_northPole_iff _).1 h)) ?_ ?_) _ rfl
    all_goals rw [show (fun x => ofSphereThree (((H.trans Φ).trans sphereFlip) (toSphereThree x)))
      = fun x => zReflectionEquiv (ofSphereThree (Φ (H (toSphereThree x)))) from
        funext fun x => ofSphereThree_sphereFlip _]
    · exact zReflectionEquiv.contDiff.comp_contDiffOn hs
    · have hz : LinearMap.det (zReflectionEquiv : E3 →L[ℝ] E3).toLinearMap = -1 := by
        rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis,
          Matrix.det_fin_three]
        simp [LinearMap.toMatrix_apply, zReflectionEquiv, Link.zReflection]
      rw [show (fun x => zReflectionEquiv (ofSphereThree (Φ (H (toSphereThree x))))) =
        zReflectionEquiv ∘ fun x => ofSphereThree (Φ (H (toSphereThree x))) from rfl,
        zReflectionEquiv.comp_fderiv, ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, hz]
      linarith
  · left
    have h := hback _ (areIsotopic_refl_of_germ (H.trans Φ) hU ha hne hs hd)
      (Homeomorph.refl _) rfl
    exact h

/-- A set coarsely equivalent to the standard circle is an unknot. -/
theorem AreHomeoEquivalent.isUnknotInSphere {K : Set SphereThree}
    (h : AreHomeoEquivalent K standardCircle) : IsUnknotInSphere K := by
  obtain ⟨H, hH⟩ := h
  have hC : sphereFlip '' standardCircle = standardCircle := by
    rw [← Homeomorph.preimage_symm]
    ext q
    simp [standardCircle, sphereFlip, mk']
  refine AreAmbientIsotopic.symm ?_
  rcases areIsotopic_refl_or_trans_sphereFlip H with hi | hi
  · exact ⟨H, hi, hH⟩
  · exact ⟨_, hi, (image_comp sphereFlip H K).trans (by rw [hH, hC])⟩

end Canon

end
