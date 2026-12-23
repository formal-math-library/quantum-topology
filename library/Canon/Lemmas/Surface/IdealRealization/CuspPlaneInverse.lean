/-
The inverse of the chart around the cusps, read in the plane.
-/
import Canon.Lemmas.Surface.IdealRealization.CuspChartSmooth
import Canon.Lemmas.Manifold.SmoothDomain
import Canon.Manifold.Orientation.Euclidean

/-!
# The inverse of the chart around the cusps

Around the centre `a` of a cusp the chart `Surface.IdealRealization.cuspMapC` of a glued space of
ideal triangles without boundary is inverted on the punctured disc of radius `1 / 4`.  A turned
and scaled punctured disc round `a` is carried by the inverse onto a punctured neighbourhood of
the cusp by a local diffeomorphism which preserves the orientation.

## Main statements

* `Surface.cuspModel_polar`: the model chart in polar coordinates.
* `Surface.IdealRealization.exists_invFunOn_cuspMapC`: the inverse on a punctured disc.
* `Surface.IdealRealization.isLocalDiffeomorphAt_invFunOn_cuspMapC`: it is a positive local
  diffeomorphism.
-/

open Complex Function Topology Set Module Filter
open scoped Manifold ContDiff

noncomputable section

namespace Surface

/-- The model chart of a cusp at the point of modulus `r` and argument `θ`. -/
theorem cuspModel_polar (m j : ℕ) {r θ : ℝ} (hr : 0 < r) (h0 : 0 ≤ θ) (h1 : θ ≤ Real.pi / 3) :
    cuspModel m j ((r : ℂ) * exp ((θ : ℂ) * I)) =
      exp (((2 * Real.pi * j / m : ℝ) : ℂ) * I) *
        ((r : ℂ) * exp (((6 * θ / m : ℝ) : ℂ) * I)) := by
  have harg : arg ((r : ℂ) * exp ((θ : ℂ) * I)) = θ := by
    rw [Complex.exp_mul_I]
    exact arg_mul_cos_add_sin_mul_I hr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hn : ‖(r : ℂ) * exp ((θ : ℂ) * I)‖ = r := by
    rw [norm_mul, norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_of_nonneg hr.le]
  rw [cuspModel, harg, hn, mul_left_comm, ← Complex.exp_add]
  congr 2
  push_cast
  ring

namespace IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)] (hb : ∀ f k, ¬ IsBoundarySide side f k)

/-- At every point of its domain the chart around the cusps, read in the Euclidean plane, is a
local diffeomorphism which preserves the orientation. -/
theorem isLocalDiffeomorphAt_repr_cuspMapC {z : IdealRealization side}
    (hz : z ∈ cuspDomain side) :
    IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞
        (fun z => Complex.orthonormalBasisOneI.repr (cuspMapC hs.out hb z)) z ∧
      (orientation (side := side)).PreservesAt (Manifold.Orientation.euclidean 2)
        (fun z => Complex.orthonormalBasisOneI.repr (cuspMapC hs.out hb z)) z := by
  obtain ⟨L, hL, hmf⟩ := exists_hasMFDerivAt_cuspMap hb hz
  have hmf' : HasMFDerivAt (𝓡∂ 2) (𝓡 2)
      (fun z => Complex.orthonormalBasisOneI.repr (cuspMapC hs.out hb z)) z
      ((ContinuousLinearMap.id ℝ _).comp L) :=
    (ModelWithCorners.hasMFDerivAt (I := 𝓡∂ 2) (x := cuspMap hb z)).comp z hmf
  let A : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.equivOfDetNeZero
      (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) hL.ne'
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    (isInteriorPoint_of_not_isBoundarySide hb z) ?_ ?_, A, fun v => ?_, ?_⟩
  · filter_upwards [isOpen_cuspDomain.mem_nhds hz] with y hy
    exact ((𝓡∂ 2).contMDiff.contMDiffAt).comp y (contMDiffAt_cuspMap hb hy)
  · rw [hmf'.mfderiv]
    exact A.bijective
  · rw [hmf'.mfderiv]
    rfl
  · refine (Manifold.Orientation.reindex_finCongr_self _ _).trans ?_
    have hA : _root_.Orientation.map (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) A
        planeOrientation = planeOrientation :=
      (_root_.Orientation.map_eq_iff_det_pos planeOrientation A (by simp)).2 hL
    exact hA.trans (Basis.orientation_reindex _ _)

omit hs in
/-- A positive similarity of the plane is a local diffeomorphism which preserves the
orientation. -/
theorem isLocalDiffeomorphAt_repr_affine (a : ℂ) {c : ℂ} (hc : c ≠ 0)
    (u : EuclideanSpace ℝ (Fin 2)) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (fun u => Complex.orthonormalBasisOneI.repr
        (a + c * Complex.orthonormalBasisOneI.repr.symm u)) u ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
        (fun u => Complex.orthonormalBasisOneI.repr
          (a + c * Complex.orthonormalBasisOneI.repr.symm u)) u := by
  set Te : ℂ ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    Complex.orthonormalBasisOneI.repr.toContinuousLinearEquiv
  set M : ℂ →L[ℝ] ℂ := ContinuousLinearMap.mul ℝ ℂ c
  have hd : HasFDerivAt (fun u => Te (a + M (Te.symm u)))
      ((Te : ℂ →L[ℝ] _).comp (M.comp (Te.symm : _ →L[ℝ] ℂ))) u :=
    Te.hasFDerivAt.comp u ((M.hasFDerivAt.comp u Te.symm.hasFDerivAt).const_add a)
  have hdet : 0 < LinearMap.det
      (fderiv ℝ (fun u => Te (a + M (Te.symm u))) u).toLinearMap := by
    rw [hd.fderiv]
    change 0 < LinearMap.det ((Te.toLinearEquiv : ℂ →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) ∘ₗ
      (M : ℂ →ₗ[ℝ] ℂ) ∘ₗ (Te.toLinearEquiv.symm : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] ℂ))
    rw [LinearMap.det_conj, det_complex]
    have h2 : 0 < c.re * c.re + c.im * c.im := by
      rw [← normSq_apply]
      exact normSq_pos.2 hc
    simpa [M] using h2
  have hpos : (Manifold.Orientation.euclidean 2).PreservesAt (Manifold.Orientation.euclidean 2)
      (fun u => Te (a + M (Te.symm u))) u :=
    Manifold.Orientation.preservesAt_ofModel_of_det_pos _ hdet
  refine ⟨Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
    BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun v => ?_) ?_, hpos⟩
  · exact ((Te.contDiff.comp (contDiff_const.add (M.contDiff.comp Te.symm.contDiff))).contMDiff
      ).contMDiffAt
  · obtain ⟨A, hA, -⟩ := hpos
    change Bijective (mfderiv (𝓡 2) (𝓡 2) (fun u => Te (a + M (Te.symm u))) u)
    rw [show ⇑(mfderiv (𝓡 2) (𝓡 2) (fun u => Te (a + M (Te.symm u))) u) = ⇑A from
      funext fun v => (hA v).symm]
    exact A.bijective

variable [Nonempty (IdealRealization side)]

/-- The inverse of the chart around the cusps at a point of a punctured disc round a centre. -/
theorem exists_invFunOn_cuspMapC (c₀ : F × Fin 3) {w : ℂ}
    (hw : w ≠ cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀))
    (hlt : ‖w - cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀)‖ < 1 / 4) :
    invFunOn (cuspMapC hs.out hb) (cuspDomain side) w ∈ cuspDomain side ∧
      cuspMapC hs.out hb (invFunOn (cuspMapC hs.out hb) (cuspDomain side) w) = w := by
  obtain ⟨z, hz, hzw⟩ := exists_cuspMapC_eq hs.out hb c₀ hw hlt
  exact ⟨invFunOn_mem ⟨z, hz, hzw⟩, invFunOn_eq ⟨z, hz, hzw⟩⟩

/-- **The inverse of the chart around the cusps is a positive local diffeomorphism**: read on a
turned and scaled disc round a centre, off that centre. -/
theorem isLocalDiffeomorphAt_invFunOn_cuspMapC (c₀ : F × Fin 3) {c : ℂ} (hc : ‖c‖ = 1 / 4)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (hu1 : ‖Complex.orthonormalBasisOneI.repr.symm u‖ < 1) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ (fun u => invFunOn (cuspMapC hs.out hb) (cuspDomain side)
        (cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀) +
          c * Complex.orthonormalBasisOneI.repr.symm u)) u ∧
      (Manifold.Orientation.euclidean 2).PreservesAt (orientation (side := side))
        (fun u => invFunOn (cuspMapC hs.out hb) (cuspDomain side)
          (cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀) +
            c * Complex.orthonormalBasisOneI.repr.symm u)) u := by
  set a := cuspCentre (CuspCycle.label (cornerPerm hs.out hb) c₀)
  set T := Complex.orthonormalBasisOneI.repr
  set w := a + c * T.symm u with hwdef
  have hc0 : c ≠ 0 := fun h => by rw [h, norm_zero] at hc; norm_num at hc
  have hu0 : T.symm u ≠ 0 := fun h => hu (by rw [← T.apply_symm_apply u, h, map_zero])
  have hlt : ‖w - a‖ < 1 / 4 := by
    rw [hwdef, add_sub_cancel_left, norm_mul, hc]
    linarith
  obtain ⟨hzd, hzw⟩ := exists_invFunOn_cuspMapC hb c₀
    (w := w) (fun h => mul_ne_zero hc0 hu0 (add_eq_left.1 h)) hlt
  set z := invFunOn (cuspMapC hs.out hb) (cuspDomain side) w with hzdef
  obtain ⟨hq, hqo⟩ := isLocalDiffeomorphAt_repr_cuspMapC hb hzd
  obtain ⟨he, heo⟩ := isLocalDiffeomorphAt_repr_affine a hc0 u
  set G := fun u => invFunOn (cuspMapC hs.out hb) (cuspDomain side) (a + c * T.symm u) with hG
  set e := fun u => T (a + c * T.symm u) with hedef
  have hGu : G u = z := rfl
  obtain ⟨Φ, hΦz, hΦe⟩ := hq
  have heu : e u = Φ z := by
    rw [← hΦe hΦz]
    change e u = T (cuspMapC hs.out hb z)
    rw [hzw]
  have htgt : e u ∈ Φ.target := heu ▸ Φ.map_source hΦz
  have hback : Φ.symm (e u) = z := by rw [heu]; exact Φ.left_inv hΦz
  have hev : G =ᶠ[𝓝 u] Φ.symm ∘ e := by
    have h1 : ∀ᶠ v in 𝓝 u, e v ∈ Φ.target ∧ Φ.symm (e v) ∈ cuspDomain side := by
      refine (he.contMDiffAt.continuousAt.eventually_mem (Φ.open_target.mem_nhds htgt)).and ?_
      refine ((Φ.symm.contMDiffOn.continuousOn.continuousAt
        (Φ.open_target.mem_nhds htgt)).comp he.contMDiffAt.continuousAt).eventually_mem ?_
      rw [comp_apply, hback]
      exact isOpen_cuspDomain.mem_nhds hzd
    filter_upwards [h1] with v hv
    have hm : cuspMapC hs.out hb (Φ.symm (e v)) = a + c * T.symm v := by
      refine T.injective ?_
      exact (hΦe (Φ.map_target hv.1)).trans (Φ.right_inv hv.1)
    change invFunOn (cuspMapC hs.out hb) (cuspDomain side) (a + c * T.symm v) = Φ.symm (e v)
    rw [← hm]
    exact injOn_cuspMapC hs.out hb (invFunOn_mem ⟨_, hv.2, rfl⟩) hv.2
      (invFunOn_eq (f := cuspMapC hs.out hb) ⟨_, hv.2, rfl⟩)
  have hloc : IsLocalDiffeomorphAt (𝓡 2) (𝓡∂ 2) ∞ G u :=
    Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq
      (he.comp (𝓡∂ 2) (IdealRealization side) (g := Φ.symm) ⟨Φ.symm, htgt, fun _ _ => rfl⟩)
      hev.symm
  have hq' : IsLocalDiffeomorphAt (𝓡∂ 2) (𝓡 2) ∞
      (fun z => T (cuspMapC hs.out hb z)) z := ⟨Φ, hΦz, hΦe⟩
  refine ⟨hloc, Manifold.Orientation.PreservesAt.of_comp_left
    (o'' := Manifold.Orientation.euclidean 2)
    (g := fun z => T (cuspMapC hs.out hb z)) (hGu ▸ hqo) (heo.congr_of_eventuallyEq ?_)
    (hGu ▸ hq'.contMDiffAt.mdifferentiableAt (by simp))
    (hloc.contMDiffAt.mdifferentiableAt (by simp))⟩
  filter_upwards [hev, he.contMDiffAt.continuousAt.eventually_mem (Φ.open_target.mem_nhds htgt)]
    with v hv hv'
  change e v = T (cuspMapC hs.out hb (G v))
  rw [hv, comp_apply]
  exact ((hΦe (Φ.map_target hv')).trans (Φ.right_inv hv')).symm

end IdealRealization

end Surface

end
