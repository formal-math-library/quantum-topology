import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Band
import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# A side of a band as a punctured disc

The positive side of a band in a surface, read in polar coordinates, is an injective local
diffeomorphism of the punctured plane: the core of the band is pushed into the puncture.

## Main definitions

* `Canon.bandPolar e`: the positive side of the band `e` on the punctured plane.
* `Canon.turnPolar`: polar coordinates of the plane, the angle measured in turns.
-/

noncomputable section

open Set Filter Function Module
open Complex (orthonormalBasisOneI)
open scoped Topology ContDiff Manifold Real

namespace Canon

/-- The point of the plane with angle `q.1` turns and signed radius `q.2`. -/
def turnPolar (q : ℝ × ℝ) : EuclideanSpace ℝ (Fin 2) :=
  orthonormalBasisOneI.repr ((q.2 : ℂ) * Complex.exp ((2 * π * q.1 : ℝ) * Complex.I))

/-- The positive side of a band, read on the plane in polar coordinates. -/
def bandPolar {M : Type*} (e : ℝ × ℝ → M) (v : EuclideanSpace ℝ (Fin 2)) : M :=
  e ((orthonormalBasisOneI.repr.symm v).arg / (2 * π), ‖v‖)

/-- The length of a point in polar coordinates is the absolute value of its radius. -/
theorem norm_turnPolar (q : ℝ × ℝ) : ‖turnPolar q‖ = |q.2| := by
  simp only [turnPolar, LinearIsometryEquiv.norm_map, norm_mul, Complex.norm_exp_ofReal_mul_I,
    mul_one, Complex.norm_real, Real.norm_eq_abs]

/-- Polar coordinates depend smoothly on angle and radius. -/
theorem contDiff_turnPolar : ContDiff ℝ ∞ turnPolar :=
  orthonormalBasisOneI.repr.contDiff.comp
    ((Complex.ofRealCLM.contDiff.comp contDiff_snd).mul
      (Complex.contDiff_exp.comp
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_fst)).mul contDiff_const)))

/-- Every point is read back from its argument and length. -/
theorem turnPolar_arg (v : EuclideanSpace ℝ (Fin 2)) :
    turnPolar ((orthonormalBasisOneI.repr.symm v).arg / (2 * π), ‖v‖) = v := by
  have h1 : 2 * π * ((orthonormalBasisOneI.repr.symm v).arg / (2 * π)) =
      (orthonormalBasisOneI.repr.symm v).arg := by field_simp
  have h2 : ‖v‖ = ‖orthonormalBasisOneI.repr.symm v‖ := (LinearIsometryEquiv.norm_map _ v).symm
  simp only [turnPolar, h1, h2, Complex.norm_mul_exp_arg_mul_I]
  exact LinearIsometryEquiv.apply_symm_apply _ v

/-- Two polar coordinates of positive radius name one point only if the angles differ by whole
turns. -/
theorem turnPolar_eq {p q : ℝ × ℝ} (hp : 0 < p.2) (hq : 0 < q.2)
    (h : turnPolar p = turnPolar q) : p.2 = q.2 ∧ ∃ m : ℤ, q.1 = p.1 + m := by
  have h2 : p.2 = q.2 := by
    have := congrArg (fun v => ‖v‖) h
    simpa [norm_turnPolar, abs_of_pos hp, abs_of_pos hq] using this
  refine ⟨h2, ?_⟩
  have h3 := orthonormalBasisOneI.repr.injective h
  rw [h2] at h3
  obtain ⟨m, hm⟩ := Complex.exp_eq_exp_iff_exists_int.1
    (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hq.ne') h3)
  have := congrArg Complex.im hm
  simp at this
  refine ⟨-m, ?_⟩
  push_cast
  exact mul_left_cancel₀ Real.two_pi_pos.ne' (by linarith)

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {e : ℝ × ℝ → M}

/-- On the positive side the band is its side composed with polar coordinates. -/
theorem IsAnnularBand.bandPolar_turnPolar (he : IsAnnularBand (𝓡 2) e) {q : ℝ × ℝ} (hq : 0 < q.2) :
    bandPolar e (turnPolar q) = e q := by
  have hr : 0 < ‖turnPolar q‖ := by rwa [norm_turnPolar, abs_of_pos hq]
  obtain ⟨h2, m, h1⟩ := turnPolar_eq (p :=
    ((orthonormalBasisOneI.repr.symm (turnPolar q)).arg / (2 * π),
    ‖turnPolar q‖)) hr hq (turnPolar_arg _)
  show e (_, _) = e q
  simp only at h1 h2
  rw [← he.apply_add_int _ _ m, h2, ← h1]

/-- The side is one to one on the punctured plane. -/
theorem IsAnnularBand.injOn_bandPolar (he : IsAnnularBand (𝓡 2) e) : InjOn (bandPolar e) {0}ᶜ := by
  intro v _ w _ h
  obtain ⟨h2, m, h1⟩ := he.injective_mod _ _ h
  simp only at h1 h2
  rw [← turnPolar_arg v, ← turnPolar_arg w, h1, h2]
  simp only [turnPolar]
  refine congrArg _ (congrArg _ ?_)
  rw [Complex.exp_eq_exp_iff_exists_int]
  exact ⟨-m, by push_cast; ring⟩

/-- Near a non-zero point the polar coordinates have a smooth branch. -/
theorem exists_polar_branch {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    ∃ L : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ, ContDiffAt ℝ ∞ L v ∧
      ∀ᶠ w in 𝓝 v, 0 < (L w).2 ∧ turnPolar (L w) = w := by
  have hP : ContDiff ℝ ∞ orthonormalBasisOneI.repr.symm :=
    orthonormalBasisOneI.repr.symm.contDiff
  have harg : ∀ z : ℂ, z ∈ Complex.slitPlane → ContDiffAt ℝ ∞ Complex.arg z := fun z hz => by
    rw [show Complex.arg = fun z => (Complex.log z).im from funext fun z => (Complex.log_im z).symm]
    exact Complex.imCLM.contDiff.contDiffAt.comp z ((Complex.contDiffAt_log hz).restrict_scalars ℝ)
  have hpos : ∀ᶠ w in 𝓝 v, 0 < ‖w‖ :=
    (continuous_norm.tendsto v).eventually (lt_mem_nhds (norm_pos_iff.2 hv))
  have hz : orthonormalBasisOneI.repr.symm v ≠ 0 := fun h =>
    hv (orthonormalBasisOneI.repr.symm.map_eq_zero_iff.1 h)
  rcases Complex.mem_slitPlane_or_neg_mem_slitPlane hz with h | h
  · exact ⟨fun w => ((orthonormalBasisOneI.repr.symm w).arg / (2 * π), ‖w‖),
      (((harg _ h).comp v hP.contDiffAt).div_const _).prodMk (contDiffAt_norm ℝ hv),
      hpos.mono fun w hw => ⟨hw, turnPolar_arg w⟩⟩
  · refine ⟨fun w => ((-orthonormalBasisOneI.repr.symm w).arg / (2 * π) + 1 / 2, ‖w‖),
      ((((harg _ h).comp v hP.neg.contDiffAt).div_const _).add contDiffAt_const).prodMk
        (contDiffAt_norm ℝ hv), hpos.mono fun w hw => ⟨hw, ?_⟩⟩
    have h1 : 2 * π * ((-orthonormalBasisOneI.repr.symm w).arg / (2 * π) + 1 / 2) =
        (-orthonormalBasisOneI.repr.symm w).arg + π := by field_simp
    have h2 : ‖w‖ = ‖-orthonormalBasisOneI.repr.symm w‖ := by
      rw [norm_neg]; exact (LinearIsometryEquiv.norm_map _ w).symm
    simp only [turnPolar, h1, h2, Complex.ofReal_add, add_mul, Complex.exp_add,
      Complex.exp_pi_mul_I, Complex.norm_mul_exp_arg_mul_I, mul_neg, mul_one, neg_neg]
    exact LinearIsometryEquiv.apply_symm_apply _ w

variable [IsManifold (𝓡 2) ∞ M]

omit [IsManifold (𝓡 2) ∞ M] in
/-- Near a non-zero point the side is smooth with bijective differential. -/
theorem IsAnnularBand.contMDiffAt_bandPolar (he : IsAnnularBand (𝓡 2) e)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) : ContMDiffAt (𝓡 2) (𝓡 2) ∞ (bandPolar e) v ∧
      Bijective (mfderiv (𝓡 2) (𝓡 2) (bandPolar e) v) := by
  obtain ⟨L, hL, hev⟩ := exists_polar_branch hv
  have heq : bandPolar e =ᶠ[𝓝 v] e ∘ L := hev.mono fun w hw => by
    conv_lhs => rw [← hw.2]
    exact he.bandPolar_turnPolar hw.1
  have hd : HasFDerivAt L (fderiv ℝ L v) v := (hL.differentiableAt (by simp)).hasFDerivAt
  have hinj : Injective (fderiv ℝ L v) := by
    have hc := ((contDiff_turnPolar.differentiable (by simp) (L v)).hasFDerivAt.comp v hd)
      |>.congr_of_eventuallyEq (f₁ := id) (hev.mono fun w hw => hw.2.symm)
    have hid := hc.unique (hasFDerivAt_id v)
    intro a b hab
    have := congrArg (fderiv ℝ turnPolar (L v)) hab
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, hid] at this
    exact this
  have hbij : Bijective (fderiv ℝ L v) :=
    ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by simp)).1 hinj⟩
  refine ⟨((he.contMDiff (L v)).comp v hL.contMDiffAt).congr_of_eventuallyEq heq, ?_⟩
  rw [heq.mfderiv_eq, mfderiv_comp v (he.contMDiff.mdifferentiableAt (by simp))
    (hL.differentiableAt (by simp)).mdifferentiableAt, mfderiv_eq_fderiv]
  exact (he.bijective_mfderiv (L v)).comp hbij

omit [IsManifold (𝓡 2) ∞ M] in
/-- The side is a local diffeomorphism of the punctured plane. -/
theorem IsAnnularBand.isLocalDiffeomorphAt_bandPolar (he : IsAnnularBand (𝓡 2) e)
    {v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 2) (𝓡 2) ∞ (bandPolar e) v :=
  isLocalDiffeomorphAt_of_injOn isOpen_compl_singleton
    (fun _ hw => (he.contMDiffAt_bandPolar hw).1.contMDiffWithinAt) he.injOn_bandPolar
    (fun _ hw => (he.contMDiffAt_bandPolar hw).2) hv

/-- For one of the two orientations of the plane the side preserves orientations. -/
theorem IsAnnularBand.exists_preservesOrientationAt_bandPolar (he : IsAnnularBand (𝓡 2) e)
    (o : ManifoldOrientation (𝓡 2) M) :
    ∃ q : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      ∀ v : EuclideanSpace ℝ (Fin 2), v ≠ 0 → PreservesOrientationAt q o (bandPolar e) v := by
  let q₀ : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)) :=
    ManifoldOrientation.ofVectorSpace (finBasis ℝ _).orientation
  have hconn : IsPreconnected ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 2))) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by simp [← Module.finrank_eq_rank]) 0).isPreconnected
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : EuclideanSpace ℝ (Fin 2))
  have key : ∀ q : ManifoldOrientation (𝓡 2) (EuclideanSpace ℝ (Fin 2)),
      PreservesOrientationAt q o (bandPolar e) v₀ →
      ∀ v, v ≠ 0 → PreservesOrientationAt q o (bandPolar e) v := fun q hq v hv =>
    hq.of_isPreconnected hconn (fun y hy => (he.contMDiffAt_bandPolar hy).1.of_le (by simp))
      (fun y hy => (he.contMDiffAt_bandPolar hy).2) hv₀ hv
  rcases preservesOrientationAt_or_neg (o := q₀) (o' := o)
    (he.contMDiffAt_bandPolar hv₀).2 with h | h
  · exact ⟨q₀, key q₀ h⟩
  · exact ⟨-q₀, key _ (preservesOrientationAt_neg_left_iff.2 h)⟩

end Canon

end
