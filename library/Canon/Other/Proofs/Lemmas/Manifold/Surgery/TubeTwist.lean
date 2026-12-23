import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Equivalence.TubeSystem
import Canon.Other.Proofs.Manifold.LensSpace.Orientation

/-!
# Twisting tubes along their circles

In tubes, turning each circle by a function of the disc coordinate that is one outside a disc
gives a map of the whole manifold, the identity outside. Twists by two functions compose to the
twist by their product, and where the function is smooth the twist is an orientation preserving
local diffeomorphism.

## Main definitions

* `Canon.tubeTwist`: the twist.

## Main results

* `Canon.IsTubeSystem.isLocalDiffeomorphAt_tubeTwist`
* `Canon.IsTubeSystem.preservesOrientationAt_tubeTwist`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Link (tubeCover onSolidTorus onSolidTorus_tubeCover surjective_tubeCover)

/-- The shear `(u, z) ↦ (k u + F z, z)` of the cover, for `k = ±1`, is a local diffeomorphism
where `F` is smooth. -/
theorem isLocalDiffeomorphAt_coverShear {k : ℝ} (hk : k * k = 1) {F : ℂ → ℝ} {U : Set ℂ}
    (hU : IsOpen U) (hF : ContDiffOn ℝ ∞ F U) {p : ℝ × ℂ} (hp : p.2 ∈ U) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞
      (fun q : ℝ × ℂ => (k * q.1 + F q.2, q.2)) p := by
  have hF' : ContDiffOn ℝ ∞ (fun q : ℝ × ℂ => F q.2) (univ ×ˢ U) :=
    hF.comp contDiffOn_snd fun q hq => hq.2
  refine ⟨{ toFun := fun q => (k * q.1 + F q.2, q.2)
            invFun := fun q => (k * (q.1 - F q.2), q.2)
            source := univ ×ˢ U
            target := univ ×ˢ U
            map_source' := fun q hq => ⟨trivial, hq.2⟩
            map_target' := fun q hq => ⟨trivial, hq.2⟩
            left_inv' := fun q _ => Prod.ext
              (show k * (k * q.1 + F q.2 - F q.2) = q.1 by
                rw [add_sub_cancel_right, ← mul_assoc, hk, one_mul]) rfl
            right_inv' := fun q _ => Prod.ext
              (show k * (k * (q.1 - F q.2)) + F q.2 = q.1 by
                rw [← mul_assoc, hk, one_mul, sub_add_cancel]) rfl
            open_source := isOpen_univ.prod hU
            open_target := isOpen_univ.prod hU
            contMDiffOn_toFun :=
              (((contDiffOn_const.mul contDiffOn_fst).add hF').prodMk contDiffOn_snd).contMDiffOn
            contMDiffOn_invFun :=
              ((contDiffOn_const.mul (contDiffOn_fst.sub hF')).prodMk contDiffOn_snd).contMDiffOn },
    ⟨trivial, hp⟩, fun _ _ => rfl⟩

/-- The shear `(u, z) ↦ (u + F z, z)` preserves the orientation of the cover. -/
theorem preservesOrientationAt_coverShear {F : ℂ → ℝ} {p : ℝ × ℂ}
    (hF : DifferentiableAt ℝ F p.2) :
    PreservesOrientationAt SolidTorus.coverManifoldOrientation SolidTorus.coverManifoldOrientation
      (fun q : ℝ × ℂ => (q.1 + F q.2, q.2)) p := by
  let L := fderiv ℝ F p.2
  let D : ℝ × ℂ →L[ℝ] ℝ × ℂ :=
    (ContinuousLinearMap.fst ℝ ℝ ℂ + L.comp (ContinuousLinearMap.snd ℝ ℝ ℂ)).prod
      (ContinuousLinearMap.snd ℝ ℝ ℂ)
  have hD : HasFDerivAt (fun q : ℝ × ℂ => (q.1 + F q.2, q.2)) D p :=
    (hasFDerivAt_fst.add (hF.hasFDerivAt.comp p hasFDerivAt_snd)).prodMk hasFDerivAt_snd
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)
    (fun q : ℝ × ℂ => (q.1 + F q.2, q.2)) p).toLinearMap
    SolidTorus.coverOrientation SolidTorus.coverOrientation
  rw [show differential 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) (fun q : ℝ × ℂ => (q.1 + F q.2, q.2)) p = D from
    mfderiv_eq_fderiv.trans hD.fderiv]
  refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
  rw [← LinearMap.det_toMatrix SolidTorus.coverBasis, Matrix.det_fin_three]
  simp [LinearMap.toMatrix_apply, SolidTorus.coverBasis, D]
  rw [show ({ re := 0, im := 0 } : ℂ) = 0 from rfl, map_zero, add_zero]
  exact one_pos

variable {M : Type*} {n : ℕ} {J : Fin n → ℝ × ℂ → M}

open Classical in
/-- The circles of the tubes turned by a function of the disc coordinate; outside the tubes
nothing moves. -/
def tubeTwist (J : Fin n → ℝ × ℂ → M) (f : ℂ → Circle) (x : M) : M :=
  if hx : ∃ q : Fin n × (ℝ × ℂ), J q.1 q.2 = x then
    onSolidTorus (J hx.choose.1) ((tubeCover hx.choose.2).1 * f hx.choose.2.2, hx.choose.2.2)
  else x

variable [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f f' : ℂ → Circle}

namespace IsTubeSystem

/-- The twist in the coordinates of a tube. -/
theorem tubeTwist_apply (h : IsTubeSystem J) (i : Fin n) (p : ℝ × ℂ) :
    tubeTwist J f (J i p) = onSolidTorus (J i) ((tubeCover p).1 * f p.2, p.2) := by
  have hx : ∃ q : Fin n × (ℝ × ℂ), J q.1 q.2 = J i p := ⟨(i, p), rfl⟩
  obtain ⟨hi, hz, k, hk⟩ := h.eq_imp _ _ _ _ hx.choose_spec
  rw [tubeTwist, dif_pos hx, hi, hz,
    show (tubeCover hx.choose.2).1 = (tubeCover p).1 from
      Circle.exp_eq_exp.2 ⟨-k, by rw [hk]; push_cast; ring⟩]

/-- The twist through a lift of the function. -/
theorem tubeTwist_lift (h : IsTubeSystem J) (i : Fin n) (u : ℝ) (z : ℂ) {v : ℝ}
    (hv : Circle.exp (2 * Real.pi * v) = f z) :
    tubeTwist J f (J i (u, z)) = J i (u + v, z) := by
  rw [h.tubeTwist_apply, ← onSolidTorus_tubeCover (h.periodic i) (u + v, z)]
  refine congrArg (onSolidTorus (J i)) (Prod.ext ?_ rfl)
  show Circle.exp _ * _ = Circle.exp _
  rw [← hv, ← Circle.exp_add, mul_add]

/-- Where the function is one nothing moves. -/
theorem tubeTwist_eq_self (h : IsTubeSystem J) {x : M}
    (hx : ∀ i p, J i p = x → f p.2 = 1) : tubeTwist J f x = x := by
  by_cases hq : ∃ q : Fin n × (ℝ × ℂ), J q.1 q.2 = x
  · obtain ⟨⟨i, u, z⟩, rfl⟩ := hq
    rw [h.tubeTwist_lift i u z (v := 0) (by simpa using (hx i (u, z) rfl).symm), add_zero]
  · rw [tubeTwist, dif_neg hq]

/-- Twists compose to the twist by the product. -/
theorem tubeTwist_tubeTwist (h : IsTubeSystem J) (x : M) :
    tubeTwist J f' (tubeTwist J f x) = tubeTwist J (f * f') x := by
  by_cases hq : ∃ q : Fin n × (ℝ × ℂ), J q.1 q.2 = x
  · obtain ⟨⟨i, u, z⟩, rfl⟩ := hq
    obtain ⟨v, hv⟩ := Circle.exp_surjective (f z)
    obtain ⟨v', hv'⟩ := Circle.exp_surjective (f' z)
    have hπ : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    rw [h.tubeTwist_lift i u z (v := v / (2 * Real.pi)) (by rw [mul_div_cancel₀ _ hπ, hv]),
      h.tubeTwist_lift i _ z (v := v' / (2 * Real.pi)) (by rw [mul_div_cancel₀ _ hπ, hv']),
      h.tubeTwist_lift i u z (f := f * f') (v := v / (2 * Real.pi) + v' / (2 * Real.pi))
        (by rw [mul_add, Circle.exp_add, mul_div_cancel₀ _ hπ, mul_div_cancel₀ _ hπ, hv, hv']
            rfl), add_assoc]
  · simp [tubeTwist, hq]

/-- Outside the images of a disc nothing moves, near every such point. -/
theorem tubeTwist_eventuallyEq_id [T2Space M] (h : IsTubeSystem J) {R : ℝ}
    (hf : ∀ z : ℂ, R ≤ ‖z‖ → f z = 1) {x : M}
    (hx : ∀ i p, J i p = x → R < ‖p.2‖) : tubeTwist J f =ᶠ[𝓝 x] id := by
  have hc : IsClosed (⋃ i, J i '' (univ ×ˢ Metric.closedBall (0 : ℂ) R)) :=
    isClosed_iUnion_of_finite fun i =>
      (h.isCompact_image i (isCompact_closedBall 0 R)).isClosed
  filter_upwards [hc.isOpen_compl.mem_nhds fun hm => by
    obtain ⟨i, p, ⟨-, hp⟩, rfl⟩ := mem_iUnion.1 hm
    exact (hx i p rfl).not_ge (by simpa using hp)] with y hy
  refine h.tubeTwist_eq_self fun i p hp => hf _ (not_lt.1 fun hlt => hy ?_)
  exact mem_iUnion.2 ⟨i, p, ⟨trivial, by simpa using hlt.le⟩, hp⟩

variable {G : ℂ → ℝ} {U : Set ℂ}

/-- Near a point with a smooth lift the twist is a shear in the coordinates of the tube. -/
theorem tubeTwist_comp_eventuallyEq (h : IsTubeSystem J) (i : Fin n) {p : ℝ × ℂ}
    (hG : ∀ᶠ z in 𝓝 p.2, Circle.exp (2 * Real.pi * G z) = f z) :
    tubeTwist J f ∘ J i =ᶠ[𝓝 p] J i ∘ fun q : ℝ × ℂ => (q.1 + G q.2, q.2) := by
  filter_upwards [(continuous_snd.tendsto p).eventually hG] with q hq
  exact h.tubeTwist_lift i q.1 q.2 hq

/-- Where the function has a smooth lift the twist is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_tubeTwist [T2Space M] (h : IsTubeSystem J) {R : ℝ}
    (hf : ∀ z : ℂ, R ≤ ‖z‖ → f z = 1) {x : M}
    (hlift : ∀ i p, J i p = x → ∃ (G : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ p.2 ∈ U ∧
      ContDiffOn ℝ ∞ G U ∧ ∀ z ∈ U, Circle.exp (2 * Real.pi * G z) = f z) :
    IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ (tubeTwist J f) x := by
  by_cases hq : ∃ q : Fin n × (ℝ × ℂ), J q.1 q.2 = x
  · obtain ⟨⟨i, p⟩, rfl⟩ := hq
    obtain ⟨G, V, hVo, hpV, hGV, hGf⟩ := hlift i p rfl
    refine (h.isLocalDiffeomorph i p).of_comp_right
      (IsLocalDiffeomorphAt.congr_of_eventuallyEq ?_ (h.tubeTwist_comp_eventuallyEq i (eventually_of_mem (hVo.mem_nhds hpV) hGf)))
    refine IsLocalDiffeomorphAt.comp _ _ ?_ (h.isLocalDiffeomorph i _)
    simpa using isLocalDiffeomorphAt_coverShear (k := 1) (by norm_num) hVo hGV hpV
  · exact ((Diffeomorph.refl (𝓡 3) M ∞).isLocalDiffeomorph x).congr_of_eventuallyEq
      (h.tubeTwist_eventuallyEq_id hf fun i p hp => absurd ⟨(i, p), hp⟩ hq)

/-- Where the function has a smooth lift the twist preserves orientation. -/
theorem preservesOrientationAt_tubeTwist [T2Space M] [IsManifold (𝓡 3) ∞ M]
    (h : IsTubeSystem J) {o : ManifoldOrientation (𝓡 3) M}
    (hpos : ∀ i p, PreservesOrientationAt SolidTorus.coverManifoldOrientation o (J i) p)
    {R : ℝ} (hf : ∀ z : ℂ, R ≤ ‖z‖ → f z = 1) {x : M}
    (hlift : ∀ i p, J i p = x → ∃ (G : ℂ → ℝ) (U : Set ℂ), IsOpen U ∧ p.2 ∈ U ∧
      ContDiffOn ℝ ∞ G U ∧ ∀ z ∈ U, Circle.exp (2 * Real.pi * G z) = f z) :
    PreservesOrientationAt o o (tubeTwist J f) x := by
  by_cases hq : ∃ q : Fin n × (ℝ × ℂ), J q.1 q.2 = x
  · obtain ⟨⟨i, p⟩, rfl⟩ := hq
    obtain ⟨G, V, hVo, hpV, hGV, hGf⟩ := hlift i p rfl
    have hG : ContDiffAt ℝ ∞ G p.2 := hGV.contDiffAt (hVo.mem_nhds hpV)
    have hJd : ∀ q, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (J i) q := fun q =>
      (h.isLocalDiffeomorph i q).mdifferentiableAt (by simp)
    have hd : DifferentiableAt ℝ (fun q : ℝ × ℂ => (q.1 + G q.2, q.2)) p :=
      (differentiableAt_fst.add ((hG.differentiableAt (by simp)).comp p differentiableAt_snd)).prodMk
        differentiableAt_snd
    refine (hpos i p).of_comp_right ?_
      ((h.isLocalDiffeomorphAt_tubeTwist hf hlift).mdifferentiableAt (by simp)) (hJd p)
    exact ((hpos i _).comp (preservesOrientationAt_coverShear (hG.differentiableAt (by simp)))
      (hJd _) hd.mdifferentiableAt).congr
      (h.tubeTwist_comp_eventuallyEq i (eventually_of_mem (hVo.mem_nhds hpV) hGf))
  · exact (preservesOrientationAt_id x).congr
      (h.tubeTwist_eventuallyEq_id hf fun i p hp => absurd ⟨(i, p), hp⟩ hq)

end IsTubeSystem

end Canon

end
